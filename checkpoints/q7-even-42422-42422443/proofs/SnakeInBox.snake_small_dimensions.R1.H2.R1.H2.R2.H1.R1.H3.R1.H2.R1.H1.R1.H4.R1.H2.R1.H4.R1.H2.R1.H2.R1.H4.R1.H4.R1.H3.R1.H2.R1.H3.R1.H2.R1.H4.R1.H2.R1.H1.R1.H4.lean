import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s28870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927831143637172248) (lf 1099005860212703320) (lf 57349)) (node (lf 10773348927598900822020) (lf 8855355973274968883224) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 958547) (lf 122609640030220) (lf 958547) (lf 958547)) (node (lf 113643749955258445145505848) (lf 882806686598234124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268778631) (lf 1116988376039227438) (lf 10268778631) (lf 10268778631)) (node (lf 1089973376418857106) (lf 918829986595848232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510190621) (lf 122606687453222) (lf 6510190621) (lf 6510190621)) (node (lf 8658067569) (lf 8560117993903508357140) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946361877) (lf 1135019267223158860) (lf 1946361877) (lf 1946361877)) (node (lf 11585104751532957843482) (lf 136347495432244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 122609640243282) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 1098987168514752548) (lf 3244331) (lf 3244331))) (node (node (lf 14698111115) (lf 1116971880478572560) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 8265105227498765598796) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 7305712368694143107080) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3244397) (lf 882803390747803698) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335435) (lf 107212853215260) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 819740897712603164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106587207) (lf 882786897200971796) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 111056580591628) (lf 8389615731) (lf 8389615731))) (node (node (lf 9887580933094851559428) (lf 131952334995508) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716797751741415444) (lf 1008908577555300392) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 140752589668512) (lf 891810589130145842) (lf 140752589668512) (lf 140752589668512)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 1135024764781297750) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1080987063388209204) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 666607512983797768) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 1044926379994726438) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 8265069165716397735952) (lf 188431) (lf 188431)) (node (lf 5167947789) (lf 8265123247394833252438) (lf 5167947789) (lf 5167947789)) (node (lf 16443662547) (lf 882780301003620360) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 9002893914660080746552) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 10939170856) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 1008892084880834588) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526426882073) (lf 105014500835364) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 891794094777729044) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 918836589504331834) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1135020364117164072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 105015709368376) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 1098969576328445988) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 1135043458626453624) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940561512599404548) (lf 8265060181606887161914) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 137454927306954) (lf 7231790284410349322248) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293511) (lf 7748515307749944885286) (lf 3293511) (lf 3293511))) (node (node (lf 1564815) (lf 83566373699608) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 666607518017028104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 801722100888010764) (lf 139104933028083) (lf 139104933028083)) (node (lf 878285499884830736) (lf 9002902928456405270596) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13355901063) (lf 123158389325864) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 134153237332004) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105595) (lf 882786895388819476) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 136350381572160) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 7896125293534955274286) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241477) (lf 107759388057668) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 882806686598234148) (lf 3359007) (lf 3359007))) (node (node (lf 828750302635278484) (lf 702640710196887568) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630345) (lf 1080981565829988416) (lf 1630345) (lf 1630345)) (node (lf 16175194343) (lf 747672307753074696) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 828760191729549354) (lf 3440993) (lf 3440993))) (node (node (lf 15100813469) (lf 1134990677303001112) (lf 15100813469) (lf 15100813469)) (node (lf 7718232147) (lf 1044940126038065160) (lf 7718232147) (lf 7718232147)) (node (lf 16712130775) (lf 127550328438796) (lf 16712130775) (lf 16712130775)) (node (lf 981874338628845584) (lf 945864779305205830) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 548883) (lf 981891931351760920) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 8265105198911463276568) (lf 56628003282983) (lf 56628003282983)) (node (lf 7852417045) (lf 127556167467020) (lf 7852417045) (lf 7852417045)) (node (lf 136905775456441) (lf 1044936275599491084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1138699) (lf 107214597963828) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 112155286732840) (lf 64325255864371) (lf 64325255864371)) (node (lf 1024029) (lf 107764957872170) (lf 1024029) (lf 1024029)) (node (lf 8658034785) (lf 7748515297854340235284) (lf 8658034785) (lf 8658034785))) (node (node (lf 83417800140907063963435012) (lf 1008919579315667022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 981896874993221684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 127550328922200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 115454627168292) (lf 3408175) (lf 3408175))) (node (node (lf 15944730714125) (lf 927820693310537744) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 9298140910026889052236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 7231952413996934955016) (lf 17248952553) (lf 17248952553)) (node (lf 3375473) (lf 1044932977064869938) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 918841536836894748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 981870486713860124) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215052822) (lf 945860935041040404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 1044950569250865164) (lf 8255332411) (lf 8255332411))) (node (node (lf 9887797112474236461060) (lf 107214598045750) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 131948912050216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 105015306715186) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 1044916484659019796) (lf 3260675) (lf 3260675))) (node (node (lf 10268893319) (lf 1008926176385433690) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 1135039055815114804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081641) (lf 828737101985054728) (lf 16712081641) (lf 16712081641)) (node (lf 3473729) (lf 801731999043043366) (lf 3473729) (lf 3473729))) (node (node (lf 1319067) (lf 9150593946049359642640) (lf 1319067) (lf 1319067)) (node (lf 13758972100) (lf 9150593984532266614870) (lf 13758972100) (lf 13758972100)) (node (lf 16846315731) (lf 909801897425715208) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 909828285704781880) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 107214597963816) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 7527091322972686172188) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769369) (lf 107764957872164) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599029) (lf 81371108507668) (lf 16980599029) (lf 16980599029))) (node (node (lf 18143082815497) (lf 112161125400640) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558581) (lf 1135024762163740712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 891820491177246788) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 108856349114404) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210772) (lf 6715299469142098378768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 963882476215304256) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 9002677715489687502856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 9002893904764476096550) (lf 3244363) (lf 3244363))) (node (node (lf 2214830105) (lf 963853888912687128) (lf 2214830105) (lf 2214830105)) (node (lf 1974479) (lf 122604673646600) (lf 1974479) (lf 1974479)) (node (lf 138555110105330) (lf 81369766199308) (lf 138555110105330) (lf 138555110105330)) (node (lf 783715955024183312) (lf 909834884116725828) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 13745036271623) (lf 819750800632234030) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225878454323) (lf 9150503880653881835548) (lf 63225878454323) (lf 63225878454323)) (node (lf 8389402715) (lf 860285396503117862) (lf 8389402715) (lf 8389402715)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 927853684363739212) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 9298086850338686091310) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 1044936275599491108) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 8855139796094808195088) (lf 1269787) (lf 1269787)) (node (lf 1908873) (lf 1117012562409111616) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 747672310840082440) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 101160975794218) (lf 3539297) (lf 3539297))) (node (node (lf 1008894837687255184) (lf 918817891968090136) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 133605092909203) (lf 1098983321566609416) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 828753594659684364) (lf 16577781975) (lf 16577781975)) (node (lf 1080953530431176720) (lf 1044943972449714246) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1204357) (lf 1080971123154092056) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8265123213309972791320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852466245) (lf 134148203995148) (lf 7852466245) (lf 7852466245)) (node (lf 141303956185273) (lf 107758045659148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2885804043) (lf 112163272884276) (lf 2885804043) (lf 2885804043)) (node (lf 31339638464533) (lf 138546787024936) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 122609640030250) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 9002893894868871446548) (lf 8657838145) (lf 8657838145))) (node (node (lf 702645114753925252) (lf 1135020368882270286) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2072733) (lf 1135019264605519924) (lf 2072733) (lf 2072733)) (node (lf 13282196226605860044900) (lf 134153237332056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 134148203937828) (lf 3277107) (lf 3277107))) (node (node (lf 10477894764999764770828) (lf 1116971880478670864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 8255348851) (lf 828737104132898824) (lf 8255348851) (lf 8255348851)) (node (lf 3506545) (lf 9003056040948131495986) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483101701) (lf 981874339434151964) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1134992876326158364) (lf 31338833158153) (lf 31338833158153)) (node (lf 1108007568553951382) (lf 122605479329812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 127550597431308) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 981884785264377910) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 963882476215304232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 882810542673657912) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 801731996492808228) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1080987066810892384) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1008906378532094006) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 74772696367112) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 7231952430489609371686) (lf 3178821) (lf 3178821))) (node (node (lf 1826977) (lf 702645108243398680) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339945998) (lf 9298167939321234718810) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157)) (node (lf 3473791) (lf 1044936275599753272) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4764852231) (lf 112161125400616) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 927827290380304412) (lf 11745419407) (lf 11745419407)) (node (lf 6107521051) (lf 111063492804644) (lf 6107521051) (lf 6107521051)) (node (lf 1056879) (lf 6789149498030877360148) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971768328) (lf 117658683621440) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558569) (lf 1117015860944044072) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 945863686705791044) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 828760191729549348) (lf 3522833) (lf 3522833))) (node (node (lf 84122774184073) (lf 7600743184681767469072) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504384708614) (lf 1117004865827602496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358860) (lf 828737101985251336) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3457359) (lf 945847188461338662) (lf 3457359) (lf 3457359))) (node (node (lf 2214797329) (lf 1134990677302902808) (lf 2214797329) (lf 2214797329)) (node (lf 1679505) (lf 882780300131205128) (lf 1679505) (lf 1679505)) (node (lf 2023543) (lf 2818867212) (lf 2023543) (lf 2023543)) (node (lf 79169132453904) (lf 9002956971651933814852) (lf 79169132453904) (lf 79169132453904)))) (node (node (node (lf 22541129293829) (lf 918841538044854318) (lf 22541129293829) (lf 22541129293829)) (node (lf 63225610002451) (lf 9298122869240100470812) (lf 63225610002451) (lf 63225610002451)) (node (lf 745501) (lf 882796792805621798) (lf 745501) (lf 745501)) (node (lf 2056383) (lf 801722103438393364) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 981896879892283468) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 918834384642424884) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 108864469827654) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 945863679390810148) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 963849490866176016) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385855918146) (lf 1135030259721961536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 801715503818424328) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 7231952437086679138354) (lf 3309923) (lf 3309923))) (node (node (lf 352291) (lf 1008889885857677336) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 105014500835340) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077785) (lf 1098969576328445964) (lf 66528306077785) (lf 66528306077785)) (node (lf 1135014318145765392) (lf 1098989367538155594) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1204359) (lf 89620667072540) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 9150666008041444212760) (lf 127005875364007) (lf 127005875364007)) (node (lf 565269) (lf 1004393986301149204) (lf 565269) (lf 565269)) (node (lf 1121531563521933496) (lf 909835981346619404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13624369291) (lf 123151745187875) (lf 13624369291) (lf 13624369291)) (node (lf 11363446580124630417428) (lf 1080963973643681832) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1827031) (lf 134155384815658) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 909808494495481876) (lf 17249018097) (lf 17249018097))) (node (node (lf 85772108734596) (lf 1080981569252753494) (lf 85772108734596) (lf 85772108734596)) (node (lf 516155) (lf 1135020364117164084) (lf 516155) (lf 516155)) (node (lf 13282196226605860044840) (lf 1099005860212703327) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424567) (lf 801731996492840998) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 8265060158517142978576) (lf 270359) (lf 270359)) (node (lf 7315497035) (lf 8265123242996786741326) (lf 7315497035) (lf 7315497035)) (node (lf 8255332403) (lf 7453367386077380771848) (lf 8255332403) (lf 8255332403)) (node (lf 3424633) (lf 7748515317645549535288) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 1080953531236483100) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 918820090991247388) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8120901719) (lf 105013293449236) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 81366679322644) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 1116992774085738550) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 1117004865827602472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 101160975851576) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 909818389160312868) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 1135030262339436640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 8255266859) (lf 666607514057605128) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 828753596807315494) (lf 3342661) (lf 3342661))) (node (node (lf 1826971) (lf 7895909108658213191704) (lf 1826971) (lf 1826971)) (node (lf 13893197967) (lf 9298276029010826690656) (lf 13893197967) (lf 13893197967)) (node (lf 8389599349) (lf 9003056017858387312648) (lf 8389599349) (lf 8389599349)) (node (lf 112161125400643) (lf 9003056044246666379320) (lf 112161125400643) (lf 112161125400643)))) (node (node (node (lf 11208302727) (lf 113262784528424) (lf 11208302727) (lf 11208302727)) (node (lf 1433745) (lf 1080949679992602652) (lf 1433745) (lf 1433745)) (node (lf 138003407790235) (lf 6376063012) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 747678909252026388) (lf 1007711) (lf 1007711))) (node (node (lf 1187977) (lf 123156241842240) (lf 1187977) (lf 1187977)) (node (lf 66524279136297) (lf 1135043453861691432) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 122608700555332) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 97862440861732) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 8855121781696298680336) (lf 101715631349909) (lf 101715631349909)) (node (lf 14430036103) (lf 1080977167783411776) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 74772696563720) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 1098969576328855590) (lf 3424599) (lf 3424599))) (node (node (lf 6509830161) (lf 963853888912785432) (lf 6509830161) (lf 6509830161)) (node (lf 1974417) (lf 909801897895477256) (lf 1974417) (lf 1974417)) (node (lf 7986896983) (lf 108856349065228) (lf 7986896983) (lf 7986896983)) (node (lf 918823943845543952) (lf 1044942872938086468) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 9740061023700435124228) (lf 981880387217866798) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213598867) (lf 8855446047466539712540) (lf 133603213598867) (lf 133603213598867)) (node (lf 794701) (lf 105014501244966) (lf 794701) (lf 794701)) (node (lf 1958079) (lf 7231952420594004721684) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 1080976071694614604) (lf 14161436819) (lf 14161436819)) (node (lf 16644513944) (lf 112155286831156) (lf 16644513944) (lf 16644513944)) (node (lf 16040911047) (lf 122609103208522) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1098986069003108388) (lf 3326247) (lf 3326247))) (node (node (lf 14698127515) (lf 1134986279256391696) (lf 14698127515) (lf 14698127515)) (node (lf 120410416455883) (lf 8043708269816829296716) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 1044909887320309768) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3228009) (lf 9002839868166017318962) (lf 3228009) (lf 3228009))) (node (node (lf 29139809902597) (lf 7600977376260437671960) (lf 29139809902597) (lf 29139809902597)) (node (lf 5973368901) (lf 107758515421196) (lf 5973368901) (lf 5973368901)) (node (lf 113643749955258445950943320) (lf 882803388063301644) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 89620398735384) (lf 115455969394770) (lf 89620398735384) (lf 89620398735384)))))) (node (node (node (node (node (lf 90117) (lf 927848735823216664) (lf 134148204101720) (lf 90117)) (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 679957) (lf 12818513932) (lf 679957) (lf 679957)) (node (lf 113643749955257345633878072) (lf 891813885987192844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268778629) (lf 1135002774548742190) (lf 10268778629) (lf 10268778629)) (node (lf 8929061901273685835922) (lf 1008901980485435432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389402653) (lf 1098983323579875366) (lf 8389402653) (lf 8389402653)) (node (lf 8658067553) (lf 828743702544842772) (lf 8658067553) (lf 8658067553))) (node (node (lf 3556974613) (lf 963883580894396494) (lf 3556974613) (lf 3556974613)) (node (lf 12550824091) (lf 138546787123252) (lf 12550824091) (lf 12550824091)) (node (lf 9076870068535266164902) (lf 1098993770618060882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 111056580591652) (lf 3309867) (lf 3309867))) (node (node (lf 14698373275) (lf 1134986279256490000) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 9150548943038434689100) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 801715506368626696) (lf 16175194345) (lf 16175194345)) (node (lf 3309933) (lf 9002893911361545863218) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597579) (lf 918820090991108124) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 85766202261532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426915254343) (lf 1004410478975811604) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 1044946171204288524) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797105876965343236) (lf 138549404860468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 112155286831144) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 105015306551346) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1044916484390453268) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1117015860944044084) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 74769206706184) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 1098969576328478758) (lf 3375425) (lf 3375425))) (node (node (lf 778263) (lf 8265105194513416765456) (lf 778263) (lf 778263)) (node (lf 59928551661581) (lf 9150566962934502342742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 9002893888271801679880) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 891813887195267128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 4496719912) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1080949679992504348) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8120967257) (lf 12818137124) (lf 8120967257) (lf 8120967257)) (node (lf 68727732084845) (lf 945837291111481364) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7600842263877932630150) (lf 927843788759089210) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 1008923970718318632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 122607895412792) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 97859890659364) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 5756068777307456864272) (lf 48932092846101) (lf 48932092846101)) (node (lf 15369609413) (lf 8265069188806141919290) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930667) (lf 666607517547266056) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 882796792335859750) (lf 3342663) (lf 3342663))) (node (node (lf 1826959) (lf 819738698689347608) (lf 1826959) (lf 1826959)) (node (lf 1695949) (lf 105012487553032) (lf 1695949) (lf 1695949)) (node (lf 139104933028069) (lf 828743699054886924) (lf 139104933028069) (lf 139104933028069)) (node (lf 734172510832263184) (lf 7748542345840383574084) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 13356032135) (lf 131952334995496) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 8043699236229295472668) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 134148203995172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 81369766379540) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 136352529055808) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 8265060175009817395246) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443547845) (lf 122608700719172) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 891813885987192868) (lf 3473695) (lf 3473695))) (node (node (lf 828746454143238280) (lf 702640711002193936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15637995657) (lf 1117010363385823296) (lf 15637995657) (lf 15637995657)) (node (lf 16175194319) (lf 6567788562548890320904) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 1044932977064558634) (lf 3473761) (lf 3473761))) (node (node (lf 10805780625) (lf 819738699360550936) (lf 10805780625) (lf 10805780625)) (node (lf 5839151123) (lf 1044909887320743944) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 7248052236) (lf 16712130743) (lf 16712130743)) (node (lf 981891930814890000) (lf 1044943972181147718) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936929988632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 8855401009271242670104) (lf 56628540153895) (lf 56628540153895)) (node (lf 729157) (lf 127550328922124) (lf 729157) (lf 729157)) (node (lf 141303956283625) (lf 101162317971468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1812045835) (lf 102265520603188) (lf 1812045835) (lf 1812045835)) (node (lf 29140480991253) (lf 119852807651368) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389238813) (lf 107758515421226) (lf 8389238813) (lf 8389238813)) (node (lf 8658034753) (lf 882786896731209748) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657363) (lf 1080977171206242382) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532061) (lf 1008918473160097844) (lf 1532061) (lf 1532061)) (node (lf 66528037642341) (lf 127558314950744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 1098993765584617508) (lf 3506479) (lf 3506479))) (node (node (lf 1946378253) (lf 981863889644290064) (lf 1946378253) (lf 1946378253)) (node (lf 8634004080183119200394) (lf 8855446073854818779212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974505) (lf 7305739390291907379208) (lf 1974505) (lf 1974505)) (node (lf 3441009) (lf 97863783350322) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1089541) (lf 927831143905607708) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1008892084880736284) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 127550328864780) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 918834390481076278) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 136347495432232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 122607492759602) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9003056024455457079316) (lf 3285391) (lf 3285391))) (node (node (lf 12282175639) (lf 1080983768276009050) (lf 12282175639) (lf 12282175639)) (node (lf 1441222253865320480) (lf 1135043453861691444) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117024664621465828) (lf 882780298318807048) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 8560090982201348735014) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 9298167898639304491024) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 9298167937122211463254) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8560199052099731406856) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 909828287046959160) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1543577607) (lf 10939269160) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 107758515421220) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 1098959680723779604) (lf 17249050869) (lf 17249050869))) (node (node (lf 1224988445433233416) (lf 112163272884288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 1008926169741606952) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 891820484734795844) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 5905924132) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252196339615170568) (lf 6862873421732043227152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12027736550504854511682) (lf 981896874993221696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144652) (lf 747672307484622856) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293515) (lf 9002902911963730853926) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 1008889885857480728) (lf 2214830097) (lf 2214830097)) (node (lf 1695889) (lf 860285394489851912) (lf 1695889) (lf 1695889)) (node (lf 136355885498596) (lf 1044916484389896204) (lf 136355885498596) (lf 136355885498596)) (node (lf 878297594512916496) (lf 9002920942854914785348) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 22541129293831) (lf 837765199141748782) (lf 22541129293831) (lf 22541129293831)) (node (lf 63225475784723) (lf 9298077833243826683932) (lf 63225475784723) (lf 63225475784723)) (node (lf 6510305309) (lf 860288695038050342) (lf 6510305309) (lf 6510305309)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 927853686511222860) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 8855446057362144362542) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274535) (lf 1004418178912763974) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 101162317971492) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 127556637982856) (lf 1135026961187029056) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911055) (lf 8560036922513145774088) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 1044936275599491114) (lf 3162467) (lf 3162467))) (node (node (lf 1335331) (lf 927825091357048856) (lf 1335331) (lf 1335331)) (node (lf 133605361344659) (lf 1098953083654496264) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 882796790993436684) (lf 16577781943) (lf 16577781943)) (node (lf 1080971122617221136) (lf 1098987168515063878) (lf 1080971122617221136) (lf 1080971122617221136))))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8855446045267516456984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254165) (lf 81370236092436) (lf 5973254165) (lf 5973254165)) (node (lf 1153058410315284712) (lf 1044942872669356044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2885902347) (lf 113260637044788) (lf 2885902347) (lf 2885902347)) (node (lf 64325255864357) (lf 100059853537320) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 12818513962) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 891794095985967124) (lf 17249050873) (lf 17249050873))) (node (node (lf 85772108734610) (lf 981902379597906006) (lf 85772108734610) (lf 85772108734610)) (node (lf 16912957596) (lf 1008919572671742004) (lf 16912957596) (lf 16912957596)) (node (lf 108807751488355205487820840) (lf 134155384815704) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375413) (lf 127550597431332) (lf 3375413) (lf 3375413))) (node (node (lf 10537361557) (lf 1134986279256588304) (lf 10537361557) (lf 10537361557)) (node (lf 5167996997) (lf 9298276018015710412876) (lf 5167996997) (lf 5167996997)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251)) (node (lf 3539313) (lf 1098976173398786098) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630585349) (lf 981891931620196380) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 9150368772665060474908) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553853078) (lf 1044940126843371540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 1099005860212703244) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 1008906383028650038) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 981896874993221672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 882806688410271800) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 828753594659684388) (lf 3350935) (lf 3350935))) (node (node (lf 12282159239) (lf 1080987068958376032) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 1116992771199598646) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 1044909887320064008) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 7305739406784581795878) (lf 3195205) (lf 3195205))) (node (node (lf 1269911) (lf 702645109048705048) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 9298276025712291807322) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 74774039166984) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506559) (lf 101162318233656) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4765048839) (lf 112155286855720) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 963856087936139292) (lf 16040452263) (lf 16040452263)) (node (lf 138003407855819) (lf 111057050353700) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 7231871355800711905300) (lf 1056863) (lf 1056863))) (node (node (lf 9731956873) (lf 117660831105088) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 1135030259721961512) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 882803388063301668) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 7895891089861657165840) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821735768159698950) (lf 1135019264605519936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 882780298319003656) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 9002956955159259398182) (lf 3490127) (lf 3490127))) (node (node (lf 4362346521) (lf 819738698689445912) (lf 4362346521) (lf 4362346521)) (node (lf 16175079629) (lf 1004410478170505224) (lf 16175079629) (lf 16175079629)) (node (lf 8121147507) (lf 97859890610188) (lf 8121147507) (lf 8121147507)) (node (lf 89619861864464) (lf 1044942872669519940) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 22541666230281) (lf 927837191689322542) (lf 22541666230281) (lf 22541666230281)) (node (lf 63225878437907) (lf 8265123215508996046876) (lf 63225878437907) (lf 63225878437907)) (node (lf 8389353549) (lf 1004410480183771174) (lf 8389353549) (lf 8389353549)) (node (lf 2023663) (lf 8560090972305744085012) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 1008918473160097827) (lf 14161207443) (lf 14161207443)) (node (lf 12416630936) (lf 1008906378532012084) (lf 12416630936) (lf 12416630936)) (node (lf 16040927463) (lf 122608834936902) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 107758045659172) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 981863889644093456) (lf 10537361555) (lf 10537361555)) (node (lf 99739700883462732043010058) (lf 1117024657037197376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 828737101985300488) (lf 1974385) (lf 1974385)) (node (lf 3342691) (lf 828760193877082162) (lf 3342691) (lf 3342691))) (node (node (lf 417827) (lf 1080947480969347096) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 122606686879756) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077753) (lf 101158828195852) (lf 66528306077753) (lf 66528306077753)) (node (lf 734172511369134104) (lf 1044946171472969802) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 9298239960631389061144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 958485) (lf 122605478952980) (lf 958485) (lf 958485)) (node (lf 1153058410315186360) (lf 108857557303308) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 111061010333835) (lf 123156241842228) (lf 111061010333835) (lf 111061010333835)) (node (lf 11363716797751741530148) (lf 1116992771199516712) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 909808495837659156) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1080981571400237142) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 13282196226605860028456) (lf 1099005867393450088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359035) (lf 828753594659717158) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 8855355968876922372112) (lf 270351) (lf 270351)) (node (lf 5167996941) (lf 8855446074954330406990) (lf 5167996941) (lf 5167996941)) (node (lf 7718199347) (lf 7748515291257270468616) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 882806687940509752) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440740) (lf 927827290380206108) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5973401625) (lf 122605479493652) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 801722100888141844) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 1135007172595253302) (lf 13892706443) (lf 13892706443)) (node (lf 135801968320663) (lf 1135019264605519912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 105015709204536) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 91265370996772) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 8265123229802647207990) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 6124985639985762959368) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 8560118003799113007142) (lf 3162439) (lf 3162439))) (node (node (lf 1237135) (lf 8043483061248158040088) (lf 1237135) (lf 1237135)) (node (lf 16040714439) (lf 9298276037806919712880) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 1098953083654602760) (lf 68727597867061) (lf 68727597867061)) (node (lf 113262784528419) (lf 1098979471933669432) (lf 113262784528419) (lf 113262784528419)))) (node (node (node (lf 11208351879) (lf 123151745089571) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 1116978477548437532) (lf 1974447) (lf 1974447)) (node (lf 1126021967331868874) (lf 14965997604) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 974959) (lf 9002758786880050085908) (lf 974959) (lf 974959))) (node (node (lf 1319057) (lf 123158389325888) (lf 1319057) (lf 1319057)) (node (lf 66524279136281) (lf 819750793317351470) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 1044942878508122180) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 1044932977064558628) (lf 3473689) (lf 3473689))) (node (node (lf 101715094446217) (lf 9150269686876188377104) (lf 101715094446217) (lf 101715094446217)) (node (lf 8486466157489704943750) (lf 1117005965339246656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 1044926380263669798) (lf 3490135) (lf 3490135))) (node (node (lf 6510092321) (lf 1008889885857579032) (lf 6510092321) (lf 6510092321)) (node (lf 1080987069697327248) (lf 1004418174752014344) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 7986667575) (lf 111055640756236) (lf 7986667575) (lf 7986667575)) (node (lf 927831143100301328) (lf 9003056050843736145988) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 9740061028098481635332) (lf 1008901984982138926) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837769598262853778) (lf 9150593952646429409308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1024097) (lf 1044940128051331110) (lf 1024097) (lf 1024097)) (node (lf 9445859000902036996286) (lf 7305739396888977145876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7748434236364146507923) (lf 1080976073842098252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 113254932676660) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 1044946171204460618) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 909835981346619428) (lf 3424553) (lf 3424553))) (node (node (lf 12550627475) (lf 79169132593168) (lf 12550627475) (lf 12550627475)) (node (lf 129207314784459) (lf 8265069198701746569292) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662171752) (lf 74774038790152) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3309929) (lf 7305793456577180106802) (lf 3309929) (lf 3309929))) (node (node (lf 55528894308389) (lf 7896125281440327368728) (lf 55528894308389) (lf 55528894308389)) (node (lf 7852466259) (lf 108864469516300) (lf 7852466259) (lf 7852466259)) (node (lf 113643749955258445950943288) (lf 1044932977064558604) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 107212584779800) (lf 1098993765584666706) (lf 107212584779800) (lf 107212584779800)))))) (node (node (node (node (node (lf 286725) (lf 963859940656201752) (lf 1099005860212736104) (lf 286725)) (node (lf 30239724216359) (lf 9298077831044803428376) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852417093) (lf 6376062988) (lf 7852417093) (lf 7852417093)) (node (lf 136905775554793) (lf 909828284765110284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268844169) (lf 100066497314868) (lf 10268844169) (lf 10268844169)) (node (lf 31339638579237) (lf 100059182432296) (lf 31339638579237) (lf 31339638579237)) (node (lf 1024077) (lf 1098969576328912934) (lf 1024077) (lf 1024077)) (node (lf 8658067521) (lf 9002839851673342902292) (lf 8658067521) (lf 8658067521))) (node (node (lf 3557007381) (lf 963883583041880142) (lf 3557007381) (lf 3557007381)) (node (lf 16845856947) (lf 927853678659469364) (lf 16845856947) (lf 16845856947)) (node (lf 1908841) (lf 1099000918718709842) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 111057922768932) (lf 3326251) (lf 3326251))) (node (node (lf 8043618171440365453450) (lf 837748699823554576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 8265123241897275113548) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 801715507710803976) (lf 16175194345) (lf 16175194345)) (node (lf 3342701) (lf 9002902918560800620594) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335443) (lf 918823944650850332) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 918820090991149084) (lf 31338833174565) (lf 31338833174565)) (node (lf 48934106488855) (lf 891794096455729172) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 111057922768908) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474236461066) (lf 837769597188259894) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 117653516058664) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 122607492595762) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 81371108933652) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546404981246148614) (lf 1008926174237950042) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1441187619047669792) (lf 1135030259721961524) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175145189) (lf 747672307484426248) (lf 16175145189) (lf 16175145189)) (node (lf 3408193) (lf 6789203551122010554406) (lf 3408193) (lf 3408193))) (node (node (lf 778255) (lf 9150548910053085855760) (lf 778255) (lf 778255)) (node (lf 7315496973) (lf 9298140915524447191126) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 891787498916200456) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 8560181064089500958776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072748165) (lf 13086654504) (lf 107762072748165) (lf 107762072748165)) (node (lf 10994736881380318601250) (lf 1116978477548339228) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510288921) (lf 105015306240036) (lf 6510288921) (lf 6510288921)) (node (lf 8389566573) (lf 81369766330388) (lf 8389566573) (lf 8389566573))) (node (node (lf 1187857) (lf 1008908582051905594) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1080981565829988392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 1098983324787834936) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 101158828195876) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846089) (lf 684626310882066448) (lf 48932092846089) (lf 48932092846089)) (node (lf 13758931077) (lf 8265123232001670463546) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930661) (lf 8559955857719852957704) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 8560172046994641551398) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627507527822) (lf 83567179005976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893214353) (lf 860278797419986952) (lf 13893214353) (lf 13893214353)) (node (lf 1135043461982863588) (lf 882786895388639244) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 89619861667856) (lf 909834882774548548) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225610018867) (lf 8265060165114212745244) (lf 63225610018867) (lf 63225610018867)) (node (lf 794715) (lf 105014500868134) (lf 794715) (lf 794715)) (node (lf 2105583) (lf 1044916484390076436) (lf 2105583) (lf 2105583))) (node (node (lf 5570256915) (lf 138549404860480) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119913) (lf 8265069182209072152622) (lf 66524279119913) (lf 66524279119913)) (node (lf 134155989721284) (lf 1098986074036666436) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490079) (lf 945857082320945188) (lf 3490079) (lf 3490079))) (node (node (lf 828750302635278472) (lf 7526974222785304559632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1908933) (lf 1135024762163740736) (lf 1908933) (lf 1908933)) (node (lf 16175194287) (lf 6789149491433807593480) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 1098976173398310954) (lf 3490145) (lf 3490145))) (node (node (lf 15100813465) (lf 7527091320773662916632) (lf 15100813465) (lf 15100813465)) (node (lf 133605361377491) (lf 105012488142856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 134148203511820) (lf 16577880279) (lf 16577880279)) (node (lf 1008895936393117712) (lf 108858899628102) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1106053) (lf 1008913529116033048) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 9150548914451132366872) (lf 30239724199943) (lf 30239724199943)) (node (lf 958553) (lf 12818677772) (lf 958553) (lf 958553)) (node (lf 141303956283577) (lf 1098979471933243404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2885787659) (lf 10939269172) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 123151745187880) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 122608700391466) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 86321931657349) (lf 1117005968225271886) (lf 86321931657349) (lf 86321931657349)) (node (lf 2072763) (lf 1080976068271767604) (lf 2072763) (lf 2072763)) (node (lf 62129454227497) (lf 12818677848) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522863) (lf 127550328864804) (lf 3522863) (lf 3522863))) (node (node (lf 18143888187405) (lf 1008885487811166224) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634058123378647646346) (lf 9150593979034708475980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105585) (lf 7453313342881852227592) (lf 2105585) (lf 2105585)) (node (lf 3457393) (lf 1098976173398622258) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 927848736091652124) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 1080949679992406044) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951430) (lf 105013293285396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 7248478220) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 927841589735833654) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 138546787123240) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 1098976173398417458) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 1098959680724369428) (lf 3293443) (lf 3293443))) (node (node (lf 14429659287) (lf 1117012567442522202) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 7527109351664846848054) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 909801896485683208) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 801732000385220646) (lf 3522881) (lf 3522881))) (node (node (lf 1319055) (lf 702645107438092312) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339946054) (lf 9298239994716249522262) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 909801898767892488) (lf 16309182643) (lf 16309182643)) (node (lf 3359103) (lf 945857082723811384) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617319431) (lf 13086752808) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7896044218846057807900) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6107586635) (lf 122608700391460) (lf 6107586635) (lf 6107586635)) (node (lf 140754468946164) (lf 747678904822841364) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1224996691971784716) (lf 113260637044800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 1080983764853276712) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 127550328487972) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 684626312492679184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027664488512300269574) (lf 1008918473160097856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408012) (lf 74769609555976) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342667) (lf 8560199068592405823526) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 1080947480969150488) (lf 4362346525) (lf 4362346525)) (node (lf 1843405) (lf 860288693024784392) (lf 1843405) (lf 1843405)) (node (lf 138554908754148) (lf 81371108376588) (lf 138554908754148) (lf 138554908754148)) (node (lf 89619861766160) (lf 945863679793578052) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 22541666164743) (lf 95668450885678) (lf 22541666164743) (lf 22541666164743)) (node (lf 32439284424723) (lf 8265069172313467502620) (lf 32439284424723) (lf 32439284424723)) (node (lf 745549) (lf 1004403883113906214) (lf 745549) (lf 745549)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 963882481382768716) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 837769590141796404) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449927751) (lf 108858027212870) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 1098979471933243428) (lf 3260709) (lf 3260709))) (node (node (lf 6107144219) (lf 79169132494864) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 1080987063388209216) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 747672312182259720) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 1098979471933243434) (lf 3195235) (lf 3195235))) (node (node (lf 303139) (lf 963853888912883736) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 81370235961356) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 91265370996748) (lf 16577650871) (lf 16577650871)) (node (lf 1116982327450206224) (lf 945866979670638666) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 1597573) (lf 89620666974236) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 9150593950447406153752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852466197) (lf 122605478903828) (lf 7852466197) (lf 7852466197)) (node (lf 9445854497302812360888) (lf 107759387836428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5033517067) (lf 113262784528436) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 918834384642424872) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843423) (lf 127556167467050) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 83572884127876) (lf 1008923975214694486) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 1080977167783411764) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040680) (lf 127556167499880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424565) (lf 1099005860212703268) (lf 3424565) (lf 3424565))) (node (node (lf 10805813397) (lf 7600977371862391160848) (lf 10805813397) (lf 10805813397)) (node (lf 59928551710789) (lf 8043744299713359953998) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 828737105475076104) (lf 7852679219) (lf 7852679219)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1008895937198424092) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 819740897712701468) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 134148204101644) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 1008913531129298998) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 1008918473160097832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 1004410481391730744) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 882796790993436708) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 1117015863829921888) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 8265060179407863906358) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 74774038544392) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 7453313359374526644262) (lf 3227973) (lf 3227973))) (node (node (lf 1269903) (lf 7526974227183351070744) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 8121131123) (lf 1098953083654438920) (lf 8121131123) (lf 8121131123)) (node (lf 3539327) (lf 1098979471933505592) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9597689991) (lf 112163272884264) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 981870486714056732) (lf 16040452239) (lf 16040452239)) (node (lf 120410684874907) (lf 122609640030244) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 747678907909849108) (lf 1007735) (lf 1007735))) (node (node (lf 1187983) (lf 119859854393408) (lf 1187983) (lf 1187983)) (node (lf 66524816023607) (lf 1117024657037197352) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 107764958036036) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 891810587452260388) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462601) (lf 8043465042451602014224) (lf 101715094462601) (lf 101715094462601)) (node (lf 14430101703) (lf 981897974504865856) (lf 14430101703) (lf 14430101703)) (node (lf 7584211051) (lf 891787497707962376) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 1044926379995103270) (lf 3539279) (lf 3539279))) (node (node (lf 6509830169) (lf 83567179104280) (lf 6509830169) (lf 6509830169)) (node (lf 1974497) (lf 891817738707189768) (lf 1974497) (lf 1974497)) (node (lf 8121147479) (lf 101158828146700) (lf 8121147479) (lf 8121147479)) (node (lf 79169334018064) (lf 107759388000324) (lf 79169334018064) (lf 79169334018064)))) (node (node (node (lf 79790579942186610048679940) (lf 927848737299611694) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 9150566931048665137180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6107537437) (lf 891817740720455718) (lf 6107537437) (lf 6107537437)) (node (lf 2023615) (lf 801722104780570644) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 1008918477656555596) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1116992771199516724) (lf 16644513974) (lf 16644513974)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 1044942872669356068) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 1008885487810969616) (lf 10537361547) (lf 10537361547)) (node (lf 99740291179273090748661770) (lf 1135039055815114816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 882780298319052808) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178857) (lf 8560118010396182773810) (lf 3178857) (lf 3178857))) (node (node (lf 1368227) (lf 1116976278525181976) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 105015708942348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305946681) (lf 127550328487948) (lf 66528305946681) (lf 66528305946681)) (node (lf 783715955561054232) (lf 9003056054142271029322) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 1597575) (lf 837759151358033948) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 9298275989428408090648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852302357) (lf 1004400583371014164) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410180968632) (lf 1044943972181000204) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15944059559947) (lf 123151745310772) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716797751741530132) (lf 102258876825640) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 945837291514511380) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1677910035) (lf 1117010366271782998) (lf 1677910035) (lf 1677910035)) (node (lf 516143) (lf 1008926169741606964) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 134148204101727) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 882796790993469478) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 9150503874056812068880) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 9150593980134220103758) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 882780299661443080) (lf 16577896691) (lf 16577896691)) (node (lf 3473785) (lf 8560172056890246201400) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 963856087936040988) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526963769431) (lf 1098983322371915796) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 828743699055018004) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 102265520652346) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 981897974504865832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 122607895248952) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 1044926379994693668) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1117024659922944112) (lf 48929945346057) (lf 48929945346057)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 6567707497755597504520) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 828753598149492774) (lf 3211591) (lf 3211591))) (node (node (lf 1564823) (lf 8264843990133075312664) (lf 1564823) (lf 1564823)) (node (lf 13893165199) (lf 12818571300) (lf 13893165199) (lf 13893165199)) (node (lf 8121131061) (lf 81366276538380) (lf 8121131061) (lf 8121131061)) (node (lf 113260637044803) (lf 7453376426261984362564) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 13355835527) (lf 123156241842216) (lf 13355835527) (lf 13355835527)) (node (lf 1974417) (lf 1134992876326354972) (lf 1974417) (lf 1974417)) (node (lf 999919527894007962) (lf 127556167467044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974943) (lf 801722100888190996) (lf 974943) (lf 974943))) (node (node (lf 1204243) (lf 131952334995520) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 1008901980485484590) (lf 35737953542185) (lf 35737953542185)) (node (lf 6778560549) (lf 1044942872669577284) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 97863783039012) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 9297843639466133225488) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630405) (lf 1135020364117164096) (lf 1630405) (lf 1630405)) (node (lf 7449731119) (lf 74774038741000) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 9003056034351061729318) (lf 3318163) (lf 3318163))) (node (node (lf 10805813401) (lf 1080947480969248792) (lf 10805813401) (lf 10805813401)) (node (lf 1728595) (lf 74773166751752) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 115454224138252) (lf 16712130803) (lf 16712130803)) (node (lf 927848735286345744) (lf 1098986069003436100) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 9740061028098951421958) (lf 1008913530592428078) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1089973376620322978) (lf 9298167905236374257692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794653) (lf 1044957720237375526) (lf 794653) (lf 794653)) (node (lf 2105473) (lf 7748461254658811691028) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 1117004868713644108) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 123151745286196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577781959) (lf 122609640079442) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 108857557303332) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 918813493921480720) (lf 14698111123) (lf 14698111123)) (node (lf 120410282221707) (lf 9150512914241415659596) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 6789203534629336137736) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342697) (lf 882803389405626418) (lf 3342697) (lf 3342697))) (node (node (lf 10773348921001831055364) (lf 8043699234030272217112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973368853) (lf 108858027065356) (lf 5973368853) (lf 5973368853)) (node (lf 113643749955258445950812216) (lf 97863783038988) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 918823944382414872) (lf 1098993765584830546) (lf 918823944382414872) (lf 918823944382414872)))))) (node (node (node (node (node (lf 90119) (lf 963877532842246168) (lf 90119) (lf 90119)) (node (lf 25841275035655) (lf 8265069170114444247064) (lf 25841275035655) (lf 25841275035655)) (node (lf 5570600981) (lf 14965997580) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554745) (lf 101160975794188) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 684626317392527492) (lf 100060054863924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339638579221) (lf 4295393320) (lf 31339638579221) (lf 31339638579221)) (node (lf 630813) (lf 122607894986794) (lf 630813) (lf 630813)) (node (lf 8658034801) (lf 7453367392674450538516) (lf 8658034801) (lf 8658034801))) (node (node (lf 3556941829) (lf 1008919577168183374) (lf 3556941829) (lf 3556941829)) (node (lf 16845856923) (lf 963882476215304244) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642343) (lf 127556167467096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 1098989367538040868) (lf 3359023) (lf 3359023))) (node (node (lf 1286173) (lf 918813493921579024) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 9150566957436944203852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974511) (lf 9002812823478508863496) (lf 1974511) (lf 1974511)) (node (lf 3285391) (lf 945853784188928050) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 918820090991370268) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 927827290380107804) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215151126) (lf 1004411578487455764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 1098989367538040844) (lf 8255332443) (lf 8255332443))) (node (node (lf 9887797112474035109892) (lf 100066497396790) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93694038668630720082395158) (lf 123151745286184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 1098959680724205588) (lf 3252619) (lf 3252619))) (node (node (lf 10268893331) (lf 1008926169741606979) (lf 10268893331) (lf 10268893331)) (node (lf 1441222253865320504) (lf 1117024657037197364) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16712016101) (lf 801715503818178568) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 7231925408891845099558) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 9298140877041540218896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758980293) (lf 8855446079352376918102) (lf 13758980293) (lf 13758980293)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 9002902921859335503928) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 100066497314856) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1134992876326256668) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120901657) (lf 105015708942372) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227619436) (lf 1044916484390027284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9346855575561) (lf 1080966176089964602) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 1117010363385823272) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 1098979471933562936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 107756703268900) (lf 3326221) (lf 3326221))) (node (node (lf 84626873552489231146975240) (lf 684626311687372816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026932878448541828) (lf 927853678659469376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722662989) (lf 666607518889443336) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195211) (lf 882796793678037030) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 918817891967893528) (lf 1318945) (lf 1318945)) (node (lf 1843407) (lf 1004393985495842824) (lf 1843407) (lf 1843407)) (node (lf 1135043461982863588) (lf 909808493555515404) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107212047712272) (lf 8560199085085080240196) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 1122313) (lf 95668450787374) (lf 1122313) (lf 1122313)) (node (lf 32439150206995) (lf 8855355975473992138780) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510305357) (lf 122606686912550) (lf 6510305357) (lf 6510305357)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 138551552344128) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 9150512897748741242926) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892455) (lf 1098986069003329604) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 101160975794212) (lf 3178789) (lf 3178789))) (node (node (lf 828750302635262088) (lf 8264843985735028801552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1613961) (lf 1008926169741606976) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 7231871349203642138632) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 882806686598234154) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 9150404799263056248856) (lf 15100813457) (lf 15100813457)) (node (lf 120410953375891) (lf 122604674187272) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 801731996492808204) (lf 16577880247) (lf 16577880247)) (node (lf 1008913528579162128) (lf 1098987168514900038) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1138821) (lf 1080953530968047640) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 9298122867041077215256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 729109) (lf 7248535564) (lf 729109) (lf 729109)) (node (lf 136905641238713) (lf 909834881834975244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5033271307) (lf 112161125400628) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 131948911951912) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 122608834625578) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 882786898073387028) (lf 8657969217) (lf 8657969217))) (node (node (lf 702645114753925252) (lf 1135020366734786638) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980074653) (lf 1117004865827602484) (lf 16980074653) (lf 16980074653)) (node (lf 66528037642281) (lf 14966161496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 7248478244) (lf 3162419) (lf 3162419))) (node (node (lf 1946329101) (lf 1080943082922835984) (lf 1946329101) (lf 1946329101)) (node (lf 8634058124478159274122) (lf 9298167931624653324364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7748461248061741924360) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 1044932977333436466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 1116978477548240924) (lf 57727112241161) (lf 57727112241161)) (node (lf 999917328870719638) (lf 81370236518420) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 134148203937804) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 927848737836482614) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 927853678659469352) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 1098976173398679602) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 91262283989028) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 1135026965952036954) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 918834384642506806) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 945830694041518088) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9002812839971183280166) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 6420169582758764707864) (lf 1564833) (lf 1564833)) (node (lf 12322848423038629232654) (lf 9150593986731289870426) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 9002920909869565952008) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 9002956965054864048184) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 112155286634531) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 918820090991345692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8255135819) (lf 108864469516324) (lf 8255135819) (lf 8255135819)) (node (lf 1056887) (lf 6567788569145960087572) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784712) (lf 113262784528448) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 1080987063388209192) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258181) (lf 1004413780731969604) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 134148203560996) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 7526956208386795044880) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027736546106338197510) (lf 1080976068271767616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590604) (lf 801715503818375176) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359055) (lf 9002920926362240368678) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 1116976278524985368) (lf 6509830173) (lf 6509830173)) (node (lf 1974477) (lf 882810539452432392) (lf 1974477) (lf 1974477)) (node (lf 138555110105316) (lf 91262015537164) (lf 138555110105316) (lf 138555110105316)) (node (lf 819744752043212816) (lf 945863681135755332) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 13745036271621) (lf 918829992434565166) (lf 13745036271621) (lf 13745036271621)) (node (lf 63225878470707) (lf 8043744272225569259548) (lf 63225878470707) (lf 63225878470707)) (node (lf 1024091) (lf 882810541465698342) (lf 1024091) (lf 1024091)) (node (lf 2056415) (lf 7748434233061047418900) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 963882483530252364) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 100059853537332) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986798663) (lf 122608834773062) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 909834881834975268) (lf 3309861) (lf 3309861))) (node (node (lf 3959644179) (lf 918813493921382416) (lf 3959644179) (lf 3959644179)) (node (lf 50033081294923) (lf 1117015860944044096) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 9002758780282980319240) (lf 16040714415) (lf 16040714415)) (node (lf 3228003) (lf 134148203937834) (lf 3228003) (lf 3228003))) (node (node (lf 319523) (lf 981868287690801176) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 12818087948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 1044926379994693644) (lf 2039929) (lf 2039929)) (node (lf 1134996725959720976) (lf 111057922883658) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 9298167903037351002136) (lf 100617059360903) (lf 100617059360903)) (node (lf 958533) (lf 860278798225293332) (lf 958533) (lf 958533)) (node (lf 1153058410315284664) (lf 1098986069003108364) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624270987) (lf 117658683621428) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 1008906378532012072) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 14966161450) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 7748542319452104507412) (lf 17249050849) (lf 17249050849))) (node (node (lf 85771907383428) (lf 1008923977362178134) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 1117005965339246644) (lf 532543) (lf 532543)) (node (lf 13282196222757368004648) (lf 1099005865245966440) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 134148204101668) (lf 3359031) (lf 3359031))) (node (node (lf 87971467575444) (lf 7896125277042280857616) (lf 87971467575444) (lf 87971467575444)) (node (lf 42336231399437) (lf 8265105228598277226574) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896947) (lf 9002839845076273135624) (lf 7986896947) (lf 7986896947)) (node (lf 3375481) (lf 7453367412465659838520) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 85766202359836) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510288983) (lf 1044957719029415956) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 747678904554389524) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 1080976068271767592) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 891803990382395428) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 9150503894947532996662) (lf 1614019) (lf 1614019)) (node (lf 7449960491) (lf 1098953083653816328) (lf 7449960491) (lf 7449960491)) (node (lf 3293509) (lf 7748461264554416341030) (lf 3293509) (lf 3293509))) (node (node (lf 1564827) (lf 7600761203478323494936) (lf 1564827) (lf 1564827)) (node (lf 16040714443) (lf 9298240000213807661152) (lf 16040714443) (lf 16040714443)) (node (lf 68727329415221) (lf 1044909887589253128) (lf 68727329415221) (lf 68727329415221)) (node (lf 10939293748) (lf 1044936275868319800) (lf 10939293748) (lf 10939293748)))) (node (node (node (lf 10134560903) (lf 113260637044776) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1008892084880932892) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855771) (lf 12818513956) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 8560036929110215540756) (lf 1007727) (lf 1007727))) (node (node (lf 10805715081) (lf 123151745286179) (lf 10805715081) (lf 10805715081)) (node (lf 31339772715033) (lf 1135039055815114792) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 107758515585092) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 945853783786012708) (lf 3375385) (lf 3375385))) (node (node (lf 88520954912905) (lf 8264825971336519286800) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503909063) (lf 1008919572671742016) (lf 15503909063) (lf 15503909063)) (node (lf 7584211047) (lf 909801896485879816) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 91266713583654) (lf 3359063) (lf 3359063))) (node (node (lf 4362346513) (lf 918817891967991832) (lf 4362346513) (lf 4362346513)) (node (lf 1843345) (lf 909832137216704520) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 107756703219724) (lf 8121147447) (lf 8121147447)) (node (lf 107212047908880) (lf 1098986069003272260) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 9739988966106397196292) (lf 963865988708352046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389353501) (lf 945860936248999974) (lf 8389353501) (lf 8389353501)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 1008918473160097859) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 1135007169977434164) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638257831) (lf 1004418179181199434) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 107759387836452) (lf 3309863) (lf 3309863))) (node (node (lf 12550643867) (lf 1080943082922639376) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233316286277107722) (lf 1135043453861691456) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 909801896485928968) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211625) (lf 828760195219259442) (lf 3211625) (lf 3211625))) (node (node (lf 1466531) (lf 1134990677303099416) (lf 1466531) (lf 1466531)) (node (lf 729171) (lf 107764957872140) (lf 729171) (lf 729171)) (node (lf 66527500640313) (lf 828760191729549324) (lf 66527500640313) (lf 66527500640313)) (node (lf 89620398637080) (lf 1098989367538319434) (lf 89620398637080) (lf 89620398637080))))) (node (node (node (node (lf 1204363) (lf 89620667170844) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 85765396955164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 945866977925742604) (lf 2056315) (lf 2056315))) (node (node (lf 42333143965709) (lf 123158389325876) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716796102272647188) (lf 918836583665713192) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12987084341976450662432) (lf 891817741525762098) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 945837292856688660) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 1135026961187029044) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 134155384815724) (lf 16175145191) (lf 16175145191)) (node (lf 3440955) (lf 909818389160345638) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 9298077826646756917264) (lf 221207) (lf 221207)) (node (lf 7315497029) (lf 9298167932724164952142) (lf 7315497029) (lf 7315497029)) (node (lf 16846332147) (lf 8560172030501967134728) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 882806689282687032) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 981870486713958428) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332287348761) (lf 1099000914557960212) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298289549712696230074) (lf 882786895388770324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 107214866481210) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 1008919572671741992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 1044940129259290680) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 91266713174052) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 1135039058432458864) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 1008908577555349562) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 9002839861568947552294) (lf 3227975) (lf 3227975))) (node (node (lf 1826967) (lf 8855139800492854706200) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 105012487356424) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566517) (lf 747678904554258444) (lf 8389566517) (lf 8389566517)) (node (lf 734170311808974864) (lf 891820484265033796) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 11208417415) (lf 123151745310760) (lf 11208417415) (lf 11208417415)) (node (lf 16107552912) (lf 7600977378459460927516) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331868826) (lf 12818677796) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138689183988937637950) (lf 828743699055067156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1543675923) (lf 131954482479168) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 1008901980485582894) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 107764958199876) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 1098976173398310948) (lf 3490077) (lf 3490077))) (node (node (lf 720660063086346376) (lf 702640709391581200) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1908935) (lf 1008923970718318656) (lf 1908935) (lf 1908935)) (node (lf 16175194347) (lf 1098953083654012936) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 1098969576329019430) (lf 3375457) (lf 3375457))) (node (node (lf 10805813393) (lf 1116976278525083672) (lf 10805813393) (lf 10805813393)) (node (lf 6107619411) (lf 122604674023432) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 5905874956) (lf 16712130791) (lf 16712130791)) (node (lf 963859940119330832) (lf 909835983628353606) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 9740061028098951421956) (lf 1080959579020197934) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1089971177395601554) (lf 9298275991627431346204) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389402701) (lf 105014501408806) (lf 8389402701) (lf 8389402701)) (node (lf 8658067577) (lf 828743701202665492) (lf 8658067577) (lf 8658067577))) (node (node (lf 29139004497941) (lf 1117004870861127756) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 131948912050228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781927) (lf 1044957723190165586) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 108858899480612) (lf 3195179) (lf 3195179))) (node (node (lf 12550627467) (lf 1008885487811067920) (lf 12550627467) (lf 12550627467)) (node (lf 129206375243915) (lf 9298086866831360507980) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200723048) (lf 7231925392399170682888) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3178861) (lf 8560172053591711318066) (lf 3178861) (lf 3178861))) (node (node (lf 88255274414891845003001860) (lf 8265060162915189489688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680005) (lf 111057050353676) (lf 680005) (lf 680005)) (node (lf 113643491687329514818043960) (lf 1098976173398310924) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 918841536568459288) (lf 127550597431384) (lf 918841536568459288) (lf 918841536568459288)))))))
set_option maxRecDepth 524288 in
private def p28870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443e19085e302560b02886d10d07f610542088e88a21b443420484051d15443674e841d1f990fc619e83f0a21704b487950d7a1ae3bc42018e3ea213110c21c8b5e893f123424f5107888610e45614a09888e110c21c8a088abf15842af84c6a20b0c8409582bca2071d843ccc79b0f3144068809103138a0b544e1510385da0b6c549510185de0b6417589e2a1ff13dc29550fd80b2010404350fb872a0e8c71350f98e1e1cc287bce911fae0ff47e850f58cc619ac32643f18b5a0fc2879c4990bd20d5c21943f181f20fc2878c47d090e2e32877c36b076a0d6a876c49503ca1a5c25050eb83ca1282874c535011a12a412387730e0b1c8438250e781de0fca872c015003a021a871c019010d438687083ff07ee3bca870cf0908163bc262dcc5507ee316a86fc0590441437624b849907d9436e27f84fb0cf509d60f98274a1b30cf407783f0a1af10641ff8e42a0e71a5483950d5867a0fc2869c4e9009e145c03d90d18ef61aee3ae86baa19f078c0b250cd90b2200c17488cea1971ffc17488caa08707d427b821c8e0f410c38350c9815e093a863c9e7202943162678516848707c40468242a18715b42b484c6a02b07c404682489c4b0dac1dd835a9c2b40541b54e0f9c1e05140a08dc29c1f381c09f8dc895eb2bd470783931c29383e1cc8af59c4a0e7c70749e7a0761afa4efc9e713be430c57782ed15e9430e16982db1601277e4f389df13a60b544ea50c18cd6198430d50bf825a10c285ec31f0b3e168c18450bb835206cc0af50b983e2025412447378eba1cda85bc1a90366059285ac5890b0a19ea859c1f7025203c411084b704fd42c61cf83a11a692cce2808b32a15f19c4336866b04320b140dd8256a15b156c18e80af049942ae3428328a153135c29a81f1011a416c12390a7a0761b9a852d0850d2619ea851c339093612641ad50a18c12184433d509f812a091a387c7a30e1d427684e823104563ad284ecf31044e3b820b3c16709b6135c7ee41679dee134c77c416382c606ac0b3509b81f20fd2154c31b0551426635b8732a00f0c5c803509780660d0284ac33900ba03041ad5093855a2cca848c17902ea0e22847c723211b1ebc383508b825a0592844c57f210f410c3a750858c5e18b426350838a7a15c210fc1f5043d2cce0fa8b32a10314fc1c58387004218d4263507f89be183c295507d8ab615fa83dc55b040a093a83cc72b0ecb1d9c3b2507786360b4480350758c5605c417f50738abe19ea838c497063e18f433d506f8b5a03e413f506d85d20b5c597506b89a207fa834c4f100a60d42833c22720c307f482ac0790f4b1ba435bc7a50d6d035e06b8fb109c23e6c26f90548c3b018c1b546198c3a198c30c47818d2a19323abc6a10dd51b5e3ab87af0dad1a9e11a81fc81af41846c88e07005a3da406b8fb509923b9c7d982350a6a07f437586a70f02419632283a50a9d4186830906386ce3e6a830c0d720a9417e39d8730a0bb12a43bf87a30ed5416e0f680370401415e299854aa0a314d42a550378682153c37ec7350d431e543c040d79f66415c3508ee709c63e6c01f81ed1f66132425984b1095632ec65e820103fa08a411a8f391b22016410f8f6904a2035c73f828b1ee61bf401480f9080e3eb237ec535065e132425984af00220a0470382fb0746023412483410d5f414437e40d7896612c402080292026055c06b80868d433b9c2718f9b007e0cbc7d984c920b20d047738fb30112005c2718f9b007e07b426484b309561cc439b86a10d5e1bf437781fd04523ce410f824b206e3da282cc3a31c0d415e37786af0e6e3b9c2718f9b007e0cbc264839f0681415620b8fb4a0a717b409b82c0a0a31e8c39847458e8a1e8c373504f82ae05440e2504d8b5618f4140504b89b60a5c10046ed8bda04dc21846d38dda1e1c36950498e8a1e8c35f50478c0a182c33d5045824217540a686010aa31b743b3879e823318c422f411382320044089454d89ee0acc02f8220894b1544252854ca07b14cc1cc854ea02703ac07481c48de7145c81e86f28df307dc80946b38d661be23a0c75d0e8140b681686fca0871ebc3c450418f461d121a3c337068d1cee350873aa07f1cec81ec7a30ee940a619b9028a0771e8c37e5039803e045a002c005000640de29a82468eef04b40e2471189d20d3a352c6a50eed1aae35587108e7b1a9439e50358e961c0a819c033006200b46eb83651bc140c62a7902f8e8a40b63d1877ea0571a042bf46f58f4a1bd2814c4e3068d409e07681168e971abc3a550258f461bca380c7950e01408e2758516a04303bc08b501f8ec61b363c786cca03b04c409a8028825f04cc0978028a03704a40938028a03302bc0674b3380c60882195c3170655173e076827e8b93173c25785c895372ccc17082c905ba2a6a599d01916660b2c5555019859e0b9454949e793ce406417382cf13c540664f38b33059a27d24f3c2e105920b7c4f34a0d888a110c21b8a0ca02f405c1fb840b1f31405e7cd83ff1f5940561e1835aa02703b42d1827ea023280c5c6843f1705403e0ee812b02c940368068fab07463e5a806c39d072e3e7a0fec1ed03f9402e02d805f03892e8e5d1844308722e825d1cbaf086e2e8a804d009201600b40188dbca017402469c80371a41402601780350076348a803c1db0651) (ReplayFast.packedGroup 6 0xec4274917d06ed46d638a829a82df05bc17f51b381461b1c39c51b18d5a1c0a8d7c517235b1a9439951ab8082015c01451a98db21c9c19451538c62454a8d3c12b02c1469625684bd0b9545ee8bd83b0a347137c2e551a1a28a401a8cfc1d100e6033a8cec6df0e55466e05880cca33315cc12f46ab8d561aa20b9c17302ea00a28cbc5a121b146560e282b704ad1b5636686d4a32701cc090814d22e2033a8c8c3490a0a019c1b5518f89c6172a8c6c3490765462e2a791898d8e1e128c3c5e50cf546162ae83b08b4f169c33d424d8aba09328c1c51723031a94374517f8e561d9424f517d8e961b828bdd123019945e605780cca2ef19cc12b477789321dda8bac10d021600a28b9c63102f2454a899d1330af9449624f912502992c8e3478b22a2e31b64365516f8de21ce28b6d01f093d45ae84686c8a2d302cc1d944638c7a118a8b3c12b058145961b6913d8ab244f28b1c0af22af0cac8a280cc84f318dc0bd827906112c8e58b8b0fa26e15f24c0c981079e2c3a180c1710c560c02587d157164611e4587513fa27e057a8b0c1ad0376057a8afc12b0585457627b915b80b2087a8acc4f7043d455e1ea8980960304840a64a458d0a0caa4c0cb0113022914188869ca12f05e42304a4596022c8c23e8a44965715641d84b01879a2c3c5808b0f13021a5c2428b2a930326041888a45212e11f459151558162156406782350afd454e1bc8460a2a3135c8a7d12b229b1d5c2a7498193022cac1e6847b1645425e1e68980964f060c31e84608b0319cc219457b8b0219442bd4b17839a452a4c0cb0f13022c0623c8b2293032c3c593909713020c44522498187ae26040e5809f162e1b343948b0122971a3c1955097a166425a8a4c0b10656451e06791458d9e1caa8a1c691065545060b1913f82560bd289ec0b1076144ee3c3857ea27318c42304b17878e2c5c06651378e5a1e4a89ac0fd032d44ce897849e8dbb1b7439551318ab215fa897c7650f21448e3a786c8a237157412750f789ee437a877c0cf210215fa874c1bb02c9432680f80cea12f2cac84b8a44962f02c458b50b383c21282382c3410e6e1b82371c7050dc5015e02a8057038942ae0d080cea13f069c3b75097878e0f341ea83d7162e2c3c59389810162156404f85490d02072c066857d21031b443c95077802e021a839c355086541ae05880cea0cf03e42d68280a0cb003400c8116a0970cec877504583e243a281bc32f206d40660fa91228f6b00c483347b3888241123d8c1f522351ebe88690f68f5b134c83247a98c5e41ca3d3c31d21911e8e09590b28f370c5c8554795865e425a3c7c53b213d1c4619887108f1b00ec825476783da41aa3aec69120ed1d4e19d9080849b0c74126424583e20912124c1f10491091e0f882468e5f075c80c434b86620d2a1a8c33106a10aae18d82aa842707bc109420f83de083a108c1ef042108560f78214849f0c74127437586660dd2153c31b054d07fe0f681fe840307b41004329862e0ca2193c317064d0c9618b832486830cbc1a0434d86620d321a7c331069d0d4e19883528763124c1d8472d8e5e1cb2386c72f0e191b4639786d0834f1d9c0d346df8ece1b7a390c7670ea51b3e3b386ce8dbb1d9c36e400b8e42002a378c7210de11b1e39086c68d7b1c8435e46ad8eba1ab2362c75d0d891e1e3c7878c8ea31e3c3a847158f361c523acc79b0eb11dce3d487a68e3b1ea438e476d8f5e1db2358c7af0d611d3e3d7874e8e371ebc38d47178f5e1c5a092c78702491d263ca87488d871e5436146e58f461b9234fc7a30d3d197e3d8865e8ee31ed432f476f8f66197a3b6c7ad0cbd12a63b784a88ed71db425446e58ed612a2371c77309511b863b884a8834f1b940d346d58dc6069a358c6e1034d049636a812480171ac400546ad8d5a002a354c6a900151a8e351800a8d3f1a7c005512d80860d1a17ec31905f90bfe18c82fe86030c6418044278922109a214c49108510ebe24983ae875b124c1d643b389260eca1b9c33306e50dde199837686e30ccc1b85117892e445a08cc497023143ae24a90eaa1bf07d486f50bf893242fa873c33d21cd424e2809092a00f1a4480350b98a7642e2848c33b2121426e2d6909aa257135c82d504d83ee413283ac31920e941a6198906884af0c8c12b43c189360f0222dc49708b50e3e19d838e87130cec1c4438786760e1a2e7c1f70b9d0afe19082be85870c8416142c586420b121f6c33d07d90c2618f8308844307d4110421d83ea0872111c1f5044509ee0fb827a84ff07dc13f43f5867a0fd21f7c33d07dd086e0fa821a886b126421a4433893210ca218c49908610af619082bc85830c84160428383ee0a0a13ec1f704f90a060fb828086b70ce41ad438b86760e2a1c6c33b07190fce19e83f2885b1264216442f893210ba250c4950941118e24b846288bf125c22f445d892e1172230c49708c1445619c9114a21f0bc488750dd867a4372376c4990dd941be0fb906ea0a70c84829454d83ea1532894c0432051449e26f85c6a24b1d8436cc79b0db1448e599822109ee0daa890c4111dc1447e26f852b223b12dc2e346fb8f361bea3adc7670eb51c663cd8718a237016c889821ea23307940b251178302046230ec0590c394456031850106b5444e05e80b90051444625c801d043d)) (q (ReplayFast.packedGroup 6 0x345e274851483e707cc1e7832307a2097a678c7030d8a31925dec5a121a908fe5de81fe83e708fc82181f299b702346444cc98e821b82654c6af068107ce91481f3193f327c26884cf1891327e66d84dd18b907ce91481f3047d314609091e30aa315440a44c4fa42a2a12622c04f00f5305e01d813f046247f22e3c4bd0b8d2f5e09d8c169797003400c811484e30c8490c41f383e609c45eb8c4f179631741468ca697972f5c2d88321179631141449219188d2f2e5eb922706420c8c1468bcb193d313e624828d193509c6913832304e2332466d8c4909d2483c5e7804f046a00c40ff86ef0dd21aec352807923321452138c41703e70c7c190832303e609c46278c5100320a0c25b821c98a30c84191821a989f489c19083231936327c6228bcb9952086c01f8059179608d48bd81fc97af0c7c190832304fa09ec25b801904452cb618f832119ca31ac64d4271863e0c8468b8c6b194d07ce190832303e609c466d8c5d1a2a0cbc9078be118120e8c3ca87310e721bc48958b2d043a139c372853519292f5608b87058622173218ac08d014509c613883150e0a483c5e747058e0a483c5f247058e0a00fc5ea873b0e620e7c1a04bd5a44e0c84191821b043a483c0238017096a2f545eb838b07561c42382c03f065e31440f983950a66313c596870498a3489c190832309ce13a4111805917a9313e1ca803f04022ef6377873706812cb618f832104d20994596431584e2483c5e14271a44e0c841918315046a086c10e8c49189e317c0238017096a139c0198c4304e231441c583ab0e221cec398839f0f2909c629a832f03e60c7c1908395012a0d0439886e50d3e09cc1388b2c862b489c18a8cc9189e2ef46784bfba40a0d025dec03f244e07f437787370f2a0e8c5fd4315a466312462f8033177a13a4027833103e60c546218535246a1dec37085150a2e166c2cc85970d0e15d43b7875b073e0d0439887390e761af41a891ed00f548d601984e9009e1d0435d835100f610ec62b517b80661bbc39b879507460e548bd523389d2013c018923303fa1b9c37786e90e761aec352835100f6145c2208cd4a46748d49198794a46b00c49025233806248cc1d1839503fa45ee274804f0dce1bbc374873b0d761a94388807b00f214540e880b10aea45ea919c03109d2013c0fe86ef0dd21aec352807b0a2e111c6865229847e0c841919229095608728dbd1b70a2d478629a86e4a02340445c091e113f548c619089dea45f14ec1ba5011883e404421e844113fd48a6914823ea45b13448c187668f4b1e940fe522b892602cc0d3522986420c8c1a3800d0435489e19083230a02018c111504386420c8c82152258a52184a911c14500f5487e270912ca427023c37786c5014d4846274834a9907025429d837698ff023c0534c7b866213a43724c7987460d0263bc31f064203e42d6828298df0c8c90d470d8e1a1dc2635c5a304f931a68c480a698cb02340534c418be2260260bc5ef05ed2fc62748bc5809e0d42576c0ef022908fe18f8321047e31a413e906f2392168c63b8c170812320a11fc23f1906103463c423f98824844190823f05160a1460b8c6b05e60bd409d815b0bde183c5e28c7b0062484c0fe8323243d08fe1908c6f06462b6c18f8aed188248445f88c7f18ca00dc8958241047e1bbc37586c50d420e9418f854f014e488632081870625486663a82f4a423310426b8c7e98df0c8490c82f318f231bc0ad840f182d31be63c921924222f146378c7b0c1e10346414c6f988200c4190921905e604ec90885ef18de0c8c26882350ece487e37786e90d761a9403f851b233303148cc521d8646036490dc58b04bd48666358c6f242a48440de8669035e19d430d836902c9485e2d090e6a42b485416882d713a948564e082d3150d4846637832113020bd463582d505b22a1a63ac6690cea184a637d21118d20c84620828505160a346358c1719060bcc17a813b02b617bc3078bc518f6484c01884d121a631d463c840b06ba31ba908c31f06424842909c235051a31ec3078c82a42309f48e485a3182e320c14b8c40a41f0c84191920d80b2086a8f6c44123d9482e18c86250ed94826347915783ae455a903c72d0ee148168b781fca407232c23688d48b4f16ac2d3520183ca04b42508663086546160599184a3ff04b40af475183b202c43a8849ea3fb01ec3d281fea3f7060c31e845e816f1a6c30b40b5816a02dc01451f98d3642ca8fbd145065147d62f582c4a3e707648cd51f183b2127a8f7c5db02460aaa8f6c1210baa109a8f5c5590af947a68f48fb70bea40128f4c5f10bee3eea898c50f2261479e09b8434a24b075489251e583aa05328f1c5d50bf947862249010a3bf03dc07981c4a3bb11fc240846714ed476e0e9868505be0ca28ecc31f02ee07128ebc17906f611828e0c123238147560ca9012a3a7010c08a51afa35e0d028a1c1db228547462d185caa15b075c856868f211a1c8c19446d58daa03328e5d1cb02fa09ea8e7c04d0425472e83791cb04f94736140904d0b5a117a8e5c5ab08bd1d461d887510ec54726076827aa38f04dc21951c5825a10ca573c0b1015e2b9a8e1c33d067611728e0c5db055146fe1be818108c146f600c810e8e3b448c06747098e3a1c228ddc12d20e546e613082c0a36f1a943b5517d8766) (ReplayFast.packedGroup 6 0x2f4e4e5843713912f2611a81fe978f409435a492783e2132c8f0478384fe0c22199c2df23520522005c00b06663052005c33300161e0c9358c4c8f07493c1ff8c548e3f46b4862449ba35a0d02199c00b186e2f241998c3b09361c7c9278d008937126424d84eb09d233ca38fc783006e13440f6849709361c7c29683870722249c5f386a70dde1cdc3ca8bc6924f125c24d81ed09a21e0c38f852d070e0e441c7801f001e00dc49381fd0dde1cdc1a08bc7874e338a493c23319ee330a3c1c08d006e134424b849b0d7e1b9c0fe86a7046608a45f38cc3190201040ad90fd018a0c540508391030e0e2400f810e8e3f0cd481d86e5202a166c2c982fb195649bc68f43339792002c61b83330e3e1e0a3dac04d0f691e0e6158335187e14d426881ed124e1b943c1859b1839249e1d28535006e134435f877f183631923c1c335187e14d4046803709a207b424b849b20761b9491d82470b1e0bec125828101ba007c00c869f071e12d48518c2700a6087c60c471f86662f240058c370676126424b909b24e630741c8871f074e308a38fcc3f006e134419783410a6a07b4398873920761b94378923b04d244aa199cbc90a6a002c01b8c3709a2125424b849b0e3e49cc1c48387001e005c00f84b5095a428c493833303fa1a9c11982290f0644b45e9854b0ae60f6c1a080c50e721b1c18a43338a6a125424d86ef0dd61b1435083150666152a493c3a3225a00dc26881ed199a316c6698331124e1b9c0fe86a7046608a45e949278a6a40ec372923b0b36164c17d8c9d24de33a23c1c08d0efe1e0c81d86c5048e31941258187043e043c5e3815b18d91c7e1c88bc9001600dc61b84d10e3e319436386c50e721bbc0fe86a7046608a41a083a717a51c7e0058bc9072214d401b8c3709a207b424a8497074e319c2a5854f0e3e1b9c377903b0e6e48ec17d834118b6466423b848319d2249c93786e5163a09a464e471f8a6a00dc26881ed03fa44ac3538233045214245e9832f06821cc481d86e52476188413485b702d60bfc14e87150e3d319e01b84d10f061e1439b86f103fa1a9c119822906822f4a60dc4890a9d2f260058c1b192e30dc1d284d103da125c24d8c8724e60e241c38c91002e14b425a84ad097a0cd48518c8f09d22f2437386eb0dca1a842c98c670a9d321e1d38c8d07fe493c6484bc9806e13440fe82331792321a633c6410b9a32625e4c03709a207f435382291792494c6334cb580b24942639c04121c604525e9cbd3196a494c639421189d6013411782108d4f13443534cf782b60452679ccf3222a3202675c293130130c60ad80868017002c6758c30987f126424d84eb09d2306488a8c26986330fc2068c3099df29a42358b8c99d7002c9278ceb07ee10346824ceb9a26100467e4cd981620764667d16d019d316e24c849b09d613a4639911519991146228844f213d113606c90fc866703142b983da801730dc914800b06660ea422683ff21ba00e4267839b06821cd46858d00889b0e6c86e8495092e334c2268b8508f611f45c4831114c52f7e1ff83f719b12f6e01c80a707c71b1c39c83408667437467b83ff199d002e86e8c3722520e441b3835d001633dc1fb8cf880174374199808f17b60fdc6878bdf19de132c299802d009e13a48bd8d0b0e9a1cfc1a883e3001607b462d4bdb9a0233f45ed8ceb099600b402784e924ee342c39f927d06a1342e3a48d0aa4fb1ae43bc807b24f7110428b4d0b8d86342a93bc23518a948a686e8c2b07ee30c282dc4d120b5342e3508d0aa07b03b41404d0b811e14cc1bb808f207933fe26e9228986f342c61b90dd07ee33fa68dc05309e20d3a61bcd1b24ee30dc20a8d0aa4ef346c927927719fd49e688186008f670bbc3d9527787f6342a93acb0b147211ac58452738932125c24d8389070e007c25e83f4a4e30bec189526f81da49b62d18280a4d70e9c24b849b07120e1c0079269895a0d1a933c0ed022949962d185cc849b02cc12652638932125c2328ba4a4c31b0c35c525f8d1e15640eb925da4ae0ca292dd12f0afd49663478326a4af44ec39452558f4a01fa929c0590082056c928c0d9010d493e24c849707dd43762d090dc87df03bc1f7524d8d2e42ca83ac28f20e9492e88185fca4931a6430d4515a35a1452923c4f7247145ee047839b22f534f669e828d051e34e269ecd3d052e353a922c2fb2475490e318845aa48346040fe40e5811e0e74051408b866a0394045869e86eb023c2998374a47f13a491ec04f069d48ee29a9014a4730ab411051cf89d6473a91bc4e90a2d0dd61ce8374a46b0ab413f51e78bda479a919c017071548a601f8200a44f023c299839d20620dd290cc037006234aa907c1f3064208a411382f305ea056c3078be0a3fb102c6014cd5a3fa483c66a521584ea1c3c373520f881e307a902ca450d621c8a8fec419081630b2681c3950a66153a668c14100f531de39687a098d71a2c2fe87a10e5a0ca261ec68b0651171e25685c69853183c17a4b2d863e0c848e44409863e0c848e4840918ee0c7c1908b2d185210146358c3c965b102420e8c77063e0c8413e85a3080e340a204cc7719a2098418f832123922cb42048c1ea3db0c8c12f51998a6a1eb28bdc44d06ed1d5e3ab854aa07b029c23b903c979f2f3c019802d17ed2f3e5e78039177d))) (q (q (ReplayFast.packedGroup 6 0x134426b84dd1fb113ee27d8253043d4c161148d64a60708a49165301a06e3c8a97fcef51d6a08bc6a952fd9af208a46b04075809a01d297dcd911dce089c79c4ecd9d9a08bc11a8eae9d9b3b341138f20a107135c2658f0ca0ab391409f8ee683ff00c482a81fe877f0efc84152f9a036059284cc795006642627fecffd1faa3f741fd8fce9ffb4be41fc84111ff94be680184051ff1423e26c908ea5af16b496b518b89ae07fa051c535011a462c05152b789aa059a4dec9bd256d4bde346925aa4af1a3c92b8b16a5eb0b6c2a852efa5ea2e3295fc1d305da4b2a8d7d1af088e4bba95bd2bf256d4bd622389fea5e711144da45ff8d1617fc19452f183b6074c4054bfb89ba2fea977c44313e14bb6347857ca2671a3489952eb83b64ba6348849f20f2450a973d13722954b9619c833706d526f695f81d3039a26f28d4c68923514b8e0d981bb0136406a970c53d076e0e1a64ccc99033f067c17f4fc98916266257acaf507360e941d08fc88bff31dc2ff421380a6084a967c68b259d4b7e05880af15c94abe9578b52a5bb31dc8f152db83a607244b152d983b6127a052c6890baa10f405252d781f20fca96ad2d525ae2644173894ca5af0b7c170895aa5ab26044bd82ed128d1e963d2807aa5a714d47bd52d19c8a00dc6e452cf8cfe2dc2966cfb71c120e8c7ce52cb8d1e0ca2964c4f906b53b761cb8e8e9c9339241478edca58f168c13f52c58d121a2c5b64e75851a39d2961c01906b54b06016802f1b9141860189060a57f076c0e781d5136547868f08f0ca57b11c45b3464fa52e193a95bc9f10392295a953c4d724a9389671284f906d546762458477170919e60e692a7233a064233bc6790cda19dc33292b6a57714f41c552b981ea0c0c13d51c184c6470295bd0db04454ad64de810513b54ace0b681a6961311fc2348b08a56304842ea9299888e0b9c94c52af88ee2d2a956c28b1f1d4aae10291eea5531c8439552a7839a0ca2952c4b7097a15c22a8c11f0bae1542951c2df13014a86905872282670b0415f8133043d4a7e16281b306114a760fa81f7057d15ae01890550d4d159e2b58566a53719fc2dc85fc9d3f3a7c1fc8e8ea0b33ecc82c8f9aa533040c2de8550a52f0cf419c842ca19f04ac17890cea03b0a3c76c464fa03a10ca301c5a10b9517fe301864f0bfd1aa60bc8196824b04943545295839e258a949c3a51c214a06219928108594a465c985bd16214a3e2df89808cab1e643b98654a18b0bb486246558b7619528dad1b50e4d15462a885fca51b007c00c80c2a51704dc16252898246109a943c1010206290a942c1010b723142941c6650ce6184a76dc28d1b8139060ea81d112e9319e6338e411db63c5232ac6470caa17f276dc28f052e3b6a940c13107e51a8e35b86a2a4ff118422d817d21a949f636e8806a4f71a3424f527988da2d9a720cc671c8d31b66368e40a4ef13a4916525580624952806d00d1c1638041ca8e048c87190c3b652739b6e36ac1ce8d328b231644372526b830605ec1f9526380621a9c0279054a49704dc161522b807e07fa002c535000a153a914d27b20d12fee01f8bfa800b1dfc3c2903b0de200140fe52199fe638c41cb8fd8a3fb393c1468e5a9e5339541458f28a3c33a8c1458f88a2ff03d48bf4d3d9a8e0a2c6c247459a7a35241458d86829f1d141bb414b829e06640a54dfd851a37f28e7c2ef13e53c0602f82209dab0a3c71c4e419e0239041478ed4a38f419c16251af93ea11145b74f0583060c226edcddb1e0a0e4c77b406380c6087a84cd09900fd46b61cf8dd6a35316ec925849ea2ff0c0c14051798cfe16ec2fe516d8d120754224849ea2c70a3c75846f78dee1d0483450fd873a0ec2851c1db2145434638c91eea18b074c86246278c4e0dda862c44921471a448bf900680f3434403c509b8be6400a054d1df07e9029693c849e800702a400180a4a11f00cc03c907ba1321e52777c7990f15376e6ed8eef073a375a6edc3a3072a376a7fbcfdd1fee0e5c71a45158a2a0d0281bc0e1183940563cb85fc850700641414075806201d27e0c4cf235d31462208c509ef7135481b4c8183ae3202736c03918f1305e1488c16941b075c8b14a09941228325e4c4d11791347e01b81fc983700ec60d4d0f88f6498a681c4d51a05342e18e922a9a03075c8bc4cf9863a41ea671c4dd19c51a9e01886a699e708bc8e74ce9807e4862522c1cd148931f60f2908a8f1f07c43c7478d83da1e325f9cbf318f9338e01f8340999b133c3ca4cc3811a32ae29a8246993b404c08b44f58bda471a279c4f309ea19ea64cc5d70551325e0bc845e99230a4414a8d5e991b18d46464c8f836606ac0cb4c8d82f20f9422f4c878a7a0e3a02ec05d03893206192908f0f4d31b6636828d05163a52636ce6d052e3e12633cc671f220a5c7394c67851a0a2c7554c5b9f820a347bd4c5583e608a41128cbe80eb089c3d28074989b47f45fb4c3f8b4e0a02403c1d3029120164028807098d30ee0e681d703a6250a5d4cba9020a04044ea4ba99366040c51b4a0d941a2854506843b175130de131829c8acf159c2634c2b816215641d94c278cca19b43264c238d26184a60ec59504e9306e14881fe97e72fcc2828c15001530663a086ee982b305486e841b081e344a60ac40f080633f25f3c2ad05e9) (ReplayFast.packedGroup 6 0x473e14b828d185a472465151878932461a0cdc251043d034602093948197032c0cd80d0a2d71a1c39387290f321e1c9b386009ff3106c2078f109f5b06bc0de815e99cb02c4904471d81621c746154cdf86f649fa66dc4ab096e17320ccc199019932c68b580ce9937178c30d4c898d1a496c9b84c498b722a4260fd28f25211ffe46588c9005109d63ff87fd005108f6287823c81cf039c13a4bf7a70a3e0c1458e9095b713742688f9c87c70f8c0014a199f363eb42038e7e910f0bac8e7484394320ba45b9469f896a12b42954409897212c4295426d897612cc29542418dda2cca106c4f500c6492a0f7c5e3058100260048409189232245fb8cdf247640ec373912b26620a2c1468285183e33949078cb080131024624831f17ee00dc004828b051a0a1460f8ce51962483c6448cdf09ae4cc437786eb0d8a1a840f783130c82081e1d293b083df337c6448c49006e061c1d28c64801300240f98c4903de32245fb8cdf19b644ac85486e7040e083410288430d3d081e6248bf719be44ac3738c892152336c0f981ef0642221c34f820715090026191832103e6312420481ef001209b41398adb19122fdc66f824109ae44ac37386e504122a12204c40919353f3e26b875726613a7e74f8ea51faa101c7fc4e9f9d3e104c1fe8fcea767074c0eb8956a76314d42a751b3a31231928c0c1f1011a1a7a8bcd1b30f2932662108bf08cab1a14170879b0e4e19543924797a076091a38bc4d1046a1a9c8c092368e270b3c13185d70c4a16ec38b87130f2e30dc20791788e2f1c5c38d8c98a0f34dc483c92caa75f178421653ad864615b433d53ab9a4e34dc1468d22a747168485f418183024e8a9d4c12d274f07740af50738bc241ca9d2cc770bf54e8e0be802895cb096457253a18a3a19ea231c18308c54e7e31a8639098d4e7612c8062a7371cf490853998d324e5e2f0861286e7124c247837286e3124c247853306e1484624984912421306e1198c1a86e7023c1b9539581de00a29c9c73b17e14e46027834c84eb166c13a538f8bca47129c6c53306ed4e2e34d90eaa69b02cc9a6453b83e214ea9c4c5c10b86159a805c3210bc619ea3d9c1d100e61eca111d00b04454e169c28297051a39aa9c3c5e908654e1671f828f1da54e0e2d3827ca51f16e494753818b52169433d44358bca19ec2d48434a5bb13dc110459d8b3e167433d511b83ae1a2c96e83288c6718cc1844cbd8166446a65dccbd1976071236bc55d040a1e9a0a4c1010876052436b8426a6ff177c2ee84c68dbb0ba436e51f783ae47da9becfad1f6a10147cd537b85e2457a9bcc52924914dde0eb807323ef47dc06746dd80e6479436e9006a6eb1b74965536f8a424dba9b9c6310c5a19ac61185c325020d5c84253718d1a47c21c1c38307814dbe2939084a6db1a4c326536ba0fa1c1c67c53698ab202c487753678cb615fa76acdbd051e374a761ced51d854d9626b80a2a6c717046114d0783e6315c1148d0680ff3dcc7da828d1dcd01f62f08432800301fc000807ca6c313f433d457d816615f29adc5bd26b54d7e85d8196a6bb1a6c2504175821a042c1919113038a05d48ba535b930216fc56c535983ea095a8bbd17705894d5e0eb832a8afb156c2be8707049d4d362ae9185269a093a386c493063a1574386824e8da747dc06641098da604222ffc1d70bfd4d562d083eca6a715649174eef9dde15fa9a8c53f070d067e39387230e321c6c0cf82a8a38f04dc27a86ed00c6471a291c2f920a51476291851d21094d3e09582f8a69b1c843854b0f8d1e2c3c193534586724d12341c68d0d062dd29a5c47d08ca29529a4ceef0bf139b626a8e6ca613137498452cf8d124b3a96dc1d125b54b1634392c4a2d315748b44bc980622f22998c4d71a3d4b963189096a49717b492540638a02018a8ebc63923ad11462478450a32b0c8c8ca4e15a5ca3852712d2e51c492cde9988b3726922d4259bc2d105d62cda9a4c2d9165d4bde97b927aa68f4d1c119822d1d754d1e78682251ea94d1627c84c6a6274c4c9a3934516a14d1e17582ef13d12e1e6778b86a68b0ba450153438a7a0e1a9a0c35509e93a863d7910d08260fe4750533f829a1b741924185813211540c2423f89ba00fc11f533d9c7e394c1148e8c842b014c10a533b9bd6375c1148e12a67311f499bc47115954cd61758a14a64f4c9c16882eb16794cce21f8b60941727a421f8b488dc710dc505453b8a761b8c3c74ac388762b0a0ffc4d1009e07fa54ac9c715460b4c54a533195722a8c16a8a949adb35b477593311ab935b69999331044a35b2999cd95044e3cf2998c23104563afa997cdb11ad208a46ac532d87463dea995cdb31eae089c7875311a6223d6c78982271b6d4c469888d5d045235b2988c235262148be917914aa65348bc192532796de0b645985325954e2a5c16a8ad0a45f44dc9764095812a48ba991cde1044e37ba990c231044e3cfa98fc22b1d814c7669282291a654c6e6f0822f1b9d4c661fc8f0aa62f2ac421f89c6a62b203c48c843f12614c4e4e38ab905da2a8a988cebf045e3c4a987ccff22df45bc671530589a240126a5d30d1ad6356c6a5822d1aa135ae9828233044a35aa982d3051b254c369868237045608c475e530da6163acc1178ee8a61708d41138f3aa61313542678f12a60f)) (q (ReplayFast.packedGroup 6 0x3a72091c8910246009c00a83110f8214bc67b88da8f83130c25885cc8ed30cdc19d83a88a5f130c013833706761da414982851f1a3fc47eb828119c60bec398852f1edd1da62618027066e0cec3dd8f9b0502338c17d873120761da23ddcf73051a3ed23b4cfa921723da22cdc33d066e43821c9c39307423882297d03b217110266548cc2865b13740fe42ab89aa152c37e8794855341ec03d420b8cd6198430b412391961da43e08123058e4464095820b10920b24422420b82560b74168888882471da41e387c10fae204434783d7079a0ce419b836b0a0a162c3e384090fce048c3ee85590afe1e4c396925882471a3c19681d724be4b2c47587bb120a22bc39387290246176c3ac87190f0e10a421382ab055215fc2bd8d1b0416166c297854719911f06408876907ae0f1c1e68339066e0dac28287fb0f8e1f0492f88210f9623aa3e0c68f0fba1f042ac81d324b9208692f807310051f1e42c925f0f8d1fee19c833706d62044347876907ae0f1c1e68505219a15642bf87910d9e1c8442687cb10421f1c0eb80b1019a0ec43fd839d1fa920861188820909b432c42a4821866e0cec7798f03072e377a408c76907ae0f3419c833706d6162c47d87eb0f96204419c833706d6162c41087688fcf04ac17891188f970cdc19d8d9d1b520e546d9476991960ce419b836b0b161da497589328ed30ce419b836b0a0a162c3b487cb0796096448488cb08124444430887d01661a3c83e87890f2642343968cf9116a341c40681d305d24b2a3e5c76911961f9c19c833706d6162c282825f10c22134484925f05ba227a3b4c68d0ed24b6446547698d1a0ce419b836b0a0a162c3b186cd0f0e15fc2bd85530ab615643b487cb0796096443a47cb866e0ce419d83db109a0f0443887cb0156151c2a481d9019a489c1d18fc48ed31a3419c833706d614143b187870afe15642ad87690e5a0f441e187dd10ea076418d92cb10b20b7444a48df8d1a4dc42ac925a842713c410948db866e0cf48868fd7080f3a9c2038ffa91ab0764066431b84b20c6a465c33706760ea457a88ca91a71a1c05885590a1e43ba467c2b50441219698d823526452046408807310c91ece343850f0f6522fe2ac91329153122423d88368fff178494b431b8636232c19b833b15e90c6e1e7831a8ff702c41cb83a31656421c8f547d786720cf432fc12d085d0c6e42688cf0fae0c6c32f88e70ff64fd446d83cd11be239c34083370676232c2a48da11b5a47ac1cb87910d9e032a3fdc31b066e0ce43fd87ff06d620869c584088fff197c47393f511b5197e19d833d0cbe490c46a465f8896197c46d83cd24050c6e46f87d7109a233c058806721ca0c6c473862311aa197c46d924d079a208446581cb06de033c8918b2a8cbf188c23288d48c470cec19e92428637019c46f884d119e1564058849306720cec19e86810c46235423188bf063218943ff831b0cbe238c2e885d5238a234a3ffc6cd019e072c9f94623a7ea236c013801d0046005423983cd0ffd0c6e340884d119e1564249833d27e24dec31188d305e222a418d85db0cbd21362b7884c8c471a0419e937b11a6124419d855927ea236c24a83cd06d2232c98490c10c36152480585d123d622a43c487870636482c32f88bf0c46118c46a53f588d2120c46a93f3a7de20829f8c33b067a198434d869311b6239c234845b11a9213619c833b01820f023fdc7d70ff601cc42653ef82f2470a36ec43f0db94fb6936906701ea04629f5c5a907d915462dc84470aa14fa62949398a34f0bc48d351d983ba4762354c1dd0d514f9e2448a64a7cb0bbc17589f6a7c718c41f94e919df23e841488e90a70b413c0cb4bf7a70a2fda166c2df059a2a4a9f0c47b15754f7e1738a86a7bb16842e653db9d4e39141468e70a50f4a1c4df810513b94f6633085aea7af1a4c30d4ad595aa27329eacff91c894cce4f9933316d94f4e7798f09080e39129e8c445174d4ace09892b2a79f025c2a053098ce6199430d5307a60e4c2477b84cb1de94f362e085c3098d4f2e78685f31e21426e84d8ffe95ab2b541738a8ea7930c8c05c809903894f1e2218437158d4f167cc83fb1f414f0e2068e90a7834f0475284111d594f06209841d20054efe27e85e106b54ef60208cf6a777178c16253b98072133c2758514a76f3ba42f88eeca76b04dc1ad53a19bc2063c7235395a0ce414a9bdc12d25671784218529189ee4a2a82fd05f19c54a3e16c8aeea25f44bc83e528b82563c02931c5ed25151c7e38f8ccc97ef2fdc77c4cf199e248ea911c63b0611473e02691ce8483090488a520f8496097a8e7c22b2445453e9c083f29a23025c1dc83889a1b138c2e6454f8162073418b84932596497c39592b30a9d341e2f1937a994710e4300454f8e521e1c39587210d9e1a3c0eb91eb0ab202c426583b1019a14cc04e854f205e4e32649d1450195160e34985832741315e25684bd0b9930b611a92629807300c6868c93011a315c616803719461bbc36283a5014d328e62b8d0d03e606f40e081af036e0c848e793311a2208946838c29197530b66868c0318ae135c338831f030e0c4c334864d251e19040de81c1035e06dc19083a5031e453c2a78c2d0f0a47243788ca326620a149078cbaa39f473c895528f8a6a324a8e7c31f0642473a904c6410625) (ReplayFast.packedGroup 6 0x2342428c0b123ed2136131819e90933cf47db82291dd5205e79c82291f611fd60128013032e4e1408a47c98f72249423888348f7311f4232883082e30f340b84773898a12cc2e686128e4b075c96542fd85d6143c091417182220bf40b8467983ea18ce432931d1a4518ae6f48dd5044e34a217ec1e705f915e684b866121650bf626082fc8a73075c9a942fd80420e2c2598013068e2bd20b8c3d70fb204440b882fd0a721a3c4644539904a14e4480811103ce23a42ac81cb01621ee40fb81f5061a232442888c1162e1cac394922f24ae1b3c39087870a0a132c284906b16564554766822f0a763ac4134888e8a7304440f388e90ab2072c05887b903ee07d434088c910a22c8c52292570a8a1cac39485050a1e142436787210f0e23f4835919f165645540338ecd045e1ff429d87e71d6222ac132888e82e3079c0b844bf85d24dda0b8c17105fb0f5447c41e7818215bc9ac41718fb20084260838b11d2124c2ac80b105fa05c40f3935882e307dc0fa926311da009400d8021002606d40dd82c50ba2198c33585e321d6425c18488fd04ea23c446086870242074418c862b02e2427a17ec8e90ab2124c0f087d903ee07d445581e704ae06d4250924d23f219f4330890111fa232418485d703ae0b5419492a11181079e33290b283bf1564976411183be205c0f3811105fa0f4c437414b80e6052a17ec1df090e205a0efc11103be0f5443d41df862211ec44141118af2044418888168223219c082886d10ce073443f868f0e4a0ca439487870e461c6c39387150af20c34435816b0c82044433c82ff05320a7417e861f0cae14e426d808d0c66091c43d903b09021dfc9d892ec8223219c2bc81f703ea098c434811110f61a5c319866b097e0b12088c1f703ea498c43b886d039a21fc347872506521c9c36c857903be04443fa812b21ea0b12319c57903be1a5c3264579910618cc40b847710f21ffc18945378a6e150c2bc46338c66219c392c86d03ea0b7c17082c90fea220468388688c6718cc392877311060c2c435887f0f92219c312886d0d1e16fc3238549079a21ba3e4c47b10f518ce436925910fd077e41f81df0622205c32584a103cf11f443d41df90fe079c43d8867038e21b4319881703ba077c3fa87c905be111483c463383ee06a4319886b10da21243fa81e30f9212042358b1710de21e4395863122a61184390916510e521262d8886d03ee07d416f8101200e1c9c36c8715022230dc43b926310d1079e0f3825e828f07440398146908b162c29547ff83061ffa41fc4b3098a173241dc68b23ed20de0ea8445093d20b6287882c8b0700542c1482f8202040c51c482d83b620a62ac8122904308bc11a8eba822310fc08847af89d6134411485168a07177c2814407a21a1ebc7508406902706ec1de807c90231a448fb480d80663dea404c40d08160fdc7e8480388e2122423e8bb0839f073c0e681cb13191ffe0fb863d06111fc661d832482471a3c92e4015802a048a3f1c1d326ea201a3eec0d91a951f5e34c92248d47178c9bc433b8bb60cea311c0b1199d0a966b882a51ac105b618b816d240917162f182c2898716f4170911a855300cc15444bf8356128225ccff721f63f2c1ce8e1689631a8c03d445b83a64b2a19ec72d26ad0cee1ef9288867340fc91b43378bb22fc218dce391cba0a3473341118242201a011c2e305de260200ec1d92191005600e80150fae1ffc409401d86720cf400a842f03564a5c33184a10fae1ffc4068447126d005600e8111002a008c9c5831b115224ea18dc111002a008c9c5801d106e188c23889288047008c00e801506760cf418d81e5094243b41eb83d5078e0f34330845b0fc610e447f431b82221fc40114111886e008a013c2cb2555008e00e882f002a008c48b81e509421a5c24489228047007423e882e803b008c00a91f9003a245c9f78465122500768fc93ef004e0cdc19e84371252227c1ef8861003a0bc4683911106360b7480b401d90c2007425c88b504420b2c19b833d0816438480b8f4102b6089c6cd4027a3f24fbc19b833d086e102c49483df081e3a22011c015004610dc9f78439126e24b4876846f1281008e00a84c309620cdc19e882d122e43b41e683d5124617144104015898612c425f84b91052008c4028917002a47e441d4015804620bc25f84b90962130c4028027066e005419e81110202102c3e5c3f71d11008e0138015107e1f7440881110d360f1c25081a9079a470c21d8027003a008c00a880910061f2c13a483f8fba47e440847cb86760cf41ef836f0f96104c74b483b888e247a419d3c508220fe47d74813888a204a416c443123d20a624e84c3096212fc25c8811088a20123fdc68523ed1fc621c89368fd71a3c2bf47cb866e0ce419d833d0f951f8e3f1882d091624423f1c8290fc61fac3f8836f0a921fea414c82906de1fec419809f1076152441f483386720cec19e8e190842387a414c833091624ba3eec4390fb9204e22188129043246c47785491ff9204621b843b10191fee19c833b067a3fb42108fde8fbb10ec40947cb9f8610847de47c7837219ea202cef31e12101478847c189ba48aa3b4c5e3057d166e7e684031d15048e091833706760e4e1c98fc507363842091c59b0ed2048c4148891004e0cdc00a833d022e0414297ce8b07fe)))) (q (q (q (ReplayFast.packedGroup 6 0xebc7368f4484cb006c0fa8dcf046208cc69283691bdd029600d81f703ea3c9478d8de91e7a099405243af8e621ce481d86f104df48ec131912a84cb0da41b083671e763ccc798818b89d20cc473687312076249c137923a814b006c0fa8f3d1e3614d46f48eb3006e04440578d651a9608d41b28f3107463dec155868126d5006e00d80a50222092c1ea825e814b0f5c00dc1f503ee0f4c93183af058e044400d88d111b2029412e88dd0d1a062c3fc826510aa0484892849f045e44ba0c5c3af00362364052825d11ba1a34088855b03ea07dc1e9926311a20b1c0958d07058a23842e8843d0a1e3bbc30040a5875e006c46c81f503ee0f4c93188d1058e04443e980af03b2062c68388e10d1210f4052849f045e43220c5c8d90fa6076408880af11a20b1c3fc88552325006e1d781110496006c12f81f503ee0f4c93182c70316341c3dc87bf015e204441d89348f7f1f943f687df087a4baa3dcc3d303ea07dc1d7801b0222092c12f818b02560b1433586630ba2341c93182c7045e1efc3f281db0f711efe0eb83250e4e1e643dc8935122a1a2c65147b9864a1c9c3cc869125d610dc44b891d0bf616c42dd864d1241062e0fa81f724c60b1c088831d098a12cc26084bb05f2099441a85e3064a046c0d981ab0e4e1cac38a86cf0f721fdc40287bf092202bc3978d01034e089c3eb818b0b621fcc89a82a08f7304443dc80730e5d1ee63f287df087e4baa00dc3d3075e0b1c088825d10e20be41328835064a046c394878700364bac405893110c208bc3f5401b83ea07dc1e9926304ba21c498a83af058e099419287290f0e04443f58505075e21c41e982f9106a06ec0df81ab036607d40fb92630642006c3dc880b087624523dcc4c5004a1fd486a87b90ffe09d608c83128037009400d802103ea004c33c931107a20e9413a88f5087e23b2438c25d03ea07dc1e99263003612cc25d80131a0e09b404283cb06b60f441a3836a90cb143c8b543d3875e0b1c088820505e6229c1e9825d116e496439487870222156c97687eb0a0a021433c83a507a222aa1e9c3af0222081417a82f30496097c436831111760f4c455847f10c90f4e1e9886f88f622ca436c81b08fa21969c588b2875f04441028865110a0ebc16e88a6875f21940888205075e07d4433930d10d60444102881b110a00940098117020a3a041148e3c90d704443e780af0622229c3fd88ba90d3483c08848678222092c90d43af90ca044410288a7110a0b740fa87dd114e097445b868f064e1ca43c381110ab60eba432c1f703ea1da4043859984ba09b43ee408783ee07d488280130036021c6a584b30ed21662431cecd25fa3532430c1d3267d21660f98c5d045a311a426c5290bc249223e3cde9045238220dbc1b70f8d20d60fb81f5277520c60eb8328905b0bac41647eb8ab61faa415c1db20f11dce3b98d6a865b00fc196480189a2306a3f0c1db27651f162ee93628d071a4434147bd802a092c08891128ad708d42b5477384624c2a0ffc23503fd188e0eb86c90d9a423439487a70ca20ca229dc623090614ea311c83108d220d229dc47712490ec645d881b114a11dc3ff88b084cb4bc446c81d50ff1079e0fb81f506560c9c8a181d3058e21740f3880a82e300e4632411182e2099408888d883cf0b4488288b282230c5c0b8811103ce0994483849304b21f9405881d704b624c4347914b0e561c8c39486cf0e421e1c29d885c84cb044412c83b10f8a076413292e910950ec613283b10a0a162c97582650222079c3e988cd11be23721d8c26503ea1dcc6a582c721461f4c0ec811103ce23341d888dd0d1a4dc42ac86230ec6208489d477384ca04440f381f500ce4d1c85187d3119a076431183b10d1a237232bc22b1d75166625d88448b2f143c2bf4451825a01f2132c26508f611f44728311103d0ebe282857e84cb0ec41d7811103ce450c39487870d22099405593590ce6154c332857f0a0a114405888570a1e24343b9847d062220aa228c5050cca19cc3e2850f0fda1dcc23e83110f8509961d883af0222079c0b883db22861cac39082650fb62cac1b6847b08ca11f43f787e125ca1f0a132d1430e521e1c39587210d9e1d9439387990e461a440ed8317091a04440f384b303ea12ec8ab80cf005a216425f853b10020994295890d1d9a0bac28781230af6196c2aa8cc30bf640ec3bf87ac84cb450c39487870d22076c08881e7004213040fa8d07115a0b44132865b0cae154c12b859708a20e3c44987ff109a230a132c57f04ca48ba2cbc1bb00fa10dc48142658222079c0fa8d07115a1ef40fb85050996142411a822f1d9a3ac48228265112514ee06781f703ea156461591eb165645542bf83310a0a132c284822f1d9a3ac429d85970b321db242cc0cf0222079c42b8559185647ac2bf84cb10b10ec612d8110875f450c39587210d9e1c8c34881db062e05c408881e703ea0f6c48587e910c602c483584bf00ce203c1d8855304ae06b40dd8165075e218421b891890c307dc0fa926300fa0bd21d7c34908a20db41d7445186ba0ea21d8c11103ce242c390848d03ea0ecc1d8834906da114412b81b510c219ac30f91c50eda108c48c486188c21194495445186da0d24339866d238a24642128423034e11440b4846112552166221883721a5215646c87f9087e) (ReplayFast.packedGroup 6 0x21c163806d0546009c17a86070c1e18345f980a5107e07cc08884c503ee009425981f500261904186864917aa19ec72c8e371c9e36fc7268553074a14d4132803722a20c541318c81117902960528107107e0c34082888a820f20fc070c30d06222072052c1f50c1e2fcc3068607058e07cc08881f7014a038441f86410622192440c867b04c6041c2a98de71e5a3ac41d28f1919024d92070c3d3103d029617d81f3030e0c4c324867b0aa60294082888c814b04440e6832519021c9c3918719211a32f412781a1054e098c3e683cb1125009e03682a3010e0bd403682a3010e0b1c00d8111004e02940f582f3111a20640e683250e4e1c8c38c908d23de32f444b88930bc246ea052c0270036029401281f50026045c72c8e5b1c6e36fc726912b0dd61a848cc40a5804a004c08b81e6804f01b4043801b062202940f58026814b0a8c17981dd058e07cc08884c5004a22344518685064e1c9c3918719211a47bc65e889711264dec1f9817910261dda013c08700da0a8c17983110616006c0fb81f52716038405280271d7e3cb41468f5e814b07dc0fa88e5014a22f2070c1f703ea231449c80a584c616fc79740278036079c0c9808700da0a8c179815303ba0c440c381f302221d7439387230e2a1c648468027197a02943228d0f1242243c40981c4814b01b404382c7003607d47608df1186e3c8c0fc83a519e101b6043801b004a004c052806d05e2221407081eb03ce045c18888bb271621ba070c0a5010e01b41788885003607d4070825d1c6e0ec441f425d814a021c307806d05e2221400d81f703ea0a941458f2b046a09741d8c311020a206a152c0e1014a021c307806d05e2006c0fa8e57046a0974188886c84bb0294043806d05e2229c163801b022222ec34283270e46423465e88ad04ba0f2c435425d86260bec1d840e1898a0094259801317a901b60528087003607dc0fa82f324c620d408d806d1d7e3cb40c58e590516225c3fb80e10b3101b60fa801b004a004c036825d022a36fa12ec01b03ea07dc6f38dcf014a021c17988350236498c07e828b054a225c07087f680db029404382f3098a12cc036825d0c1a1c1426284b30b9a20d40d581b303ea07dc93184c5004a192486a845f09421f221e9c4c509661c1212ec01b004a004c0f5811503cd07ae0fb81f503d63b041458f2e83d707dc0fa829722c5079e0fb81f523fa38da0c5c02500260452036c0a5010e0bcc41a811b03ea07dc93180250026225c3fb80e1022a01b2070c1110036021c44682c703a60c94391908d197a224c0fa860f01c221844108f5481c310fc1e3889a80db006c04380a50222223416387f703a60c94391908d197a224c39386fb0db207d40fb82f324c6225c3db8835023601b489586e70e1e41041ba80e101ce062c81b843b100d062e262802503ea3d4c7a783f506f20e9444740e1a2561bbc3628037022207dc0fa83a51e320f4c18a855b190101b604382c7003607dc0f581f51d5e3ac471b8ec10472023401a80e100da1aac60e40a5814a079c0c5801b03ea07dc6f38dcf098a12cc4c0828d0b9637c20f3c0a5003607d40fb84c509663afc7968981051a172c7af418b810e0b1c05288e103164964192893d03ae09743f6418b810e0b1c00d811104961c8c8468cbd121a0f2c0f3825e814b02940c542a583ee07d46e78de71b7e0a946f8459983ee07d475f8f2d1cb23d7c152c0e1054a1e321e9c1f703ea135c89586e70dd61c3c35090511e324c0472642a58b2a48520c5c0870222092c12f81f50036219c0c58dcf1d7e0b1c0f3c3c9079e0e940f3418b810e0be400d81f5054a062c988815b06ce3d5c72c84131e8d0ebe1458e4c854b021c00d81f50cf2056c1b38ded1b7e09be209933a8317021c088824b04be0b1c00d8021098207d40c583cf0716079c1ce934d1e9a23343ed82350c461cba0f3c1110fb22324474855d1901062e088824b0792097a052c1f504ba09b406c867926220f5c1e5825d0036044496280a503ce1c8c84683d1074a32f447440a58036044446e88cd197a1c1c898408783ea02942cc80a5003607d40c58eb3075e09bc043888484df029400d81f503163acc1d782e5010e22e20c5c0a5003613140fb8025096607d400982a504de0ebc792818b003607d405282a504de0ebc79e84d71bd244ac37586a113020f4c1368f3b0a1e22821e9c1f51e360084260857320a20e441ce8f3507920e2a1d7c2cb05b22602152c0a503ea1662137c08702221f3c05780a51172006c0fb81f5114e0bac0eb83250d163c946408727110a196c3cc828d0bf608d441d40a583ee07d43b480a504de0a940fa81f700363ac426280250966004c4428287051238dc5ea8ec0854b006c26281f7004a12cc0fa8013110a0a4c14882851e5e2f54727426f814a07d40fb8769110a006c0fa81f71e4a3acc26280250966004c0c5c28b051a39445ea8f3e814b006c0fb81f5014a062c7598f251e3637a479e803704ca0c541d18f3106ce0d946a542658d7e1b1481d86ef04dd062e16582d11119029600d81f703ea029413282a51d5e3ac475f83af06d20d9c1b08ebd1d6a062c75b43af83ea0314088824b2436352a152c0a504ca006c0fb81f504620f4c6b18d4b054a35b41d783651cda359a1e9c23304ca006c0fb81f506d23cac7908f5b06ce)) (q (ReplayFast.packedGroup 6 0x4ba28ac4cf0a2922c60ae8155038922be0b981c4915b138c9ee48ab9156251c08289429157040408189609153431c18a48a78d26041e083864c859f0b3c59848a58cea19a430b414f8a66053a451c099012e2162450c5a704fd227e29f838e88af115c0db489b8abe118244bd3db052e0a2c7c6489585160a447b9489382fe05ec01448918c2e177413f488f864204ac0e247d785e2178c34993d70c2e14842938015025e15a43eb488d8d2e1282445c1e5025a0582444c7bd04ad221602f805b038903e607c85ad2469220e26690229103007c08a487f87160e2429f845e90fb178430d487b86c210ca43cc87910f605140a08e3c90f735440a18d3890f341546ac405d95362a144c082d5150d002e005805c8acf002c2b3470780161c1a2c1c00b0b0521de005938290eb002c9e4487380164e12438c00b229d21be00591d890db002c9d64435801610d2435c00b187d05d6005817490d3002c9c0459d80161672111c00b0445219e005900a90bb002c64e48598016413a279c00b09e5215e00590b48b4f002c2d3485580164752425c00b23bd0976005825c908f002c8ca40578016015a3d4c00b0f5120fe00590da907b002c850412f801604ba41cc00b208d20d600590128cf7002c33d41c58016071240fc44725e920760ee8c8f02c102a600593810151206e4f8843713d920665e98445158520560208c30902712cc30b47e5a3ba1f92408c69b272d203e01b80351c79202e2228b1a900b1ba43528d168fff110c21c8b1a8ff312bc29547f7886e27622c9c593124d1fd68ac825b21fd1c3e25b85ca8cdf0e8c5fd466780620134113807a893300348de449789be468c25b8844892b441c9e38ad0889f1c3c07343df86120c4a0e1c58b21fd06c6026802e8017070c1b281b107ee100c0058c0683872f7c0d8c1b121ba070c669840b19f9070e0d890dd182a0d940058c008363199c337864d0362125424b8803038611942378a7c8387125c24a880314ee11ec53941bf80764c0a0dcc081005106c60df81b10372065a0dfc311249e03f40df846f0fea12541ef8b251802002c0e18cb719fa126424a8bab087210345dc860f1a09070e24a8b7105ba2b4a0dfc7f5092a06c40dc849706160c440cb8b1d16ce06fc16e8aca837f125c24a8b1d176216fc342924f01fa1fdc0df83f7196e3004682860f001506fe07e8497092a2c7424c8ba1038606fc0d881b9089e284465d8497092a2c745a282f123922cec1318ca4889f074c22747f7892a126424b8ba30b92344a3fac49708f611943fa862306222daa3fac499092e0c445d243df892a126424b8bab07be2ec23f9cb4b08d22d4a3f8cabb08d22aca3f6c7e90fda2e123f7c437088a27ea3f6c46f171d1fa623d846517111f963ef8a6b08d2298a3efc46b09062e223edc7b916211f6623e846514c51f5e17885e31a0e186c27b915b043e058c80790648fa70a0416247cf846608c493947cd98aa21622edc5db25111f2672482971ce91f0e3e18443088a273a3e1c9cb088e2b423dfc06309e91aae223844517390ce65f88237067104c63558131085d1ee65848b0b08e62c723b8d34f05891d366ea8e0d051a37da359c2971cd114ee318864c8037006c164884a8a33178430b401b8036211a260c6a700621b9c37786e9204a1aec070c6a519e60a8c070444f82420cca010c86907920082212c2c9186d0c76346857e84274ec48178c82804304440108573241d038628b8bd700f500860108213063a1efc23e881d01c21ffc29d883c863b084c010831d0f8611f43f2431d863a084c26081d9022202bc34892eb2286283439587230d9e1c8484680cf003600b440a885702d612042359169197a342c3dc84250a310c7601087be8427008410987e5062211ec3f742138d661d3410983111271084e1098311121d084e0888691141a450c39586cf0e5e00b4391908d0e424bac2ae918522d2093465e839b063a113c3dc8212863b450c3968691091a044418e8771084641a439f874908ca320a3a6c31111c91ace23d87be842704448c29169049a32f4641874d0d66006c10947bf803621723dcd18522d2093465e86d719061d343a386bd0e7a311421f9068804300841ea87b9127e20e418987ff08ee24aa3dcc69707aa242c0108839061a231c45088dd02d643ac3f48839039604442ae880f05be1fc4640872b0d9e1c84685872f22d2048408f80730a3100861ea80208983006c42540218982008418883cd071623e449f857908e624aa3dbc08702bd1ec626f85cc80bb018402e475d8a4e1484036470784ba065a382c173032d02fe05f80288def06840a646ab885a13d42f2827e8d1333241a74307860e0c4a30ac6730cca185233cc10305be10ec090927d0649188e21b92ea8b33033c066804f005a023c03d9261014d146e0218aec8a331bdc10944a38a36128c28c402f805e33422b3c4f926c1005600a93cc81a30054068455f802a4e7a0c0c015030105ce00a81728a3b00549b744c7802a4dca262c0150a3912ce00a937e82eb00540ba43f3802a4e221e9c01525f10ec600a92e2854f00542b340b5802a02d2152c01522e9099600a90c284bb00548d541eb802a1ec20f3c0150abd04be00a90a4820f005484240a5802a04ba043c015203500a600a802880db005426340279daa379200dc1f50036) (ReplayFast.packedGroup 6 0x5ec13c491f8ce6247a733c281254a21aa54bc0f1152d399641a81148cd319d4334861a9cbb3ee41468f749cb71a6c34b85c899371a6c64d49c58bc6184a4e1c9c305922712728cec31d9d236e7408ee905163dd2166c2e30599236646c88db073a0e8c7434e4f888a2742281c2190a05385e268918303f9283670b8a0c9c9316544934e398a7a0e1a717c6490b9928364eb82e915f103d696385a301ea03c4506827c9c3f21f440c4e198a7a0e324f1c2e305ba0b2c4f14e1785c60b744f44e118b9a2326952859c8a7b14f44644d9ba576366a555c89f190e219a3d7c7af09a2490249dc02312762aac17692a295574f7c5554e0f92120bca702c6491ad937b6433890295c32b8421f8ae29b9b170c097480b8876202a6e3d3171569310636c81468b030a5c62044358b0210d26b8c03f1ae1366e3a9867a8c734aec1c583890c72231256ac69b07b5221e2f5915a90872b5444388428dc7366c3718a129b3710ec9e8403d807200f26b8c037007637126b6c66b0cc2184a3fcc4b70ff12a561ff8ffa93cb279454a4d6b94ce143c5344d658dda4b5c3df4d638022438a6b0c50f133935369ea930f19e134b6583812113ad349696880351bbd345e7b1828b1cc9320e3c7903519051f5e19087d68fa704ac3e944c38872130a29bc6810a6d05b60e6816c85b719fc16d462d8c5a4f8a155c3a3055505d60ee8174829307240a44c5589ae4ec23efc4810fbd131e28e84c68b5716ac62a483f840620fa2a8c03322f105b6247816c85b70b6c2a842ab8a6a0aaa199c1d30665052609081489a271a1c8984d0f8bda471a682c1dd26bd06fe27581be99fb2d442dc8b5299f3121453e4cf7801e41da678ccf1081e4f0a678cfd708363a2a668ccd11cf20ff47cc4cd39ca60a2c793492d87b200844964cd187f2104c73e49e5a0da2792667ccc913e22bf41718aa69993332416f82dd139533264ed82e9151932ee5b8848516992a765a98483149d24fe49f8a9c982b32ec66482e1182a2ae2664caa305ca2d4265dca89182a2be265bc387071212d4606c017043d24fe49f82e905de2dba54ecaa715a20bb44e545ad8b5a49ac83348a5916600544524a9781ea0712072c0e52312415a4f2c9e905a22792420c39f0742303200dc01b10811e0e00f817f0f052a4e54b90a315562a4c54e8aad0e262a1a654cd890746365254bca9715a62a3456887131541328e6ef839d1e0524b60f3892c872f11ec5a941d583aa27a21cac3971a5a0e5469a439787460e5c6d64a6b8baa328a438c47914d5212e425887094d711ec23e8a6a994b11fc2408a5c993b17849eb45e98bd219ea62ac30504f930fe04c8388986f221410f45258a4a01b2618c30510d5307616390a2983716748d14c1585ba0bac4c04c0780c6352a410d32f10423d541138f0c9803423465e4bf383e62fcc115822517852fce0f98bcd044e311a5efd09d1b112f567738fb1046a36425e9c4ab068d2f1e11882251ad12e8e101821d107f07cc41f4b458b86079a591c3210bc6160c61187c50c92170c0f389088f7f1efc931467983a619e2584cf31045e3622576c18108b92b260d9809b01491c361f88406816702cc386449b899e126c2884a0b94162d32495c92b154d2b0e56489d1087e2b4a102c20519792a9623e847b14612a6e3ec8b8508e229923ecc4790fb122f654288bd15692a1623e8479144922f65658475145510d621a938700d9145628a88bd144300fc6ea403d807a36f2011c02314420b7417289f4944328844c04a7f9e623b841148f9c94c708b41198eb494430bbc17589d48f8f1f1c6ea43eb87d60462506c31f0389017654d805c93f728bc51082d5144527662328a7680c30184096835a92c312ac88e40e7a1f2039a4a3c087005220d40b0494189ea282249fd33513e124f656992eb155924ee4e089c505c2273a49ccf0d046e356249bcab5126b4bac551405d80ba2604175928e9267271c55a8ab9218a2a8a09cc5e1027124c6465916691bb06ec0d681608287050c46e492f91960b12496c54100d924ae4e2843f154918de31d86370eb91806343860089b3136426e92b71e2d24a62ce85ca91cf0c2431b88e6924b19cc3328616924718dc184491f8cd6247a490c4b30c25247e2a088ca923b18f4782491b82f6071407883089233002c1ad491790d2435248ad3950dd9244e00f80c29223221410d490f8cd60c14162490da4fe0fb2485c66b060a0b02147ceed1da20a3c71e49098d26219a482c1d92351240e41f822092030ad433d4131a0de04c247fc0fb005123e647c8b708bd3461c2f4806c859f0b3c5b748fd9f020a2c7474897a7b6225c80e8f1091f7107471748f993ee10fc5b2481b9036111421d8b5e91e311bc5b348ef978e01ea476c3c9222923ae232847b16d523a60ea894c8c2b005430a427984f20c24473c63b00d923968f4909a8287383c69081431a61238e70583991c09238643488df9096435246ece0f1a51236e76e8e9a91b337146e683951b8d23460ee8196919f106420d8fa0919b29fc23d8a7a919717ac2f3806c88c3060423048c98a7e19ea463d3c11fa92316303860d0cf521ce0ee887291873be42f88ef491833bcc20c8e44917321dc07d485590aa06540c988b8917b00e428a48bb89fe233a45cc139038922de0ee8776916b03b445048b38966))) (q (q (ReplayFast.packedGroup 6 0xf1c75b503f845234ea05fc0bb017d2ac621e8ab08ee31dc417a47f7888a1fda440c00f11013b4e6bf8f27044e3b4a81bcd670452367a811d02308f211945a55035814a0b127ebc63127d52a2e5488a8908e62a2a7e6cfcd0912121c55d4fcd946212145124a77890a121c2368a76952b413464b480990122a5420b8fcc952b202454a8fd6a05f119423d8b1ea017402c96545e9a6f61bb417a4431825a10c433185e8a05b1bb45045023a4f22d3256fc55b265115ee287857a8afb2b7c2be8b5695372a6c236848714e540863dc8b24872f11e41cb501d82f21172478c8f116e1406e53e846f14e5404e77c8da3044e3d222f4c66b0ce617a20c2c61d043503de07b81849d83357c78a822f1d81032e04f80caa01744dc2bd4ffd81b2097a7fbc5f11bc13fc633586730cea17a27f6c5cb23a2179c1624fcd88023f327efcd23046e37824d4c9a9013e29ea37ec6fd0a9524c625584b5096e40f44984fd3a16236841d28d2a98934d6c62489809fa34f8455a4fcb891228aa7e2c9930906258a7e1c8711f7b4f9c5c74b3d838a245c04b887e859f475c646806c85930b244c08afd05aa2bca164c2cf05920b8459e4fb981da21aa7c3c4b524653dce33f92849dbb40b48284ebd8032030c54b47578a6a1d5a680cd43083a36d247dc8fb1b9125b64b690a312e9233e4678e79082e3a12654cca91a511bf637e8340959306ec5644b099f0e0e841cf8e0a95074bbc2228443140527ee5a88b4d089227a24e1cf9d1b1208d4770420d841a162c495c36b0457096c031420d841a08ac2c5869902c642dc30d85e10bbe19a4495422b8456083434c858b261224fe860886705ad08ae10686990b16186c2f085df0cd2096c2b98ebd1a9608ac85b816312570dac76e800b03ba4192115c3d50d32162c30d85e107b224ac1e7836b0792270c6e38349158611fc342897515062afc41892a922d108361ea8b090b160834680822b1ee6058c1e7893f13f6457c2f590651db934067b983cf1a96125449fd24b13f50836584825b0b1624fc4ef820d141208ac1e7847912652c2612d858b07b215cc75e8b09216e3cd479d8d4b092a0dac1e488b7079e0d247c5847914562afc55389751506027c8b491231a013e2e55a847d14492c262c587c308162c22559cab5144a11ac5594f879f3e0e947004f7d8ed20b5a419c83326f91d5e26b8757040126966cb82971a7d0fb643483ec934726944d1843913513dd676982891df1353e7ba82930512353a7bacd87050a357a761cf711dc20a347d04c4f89ea3b0a16bc2d7059a313a7b9d00f00b92696221843713491ffe3ff89809edf2604221844713b53d5e7cd8bfb1dcd3c6e7628f1b044e35ca675c5f519d530de41f8c36886b04b42f484350ce64e8c9a24f55808621727a9c06106d53d3e02183d293f727ec9928481166d3d3602190209e8704b427a938704413d0655a843715613cee0d781bd02c93cd60d690e89e5b3cb46944f33844a359a796ce09046a3752795c22f1e793c96773930f1f35195e32b92fa9ad3138487f422b84563c946b44f218ade3c82115c22d045636c2792c23704563d5275ed0591b223ce47d88e071f3608bc9dc4bd597aa24e649c82331d793c8606082569e13492c0dd90950bd60b0a476c8ed06d53c1627183cf068d3c0e599836a9ddf01cc4cc4b0996123e7276ec36b07920d6a76ac8cb057d3b3e26f852a9ca313d47284ecd80e607444694ec39e0210ca75ec2311b613ade88a836a9d670d541ed4e1f88f62b625e3cfbb1dd60a5c1468e830b9e3dda577c84d1031270e3498e1e859b0b344e149e3939611ec4e849d388f62ab216bc9e305ae275416889d285af0ba416b8aee8caf2f1c32b4e9fa6423bb26a6c5271a993a2e44291589ca32ccc780807c9a9b182c3028d4c9bfb1bb4599842d085e13fc7804d4d825e16743d84135841a086c031821d026a4e1a32bc6571ab12ed654b828093b309fc83792b291574b2c19492c517691f2e401847b13b10ffe1ff86dd86420bca281c6dd1d150c6e18d8e5105160a5c7b243ff85f20d841ff84f505e50ffe06c836100420da41ff87c505e6178c61185c30a062c8c12f45038bc6140a36ecef305163df21ffcd4d01b2358c5de93bd06ce0ffc31fc40b081e1f2a1ffc0d91ac635345de860d277a0d9c163806707fe0f341e383d523f2128429781c7175222ac94387250d1e1c9c39591f710a21b6436781a1029a032c4fc809f136d166e306859d0c7d0ffe06c8d631a9a2ef41ff80d906ce358c9de8bbd0a5e3a7c2cd839f2525166e36e81031bf90ffe06c8d63277a0d9c9e9860d05e633dc1c883c30b3614bc14583a9155647ec9368f7d07fe3e1a758c6cf20d5353606c8d63277a0d9c3868cf1081633c49e08897073e3532757c40b19e1166e9e9930f0b35140e13285029d43323c1624e9b845239641458f2c9d2f3c3c752828b1f1537f64ff8d2d88f6281236ecd2d0db9283e21b8445141d2eae5d5843b142d2d8e71a8dfd1bc527d60c08c3e93db27b421c843b13e927b65b1844713d9272622389c88a07140c0974e89820a040c4da463f8c7e2312743c94f133210fc4cb4e7d855e0c0c0e24b079df23bcc1fd8ef08dbb25f457c89d7160e2c2c36e8a889ceb1fbc5c0843b13fd06fe7458f43037e3f4a13cc6190bc24ebc9eb88ac82f7) (ReplayFast.packedGroup 6 0xf441e582230e1e18648948ac706d612ac25b84fd00551c3e4e782239a0a004a06bc01312320f441eb81e30f92422c387912d201e42dc2558259044601746a5849501ad1c3e00989190796078c3e4908b201e2b1c25b870f21b20174419491982c61f2600989190f91273e009891982a6078c06a88a9832607123e4c1e3227d10163e48404910f2fec83c47d399a2286215ec2bd110e459a051c4d7229a4cc2009c0d907b2078c00981bd01460d943e988a582ca20d6307870f20fd1f4e0048c03018a0fd60b3841103e62fa43da8c60814703641fa8013018a0f5c1e8835d0012327c5e781f3040621040518f8a87eb078c00981bd02ca3eb41e8836b070b44a4138401381b2004a0c2c385078100ae30c93d70b99004e01583d707a20f2c3e9836503c605940958f3521160f6441a85210a4e0f640f18f35216e422c0b2812b024e058c42e800f106a004c302860b177a366c0c2401383c6058c79a8165024e21740958013001e422c85b83f5071612f446f887e87eb24941058541114a0c4c1fa8808906b1fe402e91a311be20ca3e9c3cb07a20f5c0158f3503c6422c85b81631eaa2174563800f096a12dc1c588df030900ae015836501b200ac0f187d3036a3d5485d47d383c6035444783d707a21f4c83789cf23f62a6a3e9c1e3038a223c17a81270eee20d45de87d2906b35b418491248fa709d454d47c9a1d22c1a2d6d26323ea0d6a0c2c45d1535028e4318633262214d445480a305f64822015c3cb07a20f5c04281e3018a096406a87d3219e00ac1af81e3010a09643e990cf07b2031401586110c1e18248e28185106a06de89d8808830b078c1ec815f024e44ec203402b830a06dc8ff937b0eee21742d6800f00564444983912f0c822bd43e48f8a836f0dac48c815320ca07149df92c9257244bc7028693036d24660af90bb1232049c25a84b70976237c65d8387023244ca3e9c08503c609641ec82f50256223c0af80eb20ca44dc3e9836b0ff2468c8b1d0d910111f4e095806306b612dc27e91f506061f4a89bc6ed0b5a1efa65dc153226d0e561ca8cbaa207440c3004459846608c46cf4099876e026422c81b6a2af023c9c64ab395ea2aca3e4c6332622028c43144d98f923e4c78b828b1d59059e26c8166a2ab1fe48d1515395ea2ac28a7c0990715116622c838ca277237c95289168e1f12ac3875137808a0ec2480c253120144d695e8a56a2670c4c13f891c99d70e4c80684b919d6376a898c2251e892ac655c893715622ad2897c313123a1f927eccfd91c260e7c7184fd9874a0e847ec4275a3f609d2895c4db20c144966b6936d0625431e83b8f1309a63c5283bc4d1099a132c78b4d819b0a35741468dba9aab36046aa4da7a00a0a347c74475a18e11d493a4d819b020a346d34f89a0020a347c44fef874a0e6c7f74eb99d723afc1ce8dce9b7336e46a282971ab5248e2a48aac87eb41bc48e892307e92c76095815e88eb41dc23a8b1c94eb127453a8b86a2474d9c2fd46438aea190a474c7e111d1444e3f0911303a2263288ecacf156a152456940a981524a341fa51138fc223a44f8511188aa0e22886c633074a4c4283ecea90746372a7fbce59074636fa65dcda11b320e74695413189ea04c2482cff71bc91fce2ea89048fb71fcc23f87da872f0e5c65d48e983b223a2450d07d1141043e0c9810ea20f30ec4d950219f420a347b84fcb9b6a360c1468d588f731ee48104b97891a12442498b96954b2a947e58ad28f6f02043db5105933210f44cb50ff890612044cf496b92ce259423f896aa0ef431c52040fb81f606a40b04b6787f2390a53ec51f0a020daa47fc17311fd29ce5b3847316991f6e3f9846716d51ee63ed87b908ce2c7a3f2c3eb0fca299453e847314e540be8178b25090a2c2a817c47908f62c42618c36902c5130626884c08cef044c83291670ced2ec68178b2508de2c723efc47908da12145d843eb8fbe41da0bdc66118610096012817a82fb05f41f5501b8d3621f2260c22f09811a261988688986319b461848e5858e23923e5c7cb203543ee2aa85570dc9226e44d84af21b1052e177814a93cf023463289e7048d43e67d68918a1df2b2416050e988224c6248cd0bb06d647fc48c486fa07a173c095886e82eb05d412f41b9810606e27f8c6631fe1301e603836a94f729ec23a8baea1cb0d7c1e050e38ade0f6a870c1d9252929d6240846714e943761b583c706b53d4e3de825e958f3d4c0b249cf952e09ea4e4c9c9158e10ec4e749c98872272283bd19d20ed436e84a911504ad43366a187171d2542e69578a4ea16b42e485a8a5c98831a3c19484bf0e4e068462050cb84a20b12864c44308722e02863d27508ce120451f50c39a46348414b8d36a17311d42458b6aa16b11cc52a50b183ca057a852c35d09e92e262388b8891370fbc0bc889a9197232c17a50a186060c4a84fd235096e48e284dc1950326015a842c2b1060a19ea83ec31f04f50c1e189831f060d41ee746828b1efd0c1e0e283070cf541e66d1828d1afd41de5c7847517612ee625b835a919b233423e8489177141b633190be9227419442e8913022d2a6e3ec8a9a953b329454e48cb91961dc244dd0d907de12dc44d50559102045405280ed0589359e11a82291acd413e1a48c2aa09b36e41138f5ca08f08d41148d6e9d6f)) (q (ReplayFast.packedGroup 6 0x62c82a46fd89aa1bf2494c4e3125123c647588f0926312ec498452f8c7e14ba725cdd517f63802721c36d227103de07b83a89c4307240e581cd129937fe6ff8e4b08063c2a6ffc4010836390a382c1dd0e09377e8988ef49723377c34786851721377e5a7868116a5352614b8fda96c7430498485408c1f0fb41ff41459d4e3abc1b281451a91053e1ce808f2662053c299839d16c611dc05141459d5a3aac7258ddf1d0a019c753814506ba183a6efce4b1bfe132c6ef40e5873a0392155c573055537fe1ae8e949a930d9c6a44ddf858e314611a804f006213340fe90610e2e20140e886e70d0e31449c948dd850a02420d6c1b5035a065a3f8d115057d038639887390e66409435e80e08c5f15a431746f3845e1bcc679427396060c4451b416f8c5209cc0b7460f9a923bc474a43ed8002097a1b1cd05038307740b0c0010042020c040870480af07740b0816300ae18640dd9309234e0c441b18cdb21bd015e02b860f1861015e682805703ba469c87b81c1124a0d8e000825704bd07060008021010602040b981dd02aa47b40e240578002015c060825e80af07740da81c122c2015c000802101060c2c8d388dd0fe200a40dd836300fa184429085270186095441e855f07d91fc605c825e87fb0ff414882851cd60fe4737446788ce2b4c2398ab488cf119c3f84c69873a415c0478c6887a70004010825d07a5224637c889094c7298c53f410f83e6311c5e68c9f0f6903ae075810e9b9b000417c4d9b9b2e0a346be4905920a377a6c3c0370629361629a905d20a1334601b8caf84521eba656c1010206287a1f1c66b0cc620fc1f149738cc60ac4450436f86de44f436ad0871a25199e4bc897308e625ba16ac68f062e0b542eb92070e4915ae86093091bd9139e00f800f1111024e26b88b8812302447978edf0126089c11484e71b0d024e76f80931f063e4c3378dfe8127024c1ae8f848127024479783651f2213ac76f8f9309ae024c37486a50dde1aec373873b1f1a0d9c6c392290ccd024e76f8dff26623e4a048cf930122361c0498dfe81230244273c3691f21024e0488f91074a3612048cedf1b36361c11a84d109ce3d941258caf195a1a9c3738f93207614d46688247000e024c04884cd0ad6074436a813d1f19366e7c984e71eca092c6ff8edf006e366a357c6af1985366e76f84d119860e94381873706823c52273c4e70ae6366c7fe8d869b37139c6cd8f911dbe32bc6568dff1b9a1a9c373873b046a00c426881ed066213a40278c2d0e2e3bc491f8bf10192031c34385590baa1104090808b0f221dbc8f58531074a1b9431080a281171d6c0d3808b084d139e6cd8f911dbe139c6c388051b99139e6cd8f911dbe38847bc823309a2456c2738dff1a3e1ba435285130bee3e32710ce211b363e447c98e771bfd20162688235100a1a9a73bc3a51dbe3d9429a83ff1f9e08d46c34e219dbe366c7c884d1027600040318f851de2361c8ad920d09fe388473b8f9304be00ec2b98f651bfe14d41d286fd1e2b0d9c7c14ef189a208d402784cc9c43056c8b34dcd80c63e126cdcdff22ba361c6c283a51f2536166cd8edf1f263344381873719c636126cdd21b1dbe3e4c26b8d9b011a3d926cdc0c50aa23612668c24b19a136161b28f8299a3330c7b24cc585ea479c649d06724c531d644292dc97d3324c3924bcf876a0daa317c62f0a812e1e106825e8fc31f841944b678d1617ea45cc04d044e1332083c4b5095a469408343ed87da22e25b1c0372426347a5aacc6523124ec2454c559115117d69db85f70bea3c52583d0d510112b1e00082f9138a0bca03cc079170d29ee00082f287fb0ff42098b6687fb3bc41fe8e3e8b2741bc8fd91ca866b0cd42c94a759d9a2d5250cc2a51411283610181f303ea373209cc8670271273e0e984410baa0bb463549198d0215248f548a98162074417692bf114b4ca439586cf0e4243f40664877a49a044a420d29d057e168c03647c9941a2a8c4e382df1511092629a82488f4b3df449d403d9ae200f2171c2e323c91c3e97387ea83ab07545a681d313fd07560ed81d48d731ae49498fd48d87058c0f28f4e8d730e841cf8e2c89f319ec158887681e7435486c80f302c1133601887a480ab015406143f5a16a42e21f1c2b504390efe00082f6872f0e5411a8dda8667198c9ec427187422d8a136c91f058909361468f2683c74d2c89a41b789f20efa06bc68f066502d65bd824d15c502161cc8e2080f329d453d407580020f64999401b9a4e0e946c2401380f2145a000c0d900020f640f181bd00ea22940008013003601d40c380c507a244a40048bcf193e313442083e280eb02140008075180603141b283f5001101d6000832104e231d402e8cbf198a133400081f3179a04ec0628075188d006e00081bd03c603640af4001879600041ec80d700260964188911f0f62182c4644001810a004c12c80d706be0d941e883d7079614140c381e3018a0c4418580b50a421144867821d1a0a04340c991c901aa07140a980010cae40bc1cb82dd08162f7a000c13b205e028458480010036022404340a19e8224da000cb0902ce353c81980010d721adc36186e9014207f48d68b62816b004c188825901ae078c1ec826d0d3a3414086810b032602d43bb81b681af036406b422382a622a206bc0d703c6) (ReplayFast.packedGroup 6 0xf54242924d163e269c1b78a8a963f269c4c0436f963e2ca458c836f1305269e926846d090a2dac4d38ba509862eca626c1dd0002042c0868c5c87ef00041ea81dd27163134085810d07ee31767a9822287ef0f34926938b182a313460f85c907de3ed41fb8fae989b00040108c470102020c3824c47a2824e9a3dbc00d002e1eda44ac725255230aa084c03b02120802369c1d70da517d662b85f487fb1f4c86b83fd050a22547384bf397e6298a622c12d10f6422a621cb77090a2d4261cc3c706be0d8487c40d19146034230ac615116530de33d8631139130ce8aa8695088130a6324867a8807135c8a681fc8803100420186b3881a0512147c28f0d66051460dc28b01211ace14686b297eb135c5fa4c098efe1e1481d86f119863dac6b986a71d890bfe0b582fe97eb134c7764401880605142008e9c94ff0ab42d547c797ea1f1a531ca7f14c6377a601cc09044a08cc7ad4bf5980608941198dee97e72fd45f98c0307463026789822d1d7d300e6f0822d1b9d2fd642483a30f8d2fce11282331bde0e8c7ad45979b7e36f41148dca801300242cb491b8012246a458c00911612fbe0048e6487a700241e948a38012228a5f2c009213515ae004856a97c3002463a44f9801213e25ebc0091cf9088e0048222979b00247aa4901801224025e1c009210902a600480a88863002421849138012244a5dfc0091f712cf60048b3c925300244944bb5801230da21ac0090869166e004859a970f00246a649178012245a596c00917692b2e0048e18952f002454b48df8012237a54ac0091ccd14f6004853c9393002471c48c98012232231cc0090c7127060048dec9097002442549478012251a42ac00910a9240e0048902918b002446249118012244245bc009116d22ce00488b2910b0024442400b8012002a2b3c0090acd1c1e00487068b0700242c14873801221ca435c00910d521a600488688b3b00242ce485d801221723bbc0090eed2166004885889e7002427948578012215a2d3c0090b4d0976004825c8f5300243d4483d801220f2097c009025d20e600488388cf7002433d41c580120712470c00911c1200e4288aae8f97200c3e5438588320e12457d0d500124a9443448a5850a0a44739417d803e46942e5817d071d21be14981448f9b0024733801f1d791f0600790388f6b0104813477983ae156405888a50e49119e1a6846715951c7e4f4807315451bce0ac82f88dbb072c0e689e90002261a360c00903ba22ba35bc18702023a244eb467580123842334c411082605122fac0090b361722289ceef156911060048c1a870b105c0a2432397e2311422092368643094c8ac42ab8bea4f2c77341f389d61bca0dec56521c506be4d6810513810026004836506ce06f40d7832303e6000479d815f04be0f3c1c241f38cea00241ae81bd0866300c1b2836703e61b743349231197e2f3411789c8821f388496d91068027137401c810f03f90026155832118120aac009832117c2327c62e800910de30cc5968315194e1f3465f82850d821f02190c0090a2600e419086b701b247b460185730e3e317c62183a307051c7e0f982290cde104c61c46b78a26004c00481f3178608a43378be486430c84009831517ca07cc0098321062a2f0c1148a950a270c840098cd5062a2efa190c32117ea0c8462382ab0f9a00243378cc086430aac3e686b70002002426791ed0ae60c843be87790de21a841968bef18be310c1d19050864315cc0f984eb0012133c19085130bde017235bc32105ad004e62686b70002031400482ab193e1ed438f80128d6f00241558c9f0f6a019c35b871f83e608bc275804d06422e1c62f83a30e3e2f5c1544b8783e61306275804d09811ed60f98c5d044e347c360cc951a2a043e37786eb0d8a1a843da401380ce07cc3e680090642004c880810e8d6f0c8c5c34013809a00cc26784eb00250c560ad83fe85570aac2c586b70d822fcc18a8c4d152b19bc00447b5874605c424493b08d830c8c7fe46b786420bcc00091ec862b0024155858b09ba48740f991ed018a1ed45f242ab80120c841918bef243a2f0c18a8bf305e600046218c5f0556097a1c1c5350df90c560048bef07422a540f98bc3009a423c01c81f306422f0c6218c61062a30a43608c470d6e0e0c6014a95818a31ba4b9d0431d15246e279861a910708bc4414403881e106c2018ffa90df00242098c028fd3266c6b0896e8b2f0acc488442186ae0daa1a6c4790fd1093e2ad824e853f1a1c2cb424785420a7c16391b8831b43d46114115811a13541978535031a06240168f7b0dfa1e542a886810e62031c81d8cc30ab615fc3c881a701be012c8c040899bc223a41c8891b1b9602241ae91291c660a346fd813101da010c8969027022a0fc42578a951a2221ba044c35d1c3a135c1b38089009e34ca044c35d1c3a38ac210836d06ce44b469984ad00620804373903b0e760d3483483510756129c1c58df501124d341234421883e108471490d9095e44b248dc40f1c5523a61cc88e884ff4acc376827e91d30e9471148b5965a22d20a7c4d7029d0e0e01991ce863f0c7c48d43098d2e14ea0cdc67312e5016e02d819a807b0cfc01e40bb81760e0a0bfc17f061119c6889849d11d105ee338817a9cdf076c24e89bd00024382455d007115539ae94e90ee8317))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dba1abc0530ed90b263258c2881c3013427580e084c72214110425d82561b020d2c38519e1068e3ed8a72833f0ab45d140bb89be1674036405380a6102c05d8053083230ba0cec53513cd02ee1b880ba81af122453640bb833e06940d185a121b2067406b80bb092612345bd825d227206cc13185a121b219cc1dd843284c706d4249848d16f606941e0842b0c96115a12ec0d7091a2e3c9f381a50346168406b848d09262dec86c819d0176425c336826304ba0f02131c1a50346168486c80d7092612341aa8b7a84bb06ec1de807d0b91068e0ce80d70176067c2469243203a3ef20cfc0bb00a60cfc1d4419d891e123406b849317320f0c1b88b8481af0f1c06b80f303ca124c1e68371111a1d1a06bc3cd0176124c24783c706e22de42bc8112817702ec0d28e5b01ae43ac08940d7834a02ec72d90b28177097424680bb09260de459c848f17320dc45bd837b06fa241c24881a50cba19640ce835906ae0f3c06b82a5162629b42448b9f061a00545a18b570592098c0cf88aa81af124c05d848d06e22dec1e78b9b01fa014c5038b1316ae068c20580d684bb123405d849306f22ce42478b9906e22dec1bd837d120e124407e8053067e069421785a101de115412e8a07076e17843ae864f00820daa12ed1c51fe2137c1b5815704b90ede2468493173a06942d8819d0ca61aac97a437986e2124427a8371092202ec2019263091a124c5bd83cf06f2094c0db43798926123405d848f17320dc40d284910806498c376850108aa114c8298b130cba06740d18653118a2e7494c8a0702b2016c3bb40bb86e212440d2848f091a0ed405d8379242e479c59d4379892212341bc84f5166902ee1da83b9076e0dc424880fd00a60cfc0d2848d08be485c229845501760e041bc88f510b2207c2f088390c9e01045e74859891a23d424881a5238a21647f884df179d207e2468b8d034a16c40ce8653132e27fa22fc3b506e2124407e842f834a16c4247819d0ca6123421693af085e197c33581b308be2ebc40f8a108923123c248848d172e2e041bc8ba0932f2a0c97a474794be12245bf4403834a1be49378a8b001e168c4cb90d90bda269c20183cd0e8d100e0d286f924de2a2c4cb85a321b2485c4d38371026e43cc13081f701fa16c42498653091a2dec58983d106f6268458f801516ae2e7c244935708061c9c0868715140e0b7c14e4b1f891a124c5898053034a16c432e819d173a2d5c170840b18d5269e0d286f90b4649bc4cb934121b10dc602983a106e1265e2478491091a47ec4cb83b5078e269a545d26f0616409a4d3d1e71741265e249848f09221bb45ca488b832a07123a3c38b1cb614f21b9c6491189014e1b980531842103c66b474382f21af60f0819686e7014c1b946a3a09231fa201c493091a0f341e18a6c86e70d941ae83670cba06740d1865320120dcc5e08c25186a304c351804f046a134427487430e761af4378877500f62f2494c851686e70dcc201840f18b1100e1ae84030e861a8c2078cec88070d94201840f1a11100e37886a686e70d9c2078bdc80a70dc4029837306ba0d845e88747132d0dce1ae8c4b06ba1b9c645808d132e0d845e882350dde1b1481d802d19c20e9429a82490806319417d922080a70694249848f091a014c6659129074e0f341e18b99172e2c9c27a926f16862ce465082631625014e1b9805311161d0c37889a719c1222e351888a934f0dcc4458373034a162c62584d71a3e08c41138cb318e213dc83f405386e6337490887430de23384029874717a1014e66e92110e861bc42658c4b006e014c68f8c710466494c65947478d4e312a1b9c1a522520e441d3836506ce1d1c3a1873f0de21d241b98cfb17b21a9c6294747a4221a8c5f14371834a269c5f68a8b17f244a46078391074e0d741b28bff17fa302c3a383709517102c60249a7881e3012445c36917a11d1e9cd8746834b0694445835d06ca0d9c2068ced1a122f7490887430de21a9c62c488b911606942068cd6932f0d741af8cdc9117105c0d248158d3614620d2cd1d034a318a1a9c4d518f106960d2835319ce30441d1881519ea417c351481598220d4c67381a50cde08d41af8d188d47124c248939086a70d4c1b28d1886a7069424986a70dce1cec91f835d19e906965f580d917d606941a9888b072245bc6089331045208cc6428cc724a60e120d2cbeb034a0d4e1b48d18834b2fac608836719ce0e8c0d28653092245bc9988cff045208cc6428cc700b220540a286a3051647dc0488997212604c2029c4e909261244114805303fa30641a9488b86ce339a351c493168e12341e38b4c8bcb0b1c98986a313c90fa65f3825310790dbe77083a31dd505d661985c881e70f340ee830b02ea42cc0bc86630cc21a6c1e3909708be419c0798097071612d41b7810b021a0f4c0f5877086df1aa40ba40f382ea05e4859866108be1a6c1ea83cd03ba071444788b702520bd407984b7095e1fe46478873225a43720bac1dd06de04b40ba81c50942064c85d866310f505d6445836f000200842578175097a10c20bac1dd036a0dbc09685e50866002c00083d5004205d41b783e907aa00049d480831ea5222e1b781dd1116439c83684a091170dbc096830b2752222c040887b06c222ec2f08cc487ef0d9c0b1436f878e4e2c1fb8001079a) (ReplayFast.packedGroup 6 0x129c27784ed101a152c81586810f120dec91d8f6886434d346618f6881d341040168533011e340c63f847706ed032682c8f56811732e47d980e90aee15d4190835d1f46381c773802d09d2013c19884cb03da1a9c61687171de21b9c06380c90e762fc42ea812101161e7c1b891e30a621642190c3211f6503a67d980e906433e6c1cf850500ce2f547ab40e986ba3e8c4028ee681cf174c31085b30cfe0d5c80a407f874e100a02fc05f0a9a01fc133405f86ca017c96e805f0642137c02f80e70c161fd2073c2bb09ee07d405d853d159201fc1b4804480ff13dc02f822105764564129807f035607d412d80e709be3b3c3058839141a157c2788ac900860ea49ae87b881cf017c27b915904b615349488221056e0aec07387f90c2e0ccc28d854d1612017c8ac854d049601fc79280e922423bb2074d30f1ece3e7c8548e0081cf03a427b805f044204dc86c854d00be4a4422684f70442113c0b382b7054601fc073444f88b633a477040e79612039a074c4f700be456412d825301d215340fa84e1008635a40368029041615041bf912c81cf113c7708ee51da2039c1a0444f84024c3c3738f71089e3e6232ecd9b1aa101fe27b805f04420adc94591590a9a06ec0d5825302ea0a3c5f780431d86102c03f417589ee07d45c381748cb3064c4454653874e0daa328c9e91402253c67289f88c9f1d4c61f838926864f3c0e246438d161a145dd462d82fa099a313cb9b197a2baa2c1cbd716590c1633d830510d515e67e8856788f212145694551800213f670782f889f70a4c46e44f989e6159c1b544dd93a227342a489c6885b0d7c2164491a3664142133c49100273a0c1338d3f1c7a135c009836506ba3a0473d8e7f09f23142009c0131c79099e1b38e79081639fa019c64b0b39004e4678e7909ba00cc1978dc31cbe3a0c04683a300260d4c98785510e6201ac81d91812476037417d826724da39a227cc5f10e2d099630382c90b82170c13244f18c0a14f405d445b807200cc01f8d22887b10f40be89a4887b35446488d38883f414c1ad84fd0fe10f969f289d105da2ab219ed17116010b5616a8a4f067a29941f290a2867b0f5420f42d5883e0b54530833d087a13c220fc2d514c20cf421c8a6707ca0cf416a8a610baa17bc5128d6b0c021e843968a4f07ca1c9422d84fb12c90f9619e8a2505ca28e216ac33d05aa299452783e5218a26d216ac3d5149e13e41f28c3b067a1a2c4da82ed06521ca43c3872b0e4225941e38a5f0162107c411882714ce15e42ac91eb1656497c61586d30a66141c285834917e2023c27a873f0e7a29243a4876b0c4e0b5227cc33d07b2299c00089b50bde160c1eb8a6522da1d843cc8a2509f20a7a2c1c001136a0cf43c8876522da0f5c53244fb800226d219eca4f0b060cf44da84fb21460ba4512458389f64bcc19eca690b06299c27d8a4f067a188c53045838b060f2452f458387b2259405884fb149e1a445348a25097e26d41f28a610b0610dc8514583858e0b449bc85e3149113ee53283d514d2299427d89b5149e289417483d712ca01cc1e3857992ca299c347885114bd13ee527857907aa13ec5308a670d1e00044b281d7144a15642808a4905a24b2c09188510e4e08bc868450185e21f9c1b48c9a89f329a417785731ad6196c2ac860114be11241e38a6487cb293c27c8a4f0a0229a42f0937b09f61a641ea83e514ca03bc2c388710c5a19ea280ca4f0b06140227cca2509f20b1c1758a69109a13ea27cc00112ca019c09684f914be0f1c8398a6514d2110c85143e587aa2994412816321760b1c52790a310e21f64206840f088618c408c83e5028a29a45a288c48a031a2c000896503ae0ca439587650a02299422191f08a030f54280858385d62892280c50118fa019c000896509f215e61e38a5e8a030f1c000896514ce0b1c39287290f0e297c6898a2489f7299c19ec12d000225942288349067a41cc52f433d8d1e30ac19e875489f3075c058885120d620ec32886c914d21d3c8c6845089e30f545324493a1922e0c21b8b8c8923103c20d8fb4842b13c410a448fa75e168494041af995a06ba246c5e31745117e34586d288af0b242e4442f8b0e19ea1c6cdd71b8a0a2c6fc42c3826a352a153ce45083a3c42140cca31e1d09f619783311f7d07de4b590ff1f9226aa02ac3b900a905f6148886e820f3a3c1d28dc481e303641b580db01aa0f2c00593b50389030e2d1830d0502004406182a707a240a2061c5a3061a0a040788019003e09f483386ed22fe192c32481f7020e19cc27d82c3018638948d185831069030e06c83ff018622c2083c5a3061a0a0400f827d20ce4fb4937864b0c9207dc43384f9020e10bc0be83c3071910be1d48af5182a1f4a1e0c0db01aa2a5a0bec64b0b460a049f6817c854f192c2d1830d04fa192427182a710ce172a153c3c10b460c34140801104fa138c325831103ee099415387cd0b9640a43eb83cd03d110ae1cd83a51b59100e7738fb31c0e053c7d443c18b460c3414080111e090ef641f821e82fb007c1c78aab095a05f2061c4f904aa097c2b180c28777407c9b843b787b200840f34115a05200445de41098496044413240e381c60422029c05302290b5602982d48117014c045437d80a6190a1bdc0532415069e02981a686f3014c358437180a6)) (q (ReplayFast.packedGroup 6 0x43041e781531679024e0c9830b0216021c8e68061000203cc0108093057a12541e9845d0aca325c335853f0c6a1dc428f8d4a8acb43542d484bd095e169446588571a95117644d901c87a70434000802117ca0f4c44d8aec857b064c185810b010e47340ee92630eee0bd479a83d3212e19ac622409383260c2c0858087239a0434030856503ba0af4049926305ea422a049c10d021601842b281930616021c8e682bd01260c4400080f30042226c86a8453097a12bc2d288cb1daa215c02e8d4b15250af60ad82bd0ed5024e0c9808700c20c4400080210276117464b853f0c6a147c049408780c20f3c04343d38326042c0ee80010042228c383408780c2162c1e4808703260f4c1c39351071212d425693cf002e228c89688b720950f4e18880f307a61fb4886857887a70d9c57a87ec810f161c030c00102160434079802104be1ef412b86590cda06f404391bf0002042c08680f300420f0c12f819306221ef412b86590ac221cc45b85530ada0ec403083a70ca614141e988f10e5a2b3456b8469159d1cb6347857f0f261cb49ab914312e90f4e085810d0002097c3de82570cda0fbc079901707a60b74478476d892a01423b5c05d00a1024e2e4882118923c446da900301263d623a9c36b0ca649a41c547498ca644b21e9c10b021a03cc0ee8bb1205e05e48df83d28dbb076c0ec89908b6747a447280508acb159444442e985d21d22069c4fb0f7501560698054801306cc00444ed8bbe246a01ec03d09d912ee25d85b28c871a3c32141c983921b72301c4e30c051d360f88d848cef055465d40a990d202a22bbc6730ced04e609c867a86fb15dc1be474983a631023a3c4fb20411cfe60188488e7b0b1c3d240998a7a026215ec12b05791cce33488fa8447056411142b991420ae4182429585120a5471d428797ca1262116c013050e08cc1168e36850f391c1128e56812305140488287051d16463a684fb0b223792369ce3101123f6235bc6d315a21adc399848515b11cce3698ad1249a121c51746d38da611f451746d38622387a35bc3cd1571134616a848917110a462688a05052211ec4ff42918f921344502829105aa27a452287270e2a275c18986b708e216fc14e89fd04c22472148c73305221b4c5004733852228044f489c707ae253c0eb82fd23f2280a384c2031e411346268931305f20c44370c2d502261b82369c559078e27e2268c31109a20c444ff865188fa0b52268c3d7129e0b54349829114020f1c25089e913f206a434793570e5611c439089fd1c8644f2148c7c913d20f544ff90a307aa2a0c1ea89ff0fde0f544ff858b0ffa34b40f3c5e127d21a6426387c50b86079c33d414380e6214209fc3d5027e022c55c8ab5088624d209fc36506ce022c6a58bd50926096c09a40e39f4a17c47d3408b86ca022c64d83d7078e0f541b386192252058c8fc82d513ca004c0c781430ca1022e1b28619225214c41b3816306ba17bc369808b1cea01445ea8709027e038c14890cc827f3a8c7f18fff1b62013c8418c1681c748b493b84d1094e36947f28e1b1d263f848a8813f13fe120c071470990f23c3c77e8f0d1ab2420c86946e18d6e004a369c8ad193a0452358c2f905ea079458e46aba20a267233fc48719f118a6324864b120624041de45c59d6639d22d9c4ab096a086476a45918512374a292c66b12162efc16041658226419407687b50f46427c0b2451f8a3e14922b5c8c727823a3c20a8fdc8177161405d45638d322b522b0c15302b2071222dc45b19d2354c0168dd68a9712ac25b85df005500ee009880f00763752298c03d09da0d9c80444efa5a200ec69244ed9ae2375c01a8e3e899f15942b08563181a4aea227cd3f089b0a2c1a58d7c8807039c372439f882e38321bbc40b00a10dc6504805086a712dc257821f125d0d3e17883fe8697168c06185cc8667012c0d343218102020c44942ff8b8a0b5a13ec1131752004a074ce6f039e295a064c1130025022e13c836a80ff4a2c88c40518116364402883691f6101460458d9101b23da40288e07011636447d980e90a6a3b9c01b808b1b220d9c37e8f9a80a33b9c2688e071ed2023401b808b1b2215cc02883911f6615d403f82290a120d9c7cd8f25065e0d4c5ed87310e7240ec49386c72476330c13486291b0e1e9c38482fe80ff0e4403f8f5680a33ecc028827d01923e6c19984d506420d0439a86a10e661a94398873b065e022c6c88cb9078e0da41b08f691f623e8c0f88535276213a42bb85750dca039c28b834b06ee0dc434d834e86ef022c6c8805906ed0dc67d8808b06e20dde40b8ee686e315ac1a7c7e910a22d421a5cfb10e22346c5be80471e721a6c2b5433389aa0c841a087350d4241447b443218072381a13ec08b1b2203a6831839f1f6501460458d9106ce3e6c7d9839f011636441b48fb31f620d847d184e906ce3e6c26783db075609f47738f2519c61cc439987350e761a943508711069601440748577064226648fb8b4c8643338c39a86a10e6e07b47d884cf21460c8462a8f6886433ec42ba85771972150c37086210bb20d5c3af9371130d03a64cd8b8b0a221fcc25240c981160d9c6c8408b81163ec41b28fb31dce3e6c82c80c9044e381c01683530e6a1a8439c86c70e621cec81d808b1f623b9c26b835f1f46013c0748321069e) (ReplayFast.packedGroup 6 0x17cc2b341ff86ca0d740cb81a30aca17bc1eb8001018a0b9c0ff8933074a386a173c35d032e068c2f78dcd00a217cc1738ef11fcd15962f78dcd0b65068e1ae836501b2068c7ff8db31fca1c5c78741a386ca065c2e58d6d2506159402883d701b200041ec81a310420b6c27e911d2146248c55141a38b96065c1b28565032e0d9412c805107c6308c06d800904060f2c1eb800114f60ab40d18113112e40ba0d1c0d501b6071484881790cb2068a2e5c19706ca15942b3cdcd00a1159606c82c71272159a13cc81900fa1f0a0cbc19706220964271835d07960d941eb80d900020f64061864b0c92232481485cb001a003c1de873d04f218e417984f524fe2a6a13cc05104f2352c40c448f8bc2123a0cbc3d70aca036c89483d7032e05e41dcc7df0fd9068e1eb902f1d2e068c1d2808483470f5c00083d903aa0ee40d18b5287730ee4975872316f6300457147939bc60e8477b47899936178c05d80b6872f0e5c3b7c8e9243103be07788ae8e5b0c442e444d194ee134233ac5350f2d182e2e4864b1251181639692668b5f010c39645a18cc20f7a2c2c061062513ce3db866d0b0a16bc084825e8403135c10044f1801a40a226fc64516a9110604691b119850afe3c982be885b19a471f84151df10ee6851879b25962eda1a5cde91e7a0e8c7984295852a3cb2144cccf1036206416e87f684fb055c020815b0002008445183b9128d07be98f8e9e82ef3b641448f10826706545f7411186de375205dc58b22aa162c05d4103a56a04040818a408177044430584df04be02ec18881ee817705dc2a9811104be0f5c05d89bd02661edc28282d70ede048c13e41ef879619d20bbc6050c16167416487b082671edc30281110a42137c1a5813282eb0304872411182ea148408887b704b218143058177085a0afc0f7805b04a606ac87284a107b510b626f834a82ef148408886050f6e137c0bb8345069639aa0bbc5210752044612581110c0a182c3db84df09e214f4129884082eb092c08880bb09be05d431b88390212168485e8177022602ec16b844082eb10b41298174885b137c302824b022214843dc80bb069613cc12b81090b420c4c39e8441179610b442a44f3849604442908255170d11063db83650fa502ee05d864b0c9213cc3c484411d9d02ee3c48001004202ea3c4c7bb00c2000401087b70c0a0da479a87cd10721e2493791670fae1e8c12b47d7800214a412f47cd8a52000412f87b70a4214a43028369216e1eec030800109be04242d187c58cda008412f87b907bd1eee3db8c308f731704084812e8f6f162c41a469f96ce31dc61e452b8b161a7a05dc4df12c2171c05d852a8f6b075c0e6896889c3156427047a5816215648448b2a89ef35041458d7e89c31a1c2bf41f580a20d942058d8880bb0d7c02e81f5095e12b43ae82f5056a138427b8c4f0f432c1c40480ef0349017618684af0f4240f402e84e106221e8c82990d910651e8e83292dc8f43017427088ce80bb0c341b484af095a07d43ae893b00ba058c81e90f5095e12b40fa82c122ce017c3ae893a898b0f6401084c510711e4e02f82c08f1318dc8604191818e06423b7c113250e004a3b5c2c906251d265e188b48e5b0184813451b8a3601847a644eb89d63f022c4d117071502ee2c480ba8e0f0b443bc46a980c23412346c1e523fd098e128888f04c511062c2844085b71c1c35489cd0e5a2a64547847b159e1a344bb81d102060b6c35b848923f228b2396c707151e16fc35489cd02061a344bb81d115521a148ed82df0e4e1c5414e82610e5a1adc17c92b120a62b12396c707091228b48fc870708f62b3a383cad7062228b423e8acf07621c1a354c6a9145a03cc567831108f62b5a354c6a909122b5a383c3cd156d1aa6876847d159d015e03080568d1b0f441d88ab68cff156434687508c6b01849d3428780820a1c92845a989d613a47a545a59e2e16941b490048b4b16947dd8505046615b22d2c36707fe056c2b5456d8b66159e30c86b68933135c98243e98cb2126214acfdf046608c46994089811238c208bc0ed23a6018408b40cb8d9a032a149c25317690a3e15685ab07d10246147809105260a522b2c8710cfe3f0a29fd04d1d810f96175850f05fa0ca432d93a487630ec418883e488bb018435443e5876211742b3848512f2078407983d515ae4d7455686b707ca147e1e38779158111761c8842787ae15e21d8c3911f9a121c1d88a2b084e4e2c4d68a1f078e0f5c1ea8a2712be288c51682df0ef1109e1d88a2b21da26b435b8a1f195a044c17382f900250ec61c88a8486c70bd402842ff80c2207215ec0f300c20c4435488f0854b379c6fd82291ba5088e030836283331d6c3678427034206620f5c2ff1275054693182f282530944031410da6820f6a085cf07046a36ba049c3992719021e00080210f6d018600081dd021a042c1858061010e024c010865903660544094812b25160ec45998be1203212ac3a44093836a1ef40f589311221021e626815b00c2042c086822303d612ac1e7912d14f901860308573000203cc0ee81870042064c1888087012614a415e937b0eee11449cc884d001622b40ad82a5260e116c04b83cf15ea15e41e9c8630c66124498842bd8a521a64000810b03ba008422e82bd192e465c9418916857b14a41e486990cda))) (q (q (ReplayFast.packedGroup 6 0x431412f8998850f00ec1b482c300a20d9c1b083c906220f541ec8cf706e204c4806838b0b8e3dbc639809080770da4161805106ce0f542f7869910fa096c92485df22b60a1c01d8e75259a2fcc08887af06950b0e2c3858d054f24fc49d42a5971e47c44cf428983b24684835425f90a22dea12cc0c30b91089696f883a83ff233c5de87d283bb141416385f724921ada0e2cedd1985045e0218116836f027c8cd40f5a28a41aa000c05703ba03d40ac81a900020d942a590c122520e9c2718021036e1854317825e836f010c81383de81eb015c0ac83650c31015e07a81b706ca015c6b6936d00c2010c42e8183836a0f7a02bc057036e0004030804309c644a4306885d0786244c0c185cd04aa16720c1c001030506de07a836506ce42ec0db8d6d26da1aa41ef41b780ae1834303822309c60d9c85d80f500020fb40c18cdb0b9a1f142ce41838042099202bc3f70306010c02b885c83070d9c79a40f58b5e060c8d380f520de100207ad1a701e9065e26d849883070d9c8b041038b2e0a2c15240f182d6069a077c07504bd036e06d8da31a8210546ce40db8cd2340206cc42d054e3bca06ac2251add01d61e880db01aa03c40c18179038a01d412c800901de02ec06c8103262218cc1d280ef0176096406d80d501e2060c0bc81c500ea002406c810310420004179813707ae39d203ac07507a2040e081842680eb03bc05d825900ea0364603418381b201d407780bb06d64e741e881970fba060a0cbc197078a03c4077825902060f641858cdb18ae15c42fa41a38c0e1834970853d0b35065e0cb810307ae1fb20cbc00105f203bc303860d01e2040c16192e10a7a0c2c2cd418382060f5c23340f182060f5c1e887e500ea03bc05d810301aa036c0c181b3062618f448e831f258e336c078418382060c4c07780bb01b6035406c8001038a0c0c0d1819702060c4c0c1807507ae0f2c1e88c3f1565068e07780bb0345065e6a582f905e6181c16240ef832e03bc0d1c0d900ea4e741b54197832e373400082f30bc606dc06d80d50206075406a80db04b200040cb82f3034603bc03a81b301e212dc3d041d5838a196485082c483471efc09b8d0f060607120cbc0d901de00040cb8259034604d40ea861900a201d41e88c0702060f5c22486b683ab36547db8f2b0ad9068e07786190002065c02883d71411065e1638619127503be07783cb04b200040ea81a31b9a0bcc308819683ab0d7c077813107a201d41eb80010f920a2435c41a386be03bc09883d100ea1414584805104b20f5c000829103aa282c570870f03fd03be03a850504b200040778a7b05ae014458481a281df0d7c27a80ef04b206dc06d80750002044c0c989730ed21cf40288b090ac903be1af84f51b9a18441e581b704b201d41ec80ef101106de03a81a482070efc6e682590002040c1888113077e170403a830d036e2bd41d48291105e13f20dbc103077e181c16487b700ea03641ec81b706d513f629780d501b6237c68782f2877f000427e893b06220efc00083d10dc115961eb800107a2404227ec10300020c4403a80d501b602ec9eb81130b82178c2f082d711be1f4a081c001020624ec08182c70d2613f42f1861689fb000416b810289bb43d430b410387960f44188810300ea000461390f5186e198427e8b0900021b82081c10305860c44328410387ae000418884dd020600041eb8311137a0f646e6869307960f445bd8b4d171615640918505158d040e18883d7000213746e686930206044c6e68a7b0bc605141c8807501aa036c46c853d0132071408d82af026e159426c8bf707463b6c013456587ae00041ec8afd13b62c8440587e2813302648a744dd8226040c009443f888a27da1e0c82f05210efe03a8b0885cf39b43ca8d28858701d457a41a387a20f5c00083d9052207542228b4d17161c3c571407587a201d20cbc0db01aa0f641e08bd71529048620786b2818b378c11a8e3080eb0b0c0cb8365000218641738365032e031426e83bf079603642b293110406036c06a8619058e0f5c000825900120f8c0e286130cfa0484505807511f211fc2be412187ae00040d18121052207540ff8adf15c1068e1eb8001034610fc99481d303b6285a21fc5590ab62ba20d1c00107b2286c5d6843f176d04860b483d700020f6423f81a3174e2bac3138b9b1426048438581d31a15068e1eb81a3161d15961eb80010aa30ec46e343bf832e0d941618619250635b44848a7a85870efc35b82c30b950efe26e80c5032e0d741b283d7000217bc8f48941077d137606283d7000215942a887c2889300041ec911d089213722a8c565018a065c1b283d700020f6430c92831ada0b6c2d98dc70a92154456145b3832e0d9430c800105cd15961b280d90aca16cc1d286328b670d742d985f300fa06ac1b281970c32096400445f3858616ce2d985cb87ae000450480c48b671594062819706ca0f5c00083d90c324a0c6b686e30a9215442b3ca0f1755159600083d7018a39d48528001032e0d9416182f30c310b9e85282f285870d9406c90a5077e096416141ff87ae00041ec8291088a2e2a0d1c5590ab62b92062c36501b2068c2f780c51b9a2f52062c365032e068c2f780c51b9a0aaa062c19706ca03641ae80c503fe36c48008fe3009e44aa0ffc19701b2068c2f781ff1b6a) (ReplayFast.packedGroup 6 0x6ac03e811524864e2c045848708da295453789bb0cf228fa045c01527160bcc0454021802a0f1c0108693004a17042e1863b09f20dac33d85e121b603ba015c3cd002b00ac01280210b82170c34980bf07b6192405081630a96327430d9309002a0c749aa8b63074e0a9c3e940bf87e6009401085c30d261924462867b096602fc5e78b62817f03bc1e19029001a2704790402b80560286012826501dd00ae18890650c921a4c08980c3221e240c01080251e6a4c2412b80ee804b17042e183b7005613143498e05004a231427683a7125900ae2e085c3076e13140108693004a40a4006801107aa0d7470280c30faa231427683c5044204e439e8d4b04f100962e085c3076e13140108e05118a0832010c021067200842e085c3076e0424307402181760dcc2e085c3062200ac64e854b0bc6030c86f802107920d9c01280a102ae010412d87e881430f541e780a114c6106411640a187620282012c1130fb21cf40ff40218b86170464e802b0bc6152c86f90c101860c442f7840f0042044c1b390170c7e0ff486b80fb0d7208fc0df402186ce020c2e085c30056178c2a590df21823274207901701f64e2c06184b3062202fc18e880d06fe008401281e32672049c9758a2a824f0c440f1933903b628aa07dca6308164d1a05fd38b0b86170401590c1193a103c25980c306c20f6c07d80bf030a008207dc08101f609f42a040fb824e03ea207c4b3121a2ef49aa87d9063a0e049c583da867302ec984431d8bc2337c25941db898e10dc18e83110b621a440ed832b0e4e11f420787150186443c21a8a4d084a292a18ec5c10b860c4434881db0d2617bc32092eb086e1114195872b0e5211f423284790d9e1c843c3849913720b542f081e7078619ec4df89b70aa6042418e922f20d644f461589af0996084c19c90ac898f0c4421b881f098e15a240fc47d147915a61888445103e10d62e186930bc210d433d87a90ad203ba40fc47d136106de0e581b6813314f404c47498e922efa0f3c52903cd15be2f888828a4b198429241758ade05d240ec7b703e9015604b8054801306ac00448178b4a36ea070c22f01c1204e07688908383056c0e0454f8ef2153a292c66d0a490d4e25e83528cbb353c32e471f8e3e1052382c0610e091ff647087fd122d1fee1b486a88a070184623442f8b1a10ba1ddd2df0ff508960308162839f0eec46a40e9839e39bc11280e88573094c15c417780a2034c0bb41bf9de6140c0df4219843203ba00ec01d26e1167e2cf8e2e8c77042407744fda4e60d9c3b744698b3e18ec03641df82c600041b5409385b60cac39587290d9e1c843c381df012611ec27e41df88f62b02049d2eb0762019c8f9913d03be00b40498a310d52393a049c08f08d21a8c04940f585b603d43858a2b144e288c341914881eb204c55684fd158203d458b48139026120c5534813962e120c3958abf1d6216ba407cea904523962406c3670751123612980ee844b075c24641b991d23ffa010c021037101d603a8224854b01d415247b580ea1ed2402c02111fd13ce03a84f28dbb01d436e410d80ea04322e2c0750b89079e01081e68d5701d4355435380420d4a2b1c0750ac503a603a80e88ffb01d494647f78042204a190c0210641034601080d084cb0084132451380ea144a12ec02104b91b0601086c0821f01d408741bd80ea06f23fac0211125199e03a86668e0b008438247f3804240d23f8c02114311f8603a87e08d870084361426d804209b233bc0210ced1fbe01088a68ce301d433840a980ea02a20fbc07503ed11860108460817f008405f47ed80ea26a2218c02108611fa603a8912859f008416747e780ea25b23f1c0751f891f7e01088e6886b008421a47dd804227d23edc0751d0d1f6603a8d628faf008448f47d580422c8a31bc0210c6d1f4601089208f9b0084459475d80421d720e7c075039d005601080148abf00842af4181804206020b9c02102e51476010851c898f008426344b3804212ca1f9c02107e51f1603a92d48f7701d4720412f804204ba052c021014907a603a81e88f7301d44ac47b180ea1f523d7c0750fa11e5e03a89828f2b01d44bd476980ea25fa014c02100511c5e03a89708e1f01d44b7470b80ea257a359c075130919a603a894a80db0084036465180ea2542317c0751311189e03a895c8c2b01d44d145f380ea263a2e5c075132916ce03a89988b5f01d44ba459780ea25122bec07512f915c603a89568adb01d44a9456580ea2522297c07512b513f603a897889b701d44b1449980ea250a246c07512cd119e03a899a889301d44a6442d80ea2632213c07513210f6e03a83da882b01d44c3440380ea26aa1fbc07513250f6603a895487af01d44c5402180ea00820c5c5e303150f4655e8a2708ee2b0202ec0bb00b907be26a82e681e30c6407840d59a9602ec0f78d9701aa357a0f7d32103dd0f2e1d288e2878b44a40b1419f94fe067a13cc27900a10efe34c92492182096c24642838506086a1a5cfbb051a3dda18fd0651262087a170c69507920f3c61b428785ba0b8435b40c5818a34d212fc5430805014e04683a309aa014c5ed403b80760204030808307b200843824225971a08944cc403b879e0f2418883d507b2019c1b482c300a200ec143829113f6096c12f8b93133a2b9c3fd425fa59e)) (q (ReplayFast.packedGroup 6 0x19bc70440d1883e2cca057ceeb067e00e40888515094e1bf2051c0e9044a19c2020c24b24e20912008cdd5074e38041c88e4b0082004414a80bb073d00461018391074e380467187350d421cc439d903b261e0cbc705836d06c20da402c8e031c1213a46f98c55082e249c3208e0d01460bec1348df724da0c4c00887050fb1028e29a824504924d340c240419c9601041b4862a80831f1c72540398072288201bc03506d202bc01b8e010082063c0094041815e00d47708adb1f3e00dc0c38e010082055c5848f670146298c1b08059196a3d0c80b80511f3a03448cb8f971f4218642f8864504262e4c8768cee82af02bc01a8037072201047708f9f030e38047b380a314c632d41e181570fd2094442e40a38a6a12240514037815e3804057803516123b8401b8f9f15b63d9c29a8c6516aa279c36286410c8a092c3778fa12662298c66d915a830b001c388414f852e004a057c367006b36546a880af1b12053c2718d291ae614d40468035049632ac85487030e96113c0578d892252146c1d38d8f22f6363201acd73029e02bc6c48035002644a41e780ee806b053c40e8d93015e362469480351b1a0e9c0c2905b0dde1bac36286a103c500d60a7881d1b2634a401a8185815e3624271844c806b0e7482d86ef0d8a00d20a7cd29029e02bc6c48d97030a004c21e878d0dce40ec0fa8d930ee635cc854923b04960bec0318d8b066213a419a89271b1e163c2ca8d7d050642941f84185815e36240218d971a52053c26b81ed06ca06146c9877320b61b9c3028d7d1ae6165429a90a90496018c63d8d8a829f34a40fa8d9309ae02bc6c49331029e1ba435281db2052365c02885f1246e0d746c541e38a6a02bc6c483a50f5a00d46cb91290025076e99886ef0d8a35cc0578d890086004c1d28034829f02bc6c483a7029e36320dfc39d22ad00d60c7803518c90616302865c815f36540c2833f0b6235440578d291aa2035433741859b2e1044028416f99861c0c39b82e6815f32a469480af02dd05c666190a920761dfc2df8c54815f080c6c4803909aa0d04398873920761b1c6b98cc31b0e05c4057824f039632c20b7cca91a5236246a88d7300721354046905109221d5c3bf8187020a40ec0098cc30492044c832824b05f60c7c10d414da0d6497c7788894811308d47a2405b95ea02241d2805a810b0d7477d405b80860534079808502b6079409d921f225a12ac264816f030a3c4c1ae8fe9009e016c266418583ca0f5402b804302b603cc2f886b700b7016c988416fa2520b1c07e90051e2e0d746288fea811302140b78af5243e44a471a81e507aa015c0ad80890be2031435b416f95ea44a40428399081a389a0a6c08502b60e54894814d1a6e0fec28d8d2e80b7016c42e414d82b610aa0a3cda91a620e746d940859fde0214716414391d202241cd8ff28273005430c41279e4203ba08fc025078e047c5a4812716a2175409c8cfd154600941ea8b4f0a1e2e4421c85f90f3a1e1c6898b46827304e414890ed004904e60a1841502722d1c0588aa300e6074408f8b49233e10ec19e41438276009416389e50f124c4a09cc3c70049047e08f8025082a0f1c27a8b470692049c5a883d5169e2a8c36a8c2a824f009407d802523f2009415e8aa305222d4409383d5169d049e01284151d9a05ba08fc025023e4e2c551811f05ea009463e806706d2406c09c8b50823f050c01282910e3e27942238b510bc2047c80d80b706d2207208fc02502860a441e38b47088e2d44597811f082a07444f2871f15460ffc1ea8b4f20d61c7409386cb0692141436c836b1022051c247912902021d0c16a4143965e009420a814305221c7c4f281d1023e053436d86cd20d605be1e38b46829304fc106414395462cbc01280a1059601449c582f48273009407982d5039210541ea83c7169e234c5a3402582721c7c1488415169a07640a18b4720d61b343b1916d16a2111420a8b4d03b249ec23d8b4f16a600943c086312045050e5a6841505220f245a7871f03b2050c93d801d0ec2068436c87c90299050e222829080f714d4046802d00f612c435a903b0dca05bc124413984460b5423e8b4c824f10545a78aa302763b340938b51020e2e42093c291024e105438f9369169d049e414846702860b6a07dc0fb020f00549b6851d1c0903ee9ae81a92716044c5d480fb0d36028408381a5028a10041b285bf07ba2044309861914ba27dc5b285d1058e0522083c31319b6041c271926508d20f7a083c10708161ae207dc2d508e212245a58b53002a0c22050c0a1146e03ec23e8afc81f70f340508a37090e2be2050c0a106222c0a050c79501422bfc07d822313aa2a1c766898108f647e457e40fb95f60f1c1e18af901f609cc23f8afc81f703ec1e18af881f7120457e40bf991249ec32d9102814302841e48afa81430f3c57c83d515fa028423f8b028143028429480151c0a1e02050c0a113aa1e5405f8073150d02fe1ea8afd014227544c0916d0ec61b343ca81d120d502861ea8afd044628dc1e7848115f1022e00a936c8057005434984dc802b02ec00a40218ece462c75440158c9200ac00a8693094206a401081ab06ba01f408a83c72052003c43f80c3004a170c0458867091a09b2045c0150d2612840d481ab00fa0454814800f10fe005434984a10622) (ReplayFast.packedGroup 6 0x2d405780df00360e5c3b780550971006e01080b50072037c17a80af0b16002403b858d0b0e026493983b1010a006c067839d102d006e00480990b1649cc1148039004217c42c08981051a096c00d819f0e9234ea042d31d1a6e0ab42f893ab130101de1ae80e50042037c17a83d5015e02d401c858b001213d403b88e9200a3c4c98882ad1f1e0a343ff407781ca008405a803901be140c17a83d5015e162c0049077045e08d475c82b5055a10bc30f80e7010a01dc2f880cf073a3c5a03bc13b007215cc3f6825b00ed0216042839d1dfd01de016804f09d214443ba877b0e761aec91e8bc500ee108c04f8a5b14661a4405940e78072162c4828de513020fec013851b1bb903961d880ae81bf02d405783b10d32162c3098021221a096c1f140af87aa088c06f810705aa0024057831281bf008401c82f501be429424940df80420bd42c3858d0072162c2728493221617a42f68869085e157c87381a4819f042c7fa40b58042056c0908039801200e41c980390b1600240dc828106ce051c11a83b080730f540108039016a0bc408a8b351616047c06781d7058e002406f81e717020c9439387590e320cec2ed91c1170a0f742318b4081bf008408f82f1166a0f245bd8ab503ae0b1c5c7879b0e46423436b825b15c5033e010811f058e033a05ac021023e0b1c1ea80b5019f428c2d940b580420b1c01c811f07920f5409a80b501fa0c5c09d81d7187a1cac391908d022a2ad447988f716f6039407380b1025a033c22f8067258201ac31a82d50312027412d81a715c6037c1028124826b428c5c640e78042047c0eb83d5058e1a2c61e872b0eca03948f88b8081cb008408f81d7058e30f439587650d160f5405a911b01ca0a9407382d5022a041458540e787aa02d4010811f058e0024972830f21461c8c38d8b85168241d458540e58042047c16385b9223502d608f80b50d221a2c1ea8b8c816b0f5412d80210072047c18b82c70ae603941e481350b662ad447b8b8d15c62dec0eb88310aba1cac3918765211a02d465e820916160c4415285bb0caa039c2ff84cb0e9904d622e8311069903960728021023e0b1c07483290e46423408a8b8d161604d42de8144826b096c5718ab50042162c18a83c916f632f41018820822b008460e811e81cb008408f82c701d20ca439586cf04b6162c072831522520dac0318821126d039608f858b001215cc7518ea51d32372426585331c8a13bc7318fcf01ca071411a872e815f0c3459383ea80730f541488021058e047c0f6811f0ce20a4401082c7007101562f886b680772e342d984c31701008601d81490012076c0108055046e0ec202ac00900aa0d940a140558b161dba010c00900760e541b2805524e615cc0a385f701321f3c35b84a30c32178c3be83c522521bc416685311002008202ac00900760e541b280550f9e02660f18d5c80ab002401d839506ca49cc0ee8146807700ec1ea83c906d2019c004825b0132047c02a8139218201d42f28083010211843f2407580ea16cc1dd8b8e80eb0b5424181f705122dfa02ac099023e0d8401d83d500ea2cdc27a805505d62ac203ac0990076019c1ea83c904b60b5408f847d00e902661b3807980122bd202ad0f105a900261e4800880730c9439586cf2146218485585b2803f020c04087dd00aa22c2004c01f001215cc2c583d50132019c1b39307022a00dc01c825b00f203a409a813f05aa047c1a083250e721cd439186f10d424234057873f0706129424180b4815f15cc0ab832d015d04fe04c8009022a0d9c584413589fe456a08ac09906ce162c00f800904b601e42c68587054e19ac04180810fba0ef408a8d070bba04e418983df0f0641bc43f4115982a2fcc1d840998b1601e433586630012096c04c813f06ba0ec46a583bd001a005c3a940998012083203cc01f0b1a10bc4e4809908a609d200fc58b0012007c01d83d5044a0b0c028803b1a962bbc3e1401f80120f5401d83bf04b6140c09a893b06e1002612d801f0436007c10e82f50256002408a838726a20e2461f84b5095a025c32788b1038e079410f82f5058e10bc2c585d105620f7c32087810b6208b42b993110c66218c41083a508ea01e408f82d50d56129434f8c3d031e1e1426587270e561bc40e287150d9e0a84353872e843f087417a811526a217b42174115803e087410f863105ea161c217858b0bda17ac11081a902ba1a5487a8275022a412c00c8916845b0ec45584221843a0bd410f8631085e17b434a85870ffa1e048d28588843f087417a8313123a18f4158842e843b007c178821d043e088418985931239088610f80150c624db210fc21d003e0bc41c3935107124d0c25a84ad097a1e0c46287ef0625087600f821ba122084e03088d0803f0be417986990bc614f41c5888105f21a6417985e30a7a0e2c00f89c90012161c61b9071060a3a84189400984b632dc1f18213055a2474004853d0f521a64189845d05f1002612d8cb704260ab448e83e3099e0e2c0078017012e002412e82e10625002612d838b002e087c25591590012084c156835307c6133c17c8699186e173434c87d0842708747c3821a83ff436c1b540cf971a20ec2d940ad815a033a0facc930dd907b6851851283c7348c1ce8d5683b70f2c471839b1f5506164f882bd14ad055e7ce8ee91f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x2782056c47d00e101ae03580ac823b175c16c850f0c0102ce00a853a80e302840598b0b00e20b1c08e8b250916290417f8cc8823b02cc5858311090e2902059c7690142075c059868f00e22a34195872b0d9e047411b906b04110476050876903ae02cc347832b0e521e1c2bf80b30ab2082203dc7250e561c8489e8533005a497c44a84e9009e132c05887230e3611044f38c8300f604740b6854e80e302cc3b48a8d038a0284392872b0e4201c41a4835f06ba30ac58983c3076a0e5c58540718ed202cc54680a10d1e06bc03889db05e601cc0f184f5101501c63b480b3151a0284392872b0d9e1c8c84687290f0e086c56e87270e321bec347807110a22c4c7908203036608f44c040718ed202cc54680a10e4a1cac3678723211a1ca43c3821b15ba1c9c38c81d700e208744148b1307862c2c38480b301421da40eb8a8d2016151c09187250e4e1c6437d868f1132227411d82010dce43ec0d989810b6a0f920d9c1b3035d08760d780b30a1e08bc4c081b385e211440d98af28437156c39787eb045e1e9a0e2c1af00ce02cc3b480a107fe1a3c5f4885123ee05540418081162602ac3608a41013e0f0c58541af83ee06bc0e241b3a3de2c6a0d7c1f7006a1da40d789db00e62a320d7c7690166028439287290f0e1cac39081af13021a1c0308a41039607dc01a8a8d05fa143c03583e510ca344c2bd85570aaa134c4c088990ffe10442da81b30d123e941b28f94838b0144009803502c605044ed41af835e041c59241af8ed2018452081cb016606bc28280a1091620a410d41af814207dc05987690e4a1cac39081af05fe290409c81c5164a0d242458c2b04372c2c104c3c3162506be0d789da836702cc3b4834906aa30ac58941af82761da45468cc900e600da0d5c211009a23ba015c02b0d2e43ac1ff8107249a00ac34b90eb02261ac2015d0ed005606ac1b28139127506ae43b86970356005440a8208835724ec015c3cd005649343708113002607dc58483651a9606ba015c02b0d2e43ac1e681ab249a06cc32489df120613c410d41b38d2e43ac9268113005606ac4ef82668357087409581370d2e49340d5864d1fae044c20041ab8d2e08740d582bb0366192414982c8843b1a5c10e82c101861934184852525ae100210ec69721ea179c2f1918f21d649341e6893b04372c2437042198d1210a2106c3a5235908263268fd7080d02d605a8b77040a11ec5b740b5840a2dbc36e8427016a08241068a5b22e64b945ad836d0cfe44f43aa86d120d6019c35491ae841b081423e8b6e841308145b780250622120452d4205879a310c5a8924d090e296a0fbc067006f0ddc01b41ed9a923a320f3c1d7228e0c920c8c25304a2437c2ef830682d7092c03a40f18dbe05ac0c880f083c7074c19487270db21bdc8fb41df8dfa129425385bb0935077608382ff27162a92093c25700e9024e5118a2b01d2024c07a40098012049a0edc009091903d600480f48393002410c40938012024a0e2c00903bd0006004800080af002402b41b980121ed20d3c00905b50436004810c833f00242e2418d8012190a0abc009250d052600483ec828f00243fc414380121a0a09fc0090dc504d600492c4824b002434e412180121ee208ac0091485042e0048b1481df00245ac40e7801229e2072c0091425037e00485f2819f002452c40c58012277205ac00916e502ce0048b20815f00245b640a980122ca204cc00913e502560048b60810b0024586407980122dd203bc009176d01d600480ee80db00241ed4055908600261e7800880730fbc9c790e6804300540c6401b9d82411c29f400984b6008400d82f305f2178c34c80550b0e41c46b2801b001201b457a829100420be434c82f30bc6015401c858b07fe161c838836b04560f5422d9307138a00542b98dc70fb64c44319807307d601dc6348d5680db008400d82f305f21a6402a858b138a005400488ad08c60f5400a83b880ab008400d82f90d3200e42c582f3138a005418981871a1e0ffc004857307aa0154983845b11da15441cb83d280ab008400d82f90d32162c17989c5002a0c4c02a9129191e315c271806d0b460d1c006835280ab008400d82f90d32162c17989c5002a12dc686401b8042006c02a84e3001201d400a864905ea1f5c217407584460f540048313164e1f2a02ac00915ea096c02a83c90102020c010815d02b6006c01c800900ea1a5400a86290186192417a87710c7e11843df8673015101d6010811f058e01541ea822304b60f24033807480ab096c010800900aa19dc31a405580aa162c04a808500f2047c16a81c906d60d242c5863308b64c1c01082c7001215cc192872b10c61c840e29051070645a43bf92ff208208d41ba8fc6812b162c031836a810b162c02a892b262101e622d8055001215cc03b8d531aae357429986fc80ef116c08f858b260e008416380090ae601dc6cf8d991a5636841148c6920ae07243bf9041064a0dd4391908d1aea32f40e2407799c61cd4350807704521ce43638731208240ec08f858b00420b1c0048079018a36b463f81c9064a1c8c8468d7b0f1e32f404a4079801215cc1c190571aed01de2c580090ae636dc82b8daa80ab01e43878021023e162c16383c907aa2abc55a900705121cac033872106d6096c1a491691501006e01c858b0012) (ReplayFast.packedGroup 6 0x1b241a4837b09ea108c5af406b803e10b40b6818500e604ec52b8071199e00dc1ff82f300d601d40608f2105660ab432c8d431ab2022e1458d8280d710b40e880af16ae41ac38e86cb06921b6427a8b0116bd00a600f80b5085a00a40e581d1030900a600f80b516de10b40b6806b030a04ec03982ef005101ae00f80b516de04d4045816d0a1e10b404a89f100d6442405f8b571a261e2c3c887990e4230ac1a484f5238a4c9c2e8809e817f0f0c243811e813f17ec2de807080d702d400f808b02da2dbc46b842d017e2d7c2ea80fb075603cc14f857b0aaa155c065879f0eb61b3c03583c3023e151c04f8199019a0f840d082188197007c05a816d01162dbc05f8b5f026a143c06540f3826a143c07940fb826a143c5ab8d1301e71e2c3cc80cb824229aa05fc0b5003e2dbc216808b02da02fc3c587910f321c8408e8b31268213d48278b56817f02d400f8b6f02da022c6898b5726824c9c1b14095803e02d45b7842d02da022c09d8073088e040404a814b07861b6c065811e816b02fc05a846516d102fe05f847b08fa0fdc18884da817f05b4045850f03b203cc22180be81e704840b64095885a27c47668b5680bb01740e1408b8116033c188801f015e11ec03c408b803e11f4057408580ea076c0e4890108d21daa02ac5592055007e0d783c7011603cc042816d003e037c04c805500e600a617c8036803f022c0798085003e00ac0b6809501f600a44fb40fb803e03ec23983d681f700ac00f8085012a022c079816d08e629d44f7409596ee11cc5b4408b803e0e4401583f4810b0e448fc80fa80470d841cb401f805606dc1e3801f012a008a041c5270eba04242a0402382da02d40118485005301e41fb8ecd16b9008e0458099136602144f5401f8046007c1ac9200803f05b4011938b016a06cc041812d03ca007c34681c50bd20f9c014920100860d7c10680979fb208d47e9402983021ddc04b8028803f05b4011938b016a06cc1c88083025a06dc1b4815b003e23a428780df019e027c43d836711760e4c13788d883670794845812103ed020e011910b03ca05b40d9908b06d2020c040873f0302098c03a41b380464e2c05a839103ca0f1c015816d0366007c0ad85e908aa48043bb835f06ba025c35c8fd91fa60e2c2f882350b8e3c5a00fc12d221607941e3868d010e007c0418875071600a425683e7068e30e432f41b380464e2c05a812d005605b40e2806706d213f428780790b7217242d24023804606cc9c58204838b0e44858805b223106ce0d981b700560f1c0b6820109160712100c6870a1e29745298a510baa344c21c85b9269107161fb808516b906ce0158079036e122c0674023804606dc04ac39101f5008e0db802b016a05b44f680950a1e06cc2a48fff028e008a04ac10f00aa026406780791ee602520dbc1e126ba02d40db80f3005605b42f78201038a0bbc028420181e60be20e2c48513ed06de079816d23f242cc05a867d0cc20f1c84b836d088e022c04c89eb0a1e1e920d9c9f707ee1ecc5b2402380e2008c17c85bb1f76449c7db416d82da2a9c1d881af879a047a0b6c16d0622274a0b6c47d1445002e005835a82430b9403841159d861d1c7ba410b89f60d2a062c09100e102a66f18dd11c92374a050ca1d00562852045c08b07b2028424c846b08ee15c40158626811702a40458290815302a431380a1093200ac2408570811702a4313863108920484015808b0a5e15c41e18651105a165a054c0a10932122c05481150ae102a60508483093102861888627014200ac31380a908de0f62054c02b0c4e47e429780a9061619a403887130aca32343a1903d0a4502a605481210a920452054c56d23f20c2c334862502421a0429785b90c8e1eac3cc87c5035d028623d8570810b06dc8408d1280e302840388085079a02a2042c0850d1e042a054c72b0d9e05b40628071005602a45238b11036e0f1c58c40a980e21ca43c38085018a02a416a8919036502a6042816d091602a409d80c507820ba4544410ba6ae05b2054c16d00e200ac0548981010a042c4f08501078e0f3457b8b1916221de41688a908217021403880a91302031408589b1091604561e6829082171a3c03880c502da07942808057078e0f340858af1160a0b54544855905a2495c44a919110a1042e062816d091628d451d8707143d021603880c502da00ac04240a9818a05b4038802b038a02160548115078e2914085872b0d9e06dc04241c582da075c038802b038a0f1c58c855905fa2a420e2c68b018a05b40eb84890b720f9450f41b3878e28ea0d7c5d508724a6a062c071078e01c4079802b018a27840d98b18818b03140d78485160903160e289810d0a061c0b681d7062e02c406285590a7233949ab82fd0a921cac39187290d9e1c843c3906b165630ac270802d009e166463f84e90d7e1cec1a885d506fa273a042c3cd010907168fc8070836706cc1e68b10836701c401580a902da22a43bc8981058e0b4c3c48af6818b1a140b680b100e203cc06284bf034d06be1e6807080d302c42ac868f03ae0c5c39587230e521b3c390878720d60ecc8f5806909d215142a191b70a2e18843ba83570e7617641a8416d80e200ac3cb8485079a15f2056d0c10176082a038c0ad00e24bac05040ad80e2110c4c0844508f602b40838a470446)) (q (ReplayFast.packedGroup 6 0x5540ad82c700ce020c04780bb00b2040c8bb80ab0146000c03a807b0496079c04c405980ee05740ad8083234e023c02c80ad8c52172203dcd1700f608a41d740a3901e3a6c956409999861c0c36283a51b0d0206040862904a222c40e083210625023e03b815b06ce0692041c36700ee056c0d2807706ce01f617a8223002a183403a815502ba0c4c0c883210012247491188b101720e3c0ae935d075201b203dcf1904523d8a03bc07100ce0ffc01b82dd000501be7f682f480d30c9492c81b880ab0b5451884731451007604181a70006074c00e805500de01a41d8914b0e521e1c2f781a7079a213c42983c700ee2aba034c01d00de000c051808300d22aec05b851f034d015602a806f803a0f341d8870e80ab069c00e808300061adc03783cd01460f1c03a824b0616015455d88a91581015600181a7257e1ca43c3872b0e421b3c39182ed03a60ec438d81a700061a3c429884f155e2a7c0588559227a41ac02a91eb19ca0dec04785330a1601ec2e9830122f901be04180a30006007435b8069034e01bc55d88a9078e2b02037c0830006007435b80690912069c16a88a9078e289a034c3cd003b028c5528083030e02b41c880a30182032449e83c30fce069c001868f03c601bc975885b10be074c8a587290f0e1cac3908317003a2afc04c853919ca01542ac8c7f0a8a01a4274807c8133069c04c85ae819302b405180830f8617bc0d3800303a6452c39487870786032456985af10be216c03b8abe8193069c0e9914b0e561d9434788368183020c00180b785be01c2056c57901470c44041807100060b7c0d3868f00561eec965872b0eca028c17c88370d2600ac05993371455028e186808300e2000c16f802b0f76069c965872b062200dc05185af14562a8407f80f1027a0142051c08300e2000c16f80370622069c051814101fe20ac38540a38622020c038800305be0322041c0030106272c97580a3020e1f0a051c9e301070f341d8829080fb097c35f407780d2015201dce471cae089c6a240298022051c1b2849700c2059c0388187061600a449d903d00a2164408a8bdb011a10347b640118176033403b8075032a4d740018071124a004401d805f9e4201b201dc193032a01d403080bb04a22f8432c8137007500461b280cd00ee0d7c1d48003032a4d74030867101760c4403a819300fa19f419587290f0e198c492807106d2116c0c381670a4217bc5e5801104a2394496e86590077211c02f817705ba2062008c3910496095c0dd843303d601440088567027e206401d8f1a80fb0d9430b85190bba1e8203bc0bb0a4224941af807500ee01f472881bb04ad01de1b2852701760da405680750146000c1af852101060f0c05b87f70cfa0cac3948787075202ec3fb867d124a1f34001850506da030403b80d700aa12240734077973e100c3d280768183188c23d847d14e102de25e87a0815b01d41af83cd0107020c1b283690006033407e80bb0a4e141422d80c100da158c0158789016e1fdc2ee852d00e2164408a80ad05ae2f1c1d182910dfa074c4148aaf05d2172a056c0ad05fe42dc1ef40c181060304790836506d2033422d80030176249405685210a4e01c42c88115019e4b74780865907d242dc0ee83df05ba190409787cd0bba14b49968bc6819f178c8b382bf07421f22041c3650176249405680cd01da020c06780c11e420f1c15c869301be0adc32c831304ee0c0c3ae8847070207a401c880881bf0334076827b25ba0c2c83240cf80da158c3c48812810705d404185630b4d033605d80c506ca0d7c098870c819700040b140bf841a09c477b40b59d8e3bdc26f8dd6815f065c0fe409fa196196204cd13d157d025617c818b05e500ee04689e717b6129c29a85371dee368411a8e16804b0ea457a802525d600ea03cc8171a8e0a5c6ae406b88b2270a014c2f912762c2200fcf210b5900760d3800321461f9c6158abe800701ac232806b0006025400e847b16d6117421f401d80d6025405f847d14b9000e0148107000623ac035400380d611ec001801d02da0fdc52e807302f2084c4fb4003800601ac04f807907ee073c0588b5d0786120408f400380d6000c652806b0286007c00180e9003a026424f87630f0e00b4225811f078602bc0678a5101962972057c06b015e120c03c40af8006026408f83c3003e03a4225806b028605b404f8b5d0ab21d4445f8c890a6606fc286903081331f8c0354003803a112c0358143003e05b40c381790426026433887b10f5e037c1fb830b0d660c6431280b507220f0c001862f0d7e127c2ac88bf0e7641043af92f706ae15142a181bf0e9e14243728337075902660c3802d0896050c0ec8073093e1d8c3c389f70132032c05789ea819707642ac8751117e246435181be803b01ac0a180cb19b2007403c80ef015f0f0c05a401d82da01ac05780cb019a050c66c9371003a1d840d086d901f6047c1e1845d01e627aa07dc47900d503ce1718070819b050c66c8a5107862a72065c3f7017f11ec03540b588fe047a057c06b015e120c1fb40af80d6050c66c8481023e027c1e18b5c813f120c0354095820e00a2035c01f005201ac0838b7080d7122400f8185027610b40b68073199e00dc179806b14ae0c445b881d106162cfc04a9341103502565ab80af0d0210b42ac906b0e3a) (ReplayFast.packedGroup 6 0xf7c2cf8d6c800b0e445fd8071000a011c024c01d0276003401b87b702ce41e4266804f06be316a023c01d027601d400181a70d6e1a1c16383270e4600dc0028ce905ea04ac18b824b07222fec038800d260e07f437386ef20761b1406084cd24aa001c02380490096075c1bc8169014e15841b583c304a216b2053c03719d2003447e838d1956029c0c48e60800b0d0c1b2801d00ea0bd4095824b0d6e01c41c8806f000a00ee030803a80df0bd42e4864b0b3e24040374005801a065c03b81450b76001201dc34306ca04ac006803702b22f348328251003e194c1364005801a0c6c00284d8805300dc14a803b005200d2079c00d09f63db41468f6081df03c40fd803719d201ac14a8341000601d439882dd049640ec0778fb681e300dc1198235006902de00680371f9608d405b40ef99863daa076c00d1f3e0a147c040e7874a370206fc00d1efe0a347ed40db801a369a05bc00d1f1102460068091017602da06bcf6719863e7a061c00d0b22042c33781148117003427d8e5c809b00342e4918f0c960c442bb859c805f01c40068037005e030c026866f01ad0136006803709ed00be0458071006e33a4983800d03fa1bbc35d80db009a1304017907b20fa2fea06dc00d19a62fec2098ff681af34841458d268187003401b8d3c811701c400691e109823ca2044c00d006e022c6a1407980561684875400f832e01c40068037110e2fec45c824d001d016e331866509ce1fca02cc00d006e36041d293aa801b01642d1800d1a1a00548c7405980b200341b2807501860ac415782ad00b6010c07687bd1112309c0ea92830de5016e02c807501860ab4151824b00e200341b280372012016c00d80af0dde1aec03c808880b700dc02c807501860ab415782a30496000c1638071001a0d9414b8013003a069c8b0815f04ae071c2a9805b0245030e006906f05ea0bcc000840080f300dc8048365032e02bc37386ef0dd21cec81286bb0d4a035c1ae80c30b52083c6b7405b852e00dc804800d06ca02bc37386e920764094352805b00f2330c06d85f1195e393206dcd430422395206bcf59042236d2061c4c106463d2a044c145006e40046dc81b11eb901e614b803700f239642b78ea480b700dc8618cf31b7d0166038800d022e18b201dc037046608c46bc90a91b6d00a601b8295046a3edc8548f6a802700dc00940198032089c0444019806e40da009c03b046a40fa007c0371fb6368c2608f48801b004c07680370032066c0bd8075001a173c83792b905e60bd425b90bf0ac2425412a883d06d5003600c8075002603b40bd8037055e0ab4790800d00c20c2c32c82f9207a07d412a84b7107a07fa006c0130c0a003c00c8075055a3c8400182c700e203f4130811300d2056417887270e2a0a7400681470a5640f42c1830d04aa1d2409283cd183e0e2c02d400d8026006403a82ad1e421814006803706d600a4186903d03ea2ee2014c2c700e203f4130800300d21c9c38a829d02260bc41568075049600dc62483130c664c4443182fb048640ec3bf9198804b00ac0364019802601c400180190df2173c83784b7095e00940088844804b18641438832803301d40018013006e03b401282510572072415b867d0cb2044c0b2807f038e0cac39387150032004402e81248033004c0898605001a01c407e826100520494061830d003100a6001861903ba16c416e829c804b00dc02c802902263cd40124059806e0dac01b8d4b1e120074012c2570ce6457a00cc03700e224548258e1519d6124c012401380b2030c2e4801300b200dc3db836b2126002403a85a30c1a181c06b92c70b56276400c886d06b5035e02c80130c1a00dc3db836b2126002403a824b00060b1c06182f1003a18cc988886319861c0c39b8e6d267a336c06b830b1786043c0ab85531ace048a06bd26d03ea4b0a009c059017600dc0b180710006007414a801300d5033e5e7806c80a700dc7098d2b098237aa009c037062e0b7401a8013046a3edc0298f6a819b00dc5ef909d1e65016606780cd00e2036c28280750006092c18b80d700b2089c14780de81b70334067803706d6424c06b8059046a089c06d40df81be05147fb8dbf1cb205c472640df852e37c47af80531e45036e01b801b083a395a06bc03701b5033e0668071019e059c06f80e7003a04ec26688b9008e491c06b40e780e2033c01b836b03da424c26080d681bf01c40678235044e01d40f6828f01af3d2414b8e52819f00dc6a082971b4503361c2807102fa053c74840c19a5636846618d7480d700dc035408f8c0600544564077852e306a02cc7330cde15aa01bc36700b200dc0d382c70006496439387990d1e01d400e815500ce01dc2d88081011e1adc17a82590ee245dc93185d1015617f40f384390e2d023e01b807500b2007403b8081001202ec0ad80710bde0d3c00a82230c1a181c1898321116202e412a88c520e216ac44f808f15ea2fea047c0cd0516030203bc03700b2023c00e403780ce00dc03880c900b2077403b40cd9efe37e46688f2681930a1c00140c19b8a3a346688e52816f229446d40b1879a0262051c8030e1d026607480f480ef007402cc0590006019c01b82dd00e1016602c807706ce020e0418259011f056c0d2408380ea056c1a792b90b5622c412a88c503490166038807500ee))) (q (q (ReplayFast.packedGroup 6 0x34009802b00ed00661899177121e060a009c2f500ea017c12881db00ba0ad40254007801e01d4125800703f207ec0068013005e00ec17c82f30c0e00c4089809f0566006201dc02f0026003c03a824b000e0014006803702b2054c02380150c1a181c01d8585072e247443a8aca808f01d412581f903f60bd40188055003100ee006910f03f207ec01b8f03003100be0098007008e102c05b4013801e01d4021801300920be2009c00f000e001489480b70a3601d400680010bd20bd4017801300b208d406d83a50da500be030804300560c4c875807900b6085c3fa40138002124a007c00f0f6e004a007c007000a00dc007802f00de0be403d830b00760e5c06780150e86068a01dc187000e0bcc01b804500ea092c002800d052200ec10b81730d7a0434042823500e61f6c8f040859cea022203dc00f05f20054002800d00ef0c4c48e84d080df00bc003800f001a00dc8b090bb00de0054887822300ea003401b83df0cda3c0c12b406f806e001c007916100ea003417a812b22ee01560ed82b508ad00c601b8096805f001c00780750496001401b84e3005e0be417980150c1a181c018818700a64c4431983a50075014e271859f120100ee0fc800d006e4c44319819d00f500c603a800d0626021494f90af08d100be007808f09c601d4006803722c242ec354807904ea00bc17a80150fc900be095917703b6072415a87df0ed5001e038801d000e00bc2828061034e0b1c001868f24b21ca43c380310afe154c01cc83d0a3a01ba018c1a7058e00bc92c87290f0e1c9c3cc868f0a0a1adc2de9122805f00dc00e8007000a00bc0ac800d00ea0dac018910f16663c849ae806c806300bc01b801d000e00141b58349000601840d382c7001a0bd4018802b078e0c4c48e83d1112a199a018c005021a08b2017c007003a146c16385e9034e007409d8001000a000c92c872b0d9e0184006822d00560f1c189891d07a2015433381cd0299001e00387b700e2004e006807709b2051403a828d0496039c0294007800e00dc017801d00261a3475b4013800a007401b806d06d60ed41aa8b3305e2454a003c071000e00dc00e90bb000a023c00e800d006e1aa413a80791179001e00e813b034e0b1c006803709b2319c0cb87450aea4a9c35384cd09820c6c0018c810dce001c33a4005800a0e440098031002200cc077930f00d500ce0ee801c8063001401880130722003401b8071006600ec03a824b127600e405d810b0b220454079804d8d5e07ba01cc3c3007100ee0028013006201c407880910066003401b8061216e01d4832901920a612ec09585251c2a01741ef4039801a00dc1b5861d01a100ce01b80cd01aa104432b4031802600141c88bfb00ea092c001807100530a1c0768e012662429c06b4013800a00dc1b283450026032c00e80f11a9601d4125825100520244099811280270d940028037002603c46a5836500e20244045804d231e17241298032802701d40018071050e004c129860b003a003401b80c50a3601843e080511bfa1b0c24a4013803a01d412586b70686004c04791a5079a10c43b64013806e00d40188071003a04ec0d38365001a0314045810b01e602bc28d81ab0a0e1b9c79f83351e6d001601d8071072201d412580050f6e182430885270a42014c00982f300721534128825312021964097806f8c6e0c4a01cc01305e601c403a80050f6e003403b803b0c12141400182c724c60b1408d81bb04ae154c1e68671064a048c39386d9027e4bac40380e480270f0c01d8005072201c4009807504961edc029800d0072161448e8637107a05fc64383a88073148429386110c120034059812f09e6006e1af8038800b01d41258013007601c400281f903f60e4401b801b002a1834303836b079a0f0c00c825104a62ccc12088c505e20acc02b830b075214f4229859a80af07a41834019806e218c00c9311081218ca00dc075049601c41c8800d006e003c00d861d06d60f0c80c93bf05e20acc04f8112802700ec0028391068a0d0c1b2807103f200dc03a824b0092003c00a860d0b9a16740ed8863262218cc0098535020a279a024c00d00020bcc08988810bc6029404f403b80e20e4403a82f505f2092c09580490f6e1fec0298159007601741288253056a0c1c1e6812480770e44038803b00ea092c02487b700a614ac0a382f90ff60bd409582a3000a07e40fd800d006e00248bb877124c6015c0da80b90cd60f7c86c864102320e3c03783410e621cd481286a10126089c10a8d54812700dc049932b07f23d42049cd0327623c7a037c00d006e3b4c146901280a7003403b831b09b2051414681711b81012617c82f5025601d401d800d006e01241b583c300a6015e8bb80bd0b59014e10b80ac80930be401b803b079a0bd40958075049600140388391001e01840ac836b0786006c128825303920ad412082630092012e092830680930c3407b4047801a00dc83c823501bd006e01b8863262218cc0b8801a80770d0c1b2800500e201d417a82f9025601bc01d800f801a00dc63382350e8900160388391001a00dc00e81a717f604ec0028149221e092c00186a90d1e011c6748049260e0f341b581fd07862ccc373800f00a640ec00a80990126495445c809d1e3a32ac7a34047806e0074354800d06ca015c1a180210352) (ReplayFast.packedGroup 6 0x32647724007800e01c40098005260e000400180750066092c14a82dd13860dbc775816f1d89004e0038071000a000430c808f000601d4019824b052a0b745ea80351dd23bac7628ee519860d743818ee30e823262003c0710002001c983800f800a000c03a828704963bac7628dd5022205bc770400786ba003c09280710002001c002800100ea24ec00e824b006a3ba47758ec51baa3b8c6a584cb03e2330c29a802d0662013c2748701088212a406e826b05723b42003c00502c617241558043044a001a007c07100ea001424e80010496000c0c68287006a3ba47758ec500a2375419384cb03e2330c01687270e061c543a087371cda3b841ae8ee30662013c2748c9908824114772826b011e146c14d82ab02c621e42db80a0801b00141068792800f1adc6a588cd06d60f345e9807e8003001c000831507fe05740b04007800a00041ff815d00ea000c0338071058e01a43938715001a001c00b80130b62020414d800904c2003c00a80b0801f0c5417a877124c6198c2508495001d005e002800d058e000400180690e4e1c5437d8071062a0ffc0ae808702aa01d403382390406004c2d8829b04c201f41a7801f09ea00648bb802b0156003c0f386148027001418a80d8800f00140068001062a001c06c80050006069c34783ff02aa057403a8067058e020400480a31bb621d431c91a50715001e006800107fe020c0028001058e000c03487270df6019c11c8203001201c418a800d007a0ffc0aa8075000e01f40128018801b0d9c000c00d0002008c0108013002e00a4185926e8053008401180010d52004c5e5800d0622005c66d81511c29005e00286a909ca005c21082cf00524b5c20240298d52054400b4027800a02d477c4017800a2f2c70a84b721b21012009c02100460e44006845b00e2000400985ef004e1aa41e682c7034a16c400b82610b4600a413f830b20cd00a6002813f10361a3c8da87e0802f003400086a902a200040108023001a004c0d286070622336c02286a91c2a005c3f982f2804f0014018401388b61aa4014872d1796220417b82a3260e0f341c884e500260d04013902d0fe2108493182cf25ad00a639681a4804f00147868d5901c23aea006c02106d6018c1258b330566000403880230d520c4417c83c30482424c09481db0cb20ea4185800d118a114c2fa4023800a00841b580290046009c2f7802f00da2f3c22d8ddb033e00c67868ebb104213ac779402780520be2011c02106d60004599812905661964000802905f200841b5812903b6009c0368bcf000a0074011819f1181009e0f0869b078e1d0c425824080430d7401080010d52009c1a280950042194c00086a9004e0c441a18345191e06b403281730062023c932809b100900c600086a9004e06b417c9283024d0086014800105f200bc018851b225235b40108c97077100c601780010052009c0d68075037a049a017c001005247e417c40298d520002013c00100e201d417c82f30496178c15682b3013e00343068052800f00140138bf709b20c6c0038e6d0c821cc4189903b2489001e0028007004d004e0028d531de63bd475a88c303e5003e00288c0800f2fdc26c831b07464b4a000c00500ea000c0008071058e01a43938715000e03f415082990b62098400982f902a6003a009c107250635b40c18256801f01d417a877121ea0062003c00500ea092c0009009000e0074988863310c60e9429a8cc313ce1bfc9d0818f0dea34e41088e36800f0014163800300d21c9c38a8075000201c48b090bb04ae19cc33680070b620a6c1308771020e0f7a003c0050ce60b1c941877104c23fe414c4001800a01c4163800300ea01a412587270df61c540038107001e03f414c82a104c216c42ca8d6d07be000400e80eb008600ba000c00105e23c0a007c071000e041c189807504a2092c0ed800f05e60ab42f182b3123a00343068057079a1342007c10703b60bc485d8b3306d6003c46284e30b3d003e0028d6d07be03e46ff4007800a0b1c00180690e4e1c5437d872b00ea0944125831700e22f9c17c82f5027604ac15a800f01fa15843798299048e05a42d88595218e004c05f802901d200bc35b8007120a00c44618ef28063426415480c7066500be002845b040608e411d802f1e1e104477b402f800a16c405f90c7005e0cbc66687310e6a1a840ef8509015241142088eca805f00142068ef2805300ac1e68c1e802701d41288bcc801f01c417a82b517ce01d412581db08ae00368048c67001a001401384d9218e225c18d81f11986023438187410e6e39b45fb835d214a31b41988c9909d2013c82286ad0b1e037413590d51dad00360028d5f083634e2003c0051ab635642f88d5e800b01c4003800d000a0d9405d810b022a059c01f859101e60e8c736808d0a6a2f6c398932d030e40ec320804100e90016007801d000e001401b8163002644a41d88071000e2fec0198075049600a40014013800e00dc007801d027601c4006808b018613ec32e861901a63bc435b835d01c5003e0038037052a001403880f101160244894806b00ea092c00182dd1f6e3dac966804c800f01c40068075001e001c00982f905e618243088031013e42cc159802e8063001c0078113002701d4002800d0ff60564009910f0f464d74017c00500bd004e0a981590ff6)) (q (ReplayFast.packedGroup 3 0x3f400180690e4e1c5400c826100020c4c48e801a8047008407e82c700e2000400180690e4e1c5400c82610f6e0d9417a81470046498c8b1402381fa000c03487270e2a005c37d85050406017400f935a804300043db8365034900160028eea803f001411d4019800a0a6200bc005054100560028dd8802700147644007800a3bfa000c007000207dc038801300060b74019401380e2001c00080c903ed001e00380010c8204e40098005000201d449d824b1dd23bac7628dd50996302410340138002001c09c816300ea001403880010496000c14380351dd23bac76280511baa132c661800f0e060d7428d87411dc6) (q (ReplayFast.packedGroup 2 0x41b287b702ce03f4163850502d6000c22d8019030e01840c9830b032a0bcc17c801d23f2003415185210ce2009c19283410e4e1cc439a86fb0e2a4094350801f002e0854101800903ea002c00380152332004a00cc0210046044c000860901fa0b1c038800300d21c9c38a801904c2149c01c84f3020e) (ReplayFast.packedGroup 1 0x20da40388001000600441b280c9000a02ec5fa800e800700041b4802100e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28870 : (runProg 6 (evenMask 217) (s28870,get4 s28870 0) p28870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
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
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h94 h96 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R Z7847 u108 108),(R u1 Z3 1)⟩,⟨(R Z889 u22 22),Z5026,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u46 (R u42 Z2142 42) 46),(R Z6080 u70 70),(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨Z3096,(R Z6972 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u100 Z176 100),Z4362,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1286 u90 90),(R Z5213 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 Z2363 46),(R Z6288 u118 118),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u63 Z3266 63),Z7115,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4618,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1471 u30 30),(R (R Z5540 u90 90) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2636 113),(R Z6668 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z7264 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z659 79),(R Z4824 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5803,Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),Z6809,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3813,(R Z7595 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4148 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5060 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2191,Z6131,Z2191,Z2191⟩,⟨(R u63 Z3125 63),(R (R Z7011 u70 70) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4410 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1314 u30 30),(R Z5254 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6415,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4690,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),(R Z6713 u70 70),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3613,(R Z7304 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z735 15),Z4879,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u46 Z1942 46),Z5853,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u113 Z2946 113),(R Z6846 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,Z7651,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4198 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R Z5111 u90 90),Z1038,Z1038⟩,⟨Z2252,(R Z6170 u82 82),Z2252,Z2252⟩,⟨Z3177,(R Z7044 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),Z4478,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R Z5291 u84 84),Z1390,Z1390⟩,⟨(R u113 Z2536 113),(R Z6486 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3373,(R Z7187 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z580,Z4732,Z580,Z580⟩,⟨(R Z1735 u36 36),Z5676,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6738,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4923 u84 84) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,Z5959,Z2029,Z2029⟩,⟨Z2992,(R Z6888 u70 70),Z2992,Z2992⟩,⟨Z3976,Z7740,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4240 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨(R Z2345 u110 110),(R Z6230 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3248 127),(R Z7072 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4546 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5475,Z1407,Z1407⟩,⟨(R u113 Z2570 113),(R Z6563 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7228 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z614 u108 108),(R Z4754 u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5740 u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2837 127),(R Z6764 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R Z7411 u85 85),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z788 79),(R Z4978 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2086 42),Z6018,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3050 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4030,(R Z7782 u108 108),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z5043,Z924,Z924⟩,⟨(R u42 Z2146 42),(R Z6090 u70 70),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3106,(R Z6979 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z194,(R Z4372 u90 90),Z194,Z194⟩,⟨Z1292,(R (R Z5226 u84 84) u90 90),Z1292,Z1292⟩,⟨(R u46 (R u42 Z2367 42) 46),(R Z6310 u85 85),(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R u63 Z3270 63),Z7131,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z480,Z4636,Z480,Z480⟩,⟨(R Z1499 u85 85),(R Z5554 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2654,(R Z6679 u108 108),Z2654,Z2654⟩,⟨Z3538,(R (R Z7278 u82 82) u108 108),Z3538,Z3538⟩⟩,⟨⟨Z676,(R Z4851 u96 96),Z676,Z676⟩,⟨Z1919,Z5810,Z1919,Z1919⟩,⟨(R u88 Z2903 88),Z6819,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3826,(R Z7624 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4156,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5068 u84 84),Z974,Z974⟩,⟨Z2214,Z6146,Z2214,Z2214⟩,⟨(R u63 Z3137 63),(R Z7024 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4428 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1364,(R (R Z5265 u84 84) u96 96),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R Z6442 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7170 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z543 79),Z4696,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1629 u30 30),(R Z5585 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2690 100),(R Z6719 u70 70),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3617,(R Z7327 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z742 79),Z4899,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5858,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6858 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,(R Z7662 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4204 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1048 u22 22),Z5118,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2261,(R Z6194 u82 82),Z2261,Z2261⟩,⟨(R u94 Z3210 94),(R (R Z7051 u82 82) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z364,(R Z4518 u96 96),Z364,Z364⟩,⟨Z1395,(R Z5302 u84 84),Z1395,Z1395⟩,⟨Z2541,Z6534,Z2541,Z2541⟩,⟨Z3392,(R (R Z7193 u82 82) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z588,Z4738,Z588,Z588⟩,⟨Z1765,(R Z5719 u96 96),Z1765,Z1765⟩,⟨Z2767,Z6747,Z2767,Z2767⟩,⟨Z3665,Z7361,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z759 15),(R Z4931 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5972 u85 85),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6896 u70 70) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3990,(R Z7746 u118 118),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z146,Z4318,Z146,Z146⟩,⟨Z1242,Z5163,Z1242,Z1242⟩,⟨(R u46 Z2351 46),Z6242,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4590,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5487,Z1411,Z1411⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7235 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z618,Z4765,Z618,Z618⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5745 u96 96),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6774 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R (R Z7429 u85 85) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R Z810 u96 96),(R Z5003 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2125,Z6026,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z6920 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4038,(R Z7794 u118 118),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨(R u42 Z2150 42),(R Z6099 u70 70),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3115,(R (R Z6996 u70 70) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z206 1),(R Z4388 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1302,(R (R Z5234 u84 84) u90 90),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6328 u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z7136,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4648,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5558 u90 90),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2668 u36 36),(R Z6686 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3559,(R (R Z7286 u82 82) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R Z692 u30 30),(R Z4857 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1924,Z5815,Z1924,Z1924⟩,⟨(R u49 Z2917 49),(R Z6824 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3831,Z7631,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4170,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z5072 u84 84),Z984,Z984⟩,⟨(R Z2238 u108 108),(R Z6152 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4450,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z5279 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2528 113),Z6454,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7175 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z4710,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z6726 u70 70) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3632,Z7333,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z746 79),(R Z4907 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2001 u40 40),Z5865,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z6875 u108 108),Z2965,Z2965⟩,⟨Z3884,(R Z7679 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4218 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),(R Z5140 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u46 Z2304 46),(R Z6202 u82 82),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3234 63),Z7056,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4530 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1399,(R Z5308 u84 84),Z1399,Z1399⟩,⟨(R u49 Z2545 49),Z6546,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z7215 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z593,Z4743,Z593,Z593⟩,⟨(R Z1789 u36 36),(R Z5723 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u22 22),(R Z6752 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3684,(R Z7386 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z763 15),(R Z4936 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5991,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3018,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3018,Z3018⟩,⟨(R Z4005 u96 96),Z7758,(R Z4005 u96 96),(R Z4005 u96 96)⟩⟩⟩,⟨⟨⟨Z153,Z4336,Z153,Z153⟩,⟨Z1251,Z5182,Z1251,Z1251⟩,⟨(R u46 (R u42 Z2355 42) 46),Z6255,(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R u127 Z3256 127),(R Z7102 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4602,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R Z5512 u90 90),Z1430,Z1430⟩,⟨(R u49 Z2610 49),(R Z6594 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7251 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),(R Z4778 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1892,(R Z5749 u96 96),Z1892,Z1892⟩,⟨Z2855,(R Z6780 u85 85),Z2855,Z2855⟩,⟨Z3773,Z7568,Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),(R Z6038 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3085,(R Z6931 u70 70),Z3085,Z3085⟩,⟨Z4048,(R Z7811 u108 108),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6108,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R Z3121 u108 108),(R Z7001 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4405 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1309 u30 30),(R Z5244 u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6348 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7147 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4682,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u36 36),Z6707,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3575,(R Z7294 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),Z4872,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u46 Z1932 46),Z5828,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u49 Z2930 49),Z6840,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3860,Z7646,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4178,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z991 u24 24),(R Z5106 u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u42 Z2245 42),(R Z6162 u118 118),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3164 127),(R (R Z7038 u82 82) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4462,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5283 u84 84),Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z6473 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z7180 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z562,Z4718,Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5628,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2718 49),(R Z6731 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3641,(R Z7338 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z750 79),Z4915,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2007 104),Z5871,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u42 Z2977 42),Z6882,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3939,Z7686,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4224 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5145 u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2341,(R (R Z6215 u82 82) u108 108),Z2341,Z2341⟩,⟨(R u63 Z3239 63),(R Z7066 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4538 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1403,(R Z5312 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2549 49),(R Z6552 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7222 u82 82) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z603,Z4748,Z603,Z603⟩,⟨(R u100 Z1800 100),(R Z5729 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),(R (R Z6759 u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,(R Z7391 u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z767 15),(R Z4973 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5999,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3030 63),(R (R Z6908 u70 70) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z4014,(R Z7766 u118 118),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4350,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1280,Z5187,Z1280,Z1280⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z6274 u108 108),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R u127 Z3261 127),Z7108,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4610,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5533 u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6612 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7256 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1899,Z5791,Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R Z6790 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3795,Z7577,Z3795,Z3795⟩⟩,⟨⟨Z878,Z5021,Z878,Z878⟩,⟨(R u42 Z2138 42),(R Z6063 u70 70),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3092,(R Z6961 u70 70),Z3092,Z3092⟩,⟨(R Z4078 u96 96),(R (R Z7835 u108 108) u118 118),(R Z4078 u96 96),(R Z4078 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,(R (R Z7848 u108 108) u118 118),(R u1 Z4 1)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6082 u70 70) u108 108),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3097,(R Z6973 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u100 Z182 100),Z4366,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1287,(R Z5218 u84 84),Z1287,Z1287⟩,⟨(R u46 Z2364 46),Z6290,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3267 63),(R Z7116 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4626,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u94 Z1479 94),(R (R Z5541 u90 90) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2645,Z6670,Z2645,Z2645⟩,⟨Z3524,(R (R Z7267 u82 82) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z660 79),(R Z4825 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z5805,Z1912,Z1912⟩,⟨(R u104 Z2891 104),(R Z6813 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3816,Z7596,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4153,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5062 u84 84) u96 96),Z969,Z969⟩,⟨Z2197,Z6132,Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R Z7013 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4418 u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,(R (R Z5259 u84 84) u96 96),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z6430 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7164 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z531 15),Z4692,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5582 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R Z6714 u70 70) u82 82),Z2684,Z2684⟩,⟨Z3614,(R Z7306 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z737 15),Z4890,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u113 Z2947 113),Z6847,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R Z7655 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4199 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5112 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2254 42),(R (R Z6174 u82 82) u85 85),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3182,(R Z7047 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z349,Z4482,Z349,Z349⟩,⟨Z1392,(R Z5299 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2537 113),(R Z6488 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R Z7189 u82 82) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z581,Z4733,Z581,Z581⟩,⟨(R u100 Z1750 100),Z5683,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2755,(R Z6743 u108 108),Z2755,Z2755⟩,⟨Z3651,(R Z7357 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z755 79),(R Z4924 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5962 u82 82),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3002,(R Z6889 u70 70),Z3002,Z3002⟩,⟨Z3978,Z7742,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4242 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,Z5160,Z1236,Z1236⟩,⟨Z2347,(R Z6231 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7077 u85 85) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4548 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,Z5477,Z1408,Z1408⟩,⟨(R u113 Z2575 113),(R Z6564 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R Z7229 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z615 u108 108),(R Z4757 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1854 100),(R Z5741 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2840 127),Z6766,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7420 u85 85),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z789 79),(R Z4980 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2087 42),Z6019,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3051 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4032,(R Z7788 u108 108),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4106,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5044,Z926,Z926⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6091 u70 70),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3108,(R (R Z6980 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z199 1),(R Z4374 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1296,(R (R Z5230 u84 84) u90 90),Z1296,Z1296⟩,⟨(R u46 Z2368 46),(R Z6311 u85 85),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u63 Z3271 63),(R Z7132 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z486,Z4638,Z486,Z486⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5555 u90 90),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2658,(R Z6680 u108 108),Z2658,Z2658⟩,⟨Z3542,(R Z7282 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u46 Z680 46),(R Z4854 u96 96),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1920,Z5811,Z1920,Z1920⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6820,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3828,(R (R Z7625 u108 108) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z35,Z4158,Z35,Z35⟩,⟨Z978,(R Z5069 u84 84),Z978,Z978⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R (R Z7028 u70 70) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4434,Z300,Z300⟩,⟨Z1366,(R (R Z5266 u84 84) u96 96),Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R Z6444 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z544 79),Z4698,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5586 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),(R Z6721 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3618,Z7329,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z743 79),Z4900,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6860,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,(R Z7665 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4210 u84 84) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,Z5121,Z1129,Z1129⟩,⟨Z2295,(R Z6195 u82 82),Z2295,Z2295⟩,⟨(R u94 Z3216 94),(R Z7052 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4520 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1396,(R Z5303 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2542 49),Z6535,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z589,Z4739,Z589,Z589⟩,⟨(R Z1786 u36 36),(R Z5720 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u22 22),(R Z6748 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3668,Z7369,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),(R Z4933 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5978,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6898 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3992,Z7747,Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z147,Z4322,Z147,Z147⟩,⟨Z1245,Z5164,Z1245,Z1245⟩,⟨(R u46 Z2352 46),Z6246,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4592,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z5503,Z1412,Z1412⟩,⟨(R u49 Z2598 49),Z6580,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R (R Z7236 u82 82) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5746 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2849 127),Z6776,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R Z7431 u85 85),Z3765,Z3765⟩⟩,⟨⟨Z811,(R Z5004 u96 96),Z811,Z811⟩,⟨Z2128,Z6027,Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z6922 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4040,(R Z7796 u118 118),Z4040,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5051,Z941,Z941⟩,⟨(R u42 Z2151 42),(R Z6103 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3118 u108 108),(R Z6998 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4390 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1303,(R (R Z5236 u84 84) u96 96),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6330 u85 85) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7140 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4676,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R Z5562 u90 90),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨Z2669,(R Z6688 u108 108),Z2669,Z2669⟩,⟨Z3563,(R (R Z7290 u82 82) u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u94 Z703 94),(R Z4858 u96 96),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u46 Z1929 46),Z5816,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3832,(R Z7632 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4172,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5100,Z985,Z985⟩,⟨(R Z2240 u108 108),Z6158,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7035 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4454,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R Z5280 u84 84),Z1375,Z1375⟩,⟨(R u113 Z2529 113),Z6455,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7176 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z555 79),Z4712,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6728 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z7334,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z747 79),(R Z4910 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),Z5868,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,(R (R Z6876 u108 108) u118 118),Z2966,Z2966⟩,⟨Z3885,(R (R Z7680 u108 108) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4219 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R Z5142 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2338,(R Z6203 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7058,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4532 u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1400,(R Z5309 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7217 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z594,Z4745,Z594,Z594⟩,⟨Z1791,(R Z5724 u96 96),Z1791,Z1791⟩,⟨Z2806,(R Z6754 u82 82),Z2806,Z2806⟩,⟨Z3686,Z7387,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z764 15),(R Z4966 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2070 104),Z5992,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u63 Z3019 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4006 u96 96),(R Z7760 u108 108),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨Z158,Z4338,Z158,Z158⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨(R u46 Z2356 46),Z6256,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3257 127),Z7104,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4605,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5517 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6596 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R (R Z7252 u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),(R Z4779 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1893,(R Z5750 u96 96),Z1893,Z1893⟩,⟨Z2859,(R Z6781 u85 85),Z2859,Z2859⟩,⟨Z3774,(R Z7573 u108 108),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5009 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R Z6040 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3086,(R (R Z6934 u70 70) u85 85),Z3086,Z3086⟩,⟨Z4050,(R Z7815 u118 118),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5055,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z6112 u85 85),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R Z3122 u108 108),(R (R Z7004 u70 70) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4406 u90 90),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1310 u30 30),(R Z5245 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7150 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z512,Z4684,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u36 36),Z6708,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3589,(R Z7295 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),Z4873,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u46 Z1933 46),Z5832,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u49 Z2932 49),Z6842,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,(R Z7647 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4180,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u24 24),(R Z5107 u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u42 Z2246 42),(R Z6164 u118 118),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3165 127),(R Z7040 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4466,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1387,(R Z5284 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2533 113),(R Z6474 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R Z7183 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5643,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6732,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,Z7340,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z751 79),Z4916,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2009 104),Z5872,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,(R Z6883 u118 118),Z2978,Z2978⟩,⟨Z3942,(R Z7687 u118 118),Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4237 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5146 u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2342 u110 110),(R (R Z6216 u82 82) u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3241 63),Z7067,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4540 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1404,(R Z5418 u90 90),Z1404,Z1404⟩,⟨(R u49 Z2550 49),Z6558,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3436,(R Z7224 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z605,Z4749,Z605,Z605⟩,⟨Z1817,(R Z5730 u96 96),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,(R Z7395 u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z768 15),(R Z4975 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2080 104),Z6008,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u63 Z3037 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4018,Z7767,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4354,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1282 u90 90),Z5188,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6282,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u127 Z3263 127),Z7109,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z455,Z4612,Z455,Z455⟩,⟨Z1447,(R (R Z5534 u90 90) u96 96),Z1447,Z1447⟩,⟨(R u113 Z2633 113),Z6619,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R Z7257 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4815 u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1905,Z5792,Z1905,Z1905⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6791 u85 85) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3799,Z7588,Z3799,Z3799⟩⟩,⟨⟨Z879,Z5023,Z879,Z879⟩,⟨(R u42 Z2139 42),(R Z6066 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3093,(R Z6968 u70 70),Z3093,Z3093⟩,⟨(R Z4080 u96 96),(R Z7836 u108 108),(R Z4080 u96 96),(R Z4080 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R Z7852 u118 118),(R u1 Z6 1)⟩,⟨Z922,Z5028,Z922,Z922⟩,⟨(R u42 Z2144 42),(R (R Z6083 u70 70) u108 108),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3099,(R Z6974 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u100 Z185 100),(R Z4370 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1290,(R (R Z5222 u84 84) u90 90),Z1290,Z1290⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6291,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u63 Z3268 63),Z7117,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4628,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 Z1480 94),(R Z5551 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2647,Z6672,Z2647,Z2647⟩,⟨Z3525,(R (R Z7270 u82 82) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z669,(R Z4838 u96 96),Z669,Z669⟩,⟨Z1913,Z5807,Z1913,Z1913⟩,⟨(R u88 Z2892 88),(R Z6816 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3817,Z7604,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z5064 u84 84),Z972,Z972⟩,⟨Z2198,Z6135,Z2198,Z2198⟩,⟨(R u63 Z3128 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4422,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1343,(R (R Z5262 u84 84) u96 96),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z6432 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7165 u108 108) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z536,Z4694,Z536,Z536⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5583 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u100 Z2685 100),(R Z6715 u70 70),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3615,Z7320,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z739 15),Z4892,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u46 Z1944 46),Z5856,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u113 Z2952 113),(R Z6851 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,Z7657,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4200 u84 84) u90 90),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1045 u22 22),(R Z5113 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2255 42),(R Z6182 u82 82),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u46 Z3194 46),(R (R Z7048 u82 82) u108 108),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨Z1393,(R Z5300 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6490,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z7190 u82 82) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z585,(R Z4734 u84 84),Z585,Z585⟩,⟨(R u100 Z1751 100),Z5698,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2764,Z6745,Z2764,Z2764⟩,⟨Z3661,Z7359,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4926 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2060 104),Z5966,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z3012 u106 106),(R Z6891 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨(R Z3982 u84 84),(R Z7743 u108 108),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨Z139,(R Z4244 u84 84),Z139,Z139⟩,⟨Z1239,Z5161,Z1239,Z1239⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6234 u85 85),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u127 Z3250 127),(R Z7079 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4550 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1409,Z5484,Z1409,Z1409⟩,⟨(R (R Z2593 u82 82) u118 118),Z6566,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3465,(R Z7232 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z616 u108 108),Z4759,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5742 u96 96),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2841 127),Z6767,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R Z7422 u85 85),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z791 79),Z4982,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2121,(R Z6022 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4034,(R (R Z7789 u108 108) u118 118),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4108,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z5045,Z934,Z934⟩,⟨(R u46 (R u42 Z2148 42) 46),(R (R Z6094 u70 70) u118 118),(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨Z3110,(R Z6981 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4378 u90 90) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,(R (R Z5231 u84 84) u90 90),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6312 u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z496,Z4642,Z496,Z496⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5556 u90 90),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2660,(R (R Z6682 u108 108) u118 118),Z2660,Z2660⟩,⟨Z3543,(R (R Z7284 u82 82) u108 108),Z3543,Z3543⟩⟩,⟨⟨Z682,(R Z4855 u96 96),Z682,Z682⟩,⟨Z1922,Z5812,Z1922,Z1922⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6821,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3829,(R Z7626 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4160,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z5070 u84 84),Z979,Z979⟩,⟨(R Z2236 u108 108),(R Z6150 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4438,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R (R Z5267 u84 84) u96 96),Z1369,Z1369⟩,⟨(R u113 Z2526 113),Z6445,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7172 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z545 79),Z4704,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1659,Z5589,Z1659,Z1659⟩,⟨Z2700,(R Z6723 u70 70),Z2700,Z2700⟩,⟨Z3619,(R Z7330 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z744 79),(R Z4904 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1998 u40 40),Z5861,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6861 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3880,(R Z7673 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4212 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z5132,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u46 Z2300 46),(R Z6196 u82 82),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7053 u85 85),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4522 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,(R Z5304 u84 84),Z1397,Z1397⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R (R Z7199 u82 82) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z590,(R Z4740 u96 96),Z590,Z590⟩,⟨(R Z1787 u36 36),(R Z5721 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2777 u22 22),(R (R Z6749 u82 82) u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3670,Z7374,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),(R Z4934 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5982,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6899 u70 70) u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨(R Z3994 u90 90),(R Z7754 u108 108),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨Z149,(R Z4326 u96 96),Z149,Z149⟩,⟨Z1247,Z5168,Z1247,Z1247⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6248,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4598,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5509 u90 90),Z1413,Z1413⟩,⟨(R u49 Z2606 49),(R Z6583 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3493,(R Z7237 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4773 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z5747 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6777 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R Z7433 u85 85),Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5006 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6031 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z6927 u70 70) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4042,(R Z7806 u118 118),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨(R u42 Z2152 42),(R Z6104 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3119,(R (R Z6999 u70 70) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z213 1),(R Z4392 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R Z5238 u84 84),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6338 u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4678,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1553,(R Z5563 u90 90),Z1553,Z1553⟩,⟨(R Z2670 u36 36),(R Z6702 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3566,(R Z7291 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u94 Z709 94),Z4868,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1930,Z5823,Z1930,Z1930⟩,⟨(R u49 Z2921 49),(R Z6827 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3854,Z7643,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4174,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5102 u90 90),Z986,Z986⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4456,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z5281 u84 84),Z1376,Z1376⟩,⟨(R u113 Z2530 113),Z6456,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z7178 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),Z4714,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5621,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,Z7335,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z748 79),Z4912,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),Z5869,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u42 Z2968 42),(R Z6877 u108 108),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3886,(R Z7681 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4220 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1165 88),(R Z5143 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2339,(R Z6212 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z7063 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4536 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1401,(R Z5310 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R Z6550 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3427,(R Z7218 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨(R u100 Z1796 100),(R Z5727 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2808 63),(R Z6755 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R Z7389 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4968 u90 90) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5994,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3024 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4007 u96 96),(R (R Z7761 u108 108) u118 118),(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩,⟨⟨⟨Z162,Z4340,Z162,Z162⟩,⟨Z1259,Z5185,Z1259,Z1259⟩,⟨(R u46 Z2357 46),Z6258,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u127 Z3259 127),(R Z7105 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4606,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5519 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z7254 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),(R Z4780 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1894,(R Z5751 u96 96),Z1894,Z1894⟩,⟨Z2860,(R Z6783 u85 85),Z2860,Z2860⟩,⟨Z3793,Z7575,Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,(R Z6054 u70 70),Z2135,Z2135⟩,⟨Z3087,(R (R Z6943 u70 70) u85 85),Z3087,Z3087⟩,⟨Z4062,Z7816,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),Z5056,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2156 42),Z6120,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3123 u108 108),(R Z7006 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z249,(R Z4407 u90 90),Z249,Z249⟩,⟨(R Z1311 u30 30),(R (R Z5247 u84 84) u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R Z7158 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z513 15),Z4686,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5577 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z6711 u118 118),Z2678,Z2678⟩,⟨Z3591,(R Z7297 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),Z4874,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z5833,Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R Z6843 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3862,Z7649,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z5109 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2248,Z6166,Z2248,Z2248⟩,⟨(R u127 Z3166 127),(R Z7041 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4470 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z5287 u84 84),Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R Z6476 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z7185 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z574,Z4722,Z574,Z574⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6735,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7341 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z752 79),Z4917,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2010 104),(R Z5887 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u42 Z2981 42),(R (R Z6884 u70 70) u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z3943,Z7733,Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4238 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5147 u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2343 u110 110),(R Z6222 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3242 63),(R Z7069 u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z406,(R Z4542 u96 96),Z406,Z406⟩,⟨Z1405,(R Z5427 u90 90),Z1405,Z1405⟩,⟨(R u49 Z2551 49),Z6559,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R (R Z7225 u82 82) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z608,Z4750,Z608,Z608⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5731 u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6762 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7396,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z785 79),(R Z4976 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2083,(R Z6011 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4020,(R Z7768 u118 118),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4356,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1283 u90 90),Z5189,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u46 (R u42 Z2361 42) 46),Z6284,(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨Z3264,Z7112,Z3264,Z3264⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨(R Z1468 u30 30),(R (R Z5538 u90 90) u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2634 113),(R Z6656 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7260 u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z657 79),(R Z4817 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1906,Z5794,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),Z6806,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3800,(R Z7592 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R Z887 u22 22),Z5024,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z2140 42),(R Z6067 u70 70),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3094,(R (R Z6969 u70 70) u118 118),Z3094,Z3094⟩,⟨Z4086,(R Z7842 u118 118),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4100,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,Z5032,Z923,Z923⟩,⟨(R u42 Z2145 42),(R (R Z6084 u70 70) u108 108),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3101,(R (R Z6977 u70 70) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R Z188 u84 84),(R Z4371 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1291,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1291,Z1291⟩,⟨(R u46 (R u42 Z2366 42) 46),(R Z6304 u85 85),(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R u63 Z3269 63),Z7129,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u42 Z479 42),Z4634,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u94 Z1483 94),(R Z5553 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2652,(R Z6678 u108 108),Z2652,Z2652⟩,⟨Z3536,(R Z7271 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z671,(R Z4850 u96 96),Z671,Z671⟩,⟨Z1918,Z5809,Z1918,Z1918⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6817,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3823,(R Z7618 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5065 u84 84),Z973,Z973⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨(R u63 Z3136 63),(R Z7015 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4426 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1362,(R (R Z5264 u84 84) u96 96),Z1362,Z1362⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z7166 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z539 79),Z4695,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5584 u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u100 Z2687 100),(R Z6718 u70 70),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3616,Z7322,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),Z4897,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1951 104),Z5857,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2953 113),Z6855,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,Z7659,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,(R Z4202 u84 84),Z88,Z88⟩,⟨(R Z1046 u22 22),(R Z5114 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2258 42),(R Z6186 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3199 u30 30),(R Z7050 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z354,Z4502,Z354,Z354⟩,⟨Z1394,(R Z5301 u84 84),Z1394,Z1394⟩,⟨(R u113 Z2540 113),Z6491,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R Z7192 u82 82) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z586,(R Z4737 u90 90),Z586,Z586⟩,⟨(R Z1763 u106 106),(R Z5717 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2765,(R Z6746 u118 118),Z2765,Z2765⟩,⟨Z3663,(R Z7360 u118 118),Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4928 u84 84),Z758,Z758⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5968,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3013 u90 90),(R Z6893 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z3984 u84 84),Z7745,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4314 u90 90),Z141,Z141⟩,⟨Z1241,Z5162,Z1241,Z1241⟩,⟨(R u46 Z2350 46),(R Z6236 u85 85),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3251 127),(R Z7081 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4552 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,Z5486,Z1410,Z1410⟩,⟨Z2594,Z6567,Z2594,Z2594⟩,⟨Z3488,(R (R Z7233 u82 82) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z617 u108 108),Z4764,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5743 u96 96),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2846 127),Z6769,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7424 u85 85),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z793 79),Z4989,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2122,(R Z6024 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6919 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4036,(R Z7790 u108 108),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4110,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z939,Z5046,Z939,Z939⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6095 u70 70) u118 118),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3112,(R Z6993 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z201 1),(R Z4386 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R (R Z5232 u84 84) u90 90),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6316 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7135 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4646,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1536 94),(R Z5557 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2665,(R (R Z6684 u108 108) u118 118),Z2665,Z2665⟩,⟨Z3553,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u46 Z689 46),(R Z4856 u96 96),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1923,Z5813,Z1923,Z1923⟩,⟨Z2912,Z6823,Z2912,Z2912⟩,⟨Z3830,(R Z7630 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5071 u84 84),Z980,Z980⟩,⟨(R Z2237 u108 108),(R Z6151 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4440,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z5277 u84 84),Z1370,Z1370⟩,⟨(R u113 Z2527 113),Z6447,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z7173 u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),Z4708,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6725 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,Z7331,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z745 79),Z4906,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1999 u40 40),Z5864,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2961,Z6862,Z2961,Z2961⟩,⟨Z3881,Z7677,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4217 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R Z5139 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2303 46),(R Z6198 u82 82),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3233 63),Z7055,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4524 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z5307 u84 84),Z1398,Z1398⟩,⟨(R u49 Z2544 49),Z6540,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R (R Z7201 u82 82) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z591,Z4742,Z591,Z591⟩,⟨(R Z1788 u36 36),(R Z5722 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u22 22),(R Z6751 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3680,Z7376,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R Z4935 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5990,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6901 u70 70) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3998,(R Z7757 u118 118),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z152,Z4334,Z152,Z152⟩,⟨Z1248,Z5178,Z1248,Z1248⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6254,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u127 Z3255 127),Z7101,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4600,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R (R Z5510 u90 90) u96 96),Z1414,Z1414⟩,⟨(R u49 Z2608 49),(R Z6584 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7249 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z630 15),(R Z4775 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1873,(R Z5748 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z6778,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3769,(R (R Z7482 u85 85) u108 108),Z3769,Z3769⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5007 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z6034 u70 70) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6929 u70 70),Z3071,Z3071⟩,⟨Z4046,(R (R Z7810 u108 108) u118 118),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,Z5053,Z960,Z960⟩,⟨(R u46 (R u42 Z2153 42) 46),Z6106,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R Z3120 u108 108),(R Z7000 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4398 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,(R Z5243 u84 84),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6344 u85 85) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z7146,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4680,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5564 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u36 36),Z6706,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3572,(R (R Z7292 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4870,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1931,Z5824,Z1931,Z1931⟩,⟨(R u49 Z2927 49),Z6828,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3858,Z7644,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4176,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R (R Z5104 u90 90) u96 96),Z990,Z990⟩,⟨(R u42 Z2243 42),Z6160,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3163 127),(R Z7037 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4458,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R Z5282 u84 84),Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z7179 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6730 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3639,Z7337,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z749 79),Z4913,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2006 104),Z5870,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2972,(R Z6881 u118 118),Z2972,Z2972⟩,⟨(R Z3919 u90 90),(R Z7685 u118 118),(R Z3919 u90 90),(R Z3919 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4222 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u85 85),(R Z5144 u96 96),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2340,(R (R Z6214 u82 82) u108 108),Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z7065,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4537 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1402,(R Z5311 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2548 49),(R Z6551 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7221 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z602,Z4747,Z602,Z602⟩,⟨(R u100 Z1799 100),(R Z5728 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2811 63),(R Z6756 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,(R (R Z7390 u108 108) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z766 15),(R Z4970 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5998,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3025 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4008 u96 96),(R Z7762 u108 108),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4346,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨(R u46 Z2358 46),Z6270,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4607,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5520 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),Z6608,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R (R Z7255 u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1896,(R Z5752 u96 96),Z1896,Z1896⟩,⟨Z2870,(R Z6785 u85 85),Z2870,Z2870⟩,⟨Z3794,(R Z7576 u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6062 u70 70),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3091,(R Z6959 u70 70),Z3091,Z3091⟩,⟨(R Z4066 u90 90),(R Z7817 u118 118),(R Z4066 u90 90),(R Z4066 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4146 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5059 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3124,(R Z7010 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z262,(R Z4408 u90 90),Z262,Z262⟩,⟨(R Z1313 u30 30),(R Z5249 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2479 u40 40),Z6414,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,(R Z7161 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5580 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),(R Z6712 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3593,(R Z7299 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),Z4875,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u46 Z1941 46),Z5834,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u113 Z2943 113),Z6845,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R Z7650 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5110 u90 90),Z1037,Z1037⟩,⟨Z2249,Z6168,Z2249,Z2249⟩,⟨Z3175,(R Z7043 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),(R Z4472 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,(R Z5288 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2535 113),Z6482,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7186 u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z579,Z4726,Z579,Z579⟩,⟨Z1712,(R Z5659 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,Z7342,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z753 79),Z4918,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R Z5954 u70 70),Z2015,Z2015⟩,⟨(R u42 Z2984 42),(R Z6885 u70 70),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3974,(R Z7736 u108 108),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4239 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5157,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2344 u110 110),(R (R Z6226 u82 82) u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3247 63),(R Z7070 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4544 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R Z5460 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2569 113),(R Z6562 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7226 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z613 u108 108),(R Z4751 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5739 u96 96),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2834 127),(R Z6763 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7397 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z786 79),(R Z4977 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2084 42),(R Z6012 u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3049 127),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4026,(R Z7774 u118 118),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4358,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1285 u90 90),Z5192,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u46 Z2362 46),(R Z6286 u118 118),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u63 Z3265 63),(R Z7113 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z471,Z4616,Z471,Z471⟩,⟨(R Z1470 u30 30),(R (R Z5539 u90 90) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2635 113),Z6664,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R (R Z7263 u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z658 79),(R Z4822 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1907,Z5795,Z1907,Z1907⟩,⟨(R (R Z2884 u24 24) u40 40),Z6808,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3810,Z7594,Z3810,Z3810⟩⟩,⟨⟨Z888,Z5025,Z888,Z888⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6071 u70 70),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3095,(R Z6970 u70 70),Z3095,Z3095⟩,⟨Z4088,(R (R Z7846 u108 108) u118 118),Z4088,Z4088⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28870 ok28870)
