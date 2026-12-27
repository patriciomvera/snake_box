import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s20550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922186387510) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 123151745286190) (lf 1466419) (lf 1466419)) (node (lf 827459) (lf 765686708007419912) (lf 827459) (lf 827459)) (lf 3490079)) (node (node (lf 5033517067) (lf 981902379597906006) (lf 5033517067) (lf 5033517067)) (node (lf 9224227823600260169882) (lf 113263120072780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 8707800028486463782924) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 5838659591) (lf 13422395408) (lf 5838659591) (lf 5838659591)) (node (lf 1663051) (lf 1004417075240370184) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 846774594265645106) (lf 16577880279) (lf 16577880279)) (lf 3441023)) (node (node (lf 1319055) (lf 9150512885654113337368) (lf 1319055) (lf 1319055)) (node (lf 63228026216531) (lf 101162855161912) (lf 63228026216531) (lf 63228026216531)) (node (lf 115457138689183988937637950) (lf 909830486607085628) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 819744752848519196))) (node (node (node (lf 1597579) (lf 13423108160) (lf 1597579) (lf 1597579)) (node (lf 1387172460931514418) (lf 1135024762163740718) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1925283) (lf 8707773004689676255240) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 42333143965709) (lf 123156241973344) (lf 42333143965709) (lf 42333143965709)) (node (lf 532543) (lf 1117012567778066522) (lf 532543) (lf 532543)) (node (lf 62129722662989) (lf 828753595465138214) (lf 62129722662989) (lf 62129722662989)) (lf 3318163)) (node (node (lf 10330428900450345598984) (lf 981902372551442448) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173196812426) (lf 1004411577950584844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 113643749955258445145505848) (lf 1062947376379822130) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13086605328)) (node (node (lf 4362346513) (lf 1116978477548290076) (lf 4362346513) (lf 4362346513)) (node (lf 135804116066455) (lf 114355585286212) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067521) (lf 111058459639876) (lf 8658067521) (lf 8658067521)) (lf 981891931620196380))) (node (node (node (lf 2617319431) (lf 13423370316) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 1116992771199696950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15839592677) (lf 7305739392490930634764) (lf 15839592677) (lf 15839592677)) (lf 3375425)) (node (node (lf 113259295359110) (lf 927825091356721168) (lf 113259295359110) (lf 113259295359110)) (node (lf 1630403) (lf 1008926169741606988) (lf 1630403) (lf 1630403)) (node (lf 70926084186217) (lf 801734196724121642) (lf 70926084186217) (lf 70926084186217)) (lf 3309929)) (node (node (lf 6107389979) (lf 83567984361496) (lf 6107389979) (lf 6107389979)) (node (lf 114912858300615) (lf 91267250511910) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255135803) (lf 7453376419664914595896) (lf 8255135803) (lf 8255135803)) (lf 123158389325840)) (node (node (lf 15503646887) (lf 963880281889751068) (lf 15503646887) (lf 15503646887)) (node (lf 16846119115) (lf 1044957722384859206) (lf 16846119115) (lf 16846119115)) (node (lf 3260675) (lf 936859779073704010) (lf 3260675) (lf 3260675)) (lf 10939367470))) (node (node (node (lf 9739988966106397196292) (lf 13087146060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16711622809) (lf 13422690368) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 936825693676273676) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 12013723795) (lf 4295344144) (lf 12013723795) (lf 12013723795)) (node (lf 127008023060679) (lf 1008923971792142422) (lf 127008023060679) (lf 127008023060679)) (node (lf 137455464243378) (lf 93466273710122) (lf 137455464243378) (lf 137455464243378)) (lf 3277173)) (node (node (lf 12684894365) (lf 1116976278525181976) (lf 12684894365) (lf 12684894365)) (node (lf 44535523155985) (lf 122607492431922) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599021) (lf 1044936276405190712) (lf 16980599021) (lf 16980599021)) (lf 107212584878104)) (node (node (lf 1342130966965346314) (lf 8265105201110486532124) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 778327) (lf 129749620613202) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 129750157590616) (lf 3375377) (lf 3375377)) (lf 100066497396790)))) (node (node (node (node (lf 9518817189505810874372) (lf 109963646361658) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7717937171) (lf 13422395438) (lf 7717937171) (lf 7717937171)) (node (lf 13060808272824844976194) (lf 801715506368626696) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3227941)) (node (node (lf 13624254603) (lf 117660831318102) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311931) (lf 13422690380) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 1044912086343942156) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 12282175639) (lf 13422690320) (lf 12282175639) (lf 12282175639)) (node (lf 99740291233317385855918146) (lf 1044909887320743944) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577650871) (lf 97862038356018) (lf 16577650871) (lf 16577650871)) (lf 10939293712)) (node (node (lf 1826971) (lf 9150566928849641881624) (lf 1826971) (lf 1826971)) (node (lf 12470512453668972421186) (lf 891816085010505788) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105567) (lf 103361878310972) (lf 2105567) (lf 2105567)) (lf 89620667170844))) (node (node (node (lf 1089541) (lf 13086851136) (lf 1089541) (lf 1089541)) (node (lf 65424633258023) (lf 1117015860944044078) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 1062924286635638792) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 10537246853) (lf 1135030262339436640) (lf 10537246853) (lf 10537246853)) (node (lf 1564859) (lf 1135030264822464608) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 846767997195878438) (lf 16980484331) (lf 16980484331)) (lf 3473761)) (node (node (lf 12416393367) (lf 123152819290128) (lf 12416393367) (lf 12416393367)) (node (lf 44535388921869) (lf 1044957718492545036) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200477928) (lf 846777890518827064) (lf 140754200477928) (lf 140754200477928)) (lf 10939269136)) (node (node (lf 15100813465) (lf 900822190524940316) (lf 15100813465) (lf 15100813465)) (node (lf 1108007568553853078) (lf 6376063044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 114356994572356) (lf 8657969249) (lf 8657969249)) (lf 107212853608476))) (node (node (node (lf 10134560903) (lf 13423370352) (lf 10134560903) (lf 10134560903)) (node (lf 3825655833) (lf 102259682181178) (lf 3825655833) (lf 3825655833)) (node (lf 7449927751) (lf 8707691942095406694412) (lf 7449927751) (lf 7449927751)) (lf 3506497)) (node (node (lf 10035389073414974177288) (lf 83570400100368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11953940561512599404548) (lf 136347495825484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577380161132323242064) (lf 828755794488393770) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244397)) (node (node (lf 12550627467) (lf 1116976278525034520) (lf 12550627467) (lf 12550627467)) (node (lf 114912858267791) (lf 93464864260138) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315739) (lf 7674755362948341383224) (lf 16846315739) (lf 16846315739)) (lf 138549404860432)) (node (node (lf 1908903) (lf 1117002669220626460) (lf 1908903) (lf 1908903)) (node (lf 16980386011) (lf 111057050419274) (lf 16980386011) (lf 16980386011)) (node (lf 3326211) (lf 1062960569982320714) (lf 3326211) (lf 3326211)) (lf 119857706909742))) (node (node (node (lf 1188963496839159814) (lf 138551552344140) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 67623924949035) (lf 117653516156992) (lf 67623924949035) (lf 67623924949035)) (node (lf 1621361844068098148) (lf 1062926485121695756) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3195211)) (node (node (lf 1286291) (lf 117653515911184) (lf 1286291) (lf 1286291)) (node (lf 7896134315035445444742) (lf 1117015860944175200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389566565) (lf 7305739413381651562546) (lf 8389566565) (lf 8389566565)) (lf 3449251)) (node (node (lf 1548445) (lf 1117002668952191000) (lf 1548445) (lf 1548445)) (node (lf 62128917192781) (lf 97864320278578) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484285) (lf 936852081955340348) (lf 16980484285) (lf 16980484285)) (lf 981874339165716504)) (node (node (lf 1548459) (lf 100063074762798) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 127558314950744) (lf 1827031) (lf 1827031)) (lf 3391763) (lf 100066497495094)))) (node (node (node (node (lf 1335429) (lf 963877535123947578) (lf 1335429) (lf 1335429)) (node (lf 1089971177395601554) (lf 123151745384494) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1876163) (lf 828737104132898824) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 13624369291) (lf 1008926174237950042) (lf 13624369291) (lf 13624369291)) (node (lf 4362575901) (lf 1008919579651211342) (lf 4362575901) (lf 4362575901)) (node (lf 15906726059) (lf 1044912087149379596) (lf 15906726059) (lf 15906726059)) (lf 3277145)) (node (node (lf 12282159239) (lf 117653516156944) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 122604674252808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926621122649) (lf 891810590539431986) (lf 70926621122649) (lf 70926621122649)) (lf 119857706909763)) (node (node (lf 8191210140627507527822) (lf 837755296490569756) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1761367) (lf 1044957721713770556) (lf 1761367) (lf 1761367)) (node (lf 2056415) (lf 108857557303364) (lf 2056415) (lf 2056415)) (lf 89620667269148))) (node (node (node (lf 106501) (lf 123156241842240) (lf 106501) (lf 106501)) (node (lf 93696104730989123407757334) (lf 1135043453861691438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 860261) (lf 6936777489418304241676) (lf 860261) (lf 860261)) (lf 3424567)) (node (node (lf 1140973575) (lf 138549404860528) (lf 1140973575) (lf 1140973575)) (node (lf 96718788228421268288241696) (lf 981897974504865868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211051) (lf 91267250290726) (lf 7584211051) (lf 7584211051)) (lf 3162467)) (node (node (lf 12416393353) (lf 702645109048705048) (lf 12416393353) (lf 12416393353)) (node (lf 59928820162629) (lf 1004400584578973734) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153058410315186360) (lf 891813885987291192) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13086851088)) (node (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 129749620613188) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050849) (lf 127550328864836) (lf 17249050849) (lf 17249050849)) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 113260637044812) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136281) (lf 109963645648954) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040927463) (lf 7453331359479384997900) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 1204243) (lf 837755296490422288) (lf 1204243) (lf 1204243)) (node (lf 12027736550504854511682) (lf 981897975981359182) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 828755795830571050) (lf 7852679251) (lf 7852679251)) (lf 3375473)) (node (node (lf 1279039888305635340) (lf 819738700165857304) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846119099) (lf 909828287583830072) (lf 16846119099) (lf 16846119099)) (lf 819744752580083736)) (node (node (lf 1908921) (lf 981870486714155036) (lf 1908921) (lf 1908921)) (node (lf 2072801) (lf 111058459811914) (lf 2072801) (lf 2072801)) (node (lf 3227913) (lf 1044949469739286608) (lf 3227913) (lf 3227913)) (lf 123158389325870))) (node (node (node (lf 10268778629) (lf 1008919577168183374) (lf 10268778629) (lf 10268778629)) (node (lf 103916399648939) (lf 136347495530560) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904835899593) (lf 891789699818504204) (lf 136904835899593) (lf 136904835899593)) (lf 3359055)) (node (node (lf 1286277) (lf 136347495284752) (lf 1286277) (lf 1286277)) (node (lf 128107132035271) (lf 1004393985495842824) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147479) (lf 8560118010396182773810) (lf 8121147479) (lf 8121147479)) (lf 3375485)) (node (node (lf 221207) (lf 981868287690899480) (lf 221207) (lf 221207)) (node (lf 12396716473473078771788) (lf 1004406083345154104) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1056863) (lf 1062952873400762428) (lf 1056863) (lf 1056863)) (lf 89620399128600)) (node (node (lf 1548429) (lf 102262098051118) (lf 1548429) (lf 1548429)) (node (lf 12987084341976450662432) (lf 1062977070374420584) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3375389) (lf 963877534855512118)))) (node (node (node (node (lf 1335431) (lf 102265521045562) (lf 1335431) (lf 1335431)) (node (lf 958515) (lf 1008919572671741998) (lf 958515) (lf 958515)) (node (lf 1892547) (lf 936823494653018120) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 15944059559947) (lf 1117012565295038554) (lf 15944059559947) (lf 15944059559947)) (node (lf 12685107357) (lf 1117010368754810966) (lf 12685107357) (lf 12685107357)) (node (lf 9224444023324234301610) (lf 6789203551122010554406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1253401) (lf 963883575726948368) (lf 1253401) (lf 1253401)) (node (lf 129207314768011) (lf 1004403881369075724) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500640313) (lf 1062947375842787378) (lf 66527500640313) (lf 66527500640313)) (lf 89620398407696)) (node (node (lf 6509830173) (lf 927827290380156956) (lf 6509830173) (lf 6509830173)) (node (lf 48934106488855) (lf 108858027065412) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445859000902036996286) (lf 111056177938500) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 927848736091652124))) (node (node (node (lf 1122437) (lf 136350381572160) (lf 1122437) (lf 1122437)) (node (lf 135801968418983) (lf 109963377213494) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 8707664920497642422284) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 5301723143) (lf 83565970915344) (lf 5301723143) (lf 5301723143)) (node (lf 565315) (lf 981902372551442508) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 1044926380800540710) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 3959660571) (lf 8264843990133075312664) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 1004413778718703654) (lf 1695823) (lf 1695823)) (node (lf 8389615707) (lf 101160975892536) (lf 8389615707) (lf 8389615707)) (lf 117660831105040)) (node (node (lf 56628540203047) (lf 85769423683612) (lf 56628540203047) (lf 56628540203047)) (node (lf 67626072694811) (lf 14966227012) (lf 67626072694811) (lf 67626072694811)) (node (lf 3187075) (lf 127551134302276) (lf 3187075) (lf 3187075)) (lf 10939269166))) (node (node (node (lf 7305658333200028598407) (lf 119859854393420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023577) (lf 8265105217603160948794) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 8707709956493916209164) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 10109185075051814371347) (lf 1008892084880637968) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 98531217821735768159698950) (lf 9150593980134220103758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255332403) (lf 1044928579018194986) (lf 8255332403) (lf 8255332403)) (lf 3482023)) (node (node (lf 1279055281669775372) (lf 83567984508952) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 8781650092016033906830) (lf 1004406082942500914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 114852675792889672658419772) (lf 8707800052675719594040) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 107212584779800)) (node (node (lf 1400875) (lf 1134992876326453276) (lf 1400875) (lf 1400875)) (node (lf 138553499271324) (lf 1062963868517261392) (lf 138553499271324) (lf 138553499271324)) (node (lf 3195149) (lf 1044949470544724048) (lf 3195149) (lf 3195149)) (lf 138549404860462))) (node (node (node (lf 1812045835) (lf 1117005970372755534) (lf 1812045835) (lf 1812045835)) (node (lf 7010609527555859234970) (lf 1117010363385823296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117020816129425608) (lf 8707773006888699510796) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539279)) (node (node (lf 1677910023) (lf 5100797968) (lf 1677910023) (lf 1677910023)) (node (lf 114362699792520) (lf 122604673859592) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712130803) (lf 7305757427780161077298) (lf 16712130803) (lf 16712130803)) (lf 3539325)) (node (node (lf 778263) (lf 1134990677303197720) (lf 778263) (lf 778263)) (node (lf 123159329751240) (lf 122607895199800) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007679) (lf 891816088097570876) (lf 1007679) (lf 1007679)) (lf 1134996726496591896)) (node (node (lf 25841409253391) (lf 5100797998) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206689) (lf 129757338304620) (lf 15101206689) (lf 15101206689)) (lf 3522845) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90119) (lf 1135007172595253302) (lf 90119) (lf 90119)) (node (lf 3959873587) (lf 7516717102) (lf 3959873587) (lf 3959873587)) (node (lf 876647) (lf 6789203534629336137736) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 9597722763) (lf 1008923975214694486) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 117661166649420) (lf 1548349) (lf 1548349)) (node (lf 7449960523) (lf 936825696092291084) (lf 7449960523) (lf 7449960523)) (lf 3227987)) (node (node (lf 5838921751) (lf 113263120072720) (lf 5838921751) (lf 5838921751)) (node (lf 50033081294923) (lf 74773166702600) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880247) (lf 891810587452407858) (lf 16577880247) (lf 16577880247)) (lf 3473791)) (node (node (lf 1564833) (lf 8265105198911463276568) (lf 1564833) (lf 1564833)) (node (lf 50033618214931) (lf 122607895478328) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105595) (lf 936852082492309564) (lf 2105595) (lf 2105595)) (lf 878301993364799516))) (node (node (node (lf 1335443) (lf 13423370304) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 1008926169741606958) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 936823497069035528) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 9887797105876965343236) (lf 123158389456992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 516155) (lf 1135026966287581274) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 828753596807315494) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 10330573028833030774806) (lf 1008923970718318608) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8634058124478159274122) (lf 76972189958156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 113643749955257345633878072) (lf 846777889579302968) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 100066497314832)) (node (node (lf 6509830161) (lf 1134992876326207516) (lf 6509830161) (lf 6509830161)) (node (lf 135254830145734) (lf 122609505796164) (lf 135254830145734) (lf 135254830145734)) (node (lf 8658034801) (lf 114355115524164) (lf 8658034801) (lf 8658034801)) (lf 1008895937198424092))) (node (node (node (lf 4764803079) (lf 117661167542358) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 8265069186607118663734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 7453313345080875483148) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 9346855575561) (lf 963853888912556048) (lf 9346855575561) (lf 9346855575561)) (node (lf 1663171) (lf 1117012562409111628) (lf 1663171) (lf 1663171)) (node (lf 62129722695761) (lf 801734198066298922) (lf 62129722695761) (lf 62129722695761)) (lf 3342697)) (node (node (lf 85232590957988797898440714) (lf 963853888912736280) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 131405666967755) (lf 122606687518758) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980599027) (lf 7674737348549831868472) (lf 16980599027) (lf 16980599027)) (lf 10939662352)) (node (node (lf 1035927981061849222) (lf 981894680399265820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504347) (lf 1062972120894373958) (lf 14698504347) (lf 14698504347)) (node (lf 3285391) (lf 8707800062571324244042) (lf 3285391) (lf 3285391)) (lf 13086851118))) (node (node (node (lf 9739988966106397196292) (lf 136350381572172) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136351858475160) (lf 136352864600128) (lf 136351858475160) (lf 136351858475160)) (node (lf 66528037642341) (lf 76971317428236) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 12013756563) (lf 13422149648) (lf 12013756563) (lf 12013756563)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389566579) (lf 1044928579823796266) (lf 8389566579) (lf 8389566579)) (lf 3252619)) (node (node (lf 1319069) (lf 109961363947544) (lf 1319069) (lf 1319069)) (node (lf 62128917192783) (lf 1004411580500721714) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980598973) (lf 1062950674914705464) (lf 16980598973) (lf 16980598973)) (lf 927848735823216664)) (node (node (lf 12550758539) (lf 1008892085954936860) (lf 12550758539) (lf 12550758539)) (node (lf 778319) (lf 129757338239058) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1062977063193772136) (lf 3457297) (lf 3457297)) (lf 107214598045750)))) (node (node (node (node (lf 1106053) (lf 102265520750650) (lf 1106053) (lf 1106053)) (node (lf 63225878437907) (lf 123158724870190) (lf 63225878437907) (lf 63225878437907)) (node (lf 1892581) (lf 801715508247674888) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 11476787339) (lf 1117010366271782998) (lf 11476787339) (lf 11476787339)) (node (lf 4094124061) (lf 136352864600140) (lf 4094124061) (lf 4094124061)) (node (lf 16040960235) (lf 1062926485121859596) (lf 16040960235) (lf 16040960235)) (lf 3490135)) (node (node (lf 14429659287) (lf 136352864600080) (lf 14429659287) (lf 14429659287)) (node (lf 99739700883462732043010058) (lf 1044957718224109576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150697582724241866934) (lf 97862441009202) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939293760)) (node (node (lf 1237135) (lf 1008889886931681304) (lf 1237135) (lf 1237135)) (node (lf 12470404365078690807826) (lf 103360469024828) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105535) (lf 103361878360124) (lf 2105535) (lf 2105535)) (lf 107212853215260))) (node (node (node (lf 872488965) (lf 113260637044800) (lf 872488965) (lf 872488965)) (node (lf 65424633159703) (lf 1135030259721961518) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315726437) (lf 6936723446222775697420) (lf 7315726437) (lf 7315726437)) (lf 3424565)) (node (node (lf 85771370446980) (lf 1135030264486920288) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564855) (lf 138551887888496) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 891803990382641190) (lf 16980484325) (lf 16980484325)) (lf 3490145)) (node (node (lf 101715094462601) (lf 1117015860944044048) (lf 101715094462601) (lf 101715094462601)) (node (lf 59928551710789) (lf 76973599350796) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153058410315186360) (lf 846777890921480248) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13086752784)) (node (node (lf 123156108116120) (lf 837755297698627612) (lf 123156108116120) (lf 123156108116120)) (node (lf 66526963769431) (lf 14965997636) (lf 66526963769431) (lf 66526963769431)) (node (lf 8657969217) (lf 5906251844) (lf 8657969217) (lf 8657969217)) (lf 1116982328255512604))) (node (node (node (lf 11208302727) (lf 136352864952440) (lf 11208302727) (lf 11208302727)) (node (lf 8120639543) (lf 1008908577555349562) (lf 8120639543) (lf 8120639543)) (node (lf 7986798663) (lf 828739305035202572) (lf 7986798663) (lf 7986798663)) (lf 3522881)) (node (node (lf 10035389081661512728588) (lf 1116976278524854288) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1459221259480481796) (lf 8265105228598277226574) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323209296) (lf 7305739408983605051434) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309933)) (node (node (lf 14698373275) (lf 1134990677302951960) (lf 14698373275) (lf 14698373275)) (node (lf 131405666967695) (lf 122606955561002) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315707) (lf 909828285302128696) (lf 16846315707) (lf 16846315707)) (lf 878287699444989976)) (node (node (lf 12416508041) (lf 1135017067730141212) (lf 12416508041) (lf 12416508041)) (node (lf 15101288605) (lf 122609103159370) (lf 15101288605) (lf 15101288605)) (node (lf 3350935) (lf 111058459754570) (lf 3350935) (lf 3350935)) (lf 119859854393390))) (node (node (node (lf 1188963496839159812) (lf 963883583041880142) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 67623924883483) (lf 119852807848000) (lf 67623924883483) (lf 67623924883483)) (node (lf 136904835915977) (lf 76973599129612) (lf 136904835915977) (lf 136904835915977)) (lf 3244363)) (node (node (lf 10537345157) (lf 119852807602192) (lf 10537345157) (lf 10537345157)) (node (lf 8486430125394151096454) (lf 122606687084582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724936103172250681444) (lf 7453313365971596410930) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539321)) (node (node (lf 270363) (lf 1135017067461705752) (lf 270363) (lf 270363)) (node (lf 53331750395921) (lf 122607492825138) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153060609606910140) (lf 103359596494908) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 981891931351760920)) (node (node (lf 1400973) (lf 102258876825646) (lf 1400973) (lf 1400973)) (node (lf 1827023) (lf 7785406552) (lf 1827023) (lf 1827023)) (lf 3424537) (lf 107214598144054)))) (node (node (node (node (lf 1597573) (lf 981891933633462330) (lf 1597573) (lf 1597573)) (node (lf 1089973376418857106) (lf 7516815406) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876131) (lf 828737106011947016) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 13624500363) (lf 1008926176385433690) (lf 13624500363) (lf 13624500363)) (node (lf 8389140541) (lf 113263120351310) (lf 8389140541) (lf 8389140541)) (node (lf 16040943819) (lf 1062926485658894348) (lf 16040943819) (lf 16040943819)) (lf 3293529)) (node (node (lf 14429642887) (lf 123151745384464) (lf 14429642887) (lf 14429642887)) (node (lf 129207314800843) (lf 1004393985764278284) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528306077785) (lf 909824989048946738) (lf 66528306077785) (lf 66528306077785)) (lf 123156241842243)) (node (node (lf 2214830105) (lf 85766202310684) (lf 2214830105) (lf 2214830105)) (node (lf 48934106587207) (lf 105015977869372) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023663) (lf 1062958370958917700) (lf 2023663) (lf 2023663)) (lf 85767007789084))) (node (node (node (lf 4630618117) (lf 123158389325888) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 109963377115190) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 801717704049704972) (lf 7852630117) (lf 7852630117)) (lf 3473719)) (node (node (lf 3154255887) (lf 1135043456478969976) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705601568) (lf 1008919572671742028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 891803991590617126) (lf 7584211047) (lf 7584211047)) (lf 3195235)) (node (node (lf 828750302635278472) (lf 900805697581842456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 44535388872717) (lf 1004403883113906214) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754200363192) (lf 909828284765208632) (lf 140754200363192) (lf 140754200363192)) (lf 113260637044752)) (node (node (lf 19596607492) (lf 109961632284700) (lf 19596607492) (lf 19596607492)) (node (lf 1549304248956297302) (lf 129757338239044) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17249018081) (lf 129749620555844) (lf 17249018081) (lf 17249018081)) (lf 100066497314862))) (node (node (node (lf 11208417415) (lf 113262784528460) (lf 11208417415) (lf 11208417415)) (node (lf 4362543129) (lf 1008916280176803898) (lf 4362543129) (lf 4362543129)) (node (lf 16577798375) (lf 7674692288364302270476) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 5570224147) (lf 85766202163216) (lf 5570224147) (lf 5570224147)) (node (lf 12027664488512300269574) (lf 9150566958536455831630) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 828755797709619242) (lf 7852679219) (lf 7852679219)) (lf 3408241)) (node (node (lf 1279055281669775386) (lf 9150404799263056248856) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 8191291231262545068174) (lf 122606955954218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072701) (lf 936849883066400824) (lf 2072701) (lf 2072701)) (lf 878301993096364056)) (node (node (lf 1908873) (lf 1008892084881031196) (lf 1908873) (lf 1908873)) (node (lf 1843357) (lf 122609103437898) (lf 1843357) (lf 1843357)) (node (lf 3293449) (lf 1062963868517204048) (lf 3293449) (lf 3293449)) (lf 10939662382))) (node (node (node (lf 13490135177) (lf 1008919579315667022) (lf 13490135177) (lf 13490135177)) (node (lf 103916399648923) (lf 138546787221568) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712016101) (lf 7674755338759085572108) (lf 16712016101) (lf 16712016101)) (lf 3408207)) (node (node (lf 85772108710020) (lf 138546786975760) (lf 85772108710020) (lf 85772108710020)) (node (lf 114912455614601) (lf 1004400582565707784) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147447) (lf 8707691962986127622194) (lf 8121147447) (lf 8121147447)) (lf 3391869)) (node (node (lf 221199) (lf 1008889885857775640) (lf 221199) (lf 221199)) (node (lf 12396644407632502292496) (lf 122607895085112) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007735) (lf 103361878196284) (lf 1007735) (lf 1007735)) (lf 107212585173016)) (node (node (lf 1941693) (lf 1116994970222805038) (lf 1941693) (lf 1941693)) (node (lf 12987084341976450596896) (lf 127551134302303) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3391773) (lf 981884785264377910)))) (node (node (node (node (lf 1597575) (lf 1116994973108994106) (lf 1597575) (lf 1597575)) (node (lf 499769) (lf 1135020364117164078) (lf 499769) (lf 499769)) (node (lf 1892515) (lf 74772696825864) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 42332338626571) (lf 1117012567442522202) (lf 42332338626571) (lf 42332338626571)) (node (lf 16980091067) (lf 1135024767264325718) (lf 16980091067) (lf 16980091067)) (node (lf 1941613) (lf 6936777503711955402790) (lf 1941613) (lf 1941613)) (lf 3473755)) (node (node (lf 48929945346057) (lf 981897974504865808) (lf 48929945346057) (lf 48929945346057)) (node (lf 1053962173398212802) (lf 1004406080392364044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 113643749955258445950943288) (lf 97864320221234) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620666875920)) (node (node (lf 2214797329) (lf 963856087935991836) (lf 2214797329) (lf 2214797329)) (node (lf 65426915254295) (lf 122608834625604) (lf 65426915254295) (lf 65426915254295)) (node (lf 8658067577) (lf 111056580591684) (lf 8658067577) (lf 8658067577)) (lf 963859940924637212))) (node (node (node (lf 1155205) (lf 136352529055808) (lf 1155205) (lf 1155205)) (node (lf 7010591510958326464662) (lf 1008916279908368438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 958565) (lf 801717707270930444) (lf 958565) (lf 958565)) (lf 3440955)) (node (node (lf 5301985295) (lf 837753097467133968) (lf 5301985295) (lf 5301985295)) (node (lf 581699) (lf 1008923970718318668) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 1062940779310055462) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 6107144219) (lf 9150287705672744402968) (lf 6107144219) (lf 6107144219)) (node (lf 44535523139655) (lf 122606687240230) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615675) (lf 1044936275599589432) (lf 8389615675) (lf 8389615675)) (lf 119857706909712)) (node (node (lf 1324114368627269638) (lf 1116978477548437532) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12765570287405265141786) (lf 1004413780866187334) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 129750157590596) (lf 3195139) (lf 3195139)) (lf 4496818222))) (node (node (node (lf 1122313) (lf 123156241842252) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 13422395456) (lf 12416639129) (lf 12416639129)) (node (lf 15503777959) (lf 846753703544717324) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 1237139) (lf 85769423388688) (lf 1237139) (lf 1237139)) (node (lf 118211393167559) (lf 9298167932724164952142) (lf 118211393167559) (lf 118211393167559)) (node (lf 7718199347) (lf 93466273546282) (lf 7718199347) (lf 7718199347)) (lf 3506545)) (node (node (lf 10537361549) (lf 963853888912883736) (lf 10537361549) (lf 10537361549)) (node (lf 1712209) (lf 97861098790962) (lf 1712209) (lf 1712209)) (node (lf 14020102025499227619388) (lf 936849885348102200) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 109964250251288)) (node (node (lf 32438747488267) (lf 8043708243428550230044) (lf 32438747488267) (lf 32438747488267)) (node (lf 1826911) (lf 6376063058) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1062963869054238800) (lf 3244301) (lf 3244301)) (lf 138551552344110))) (node (node (node (lf 2885787659) (lf 1135020366734786638) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150620029098) (lf 1117015860944044096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 909804098328018956) (lf 1925227) (lf 1925227)) (lf 3211601)) (node (node (lf 3691192343) (lf 123151745286160) (lf 3691192343) (lf 3691192343)) (node (lf 127556839325832) (lf 1004411577682149384) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712130791) (lf 7453331380370105925682) (lf 16712130791) (lf 16712130791)) (lf 3359103)) (node (node (lf 86441664369572614215221262) (lf 8043708241229526974488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027440328) (lf 122607895248952) (lf 14027440328) (lf 14027440328)) (node (lf 974959) (lf 909830484325384252) (lf 974959) (lf 974959)) (lf 1135014318682636312)) (node (node (lf 61026049810471) (lf 113254932676654) (lf 61026049810471) (lf 61026049810471)) (node (lf 1153045214564843680) (lf 630578719186059272) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359007) (lf 100066497790006))))) (node (node (node (node (node (lf 155655) (lf 1135014320695902262) (lf 155655) (lf 155655)) (node (lf 3691405331) (lf 136347495432238) (lf 3691405331) (lf 3691405331)) (node (lf 843843) (lf 6936777487219280986120) (lf 843843) (lf 843843)) (lf 3178789)) (node (node (lf 10403029131) (lf 1008923977362178134) (lf 10403029131) (lf 10403029131)) (node (lf 4362575931) (lf 119860189937740) (lf 4362575931) (lf 4362575931)) (node (lf 8255266891) (lf 1062926485121810444) (lf 8255266891) (lf 8255266891)) (lf 3277139)) (node (node (lf 10268893331) (lf 119860189937680) (lf 10268893331) (lf 10268893331)) (node (lf 58829979639883) (lf 122604673974280) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781975) (lf 909824986230325298) (lf 16577781975) (lf 16577781975)) (lf 3506559)) (node (node (lf 1269911) (lf 963853890657894424) (lf 1269911) (lf 1269911)) (node (lf 63227757748243) (lf 103360468910140) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105591) (lf 8707800054874742849596) (lf 2105591) (lf 2105591)) (lf 837759151358033948))) (node (node (node (lf 1597587) (lf 10939367488) (lf 1597587) (lf 1597587)) (node (lf 31339772698647) (lf 119854284357678) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990819) (lf 74774576037896) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 9887797112474035109892) (lf 1117015863829921888) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516151) (lf 123158725001312) (lf 516151) (lf 516151)) (node (lf 13429734148749317144652) (lf 828753598686363686) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408225)) (node (node (lf 84628054252200188107210760) (lf 117655261069328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535388921925) (lf 76972190007308) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905775456441) (lf 7453331383668640809016) (lf 136905775456441) (lf 136905775456441)) (lf 107214597963792)) (node (node (lf 6510092321) (lf 819740899189112860) (lf 6510092321) (lf 6510092321)) (node (lf 122060220711062) (lf 6376013892) (lf 122060220711062) (lf 122060220711062)) (node (lf 8658034785) (lf 1044949469739221060) (lf 8658034785) (lf 8658034785)) (lf 1008913529384468508))) (node (node (node (lf 4765048839) (lf 123158725419104) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 7674674273965792755724) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 18143082815497) (lf 981868287690473488) (lf 18143082815497) (lf 18143082815497)) (node (lf 1459221259950268482) (lf 123152819290188) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 111225898279995991999184976) (lf 8560090984400371990570) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178861)) (node (node (lf 12550643867) (lf 1008889885857529880) (lf 12550643867) (lf 12550643867)) (node (lf 114912858300559) (lf 1004403883382341674) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980599019) (lf 891813887195267128) (lf 16980599019) (lf 16980599019)) (lf 13087146000)) (node (node (lf 1515687) (lf 1008916278163537948) (lf 1515687) (lf 1515687)) (node (lf 1126021967331803290) (lf 108859436556358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 1062960569982271562) (lf 3293443) (lf 3293443)) (lf 113262784528430))) (node (node (node (lf 1188959098322862084) (lf 136352529055820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1531963) (lf 138551887888448) (lf 1531963) (lf 1531963)) (node (lf 1621357445551800420) (lf 76971720081420) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342663)) (node (node (lf 10537345171) (lf 5100650512) (lf 10537345171) (lf 10537345171)) (node (lf 118211393151111) (lf 9298167937122211463254) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389599349) (lf 6936804531906789441586) (lf 8389599349) (lf 8389599349)) (lf 3408249)) (node (node (lf 12684861581) (lf 963880281621315608) (lf 12684861581) (lf 12684861581)) (node (lf 53331750412305) (lf 122607492546610) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249050861) (lf 891816085010546748) (lf 17249050861) (lf 17249050861)) (lf 963859940656201752)) (node (node (lf 15772115115) (lf 100059853537326) (lf 15772115115) (lf 15772115115)) (node (lf 1843423) (lf 7785406546) (lf 1843423) (lf 1843423)) (lf 3490065) (lf 109963377926198)))) (node (node (node (node (lf 1138821) (lf 927843788759089210) (lf 1138821) (lf 1138821)) (node (lf 133603213631667) (lf 138551887888430) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925349) (lf 6936804508817045258248) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 13624270987) (lf 1117010368419266646) (lf 13624270987) (lf 13624270987)) (node (lf 8389107771) (lf 138551887888460) (lf 8389107771) (lf 8389107771)) (node (lf 16846266603) (lf 76973599293452) (lf 16846266603) (lf 16846266603)) (lf 3178841)) (node (node (lf 12282159251) (lf 138551887888400) (lf 12282159251) (lf 12282159251)) (node (lf 99740291179273090748661770) (lf 1062924286098661384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 1044932977064706098) (lf 2039929) (lf 2039929)) (lf 10939367491)) (node (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 12470512451469747699730) (lf 103360469073980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056439) (lf 1044938475428446268) (lf 2056439) (lf 2056439)) (lf 109962102800412))) (node (node (node (lf 73733) (lf 117658683621440) (lf 73733) (lf 73733)) (node (lf 93694038668630720082395158) (lf 136347495825454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852597349) (lf 747674508521160716) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 1171471) (lf 136350381572208) (lf 1171471) (lf 1171471)) (node (lf 11806208975238779568160) (lf 1135043458961997944) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138554371817700) (lf 909818389160558630) (lf 138554371817700) (lf 138554371817700)) (lf 3514795)) (node (node (lf 10805780617) (lf 136347495825424) (lf 10805780617) (lf 10805780617)) (node (lf 42336231399437) (lf 122604942688268) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200477880) (lf 8707709980683172020280) (lf 140754200477880) (lf 140754200477880)) (lf 13423370256)) (node (node (lf 1368227) (lf 8264979100320919928860) (lf 1368227) (lf 1368227)) (node (lf 53332287348761) (lf 127550328922180) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657838145) (lf 129749620506692) (lf 8657838145) (lf 8657838145)) (lf 1116999920441557020))) (node (node (node (lf 13355786375) (lf 136352865214584) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 102262098100282) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986798631) (lf 846753700323491852) (lf 7986798631) (lf 7986798631)) (lf 3547567)) (node (node (lf 10035389081661512728584) (lf 1134990677302771728) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11953940561512599404548) (lf 963883577471844430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577380161132188991568) (lf 7453313361573549899818) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342701)) (node (node (lf 1286173) (lf 819738699360550936) (lf 1286173) (lf 1286173)) (node (lf 131405532717255) (lf 1004411579963850794) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250203) (lf 909828285704781880) (lf 16846250203) (lf 16846250203)) (lf 89620398587928)) (node (node (lf 15637880999) (lf 927827290380402716) (lf 15637880999) (lf 15637880999)) (node (lf 2072795) (lf 1044946171204460618) (lf 2072795) (lf 2072795)) (node (lf 3178761) (lf 8707908148962381332554) (lf 3178761) (lf 3178761)) (lf 123156241842222))) (node (node (node (lf 10268778631) (lf 981897979403911246) (lf 10268778631) (lf 10268778631)) (node (lf 94905178124558541550665754) (lf 123151745384512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16712016103) (lf 7453376395475658784780) (lf 16712016103) (lf 16712016103)) (lf 3293515)) (node (node (lf 1286297) (lf 123151745138704) (lf 1286297) (lf 1286297)) (node (lf 8486466154191170060422) (lf 630578720997998600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023543) (lf 828760193474428978) (lf 2023543) (lf 2023543)) (lf 3187075)) (node (node (lf 270351) (lf 927825091357147160) (lf 270351) (lf 270351)) (node (lf 62127843418129) (lf 860290895269298232) (lf 62127843418129) (lf 62127843418129)) (node (lf 1056887) (lf 103359999148092) (lf 1056887) (lf 1056887)) (lf 1008895936929988632)) (node (node (lf 1941675) (lf 102259682132014) (lf 1941675) (lf 1941675)) (node (lf 1843297) (lf 14966227032) (lf 1843297) (lf 1843297)) (lf 3490073) (lf 927841589735833654)))) (node (node (node (node (lf 1138823) (lf 1008908582051905594) (lf 1138823) (lf 1138823)) (node (lf 466995) (lf 136347495530542) (lf 466995) (lf 466995)) (node (lf 1925351) (lf 846751501300236296) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 7453250302387237781643) (lf 119857707090010) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723839311901) (lf 1008923977697722454) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 765703200681836582) (lf 16846250187) (lf 16846250187)) (lf 3342681)) (node (node (lf 14429905047) (lf 7516815376) (lf 14429905047) (lf 14429905047)) (node (lf 120410416439435) (lf 1004400582834143244) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306077753) (lf 936846586813218866) (lf 66528306077753) (lf 66528306077753)) (lf 10939662403)) (node (node (lf 2214830097) (lf 109961632137244) (lf 2214830097) (lf 2214830097)) (node (lf 65426915254355) (lf 103361878417468) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023647) (lf 108859436351556) (lf 2023647) (lf 2023647)) (lf 107212853313564))) (node (node (node (lf 565253) (lf 10939662400) (lf 565253) (lf 565253)) (node (lf 101717107957911) (lf 100060658925622) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 801717705391882252) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 5301739535) (lf 1135043458626453624) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705568800) (lf 113257214492748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 1062940778773020710) (lf 7584211023) (lf 7584211023)) (lf 3228003)) (node (node (lf 1269787) (lf 702645109854011416) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 122606687125542) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056315) (lf 936849882932084792) (lf 2056315) (lf 2056315)) (lf 113262784528400)) (node (node (lf 1368103) (lf 85767007764508) (lf 1368103) (lf 1368103)) (node (lf 1549291054346977304) (lf 12818743364) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141304157634784) (lf 7785349188) (lf 141304157634784) (lf 141304157634784)) (lf 107214597963822))) (node (node (node (lf 13355901063) (lf 117660831105100) (lf 13355901063) (lf 13355901063)) (node (lf 8120705081) (lf 1135017069743407162) (lf 8120705081) (lf 8120705081)) (node (lf 15638257863) (lf 846753701263015948) (lf 15638257863) (lf 15638257863)) (lf 3260741)) (node (node (lf 5570256915) (lf 109961631989776) (lf 5570256915) (lf 5570256915)) (node (lf 12027736546106338197510) (lf 9298140911126400680014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896979) (lf 846770196219133994) (lf 7986896979) (lf 7986896979)) (lf 3441009)) (node (node (lf 10478020867438799962124) (lf 837753098675372056) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8781650092566125297806) (lf 1004403883919212594) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329366077) (lf 936849883469054008) (lf 68727329366077) (lf 68727329366077)) (lf 878304192119652376)) (node (node (lf 15637880969) (lf 85769423781916) (lf 15637880969) (lf 15637880969)) (node (lf 16980385949) (lf 114355585302608) (lf 16980385949) (lf 16980385949)) (node (lf 3326217) (lf 114356994637904) (lf 3326217) (lf 3326217)) (lf 136350381572142))) (node (node (node (lf 900803497552822404) (lf 113260637323342) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 138001394393267) (lf 981897974504865856) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241481) (lf 909804096046317580) (lf 15638241481) (lf 15638241481)) (lf 3457359)) (node (node (lf 1237015) (lf 102258876825616) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 1004406080123928584) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896951) (lf 828760195756130354) (lf 7986896951) (lf 7986896951)) (lf 3416479)) (node (node (lf 778267) (lf 83570400526360) (lf 778267) (lf 778267)) (node (lf 123709085573321) (lf 1004411580903374904) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007727) (lf 7453376421863937851452) (lf 1007727) (lf 1007727)) (lf 1116982327987077144)) (node (node (lf 1941645) (lf 1135009369000722478) (lf 1941645) (lf 1941645)) (node (lf 106390194929471083827036192) (lf 127558315049064) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3473693) (lf 981891933365026870)))) (node (node (node (node (lf 1204363) (lf 1116999922454822970) (lf 1204363) (lf 1204363)) (node (lf 958521) (lf 1008923970718318638) (lf 958521) (lf 958521)) (node (lf 1990891) (lf 1062924286098440200) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 15944059559941) (lf 1135026963804553306) (lf 15944059559941) (lf 15944059559941)) (node (lf 16980091037) (lf 1008926176720978010) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930667) (lf 801731997700866086) (lf 68727060930667) (lf 68727060930667)) (lf 3490139)) (node (node (lf 48930482233353) (lf 1008919572671741968) (lf 48930482233353) (lf 48930482233353)) (node (lf 981897982089117834) (lf 76972189843468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 113643749955258445950812216) (lf 8707908135768241799218) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212852920336)) (node (node (lf 4362346521) (lf 1008892084880785436) (lf 4362346521) (lf 4362346521)) (node (lf 103367511432038939215151126) (lf 111057050353732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067569) (lf 1044946171204288580) (lf 8658067569) (lf 8658067569)) (lf 963877533110681628))) (node (node (node (lf 1105927) (lf 138549404860480) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 1117002670965456950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827461) (lf 6936804511016068513804) (lf 827461) (lf 827461)) (lf 3506491)) (node (node (lf 13892706443) (lf 83567178874896) (lf 13892706443) (lf 13892706443)) (node (lf 614467) (lf 117655261069388) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 6789203553321033809962) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 3959644179) (lf 83567179055128) (lf 3959644179) (lf 3959644179)) (node (lf 100949364644900102929465358) (lf 1044957720237375526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332443) (lf 1062950674377506872) (lf 8255332443) (lf 8255332443)) (lf 119859854393360)) (node (node (lf 1324114369164140550) (lf 1134992876326354972) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12765696389844703002650) (lf 108858027163718) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 8707773038774536716358) (lf 3219847) (lf 3219847)) (lf 13086752814))) (node (node (node (lf 13745036271623) (lf 123158389325900) (lf 13745036271623) (lf 13745036271623)) (node (lf 16711622839) (lf 117661166649408) (lf 16711622839) (lf 16711622839)) (node (lf 9076870068535266164902) (lf 891789696731480076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591)) (node (node (lf 1269907) (lf 100059182383120) (lf 1269907) (lf 1269907)) (node (lf 127007486189767) (lf 8265123247394833252438) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577880243) (lf 891806192492920874) (lf 16577880243) (lf 16577880243)) (lf 3539313)) (node (node (lf 12684861595) (lf 1008889885857677336) (lf 12684861595) (lf 12684861595)) (node (lf 53331750412365) (lf 105015306387506) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020102025499227553852) (lf 101162855104568) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 89620398833688)) (node (node (lf 58827831894059) (lf 8265069172313467502620) (lf 58827831894059) (lf 58827831894059)) (node (lf 794719) (lf 127550328922194) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 1062977062656868440) (lf 3293453) (lf 3293453)) (lf 837769597188259894))) (node (node (node (lf 5033271307) (lf 1135020368882270286) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150620029082) (lf 136347495825472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255283307) (lf 936825694213242892) (lf 8255283307) (lf 8255283307)) (lf 3244369)) (node (node (lf 5838675991) (lf 7516717072) (lf 5838675991) (lf 5838675991)) (node (lf 1044949476249747592) (lf 909801897895477256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712130775) (lf 8560136024794692288562) (lf 16712130775) (lf 16712130775)) (lf 3383707)) (node (node (lf 1319067) (lf 8265069170114444247064) (lf 1319067) (lf 1319067)) (node (lf 15034097870) (lf 1062950674377728056) (lf 15034097870) (lf 15034097870)) (node (lf 974943) (lf 909830484728037436) (lf 974943) (lf 974943)) (lf 89620667023388)) (node (node (lf 11142328850567594852366) (lf 117653516058670) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 7453115184498247565320) (lf 843877) (lf 843877)) (lf 3408159) (lf 107214598438966))))) (node (node (node (node (node (lf 548871) (lf 102265520652346) (lf 548871) (lf 548871)) (node (lf 7717969971) (lf 138546787123246) (lf 7717969971) (lf 7717969971)) (node (lf 942187) (lf 801715505026449416) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 11476770955) (lf 117658683834454) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026781) (lf 123158724870220) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255266859) (lf 76973599244300) (lf 8255266859) (lf 8255266859)) (lf 3342675)) (node (node (lf 10268893319) (lf 123158724870160) (lf 10268893319) (lf 10268893319)) (node (lf 50033081278475) (lf 122604674023432) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781943) (lf 936846584397201458) (lf 16577781943) (lf 16577781943)) (lf 3539327)) (node (node (lf 1269903) (lf 8265123213309972791320) (lf 1269903) (lf 1269903)) (node (lf 63228026183699) (lf 122608163520572) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105583) (lf 936852084371357756) (lf 2105583) (lf 2105583)) (lf 878304192388087836))) (node (node (node (lf 7158066364012550996100) (lf 5100822592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239992635415) (lf 123152819290158) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 1044909888126124040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522863)) (node (node (lf 10537246859) (lf 1117015865977405536) (lf 10537246859) (lf 10537246859)) (node (lf 516143) (lf 1117015866312949856) (lf 516143) (lf 516143)) (node (lf 13429788191944845590604) (lf 846767993974652966) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440993)) (node (node (lf 10268893321) (lf 1117010363385823248) (lf 10268893321) (lf 10268893321)) (node (lf 59928820162635) (lf 1044912086343999500) (lf 59928820162635) (lf 59928820162635)) (node (lf 141303956185273) (lf 7674692312553558081592) (lf 141303956185273) (lf 141303956185273)) (lf 102265520603152)) (node (node (lf 15100813469) (lf 837755296893321244) (lf 15100813469) (lf 15100813469)) (node (lf 135254830145686) (lf 14965948484) (lf 135254830145686) (lf 135254830145686)) (node (lf 8658034753) (lf 1062963868517138500) (lf 8658034753) (lf 8658034753)) (lf 89620667564060))) (node (node (node (lf 9597689991) (lf 13423108208) (lf 9597689991) (lf 9597689991)) (node (lf 4362543159) (lf 109963645550650) (lf 4362543159) (lf 4362543159)) (node (lf 7047274535) (lf 828739302753501196) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 44531361882121) (lf 1008889885857349648) (lf 44531361882121) (lf 44531361882121)) (node (lf 1459208065340948484) (lf 1117015860944044108) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13577312605488510992464) (lf 6936804527508742930474) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195245)) (node (node (lf 12550627475) (lf 83570400280600) (lf 12550627475) (lf 12550627475)) (node (lf 131405666967751) (lf 1004406082405629994) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980598971) (lf 891813889074315320) (lf 16980598971) (lf 16980598971)) (lf 136350381572112)) (node (node (lf 1368201) (lf 109961632677916) (lf 1368201) (lf 1368201)) (node (lf 1843419) (lf 122608835002438) (lf 1843419) (lf 1843419)) (node (lf 3318163) (lf 111058459705418) (lf 3318163) (lf 3318163)) (lf 117660831105070))) (node (node (node (lf 1188963496369373188) (lf 138549404860492) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32439015923739) (lf 113254932774976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1621361843598311524) (lf 1044912086343778316) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162443)) (node (node (lf 1253523) (lf 113254932529168) (lf 1253523) (lf 1253523)) (node (lf 8486466157489772093634) (lf 1117010363386036310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121131109) (lf 828760192534904882) (lf 8121131109) (lf 8121131109)) (lf 3424633)) (node (node (lf 1286285) (lf 1008916277895102488) (lf 1286285) (lf 1286285)) (node (lf 62127843434513) (lf 97864320016434) (lf 62127843434513) (lf 62127843434513)) (node (lf 17249050813) (lf 909830483788464188) (lf 17249050813) (lf 17249050813)) (lf 963877532842246168)) (node (node (lf 1053944578863022218) (lf 1008906378532012078) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1827035) (lf 14966227026) (lf 1827035) (lf 1827035)) (lf 3522833) (lf 109964250497078)))) (node (node (node (node (lf 1204357) (lf 963872585778118714) (lf 1204357) (lf 1204357)) (node (lf 837769598262853778) (lf 119852807847982) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990885) (lf 828737102790721544) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 11476885643) (lf 1135024766928781398) (lf 11476885643) (lf 11476885643)) (node (lf 68723570860061) (lf 963883583377424462) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091)) (lf 3211609)) (node (node (lf 14429642899) (lf 113254932774928) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233316286277107722) (lf 74774576095240) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528440295513) (lf 97864320057394) (lf 66528440295513) (lf 66528440295513)) (lf 113260637044803)) (node (node (lf 1826967) (lf 1116976278525575192) (lf 1826967) (lf 1826967)) (node (lf 12470512453668770955282) (lf 122608163684412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056431) (lf 909835981346619460) (lf 2056431) (lf 2056431)) (lf 109964250284060))) (node (node (node (lf 4630585349) (lf 119857706909760) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 138546787516462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 6789203536828359393292) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 1140973579) (lf 136352529055856) (lf 1140973579) (lf 1140973579)) (node (lf 11806492703664705601592) (lf 963883575726948428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1957999) (lf 936839987327434790) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 12416458905) (lf 702645107840745496) (lf 12416458905) (lf 12416458905)) (node (lf 59928551710733) (lf 1004396186532397094) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905708339384) (lf 846777892800528440) (lf 136905708339384) (lf 136905708339384)) (lf 10939367440)) (node (node (lf 1400995) (lf 837755300114546716) (lf 1400995) (lf 1400995)) (node (lf 66526426882073) (lf 127558314950724) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050873) (lf 7785300036) (lf 17249050873) (lf 17249050873)) (lf 1134996726765027356))) (node (node (node (lf 11208351879) (lf 138551887888451) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 1135009369000771642) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 7305757406889440149516) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 10035389081661512712200) (lf 85764994203664) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 7986913395) (lf 828755795427917866) (lf 7986913395) (lf 7986913395)) (lf 3285391)) (node (node (lf 10478020867438799962124) (lf 900819991233216536) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113813078204559) (lf 1044957720505810986) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250171) (lf 8707773031077955321912) (lf 16846250171) (lf 16846250171)) (lf 107212584632344)) (node (node (lf 1515657) (lf 963856087936237596) (lf 1515657) (lf 1515657)) (node (lf 1794205) (lf 1044957722653294666) (lf 1794205) (lf 1794205)) (node (lf 3211529) (lf 1062960570519355466) (lf 3211529) (lf 3211529)) (lf 123151745310766))) (node (node (node (lf 13490004103) (lf 981897981551394894) (lf 13490004103) (lf 13490004103)) (node (lf 94905178124558541550600218) (lf 7516815424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257865) (lf 8707754992490189996044) (lf 15638257865) (lf 15638257865)) (lf 3342667)) (node (node (lf 1253509) (lf 7516569616) (lf 1253509) (lf 1253509)) (node (lf 8486466157489704943750) (lf 1004379691844468744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147507) (lf 828760193877082162) (lf 8121147507) (lf 8121147507)) (lf 3219847)) (node (node (lf 778273) (lf 963853888912982040) (lf 778273) (lf 778273)) (node (lf 62128917192721) (lf 846777891391242296) (lf 62128917192721) (lf 62128917192721)) (node (lf 1056879) (lf 1044938474622844988) (lf 1056879) (lf 1056879)) (lf 1008913529116033048)) (node (node (lf 15906201741) (lf 1008908577555300398) (lf 15906201741) (lf 15906201741)) (node (lf 12986944728738332016672) (lf 1062977062656868447) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244315) (lf 963870386754863158)))) (node (node (node (node (lf 1204359) (lf 1008913531397734458) (lf 1204359) (lf 1204359)) (node (lf 499763) (lf 138546787221550) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 909801896486141960) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 1155085) (lf 119859854573658) (lf 1155085) (lf 1155085)) (node (lf 8389107741) (lf 117661166862422) (lf 8389107741) (lf 8389107741)) (node (lf 15772246187) (lf 765703203903062054) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 7896026202252887867526) (lf 136347495530512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 129206509461643) (lf 828739303625916428) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528305946681) (lf 97864320172082) (lf 66528305946681) (lf 66528305946681)) (lf 136350381572163)) (node (node (lf 4362346525) (lf 85767007617052) (lf 4362346525) (lf 4362346525)) (node (lf 48934106587159) (lf 122608163913788) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023615) (lf 936859778536783940) (lf 2023615) (lf 2023615)) (lf 927831143905607708))) (node (node (node (lf 9463472261) (lf 13087146048) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669491) (lf 1116992771199598646) (lf 135802102669491) (lf 135802102669491)) (node (lf 893029) (lf 8560090967907697573900) (lf 893029) (lf 893029)) (lf 3359035)) (node (node (lf 5301723147) (lf 702645106632753168) (lf 5301723147) (lf 5301723147)) (node (lf 1597507) (lf 1117005965339246668) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 91267250454566) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 1946378259) (lf 7895909108658213191704) (lf 1946378259) (lf 1946378259)) (node (lf 59928551661581) (lf 1004411579695415334) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389615731) (lf 101160573239352) (lf 8389615731) (lf 8389615731)) (lf 117658683621392)) (node (node (lf 30239724199943) (lf 1008892084880932892) (lf 30239724199943) (lf 30239724199943)) (node (lf 1549304248486510616) (lf 7785406532) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3162371) (lf 1062977062656868420) (lf 3162371) (lf 3162371)) (lf 102265520603182))) (node (node (node (lf 13356032135) (lf 119857706909772) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 8265069188806141919290) (lf 8120639513) (lf 8120639513)) (node (lf 16040911047) (lf 846753701665669132) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 5570453523) (lf 85767007469584) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504384708614) (lf 1008919573745631310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986896947) (lf 936842186350690346) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 1279055281468424204) (lf 109961363849240) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8781650092566125265038) (lf 860290894866645042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14020102025499227619436) (lf 8560226100085774745656) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 89620398735384)) (node (node (lf 127555698213000) (lf 1116978477548535836) (lf 127555698213000) (lf 127555698213000)) (node (lf 2072733) (lf 1044957723055947856) (lf 2072733) (lf 2072733)) (node (lf 3178765) (lf 8707908152260916215888) (lf 3178765) (lf 3178765)) (lf 136352529055790))) (node (node (node (lf 1138699) (lf 113262784806990) (lf 1138699) (lf 1138699)) (node (lf 138001394393243) (lf 1008923970718318656) (lf 138001394393243) (lf 138001394393243)) (node (lf 16712016073) (lf 909804096448970764) (lf 16712016073) (lf 16712016073)) (lf 3490127)) (node (node (lf 1677910035) (lf 13422297104) (lf 1677910035) (lf 1677910035)) (node (lf 128107132035209) (lf 74773166587912) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986667575) (lf 846774591044419634) (lf 7986667575) (lf 7986667575)) (lf 3506557)) (node (node (lf 188431) (lf 1116976278525280280) (lf 188431) (lf 188431)) (node (lf 123159329751240) (lf 1004413779926663224) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007711) (lf 891816085815869500) (lf 1007711) (lf 1007711)) (lf 1116999920173121560)) (node (node (lf 129754989936780) (lf 13422297134) (lf 129754989936780) (lf 129754989936780)) (node (lf 17248821457) (lf 129750157590623) (lf 17248821457) (lf 17248821457)) (lf 3490077) (lf 1008906383028650038)))) (node (node (node (node (lf 1335435) (lf 1135009371618508858) (lf 1335435) (lf 1335435)) (node (lf 958525) (lf 1117010363385823278) (lf 958525) (lf 958525)) (node (lf 1925315) (lf 74774575874056) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 42332338626565) (lf 1135026965952036954) (lf 42332338626565) (lf 42332338626565)) (node (lf 138551150198940) (lf 119860190117978) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930661) (lf 801732000922091558) (lf 68727060930661) (lf 68727060930661)) (lf 3539291)) (node (node (lf 48932092846089) (lf 113257214492688) (lf 48932092846089) (lf 48932092846089)) (node (lf 1053955576127045770) (lf 122604942295052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 113643491687329514818043960) (lf 1044932977870307378) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 10939121680)) (node (node (lf 6509830169) (lf 85769423536156) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215052822) (lf 122609103093828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067553) (lf 1062960569982206020) (lf 8658067553) (lf 8658067553)) (lf 981874339434151964))) (node (node (node (lf 1543577607) (lf 138551552344128) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 1135017069474971702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 828739301813977100) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 13892706439) (lf 83567984181264) (lf 13892706439) (lf 13892706439)) (node (lf 680003) (lf 1117010363385823308) (lf 680003) (lf 680003)) (node (lf 131407344877774) (lf 6936777505910978658346) (lf 131407344877774) (lf 131407344877774)) (lf 3228009)) (node (node (lf 6107127827) (lf 109961363701784) (lf 6107127827) (lf 6107127827)) (node (lf 100949364644900102929432590) (lf 1062972118746890278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332411) (lf 101162854940728) (lf 8255332411) (lf 8255332411)) (lf 123156241842192)) (node (node (lf 12282290311) (lf 109961632383004) (lf 12282290311) (lf 12282290311)) (node (lf 12765696389844702937114) (lf 122608834723910) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 909835984165224518) (lf 3227907) (lf 3227907)) (lf 13423370286))) (node (node (node (lf 13745036271621) (lf 10939662412) (lf 13745036271621) (lf 13745036271621)) (node (lf 136901614297241) (lf 123158724870208) (lf 136901614297241) (lf 136901614297241)) (node (lf 1908841) (lf 909804095509397516) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 1466515) (lf 102258474074128) (lf 1466515) (lf 1466515)) (node (lf 113812943986823) (lf 981902374027870294) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846315699) (lf 93466273660970) (lf 16846315699) (lf 16846315699)) (lf 3178869)) (node (node (lf 1286299) (lf 83570400428056) (lf 1286299) (lf 1286299)) (node (lf 62127843434573) (lf 97862910771250) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020102025498824900668) (lf 8707908139066776682552) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 83567984533528)) (node (node (lf 1342130966160039946) (lf 927827292662120476) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 778331) (lf 127558314950738) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 127551134302296) (lf 3326221) (lf 3326221)) (lf 878304194132918326))) (node (node (node (lf 2885902347) (lf 981902377450422358) (lf 2885902347) (lf 2885902347)) (node (lf 9224227824150619963546) (lf 138546787516480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 8560226075896518934540) (lf 7315742795) (lf 7315742795)) (lf 3342673)) (node (node (lf 3691175955) (lf 136347495432208) (lf 3691175955) (lf 3691175955)) (node (lf 127557309112456) (lf 1004413776705437704) (lf 127557309112456) (lf 127557309112456)) (node (lf 16712130743) (lf 8707709977384637136946) (lf 16712130743) (lf 16712130743)) (lf 3408255)) (node (node (lf 1319063) (lf 927825093638864920) (lf 1319063) (lf 1319063)) (node (lf 15034097864) (lf 1062972119954849848) (lf 15034097864) (lf 15034097864)) (node (lf 909407) (lf 8707773033276978577468) (lf 909407) (lf 909407)) (lf 107212853067804)) (node (node (lf 11142328850567594819598) (lf 119852807749678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (lf 3440927) (lf 1116992774085738550))))))
set_option maxRecDepth 524288 in
private def p20550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b635685ec801318fc004460d8c7e18322efc63f0bbd175631f85d48b8b1a842e246938d421a4a2eec6a10bb91b5e36c86d68ceb1b6433a46238db2188a315c6e90c551a26374868881b31bd406c46e18dea1bca34cc6f50d3118e637a86388c531bd431446038dfa180a2e4c6fd0b911a5e37e86968ce31bf433846378dfa18da316c6fd0c591b3e36786e08d231b3c34841438dc6050a33ec6e30cf919ae371866a8bb71b8c2ed468f8dde1a3a33dc6ef0cf5180637686008b6f1bb42db46818dda1a022c0c7030b011ae638385808d6f1bfc2c046b38e0a1602358c7010b01180e37d858088131acc20446018d6210222ffc6b9081117ee35b840882f718040bd45ef8c0605ea2f4c5ff02f517262fd817a828717bc0a140d98bd20362004c5c9001117162e280088b83170400445bf8b7e00222ddc5bb001116de2db80088be706641ee83f30d4a1bd42f98e6484db0a8c136426f854609ba1dec3df07790e761f0839c873f0f841cf433f87c60cfa185c2bd06150c3e15e830e86130af4184438f857e0e3a1f8c3dd07e10fbe1ee83ee9cd306947344e618552398235ac3e90d6938fe0d18e3e9c3f16b470f462189121882717c2c31c5d38761518e1c99030b0c6404e1b8576386a1acc3eb06b10c8e1618322863b0b0c18e431b85860c6a4a9c1b112a50d4e1f5835286a30fac1a8435787d60d5a11ec2ab04790906155824084870aac121428185520a0213dc2a904f509e61548278838706b40e1420f8362083a108c1b104210bb616082ec87530fa41d443a787d20e9a11dc2ab0475084e0d8821283cf06bc0f342ef85820bba175c2c105d50b9e16082e685d30b04174431f85860c7a190c2c306410e8e1f483a2874b0fa41d243c587ce0f12735c2c11cd508fe12f823e9bfb0fa46fe4e078556381a739c1231ce31a9c2f5c6e90bd539be0b9814e8bfb17f40bd468b8d5a1a2a318c6e90c6139b60d481328097012c02b82fa9cd7015c22d82ee85970ae4165423f855613fc084823e9cd30f742d683f0921f0da4487458b8292162a170c10b05c1399e0cb82871ccb04e40a94e6383321abc0a985f98c9a17e272cc1a51cb139862a3827a87eb0f741fa4e5f8556042411d4e5d8d4e1b9e37486e698f70cac19b8c7a85c30fa428282e10751396e17d82ff06820bba72cc3dd0b5a0fc471082b284fb0aa413e4e57890201ec20481df0d72187e31f861e9cab1114021846700ce1b042e9c6a10ba5172e05981fe89af113426b8229081206f42e586b884ff0aa413f4e538552151c13f4e518b3613942ad4e4f885e119a1dbc393076d393603d81e09c970bfc17d834705dd39261d783ad154d391e21782ca9c8b16342c185308d6b042c1d3466d857a122433686208caf00cc1644621810207822dcc337086a120415c807b006616e230dc6a10cad184e0be81850265178e1b781a30b520f7425b82a70166099435186a90dfa1b642fd86210df6178c36b8e4303fe032c06684c909960764223804100f600ac240842b03c2187430d86a10dc6171435a8613001210240de80ff09ea05ec2c081350a6a09fa721c4b7054e02cc0fe46d38b3a14e4251855d09921bcc37a86d29c8316841584e3f87ba16a41b783f2859310d416445558866155271ec6bd0c0938ee2a185af0b3138e616083eb07d20bba292c5250a4e166271bc43b086e36ea117c2a5045d38d62e786509c3f0a8470f4e33805e0b22718cda3066e31f2717c0890639243e1b78363121d38b63208e2b8dfa1882712c3dd07e605446e1c6a51b2f1bd42f94545821604ca2a1c5450a86109a640c089063d31ce6398da71c4a365a639cc73065a0cac6404c739b860cdc6394e2982e6032a713c13b077d3896197832b18c1388e1ee81a51c3e0fcc710c6490d571ab43554e1f834a0ad270ec541028209b2708c4091c22129a70dc44f008a0b5a70cc1b31c2f019430385cf8dde173a299c64f059514be29985850a5d385636486089c2700ec0b380aa858b0ae416245558aaa129a708c6c50dda1ac2166c2b90599383e24084a49abb087c6ae4e0d8592382e2538e058ca61b2637186c88c33381430c45c78cae171c30581b28b73078430c85b90c9e0b32704c2191ab9381e2848115047d380e0428e028ccf199c702c6ed0c9d380e00a800d010601d4700c12d024e06426fec509022a0e9a30bc17b0d321bd42fe43fb87ca0fea201c2c3092e024c18f40dd8806119206dc0dd01b60642307c4671bfa183a1aac3eb06a9172e2e586168cc71a843314dff8dda199a32dc5b90cb537f637686ba8d7b1bb430c4685890237f22e1c5c30d0916f62de86bc8cbb16f432e4dfd8d8a129a336c30d0cda18726fdc4a71bf3199c37686c48c231bbc308466d8b8e19b26fbc6ed0c1d37d6371861a9be71aa46f8c6d90bc537be0878113004d0436088810d004d04160838105004d28de05980cc85670a84159495381be08424a6c953146e095c125894c946f254c51b824912c1254e12a824704a6254a55fc977158e0eb455f4ded9bda353c19b8d329bdb0cbc1968d3c9bd70cdc6b34d019bda37ac10e82151a01162e2c5858303c609fa6f6c21b1bd937ae6f58ded843e085c67a4deb99ca08646974de9950e0dbc4804de7954a0dac484405384a609543bb404f809e014c0c842c785720b1a6f2c1a50561) (ReplayFast.packedGroup 6 0x1bac32582b49f5f37dc0dd4fad882e103c23c4fab9c820e327d4c43f08f11c1625187049f4f003c00b80749f4b003c00e80aa9f47111c2324e159c2a12927d0c51908cd3e7e03e830c9f3b10dc7cdc02d03653e6630e85dd1ed53e5e01782cb1c6a019230fc4890c3e18822f4c6310bd13e5620a84ac9903123c6404f938086019a7b2c1191ec93e4603d80a29f1f00d475d81b29f1b18340d941e7892e024c0f34f019e02119a7c5c4810c013cce55f8abb1e6625ba7c4c9771f0f3e1c5204abf87222afc1d583af12e53e1e126825114e11ba62d686e892570ebc1d88922924f249c46583ad12553e161f180bb02f53e0e32e85ba9f03019c7bfc5cf0c0e06ca7becee902a53dee08f80669ef301f430585dd01493dde1a084029eeb11141684f73809a0bb27b8c08109120c3a7b7c07d01493db624784ac9ed701ec0524f69890239327b3c35505dd3d9628682629ec711147b0c04305ad3d7e01a8f389ebb115417644db89b6035c1c64f5b85520aac78b4f59896e132279ec3af1e793d5e14986d885470a8c29d86029eab0a2408184f70406091c11786d91ea718b43204f518b563aa60d08ea88d73192c35c4f4f9e9e3d445488367120d3d461b7836312053d3e4848a9306ca2a927a6c0350b8e0b12768c4df1da13d2e050819502a93c2622f8f0905f53d260c283c49dab02ec76a4a4f852e293a1dfc6ab0c7e0fcc0b583be9e8f010401780671c6a0b1a7a2c5af0a593d0e2d9852c9d0f3a1c15a4f41827214ec1364f3f8b660dec1fd4f3d81fa13c41ce4f3b8c721ada2ffc60d0bfd3ce621e82ca9e6f094407d823189e608c26afcf371abe145c6f14f378a2614646b14e4992ce392454a4a998a7238924b2cf3715320ec44b24f3787560eb44b44f3589e21472799c3b1157d37266e48c8b065a36ca738c5a5033e0ec47384f31833a0a4c2d0825305613b062d085391d813cbe0a2827e9e23040c7884f2d9e2e3402742c1a51d092b1e2a08ea0925b2b1c495892d06d2245a563cac706d60dbc5644ac795d20db45634f2b8342390c2d58e2b0c820ad237ec4a30b3a06641b48ec50dfa3892794c1950b3a02847724e29832a17942fb8e289e4f02840ca836b1d8a3c966f980ca81cf039c07780269e4701040de4f218326054a78fc5390ab93c1678281529e3b00e403a4f1b8cea1aa278cc23b0a06084a70ec2031c393c5e06f820e9e2b04541d44f1382160ea2712c59f1c493c4627b822e9c1b1a8c1f941059c1a04cc07781049c1b01b40388e0c9e1f005c0794f0d8bde19e2785c10309ee1c1a784c05b01993c1e75181549e0b17dc31e46fd8d5215d437e4f0382161c0a780c5bd08113bfe0c582409dfb04f41364efb8146177c32c4ef983c201042e2861c9def16f43284ef58a9e079413f4ed385523b4a0ecc27f017607647674ef388b20bb2778c63f027614e40bd839707793bbe34486a69ddb0acc775c1551dd317dc3244ee78cda0efa75dcebb05953b962518ec89dc71aac1f94ee18d3219ca76fc2cf067d3b760658df10d5238fa76dc3030ce20cf276cc5010b313b5e1818ed589720cf2769c54b04fa3b4626e85989d9f12e40fe4ecd8b7a181a765c54f04fd3b2605984b70e093a7614a8e9c9d8f02cc0654ec58b3e0fca759c2951d653b0e2d08ec185663afe2ae80eb8dc2190a072c0eb01ca009a2ecc5bd0bb13a0e0d28e829ceb39d42644e7187ea39c40924ea58b563a9275ec1731d513aee30686589d7338ac2f04eb78a820c0c1df4eb581760cfa759c1971d593ac62a883c49d5f04dc0a94ead86de3a0a73fc4b51cfd3aae0598ea985663a1c0654ea7896e3a967468e7709913a56251859d027614e4181855d1d2a0efa2fecd970bf93a8e2fc86f88beb05542fa80ca9d4305041df4e9f82120902712ce2507e538a671481549d3b16841594e9b896a0cf274cc45b05d93a5e29c83be9d2b18fc37b4e939c2a129a748c2db06a5133616d83570b260ea2263c4cd0ade131a747c19907e53a360cb8e8b8b560aca744c55d0aea1322743c5e50c913a162d682b29d0716b41598e819c420fca73fc0b5067939f66f880cc9cf71b5c2654e7982aa370c1f94e778c961b7273ace5b07e917b62f686489ccb0fcc72dc6ab0db5391e25c81fe8beb37c42fa4e418b861952719c5390779389e0c581329c4b157437086a49c4738fc70ccdf30199187e30f85fe9c1b039c0134de5808e01240c84a378b8a17ea383c17b0d651c1606584c90bce1b72381c2db07511c0629c86a08dff02d406646fd8dae13222afc6e10abd1bee2ad84330ab9178e15485e28a6710e429946f58586396a379c2b91c191bbe0cc8e248ddb00b470c46e98542388a32bc3370cad1b8e0178e468cdb020433645cb854e172a36cc2a11c810b2615c82c88d5b0ae471946a187be389a15ac2a1056907f615381fc86230af4188469d834228da1f9c3dd07e50b4615d82d085af0aec16b4231854a08c20ffc2a703fd0c3615e830c845b0a94116464d85423792158c2a105610abe15082ae855b0a84156438d857e0e32169c2bb05a50b5615d82d485b30aec16c4389857e0e221c5c2bf07150eee1ef83ba877f0f7c1df433d87c60cf22f7c64d0bdd192e326864a8c4f193431345e78c9a179a0bdc6ad02f517de35685f68cef1ab433b463f8d5a1a722f2c6ad0bc9)) (q (ReplayFast.packedGroup 6 0x2fa60d485448caf0ae432b46e385721b8a326c5ad0c992f8e0a2828083bf01ec24081de97bf10e41654bd388a2114c2cc4bc389e608ba5dfc3f31e360cfa174c05505d12eee245843f084d2ece22b82ea80a301440c84baf837e09025a9c36b06de2a225a6c2ad1c5a172a030cf7f00c11d9e76882128ecb1d943b38426967b065c0d0819d116d229644583ad11492cee1ee83e115c52ce61018220966712ec2134b3181660dbc76e4b2f816a0d9c25a833e964302441e18320958316bc2944abf896a3f8a0aac13b02a9261e0cc815282ab06640aa45ff8d5e192c70f457997a6261c5a9447b8726136a191c3bd0af217220f7c1f316fd021e59d845f085e2c840438b75005a10c41fe82bf1312134455f85ff08f60c8c0f78bba957f117c2178b2107d20fac73581f51312134415f845f085e2c840438b75005a10c41fe8b3f0bfe11ec23f83231671171e1f483eb157d110e0168fce83972ecc36140878396106c20c841507fa0fa41f5845f131210b42218bdf1cd6013459a808704322cc2043c2b9085e2c8401c80df064600d40138b390596021c3278baf165d110e2688b3a83df122423f8b4d03de2f0a1fec443088e11141fe8b750397171c59e81ca8b8f2ccc10e898887fb00b420283fd0dc62b021fec3fd0b8d2cc61f483eb1661072e0e58b3696c701cc0994b3196c639ac5984b3b87d20fac59d8e6b177d2f7e0e38b3696eb0fa41f58afb1cd62bc2599c3e907d62dd47358b3296430fa41f58b2097af00b40208f80979737dc2e64ba38baa1992191c3e707d602241914b9f88fe18025a8c42b1f152d1e12985ed824617b41584aff9dee393a379c02b1ca910be217838115fe1bcc5a88b4717c52d461f483eb088e11145e54b4787ce0fac2188b4716a211ec18d4b91803a03ca5a8c2bf0c0213445fc4b4b80821bb25a3c03108623f5a379c6f31fda2d1a2ffc5ff1f9d2d1e1c08b47066a0cdc5d14b47890200c421883e507ce2e4430586090bba1b247b584a7029a154c1ec46f3885e2bfc4c38b51168e2e7c01883810862261c1f283e707d60c6c1ec847b0aa61bcc5a54b4782d2261c5a3821f16a52e7e19b8b4a95ff3f74217497d81be03ca217cb9f12fa10bc23f8031070210ac0d982bd0c0a182c30d82cd174e2ee456084d10c0125f6018838112fa3f3c305861b15fd25f60e78bd3043a2dda217c031070225f42174bb38c1a3f3a217c381176610bc1654bcf8caa1a441db4bcb978639ac59f4b9f870207b4218803117221814305861b05962e7c5dc8ba715822d2c15e8bc189a22ebe2448600972300c47e74aff97962e7c57f82bf0dc52dee0d285ad056a38847344b4f844606f2594cb290a2a144c5bd4b2997da14645c14b0b9e1a0cf2561c67706792b061f483eb088e111455fcb351cd62e6a4c4c3e907d62d0c7358bc69303037c109497d8862171a48cc035058d0b56022844f05a90e065d783811fd62f3c1928fed17ad0e061c08119130117062e185c087e316fc335830c870703f40cf83ad0b3e39cc1f8438193122f3c1c0807d165201dc4be80ed01de02aa1c0c989179e2b0423f8baf06562b0c3278dff061e10d415e891917be2fa41c1838107262afc5e0802f0c022c2c2218b3d809a38e2561cac1175e10d44c48bcf06560b12560cac11fde2ca2166c32d05992b065fa8989179e01f448c85890b2a0f9c5d78bdf17d214a4196803308720b343278abf07062b0c1f283e707562b0255fc3eb07d224641c98bc11cd62cf44c48bcf057a25f42db803d00820ba40398b0a93132f7c1f383eb131238bc59449899fba0afc4c48169157e154c7058bae957f0f941f383d893132fc44c38b4f09022e444c48baf17ea195c702855493130cdc5d7498787ce0fac0498497064525f64be8bf11302261c5d74981930224624c3cfeb06562f3a4bec9871fba2f3c48c858907ca16541f58be90a5225f44c0c58907ca165455f497d860625f41d58980930f0f941f38987123216242ca8be90a52262255fcbe90a522afa7f7c1f517e126261d58988923324647f6c3e507d60df2705c3e707d638bc18d831d1fba2ca423d8415002a2fc471c8bc1057610d47f58e0b0cad3b3e05d8ece8d1f1a3c3284feb87ce0fac7178fdd16520cdc5f84fe98bb617427f3c5ab096a06841b38fe59cf60ad27f1c5a906de38fc79dce5b09952b362ed85be924b150479d8e1c92332f5c1f283e907d624645658ae106ce248a48ccbd707d20fac492836306de2462492c3e907d62b341b289249fc316ac1574e7b9cf6191a075c0eb0ab53f7e7bf806a8d831b0430d803505952c865908e6b16253f761f383eb1ddb123c18d4ebd86da02840ca859d052a3af47764fdb8aa2052c13f4e9980ae3a627ecce5d0a393e8612d8240925710bc7d049279256249a7ebc60503653f562b484ac9fa710dc0d94fd18a260eca7e7c43103653f3676681b2894b0cd426184a480f30afc06a80790b6d3f2e1388212861b01f423f830c9f93111402182d49f8f111c7914fc5888a119a7e1c6110b750c36197830c9c7b12040d98e3d1c993f0619b82cc9e2b142478a440d881a102c1a082eb002a0c7a6fdc07d08fe0cbc6fd830c9f7f00c40168bfa9f7b10f401a81b29f7718443034fb98dd614727dbce9d0b9219027dac1971dd93ece195847f094d1bae32586ea9f63) (q (ReplayFast.packedGroup 6 0x41a622c8598a0cf0684828506583420aca82ec4b91daa41740ff50639d0e032a28fc1a10a3d41861b38f50a0bf125418d505d8cee189282dc1a9207316cc1fd4a7f8b52167c53f4dd1833637422e7c2510b9d3fbe28083a29d6b12e475a4f09805e2f7a778c5010d693b962848fee9c97130c7844dc187be3bc2585c3e31615367e1b68ee498e740e47254bb3868e2eca634cc7318d20cc419a832718bd31266248c7998f20cc419a8c3e98f3311419b8d349893356469e8333189122961938d328edb1db445287748edb31e43b683af110531e61d883ab0ec931a663483290666367a634cc69064a31e263ecc7d1b820cb46d1505985b63c5282bc959075a29a282ace6514ef29dc53d4e658b5239942644e779cee410a262c5a9098a0fca666c47f09023332829c457068e12fa828ce8b1cef39dc81f504f808a28da826c431086e10f46db50478082018249cc287208d20ee49c883aa097298452d904986d2297a73dc5ab1cf63a32823c1391f6940460ce8259208520ee80a90108a3f169c28f82b48eb31d6441d49878276261a822c7f910e6217440b889309e61502821c5ab056929de53b83af12b9410621e8f4ca043093c12c89508eb3408412c8758a07f16ac2644e5b9cb6131a73ac5a91ce940f60d285ad07ea3884742503b9cee3a2a499c9c5076224ca81cc2c105f540de16082f8927340540ce819712713ffe7ff855c907720ec3bb4f138352161c2c98f129f1706a47c5455f8526157c7514ead865a3522299c27f0a6609ea59cc62b167116fe2d285be9cf32f0c0b8826c8dd7068c3754ac398723ab247acac30c911bae0508e788a3f1bac28f48d3808a06f22f6c3af0bd9234646888d3051e23d24dec28b051a26f27abcd231a5a0cac6924e51852e3942468c289052a234256bc36115ad3cd6272859b034209547ab8dd58dd63cd26e8c19d0326234a6abcd570a26356a6aacd551baa14546e85035891612b2819ca07051a27aa818c1a507e940be0a2829904f940b625584268aaf1b842ab48fda05a23f27fac5ad1fe940b61b488f8a057095c4ab48ffa05623fc12b88bca057094c12a88ca9e0f3c1c1fd502986de0dac53741a7834e0fea789cf13068e0fea813c9f90946281a599c5931665287e1d68a1ea04b0ec41d78a1c924f046449350238022007c05550218eb2093c3a9501f84063c127e9c0311fa520ee41d824d100140761458a46a037078c04a4d7d8b560ac262bcc571afa0cb46b6422d81f608b253ec2891351261653e901b130a262a80dc3b1075e2b824c2c3ab1309406622b82ee949b128c71249af935e293414589b8a02f0d7c4ee4cb3808601046595015834a06640cf8930a00f0f8480350139b6a08646854e499e2a25920dfc019002a002c0df810d00b125964b28e4893630a141488293136140464ae8193136d17b607e85ec947b095451e4e4b9c96115c17d415985223a8c774815888a310fc22849af85220a144d7482385220a4c4d1478f8946373a042c82305221e3a041c08501060642060c00b001a0302807c0e304e6083a806c2031e21402e1d58a969fd706bc0d8882f1e6e201a78dc13b02f5394629c813b1ca11f8e07d8fea8eb31d6412887e29d47065c14882b08a830f8c75685411e3539460a98ea31ca140261ae8eb6a00b163c2c9820d200a090a7dcc2591e6213947dc500789e20a8a802c1850501400e01d80f28de31bc42ad4f1b8d321ada782ce05051e04e4782445188a211e2599c2db074512f625e8b329aff35fc78d8d708bdb067414885ec82270e9c1d1811305d53ca616083a28adb093c79445238402138228fc5230ada147a800c19911a53fd60d282911fe93ffe75181529ffb18c41174acd959a0292492c3df12493fee2d283f495cf066c0508ae6822b04541214ae7852e2b9a492c2a51249398e73183f29ff3061412145cf81f62f0a2ddc5cf0b753fde2d68ff59d0219327f9c5a907e9045e06d81169fbf00b47ef455f8abe190a6f6cded189230fc1958c429fe30cac1644e17805a110c0218e169fdf04541204faf9f5e18127ecc4d90c013c1e0bf83a89b9b3734647832d1b6d370e0cb82950db132266ee8c89066e36c261cc6990c8505ae09d8f071e3d055e0ab816b02b12ba610c8c3895cf2fc46e181588be7167c2f94a7d95d2263c1d68ae692bf257c12b8a7c9e6f052c14049298b4e067479b491f923e24a41ae89148b7f13947ec83f48287050c2df4fed833e0ec407d85a51ce53fae2f581229fbb166c272851c9faf13cc07d87069f7f16940cf83b107e93ece19586ac9f4314e43014f978c2a198c70d4f53865e0cf203ac00d00e93cde79b8f5305613e2e1ba83fa9ce739cc1fa4f858a7a0c3a734ce691c4219327bfc5151bc13d060208f969e5313cc29046d58dce1b52262c6a90dae1312628cc510656313278dc32d18b101d600a80749b9f36ec6e7832d19253c3607082108a67038c10842b9857214ca030c02d00c1187e15e861e969b06845a644a58856129277bc36d1e513a9e2d58ea69d57068475545f3851a17ca5ddc45117752cc60d18b309dbb00c40d942cd80660b32495c44712553b5e21a8fb29d8f0a9c7c24eb781763b5a756c1411d6d3a760d08ec69c9f068c7564baf82222eba71cc1091f41382e01a8fbe9c0b0a3c7a04bf5832e3a725f8c1991d89) (ReplayFast.packedGroup 6 0x3ab22bbc43d086234ea2b8ce31066a0cc4632454d883e1044256454984aa0a4c272822083773f0c0dd45279ed21af43028fd28a4b149410c8bb48a4b0aa41558f1716b9148e21b8e151fa514060ce81a1118d138624084a6878701ec2db43a39df61ab21a7c3931ec50d361b49086864f10c42218ecd1f890c7e7d781b28633139429d859b0406092c378862d0c6e39e218acb390c750c4e8358e2120850c4627e83a285eb115417342e5811a0c7a0b7c16f0ab10b8e0e782fe858b052c2a8827c82df1be432582b282b3094c0ac407789fa1c0a014c90706da2a9200ec5870b0a41ca007c00f078e0c42007c00f00520c44193807707c20f741ad801d05820b6c16f82dd110615241a783cd079e2b9455d89e1058a0c4c18a834d084e05bc27084fb09ca2b8a0b7c3dd07c2220c07389830aee0f6c0ba816f0ae2080406f8f05004e296401c803b0552083437a8a4509ca0a5c1248b3b1ffe149463c42c587c20f74441816f0cfe0d5452c8593097a148c782401d86b6003c1ee83e10d6a19ec55d400f858a00a4188832700ee0d6c17f82f908aa0f741f183e1159605bc6fe83cf14860f344ee8adb001e19fc172400f87c60f741e68adb10e221cc2a483e115960f3c4ee8dfd148605bc20183c3003a0c7c20e82e3001e084414082e5a03e295a171c3e307ba21cc43883e1159637bc1d384fd09ca2b6200ec3dd07c621c443983e115960f3c006801d0632109c77880f2858b0f8c1ee887310e20f84565802906220b14193803915660b8c17a8bad0a9a0cc41998bef19022c9a171cfef07460e942c68505030a37bc2138319078900a61f183dd15220f841ee8a9506220d6c35a80290b26163c1a68f49074d00a61ad83110a02062c1aa83c106220d6c280818b06aa0c5408786b505ca0b04162807705c62f745e885c30caa0b1403b83dd175a211421c82cb0052009a171c35b0d6a14041d083db031a16640c5835502160b8c1608dfd064e0f7448d896714762a1c23c8aa51c76149c8248aa91eda0934347491b87ba2112280c35b0d6a0b8c1608311064e0f741d3858d0a020d3c1aa8313108a109a346c4fd08f10d3e0c3834f07890c461f183df07c20f741ad868d15ba2b3c18886b5874a0e8c0c5859306ad1a3634683e107be2b7c55c836d12411a361e8835b0aee0f8c1ef816f0ae2246c1d386b502fe40e41e9868d14ea276c4bd8ad315aa2b445588259052a128c491cebf05611a3648d83a307be1a3248dc35b0b0a0fec0bf83a50352069c27e83d107be246c346c2db0d19246e1f183df02ea05bc2b88a7513b6246c558897b15a62b5412c82951e963ba4158468f89462df2346ca9f150a0db4482467f82963ac22a6cbcd064a2eb22a4c5490a9a109a33dc92306da2b822aac43917c90dc63068fd2862319ec54e42c580ee0b141b883e107ba2ea45d2851306220eca1b8c42d06e10c463468bd0858b0c441628077085a15545f042c580ee0b1419981f5085a2c8c2aac03517c90b1603b842d058a07cc10f8b8c86232ec42aa807681030f8c1ef808109120c4233dc3e307be0f841ee8add05b62b3a1b9c5b320ed0c9e03b867b06e615545d88335064e2c742efcb9d0113022470943738cf601dc1b9855583e610a610f8b8486e719ec03b8bb106e6177c362860508522e7423f81f10aaa2e12214c4290112059c05580290365177e3408b0886e719ec58e867b00ee103c1f183dd0d1e0dcc33f85df00623e4410f821916922e145af80df1f952c265e88ba48d1f19ec22080c7178919f62408e9286e30cc433e83e307ba0cc42618370858b0f841ee8513058a1a3c1d9467b8cf6117c03b8441085200d45f2821f03e62e2a33dc07717ee2c2421f867b161a0cc401a82c9160519ee214802f17ca2f84198867a96132c24214802f17e52fde03b8bf70936074c2204bf7885200d45f28bf7087e2f825fbc429006a2fce5f28bdc97d739041654be5859639045e8467d8cfa0b125e8c4d107be0f841c44bc583a62bda5c0c4d107be0f847e986050d020e22164c3df07c213441648e4107111a36340868c8cc31a443304b2b87c60f7c23f8308961f0f8c1f08f748cf710a47a6438b80860b4a03bcbb707c60f8421e8b81161e01dc5e2804305a6196c3278beb0d5901de5f58b81161e3d045a08057058206b41f183df07ba246432786511bfe1a0433d8373018e2cac01d838b004e01dc044830b17a10e2e1ef83e101a20e2c5f24beb86660cc45fb8b2a97032e04199908d16552e0648c86510b7a074c0e381cf17e62d045c0892b17d5423601c832517a2059c04480aa9e8310f47a080c716563d341988bf783ea2fda7a0c43d1e81422e0208066a1131af403f81e1027a16da234c51908d13bbe23f830e873f3fcc777839ea10f16a41f9505d817641727fbc1a51fed421615584ff0b31420e02b9082809f013c0e1508388b60baa840c193032a22fa33ec67d0ca537560d085a71baa0ad2723c0bb1c8d41fe12c8b7aa0fb365c32182ac89f713ec27c8426a05b12a4816507b896a0d9c2644e8783423a1a83cc25f1d3d41de27e8528a0eb13f4839c2db0e06062c1ab4e879d0e0332838c205045d41b616d82fc88d711ac836506b8b5241aa837c1d30a5d41b62388542a0d7068c1b783f49c13096470f406b9c1233ba034c4fd07510006035800100d1)))) (q (q (ReplayFast.packedGroup 6 0x3b43b083d707a621a468d885d04220e0c78a88548adb0cac19b8c76895f1af4310405380a60b042608c1b0ada3c544218dab0586366c1608d91056e185c424872d0f7e12bc6d88327088610c422282551baa18145e08f2a895f07440e484af1a7115b621180250422404a28fc1191f2512be129824704aa1d6c3f38a751099128621a8fb2889f12dc3e1431f8b1a160c29640538c2e0b0417d84a100a60c7c1228e6d021211dc12382551001014e16082fb08ee014c18fc2c105f607240e884af0b5640dc1ad82c31822328c69c8d4d1a8a32cc017844f208210f4196832b063e2d2c0d08ec8895f0b0417d845f0e8a185c257877308ee074445782590a3e34e421c8f8e895f0b0417d84a10e8a117c30b81a108ee2a4445787fd0b4e093c7d8856c8943185c16082fb206e1284451835b0b5a40c4357864b1c3e11dc12a88ae894312842d5861689430b0417d903708be12843a084af06b6185c23b88a70fa212dc26586dd0c96095482144af8342185a250d03706b616a425090310c2d12862d4903705820bec22f835b0d5237c436b84cb098e12bc25b84b506b60b04161837d06b21f0c39080ad0942128c0d180cb1bf60cdc6cd47bd889e234a3c5c52b0e5716342b546178c2e2b8c4194617906e1cac3de8b310e56185c41f83d7105202843c54ae38c2e0f4441f4ae18346032a30bc6171052128c41b46178c2e20da56ec1a31e4a0fca30bc61715ba20ca56fc4b71cc92b763de84b70e562b6e0d1836f1cc9185e56d83d30f150e6e35983950736185c1de4adb905220dc3de8ef70e552b6623f904e8bfb03ec15285fd1e4121ae16083e107c61d8c565886a95ab2b5445385a9115d2b562d185a511452b4e74d8ee10d412b4627e8f28959f0b04565c10b07492ae6098852e95630da42518e64953b356c10d8d868deb15942b085988d870d24060445988b214247b946bb8292406a346c1991cc5173e018803518bd122e245848d0b31130621e8f8e88cb087410d8d8a88b713fc7a243c18782144c37c431b865635220d3c5b3034d043e087831a882b3dfc6ee440d86de17ca0b2c16520050f0637a8c8f0dea31fc37a833118cd0e1653683ab14d10dde0d483fa86e3042c18dc4fd074d0ba61b48e6485b3068c7fd41df86da3d6208ac509022904ae7cc8f6880cb0dc436183370256301c0158065066a341c6858fd30c16174c0ef8d0d05e2074416c41df866e342c0958065066a341c1978d0508be0bec7bb83411982077c12281d7009601d473541df9fa6181435e81df1ed2182c2e98df7086e0cdc0958c0700562d6c5af8ce7038a327422380411e462d2c0fd81f908ca119c03380fb17860314260850f0b9e18c413586b085b3340c673811f1f25079e0208f7a8257019419b83351a0e0bcc17b8d0b1a06343422284950856119c28c81cf19cd024e02182bf0cb616dc1c28f6280eb116c0e28e070385019619b83351a0e01941fc837e80cb0cdc1978d0503ce02340488015066a341c2928b6103220194681834117660ba417583a1082a0c6c1e0859907ee0dda032c3370256327403a8c07065e34140f38091011a14945b0819101ea342c0498cc100ca2d6c19a82d90a26343a16cc2bb008200ac240842b1caa3f1408e86bb0d7a196c84481df1f9207e40fd8b0a82570cdc685806500ea301c1978d05066a341c2068d03038a339c28c832680eb019419b8d0b065e341419a8d0703ce0244046852516c2064403a812b19ce146416c842b08ce12561b886c285d30d04174407580ea079a16cc447088a32742068d0283cf0cdc19a8d07065e34140f3831d078e0de20f3c3370d1a327419a8d07065e34141a08d03008a0aec19c806503ce330403d84471a1200c47e986050cb616dc5a8838505b1079e24a84971642079a346c337065e341419a8d07081a340c0da8065038e301c7e9860b0cc6111415d842b066e0cbc68283350056010c7e48f63067241742018cc100f6395c68483850b89125624a83c1064110361a0908283cf079c0f4827c82272e8c7c94065866e019468640d38782417a032c33700ca074c6034065866e343c19a8d07065e341406980651a060d0422a82e70d1a044a032c3371a1e34242688d0b066e2d6c03240d3866e34242688d0b16b60cd4683832f1a0a103468180658726010c0188335065e3f4c302860b0cb61a0403c85d305ae0b4c1c68f9300ca1124069811d01862c2a2f4c0b5032e0a841f190431fce192478d85e8952306a4084825b16c529d627f90788bd3191c36b86490cee17942d581a120f612d405a842b067a032c23f8099094e37e477745cf81f617a42e74a59832a02847644a57850e3a32366c4a706e21b324d3c9b1137a269a522c43f0959290e1f48ed88e0b1674382416d881e12b2067c36720a10326064816d019d28ee15280fb0bdd27862d0813b1f69277605a90608ae715cc13646eb86d61baa18cc36f1cb638fa146c28d0631276e2d48ee28a6313fc298497b896e24862d4906b06de3cea37cc6f9192631ac1988c82923720a441280268ec31d843ae80269107095412989768df31be419983371bb51be66dd83351b511bd637a8333066e375a37acdb7066a3692378c48f06411ad64ac824914691a3e2368473084d045e08b81908cf719ec61f8c45064a310a33dc67b1a6a0ca4699467b8666) (q (ReplayFast.packedGroup 6 0xb0c1c7432387a60f44191438f9b8a0e4c6de43238f621e541a9830b8526185a0a9c72d0646097c1a9830b02a60c8c12f838f072b1cb41a9c6330d620cb41a9438f87562172191c15303b20c8c44285a510aa22140cc814d05860c3c44783d90cfe3c14408430f8e720f34440813b01420dac377415383b2054c187832387a2215444787c70e723bdc444430f8e5a054c12f86330d620d4c196830b878e0f443df861682a70764161832302a6221444081990cfe0f344088f05111d054e191825f058213a40a986b106160e4c10f8c708617087c64341538e5a054a163cd990726363a0a9c199058218cc03e835300660cb4163864f0caa37fc34086cf061e3bbc18583ff080e120c24281531aee0cec71284eb1b11054e0cc83e107260e541c78b8901aa054c2f886031af2167c275435385820d4a274c2c10586224c33f83cd102e2174455828f0c661ac419683539ad60e4c6b2432383b2097c1a988a7110a185c27488a3032e1f44153813b0b560acc19180b30e8113a63e88295050e22ac40b85af0a8e21742b588a3093616ac3a0836d14b10d4e0ec825f0332185c1a9888d0f8e0e5c14a8287111e20442d7854710aa15ac444849b05d312dc17443978e72393c444435384be13a430b863905220b041618397015a3a0c1ad83530e691ac61608c4f072631521cbc5ad0542066409d82b306470f7c16086490c8205ec19183971aed18e62d6819902760a4431acf7d20c918be0508b3089d30764317888510ba185c09d819711460d7c27487d08c670b041618d75072635ea317c13b033218bc30b85ad0522398c1b287308c5f185c1ae813b0b5a06641488e6289d30c0c1538eb7097202ec3398b0b0d320e5c1dd41d985820b0c78a8f29074a2b4456784ed0b1a164c07a818503160f141ac8759059a08bc31a81d90eee226c43c84e90f5a064c09d8ec70fad13a656882c1074a062c1618f290b260d6443c81850b1a0f1444d8acf0eee13b407a82cd045e18d433b86ab02fe161424488a707f60d6c4328eb70fad12260cf83d710ca22d41ae8ec483b3097c1608f15159e3ca41d2818b0586164c1ac81850b1a0f1421180250036008400981d907621dac3b184890ec1076612f81d91e520b0478a83a503160b0c2c98359030a16341e2889310e6108c01282c310ba122610883031a26087c67d41d99e5213b41608f1515a22b3c1d2875901ea0b341178631054a062c161859306b206142c683c507a207641e987a10f321ec41ef85390b361ac425a87a887330f4c3ca41d99e520b041d284ed1e2a2b44567875901ea0b341178635030a0b0c2c683c50316164c0ec82c105860d64012801b0042004c3b0885910a6064c09d8ec70f850766794858505820e940bf83fb06b613b478a8ad1159e1d6407a82cd045e18cc311862f0c7218d433b863f0c620a940c58593030a163416082c306b20f141cc84890b363814274886f03b2204a274c3df1d6e14e435884b710ed122643e8eb7113d0e663ed87c50f960c0c38042cd85822b3c5688f150ea620041d887f907a60f443fe87250f061fac4028ef70f69097e12f8acf0731097e12f82c302d20b343ce83ab0f4a0f443ca87b10a9a1ea4272878e859b097c0b482830c2e09542d3819705621914324862b0bee15243ad862d07561f9c244889e84bf0a0c012801305860b34122816901e6185c274825f0f5a1f7c32485f71cce1d6c40e867f11351f7e3268dc3114e0f4445a44e982d2185c122828309d21e740cb907d0c5b0b0c733875b102219fc44044e98c2e0a0c16184e91e221e0c0cb82ad0c9217dc733875b0fbe19fc3fa44e98c2e0a0c31a862d0bee190432687e709d21d6c3d885a1055d1f9e14183d1079a1e94449875b832e186609d815289d30a0c30b84891102227c3fa8f110c5a19043268dc311260f4c3d044af8a7216842ad4489858619fc1e7829e859b108c01282c302d213a410882130cfe0b34446845b09fe3d0c1ec42cd88460094109827104ca0b0c16684af0726371c6438cdf091236ba257c2c1058636fc6388d9509123372166c2c1058612bc21d821d1a82310466582cd1a6112be1c9821d0c310b3616684af0c9d18661618d4b188e333c69b848980fa0cb424481e10c322462274c2c109d21d6c10e87e68eb70b0468b83931a2113a616184e90ad221546f6821d1a2630ec1968d0e89d3223420f84190eb610442118765047e1fc416082c3111e185c1238cf519ce30bc6758ce919da13a45e782cc8fcf33a41c98cec8eb704641ccc02500261d6a191c69707c20e4c1cc83228f7f2164434819702763df45fa475b82d203ca3a2c4ff04791886333830c810b051413c406b887a0b32029c06b02ce014a035c2c300d615b40298411083e0f5c256405380d6014c0128013058603cc36e856d0e8a188403980848e8b104420f8fd48dbb008400980aa8c430b0c62b456d9b9215b46cd832f18c901ae36e806b00a60094009862080d701ac1e9885c80d7185c141806b048a39a2310c0f3026201ae2118025058601ac10e82151a36372c6da821312320994138864f095e3382035c423004a0b0c0358d390426246413282710c9e1af46a6862119a11b7636e90411ad91b7636e821b042e410402980131a72342c098897c8e5b0a4430b46dd8436087c10b8423004a006c01080130582) (ReplayFast.packedGroup 6 0x3fe2212c49b012e07da20dc1dd09ad0f1681181f684d306c40d68115084a104c210841b1cbe1d143b64069821601a2114c1ad0789089e134822704521c1a262c1a10615122605a8e86890b393c74183630e65120e0d881af17c511ae0d09042889f14ec1818ea0884706bc0fb828308461d0c43a88350f4e02d40d080a101963aa42f0856f0b4219c4458833d07920c0c44a4423835e07dc14184190792107c39987490e361ca425a84a31d49107e20f87970f5e1e2425180258342009220fc0a1032a107c25a80b513ba1c1441e441f90f63af441544198506108c14d844f083202840ca841f10f621b44f0882a889f1ccc3a4873b1d2a1c6a211c4230e661cec38d87290e4e0c3c5618e8a884710640508195083e20ac40685ab1271107e25a80b513ba032c4178edb0bc110663cb879f0f1212d405a8303034223d474543ff851241921eac35f06da1cca1ddc7d307fe10443db83bb0efa1f0420c87b9050a0f543e683691fed0ac620f82b087770ffc3dc87d305220f441dd87cc882306c40d7829b1cc10ffe3dc87d908221df40cb83ff0c9217dc22787c90296108c3db444f8f72065c1ff86490bee0a5430c44239cce1ee220fc6490bee399a20cc7b9035a094c12a82470e9a1f5453a87b288231f643dc80850f6e0a243e9871f07a6393c3e6440784ba1d121ffc7b9052606c40d686d91e620914123874d1cbe1eca042c1b1035e0a6404243c584c211dc0eb43bf86d23a0a1ddce4f0e3d0c8e2b9822e8297052c19143a58b4e3a1a1cdc0090b1a11ac560439999e233d42898cee872f111c218846681d7168407582ae872b0a4c4ec427d84fa0e3e0f4828086a706640cb819511f50c8e0d881af0aa20a02187c197032a1ca2185c5ab1fc9014e1b6835f11810026004805285d30dbc76441d98b5a0762163c4b7058d0b3634e8eb90b950b1e0da81fe85870a8409d8fb6858313fc12042b79b9e31ec6d0832f18d50a962dd806684bf067482141d98bfe40c20a9c19f1ce5033e14982550c9902e60d18e18816f155c3524025896a033a009c29513c1002600481670dba00260048013016e02e4208841f095a15a41a983ff0026002405b8411083e12b42b48394804316ac265401b8332097a009c0b90012009400d8021002621741d583ad10ca1d84420815308be21842278fe30e61054e1608ab905f502e600483d10a9a02dc05c83d10012153405b88690e622184227859d078e216429c815307c20f4c3ca8195027637041cd415381661f0a05bc2c102a602dc0ec832f054a318a0a9c2c102a60e3c1968c85072631ba152c39318b9076616082c3058d02de19b832b016d054e1608dad0726364a05cc2a70f8502de16082c318da0e4c63a400983b22b44567800901720e64012801b0042004c05b8760817302e40a9425f86c612d42624153959e009400d802100261d84166819305823ca42c982c3074a062c1ac81850b1a0f141528ad110ca2164429886907be04ec2cd853910c21cc422780b51fad02e61e88acf004a006c01080130ec22b4405bc85d07622192004c2c103b23ca42c982c3074a062c1ac81850b1a0f1416682a501ea2b3c5688f1502a60adc05b8ad504be0ba40c980b9114e226c43c88af06d23a3c18186a30b9e1a5c00440b983260b0c1e28201056e0ec44498873114604ec181835f096a173c00490450d3e09f42fc82831e4102de0ec80b707a23ca42c282c1074a05fc1fd835b0b260b0c0c58359030a16341e282cd054a13b41e987a10f321ea43d8871d07be0c0c2ce84b50a7202d435986771d3502de1e881d902a6080405c8f290b0a0b041d2817f07f60614161858d078a03d4166830b016e227c44b873d1dee1f2a185c2c11e52164c16183a503160d6443b887d0e6a3bdc3e240b783260d6c15280b681730b04794859305860e940c58359030a16341e282cd054a13b45678ad10eee1dac3b187730b4612d42a0875504fa0a0c74a83d10ef502de16183030b9e04ec1ef82b700121a6c34f86750bde3b5405a8720801304ec35083bb0aea035c26d8b0b0d0e02dc05c800885d30adc161876f0eee1dac3b1886b0b4a066409d835d06063a3c2e786a30d2e17241dd80b70172035c2e084da84bf0b04794859305860e940c58359030a16341e282cd054a13b45678ad104be1dbc3a587770ed61d8c43585a507ae0d74181877b0a720efc35984b90e9d097e16083a5030a3ca42c682cd0402097c1d887a5040605a413e881684bf0b04794859305860e940c58359030a16341e28ad1114e1eb444d887909120d7418186a30ce23b543eb41d983b2185a11fc32d1b010766174879d03b222342d3823f111e097c12a8dc284bf0a5412f423f85d21e741e88885061e21520ecc2e90f3a054c30b81d9111e0f4444288550b5a0c3a0ecc2010846104420f8419052a07643f8823f0eca3cc412fcee90c59076614a82c30406091c4088dc30cfe192444085f70eb5054e0ec815304be1e74174c3d3110a0f5c447861705260e5a12fc15304be0c8c174830b004a006c010801310ba0eb43b0430b81da1e52174c25f02a60c8c1a9840706160eb4203825f02a60c8c1a982e90c2e0a4c076877a86170c2c455440784be054c191835307ff0f5c174c7a507561eb418586170f6206942d782850f0e151c2b5849b0f520ba43bf438f8582))) (q (ReplayFast.packedGroup 6 0x388a19dc53905ae0b4c224833b0d6e1a6474b427784ee0a7a30bc59d09463c7a2fcc0cd0196010c015807d00ce3fa405245ed9f2e1ef22e7c45720d10026004902c8b6f002434744fb801213ea0dfc009037d12f600484bc8aff00245dd40e580120392073c00901cd041600481048abf002471d45438012150a086c0090219009e0048026884f002421343238c8a19043188637064515660308411053a1e120fdc1b1035a07ec3f04541853203ca1ffc5a107fd01d614a84ae804312dc010405780ae01d2189c1a50625140607f9070877f169c1df44e9834a140226dc5ad14fd10960078ba08843003c5ec441b801e2f52209c5a10abd0f1612587e2857300d415c43bf84b217b20acc19d02b109be2d08fb884d30dac5734267850a26f2114c24d1251089e12b8fec844b38ac2e5407780e608a2030c07707ae01820edc3b120fd018603b83d103b61e2403081b1035e01dc730828b100d07ee72f875683b701840d881af00ee39840ed82850f09076e148806184d2106c03087e10ff60efc3f44061883606c40d780771cc2018440381b1035e01dc7308819077e202a030c1b1035a01841018c9a80c309bc1dd81db083613a40fc81fb044e1094742864903620eec0db84e907ba0a9c0bd80fb01fe08946728267093607d461881d1039e00c467e8c050862110c030860508261c342db4267835e0f12113c1b1035e01dc7308789095a10820fdc3bb03f207ec1ee82a704ce136c11344e9834a06643c444db8b5a16a441a441b836206bc03b8e61102a1e8c20d813910620d4c4508eeb14ad106e42d80a10e7d09a6134873f04d220c43d1885b036206bc03b8e61102a09bc1dd81ad0142408c61581fb1142295c1b6841a84d309a4212c1b1035e01dc7308425101604e43c84425836206bc03b8e61095a10941b58e82895b201c09c878888270dac2d68ea90142104a212c42502721c6a212c1b1035e01dc730872684d309a43c48421906a20942d486eb0e5109a620381b1035a045472c842104d2096c7994421880e06c40d681151cb20efc134825b1309104e0d283bb0f4e1e4425b836920a109be209826f10621e8c1dd873f1142390c7168a5684df104c1dd81af04de1ca43c48835016606542d48e4306de189471585e50da2032c2128f5884df0eec0d781a504de1c6c3d380b3096e390c1b786251c56179436880cb084a40fa137c3bb050e04e474286411c5618dc137857503fa02cc3a183bf0e5d104e0d881af00ee39841dd88150e4e206472186250d5638fa13cc649055901de03b84e911621d2441e83bb096e16ac12281a1056a106c1b6886680ef13a42098077032e06840ce871b0e32021412d82610e4e1c8c146874680ef104c2d084e9048a06c40d782b500ee14d42ba853b04f62064393841b06da202a03bc4130b4213a412282b50c8207440e783bb054e01dc12d8261052609e426d8421095a1d1a26dc3bb035a06bc25b88ad09ca33540fd8ca8884319042d083bb054e108445684ad89e613945ca8602884319042d083bb054e106c00786030ae613cc27b8421111509e632186e10c8216841dd84db0ff61ffc25b841b09ca15642618d8c80ef104c2d084e9048a0ad432081d1039e0eec13c84ad09b615fc25b83bb0166091415a8649054e106c2a0800f06ce09740bd87510fca1fb407a80fd00ee1fba2bfc7710b9e1fea2a0c3bb0166190432482a7036206b420d800f06ce0dbc301817b09da03d412187ff0fca1fb43fb84f10a9a1fba26dc3bb036206b43a18723096e045426d84070e6e1c9c8038746895b104c2d084e9048a0ad413c864903a2073c256857f0e321c2432086370c9217dc20984e903a2073c14985410e4e0214790871a8aff0ad432083bb054e15fc20d800f0ae6180a2bfc3bb01660ad432482a70ee203ec0bd8ec707ba0f8443a88a1110e153442344ad87760a9c2bf84b70e861dc405980fb02f509e63208637082613a40e881cf077606c40d7813504f212b425b88190e861c543b882890b9e15043fd45cf836206b408a8407110e22b41d78f34895b06c40d7813504f205d40b986430dc2190471584130b4213a40e881cf07760a9c0ff81fd0c0611342e784ad09ee13c414985ff04ce30147918fbb0bf117fe3ee8407103517e62d0802d03660a4c37d44ad8c8238ac0b983bb03fa06c40d7813504f21cdc4078887095a106a2e7c641036206bc09a82790c6e06b408a85f90e121c9c2e787228bf306c40d681150c820eec15385a102ea180c0d7813504f218dc21087fb10321c542e7c2890a8110863208e2b02e60eec0fe81b1035e04d413c841b06ce0dbc21084ad1012153440644ad8512099c6028cfd018e130c61881f519fd10860d881ad022a06bc09a8279108a21c440a87f705b60a2413384f319f230141938cfc8837191c36b86490bca0eec0d7903f084a3a72209c4e9082610840d78729106a173c20d84ad03ed173e394830f03361e243ab808504b6098440387e1051a20e22e0c5350a7214ec7f545bb879e20ba2b9c6411c56192415380b30342172c115817a8aaf16848328bf50e35106e2ce83bb012e367c412426d84da106c137454d86ea41b22a0c3bb036206b40d78203197e326c67e826d180a07740db8443005a422430244e983623402203c1b1035a101a26dc1b1035a06bc13d82790b1a) (q (ReplayFast.packedGroup 6 0xbf41ad8e82860f06c40d681af19c230946f08d1b196e1474182c4370902010426b423d80c208b40f881f303a208f2137c0fd168d08f627384e5036206bc10c826f060a08f4662851319850c1661b8513186909be68e85131a3108b611684e709ca07e403081b103e607c4136c21919e630bc11ec0650cfa3f4a116c1f90176011419c8061036206b467a8ca503e607c46b18c4b09023f4c30286090d7a37dc6ff86c91ed20c341018d510f7a351c1a08d5b018e129460981d31ac107e60d881af197a086466940bb836206b405d81f90e8e08b43918115047a397c39b84ed0e320ebc1368314845b08b439d874303f21d1c2d183bb096e0184141824b09e62494393806105061044394874909ca03ae29c80ea845b07e43a380bb029608b4393426d80c20a74394826f0e9108b611681b1035a046472f87230496080c67a8c990732139c0e99047180507e63a18061050607e411680ed0e360f1c1e6872f0e7e1bf43a4422d80c205a418a41f981761cec13683df080e1c8c030828307760a9c0d881af063e14bc24181d30e4e080c70e81410c7618f431880ed0e32092407d822d180632f467781f9023a05ea136c73b080e1c8c05d826d03a60c1418a831f060d0c56011801101e50c1e0308283036206b40d781190c260a043938203062a300c64c843b208d0c162038723048e1ca2136c52f01771d0c0308283048a1ca47f086490c8617dc37080bb0e8e101c13087230e3209b4393814b05321cec38d82e982763c82136c71901f6190431b80610506080c70e83230e7604e41e7871a81771ca42d583bb096e018414180bb04b61c8c279826d0e920a6c3938925079a1cea136c061051a1394393814b05321cec03a871a817714343948061036206b438c8263022a1cdc27883af077e09bc211871a8127065472840458176024c022887506c2217a05dc743012701141ea872f06ce2142022c06105060ffc05d82e9012612140224093834616a43388e0c808b0ffc02282e9105602ec0d183bb096e39fc597826d201239941dd8419060a0c1c15e80b31c7e18645988abf0d4600ac021842b088a1a5c2538e110d8a14f48448093077910660d185a91c863b8c312426d85d20ffc022882b1cfe02ec1dd85a9096e106431286db1c863d64265842b04da0cbc59844198346276a174c4190e5109b67b88dff0d0901161ff80bb00c20a0c02284850e5101161ff80bb0b520eec25b8061050602cc0d18ab1083201142648e7505d22a6436d86d10bca19dc71580cd00560eec227882a808b20ac1dd80b3008a186425b8bf10d4638ac0ff80410c6e068c2d486ab093e0f740308283054e2efc15d85c10d66133c09c826c808b20ac1dd80b3096e068c558844d0c4a07fc721849d093e16a41ee80450cf2179c06680cb00821c2c2ab4045877602cc25b81a31562113431281ff1c86127424f85a907ba39fc59782bd008a15742ab8b308abb0eec2adc0b30c31155e31e806105060eec153802b02563dac29d85d70d664224136444d83461aac762441f834616a4740441987fe02ec0308283090902ee1dd83ff096e018414182a701761064059844d083e21c4389883111520f8c2d590671ea2068483284a3093a192432085e50cee38ac34e8e7f165e390c0ff85f90056010403e84d5014a155c0bd441f889a10641ff80bb00c20a0c1e9841f0f21155e84485d6889b02ec030844d053a1e5a226c3bb083202cc1ff80bb096e0184141844d0f1216ac8338f5120ca192433b8e7f065e1e4220cc0bb07fe018438d841908470a743a444198e5216741dd84b70832191c36b903f09461cba20cc061050606c40d682af1e62091412387191cbe1c8a05dc3bb07fe12dc20c84230e661cfc39383d10e92167405d430f875e13c412b8fdc817704e41dd80bb07c6018414181b1035a0c3c39482b30c9219047638e2b054603d40ff84ed0456090c3914423877602cc1ff84b700c20a0c0d685570aa6108c73d85ab20ce3d44832845f0856028404e86490c821794715869d1c8607fc02d804109c2111c0eb86c50d961b1c0decdf70ba616f40de822308ce3d94033442380c207c40f9814d0046006400f80111062108c48d45578832053414f806089ab03ec07e85ec883305341ff806102961354208841910cd13561ff859d029609940a683bb096e018414182a7061e10642ab87330e761ca41f180bb027614e476082b315a6127c32486410c7e19dc71586031c663ad4767844b09a9155e13280230032007c00885571235135626a861e8aaf0eec059859d096e018414190671ea2419424e8099013a192432085f70bca19dc7158eaf0d3a390c0ff80411c9a18742e282bb165e1c3a267c0610506201c0a58411105e20f409d859f0d1912e60a584111139113e76a8eb51d9e391c7b8866f0cd2175432e8f93075a386a226c29d00c10ffe1ff88a100c20a0c741883487ff0ffc43a83d111621d0c3d38195077612e41f1871500c20a0c153829f106a052c2d08557112a3aac32486410c8614e404c809d0bee18fc33b8e2b0dc2180c2ad855d1d5e1bec3808eb51c8e11342678ad887ff018414e82990e8621d442f8819116220d41ff86490c7e0f2c227889480a30154028464d814238a2262c255098918e6357864b1c110c5618a8e1c8c6705dc092462d86d23fd230cc36f0346) (ReplayFast.packedGroup 6 0x134415f83eb0aa615a45bf842f16322ca471784eb16ee2e7c36f4135918e230c1d588ca802f08040b880170479002e0058f0e802f05a41008219026a2fb40c48bb9087a00d40ee81412006005c1018bc717d611ea0eecbb9087a05a41f283e707b2154c2b48bf9066e195c32986c91dae13842bc4189843205a41158b8317da080409a8119026207740f88b2d031215a45fc8bb9066e195c7a3864f03fe262211ec42f040207c40a0423b807201cc4be422b843a08262608bb8840f17547c9420387d20fac0fc41ff8d0211ea0fcc45505dd077e01c80f282e305c45cb821716d506262c88189071e0a7a0eecb1104322bca0a9caa902a625aa0dcc1cd070106c61f483eb05e906be0e88380835b10c41044179960e2bc458281758726386a0b8c219043e2d620b2c0c7074505663068fbc810b02144e54153875a2a6a0a5c19d04dd05065968219162904d65f3821916c9040e4418a7104ae256205dc0fd02a5021653e89b280ef095427284a3082501162d080238142056200fc0bd017e039a00cc0df02c900461b7841e801f312c10c8c2e800f02ec00780190f4e06540a087fb000e01dc022833900c20a0c0d8883503e607c415686490c8218fc31b801103f2007c1018e0519ea10ec136401f9032052c20888951162004c38080a10cd90046011801104c203ca00cc141001e1fec03b80bb00c20a0c41a829903420ab440c86410c6e38741e78894801f003c03083bb096e02ec14180230032007c008808512360db4081829d107a1b4c2dd410384ca0eec0598061050612b43c48195014217d2042c00f00c20eec0a0807701760a0c7f086410c8e18dc36b8085026a05c440181030fd105c6030800f017601dc0a082831fc2190431b8085026a191c36b806105063874132829f079e0eec44e810310ad04d60308283053a1e0470e83cd0f3d021603b806105063f843208637017609940a0814d035a0a7c3f48061050638741e68856801f018405d800f0536156440381ad1015003e1dd84b7000e050403b80bb0166018414182a7036206bc007883d1006207c0d085ab1fc2021425c86490c821ebc1ef813b0ae605ec30180fb0a6a1de4140826120de184a007c3bb00ee02ec0308283001e201c7f086470dae202c081c59d0946077a007c007028201dc05d8045067206c40d7814b010a040c0078135050214d42c78171105e04ec3c4417182ea16741dd84b700c20a0c1538fe10c82180c27b81710f3e06b442b41718b3a0eec25b8061050604ec3cd81790da605c20bcc35b20ea1e320b8c3bb1e5612dc059806105063aac8338e87005604aa081c06105060eec3f087f30f023f8479581ad0c9219b431f8700801f0eec042814b0b3a12dc0038077017602cc0308283054e003c2e0882f0f120f7c0ca8f0b0bfa20b41b88756801f0eec25b806105063f84007857d0ae5003e03082831fc2191431883bb096e2d340dc86410c923cac2ce80b3020605e41ef800f045e1e7c3888eab20ce39ec743849f040d040e0d0859d077612dc05982a702f6180c07d81030a7221fc3b4879f09fa09847598f431121001e0a08077000e02ec030828307760a9c45687ff096e05c40ee881b029622641ef8839082216ac7f088b30c8215cc7d041dd82e2050400387ff115a01dc05d8203077612dc0308283107216ac7f08b4d0c820c8c0bc822b054622cc14e87ab10c606b62d5806105060eec1b680a11d5505c61dd8007115a12dc0a087ff00ee02ec0228061050605c40ba8135035a20e42d58fe10c8a190431881ff1116077440d8203045e13b4781884a845b175c7b541ff87760a9c0d881af09ee180c80685350502206a0d6c3bb096e1ffc38b8061050607c441c82631fc23cac5a68645037206dc31881ad103607760a58085113204ec3d541ad80fe05c41dd81b1040604f40ee822f19ea30bc27a843b006228da0a0c077000e0eec05d80b3008a0ce40308283054e06c40d68115080e07fc456888b10720f840d08fe10c9208b40bd813902821eac1e78898845b06b40d88115080e222c07a80fd0476096c3ba41ff8446018414183bb080e17fc4568839029602142088fe11e5622643d588b30c9204ec77b85390c7e3b9a03bc007036206b412280770e8a397c3ba8253107101de03b824904a61f8203bc00703fe08b403b8821048e1f92116c757048e1d420ffc7ff048e20e20fdc4fd0a59001e003824504aa092c12b81fa800f0eec05d80b3008a018411681cf03a207cc0f8823d060e12dc2d18007061a07fc6ef83990daa0c120ffc5a3077612dc0d881ad035e118c23081ff0a1e33846468de11a3632dc103c041040d0c36614830d184d0e6664880c70995001e1dd84b701660184141870b169a0e640038c91018e1312003c4050802001c0de4399874a30a42618c26860b168c1dd84b701660c1428d846308c207fc614830d89860eec05983a5184620841ba8619106107fe0ff8209808206f20ffc3bb054e06c40d681af192e327c65d81ff1682120422186230c0a3f642c04207805601ec24082091f8e08141038a368413185430885c5041210220dec443005a181430581bd0c0d0c160d881ad035e143c6718de3184e347c1828cb8860f01841418715106a169c83286450dce0c1c423830d110e0eac450831586ea0bfa186c83500c20a0c2a682db1142))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca28fc1811c4d147676584268573195428982b88a37087c69345119ac608644a98cf28a1f12dc73a450b9aba34aa283c0e10425043e087821086670ccc6b844fb89f6299414b89b28a0b2a3452d8295137d140e5438b7b14b513ee149829113950ed61da81e90589105614a841489ef0e4c2f644ed86da2b5a101c203148913ae5748c9289cf29a44ac83af14e10b5632d82d489af2adc55783af12d9134611a82730239133e10f82171a1d0e561ca8a73052e26d21cac29107290ca66b38d690652313225cc95b075625821dbc593076d038e25c8f3281c3038407144cb8b6614c20f7c43103dd129e4ba8abd075e2b221cbc5af0a550d96253890f122a0d9455a41cb83960e5a264c8bf12ea0dbc4b9440b88163e5225cc13506da2612183c4ab060d12b62ba8ec287470aac1d144a792262acc1b38ac4894b16342c1852889170a54523445d8b1a163c22e436393aa27341b189d282db10740b64485917e245c1d7891081770eb405d42c3832e0b0a241c3671cfd11ee0ca863488cf064c2fe444f86ce17a2161c3df05850cc66578cad065230b2192c5711b66322c1998dd286370c94198831a864b353c1928d58870b0e14538444d83263942225c4c11a6911261298968861b0c341238a3c885f130469c4423848e094c4a7441f9a5a349c1988d2281c7038c08e441988320a441458a4a883326dc14289ac851b2a2c5288a8d051a28e220ac1970b42248a068c9c5154e297c52985a701a1104e77481568823166c272851a84cf099c5274287850e2952203c19f12b10cb61968bfd06562ffa196c337065a308205bc59f016e0fca1ccc3990281101627d8ac08803361462983371ad104361988335189902560c2809502190bf617e8e4887ff2a0c54583ab150d0ff606d802687d731441978dea87d334b461e83371a450f9e5438e8314b50f96229850a84a33e24128902112b109461288f8687b725148128a2887b3168c29043d58b26161c29643bd8a96153c2db42818a960a021dbc58d076d0eee27d8528876f12641a743b58aa23cda1d9ca6509ca298a1d4c00505d909be2b1826e87470d3c0a04059820e01621d0c48d0a96109a1ccca430a0a109a1c7c4f3049616fa1c6cbcb00cd0e260cf88bc87030e447d543719abe1052137c56702810946137825114690bae10382ea869f141c2818426826b249c09a433b921e0dac48f43238322254a00cc01914bd0c36519824b14c5056e02a815a860f13ec29543058b5e15aa16bc095004d0b2e33083b285731a441d94091812202340d84149832208420a3c149028e009a0bcc52d09f208420adc3a11de5039601d8127025a020c07280ab02b605e2158c09106410a8e21f8f6c84df093412c8a4084db0aac084811c847b18e47df40e5800e020c01d80e5015508ae1a08e6a82cb00bc19981648413023c08e405185e60ea2002c00500a1081e00285ce8407001424541dd800a1bd208bc005022d0736002876681070014041404f800a013a0dcc005210906c60028e00835f00145e94191800a3b420c7c0051da505e60028de482eb00142af4171800a380a06dc00501b505060028598823b00140c840d1832e0a1c158408789f614b2031c00500a20baa01ec3b114f1006652e83ad12ad005e2688b50800b08f4136800502e2005c0b4800b00322c4457c81b108761b0200cc00502e2005c0b4800b0032080c2608b9a803300140b8801702d2002c0a0818f0b1216541c08529085e021c0da82630446090c7e380191bee2c7c15c826e800b00142608ba6800b08f41368017007a00140318381069e2be2031c03d04da05d411e8017000a05040e68b34800b00d479c864f0d0205d41c98171028205a40d784d1071a001406882d720060ff41c08063039a05e2031c393006a3ce4327868109a20e3400282d707fa0e0416980d50712195434886cf0cb217540ba843d02e20a0c0a08063023a073416b844b08920f6c5758b1303720ecc27585390b3e180c19d8e0c837305c41f283e90a1a13941d88ae50ad23ccc19b8b3e80c70e4c1f283e9130624dc03183b706ca144434641af82822c445a1834f037100f611e865b0c9e3d7c332860d17722be421d8f9a802f09b411e803d0232005c57c8ba7005a06bc1db82070d2906be5dc851303ba0e0200bc11902e20a0c00b822b006a10f4165864f0caa196c34881af17ce08845888393069e0edc3148043076a169437282d70896146a0d7c43d006a0b2c32a8691023205041048b05076e144c0d74209887a00d416586590baa147a01ec23d023209b401e8bb9162208244c4403d8876046401e8af917ae171a01ec43b028200d416586510b7a00f40d88209010e0e0410181cd166d06c65ba8afb04060e042898396807b00d416586590baa0a8c01e8aef15f610bc0d882f116020ccc820403d807a00d403342a383e205c2137cbc7165a080c2174209805a082479c426d89822eaa11ec1cf0281082671a818883ff0cdc82041ef9f9a119a0b8c209043e05c40eec1d102810626016908a82e3005c5ac80df02820e0421783fd1636059c8018131171e2e1c57a851315fe3c220a0c22b1706050410f8b70828308ac0f7822b0b2a005c5aa818f0282090478b826516e607a45a285b903e22c620a0c1c902820f9c1f2816907b105061158b83070210b41fe83e716f2) (ReplayFast.packedGroup 6 0xf6672e83d8860b151c18243ff887a38da101c06104050fd680b89e287d740744d943e5842e087c60543db9bda087415b439b87360c121d3c3eb1afd0e8674c81d687131ba453242a989d20aa2199c4e90666066c47d43818326153a199c4e905522572086c10d066631621b8cc1d182e0cbc5fd42a983460e220a4c2a902910d562b4806a869f2cf4498411382263f22183cc250432302217ecc8d043230d2171c1f305c50bbe1498a2a83f307e417c42e3805201ac16bc4770a5d0ac610d8558854712a42b2830684f709141b84267843a348a0c6c46f084d05960e882e2826b40541fa40e9801a2e42013c0f101d2009a071d02911f90236158808d0de101ae014806b01da099c0b68d01130201ac0f681451d9629140fa895304f6126c1e981351bfa038c0c641359a02037c6fe80f1031a059409a82fd130a016c05984b70c320d3c53b427b80d6099c0b6849b07a623fc68089530aa209ec26d81a307e637f4354818d0dae0bf47ac898484f7154447f836b0205099e1eb806a830b061410e8a9c847f18bc49d41839aaa060c6ab41858a362a720c1c5170a323762035c18300d600a40c2818d1076126c6fe898505fa3ccc09a84b706da0f6c7328550831f068c800418580e601ac0148d0101be07d40f68613031e11d40c2418f830601cc03580291a02037c1f281f503da184c003818f095208240e48184831f05b42da9035031e2602101c3a104fd06160778164830701ac01481ed03ea3404101894d09363cb44be818312a63f6c0068185030e1374378826706b608fc748867b1e6614c2133c44b06fa1c0c1ed850a840701cc309818392a63c5c729816c82cb001c17d82d705fd058e0e4804b0385035e050899280d701ac014823b1a0101ae0c1800b00520f440b6840b00d60bec17f837505de37f44a9805703ad01ae0c1800b0a9600a41e8816d0816001c522857f05461234248806b0b0a0fdc17c80d71bfa0bbc1aa81c91dfd035e4a9894d04f6099c6938cc71a5e30346918165187901ae1e882a3000e05b42bf81830016152c014840b093601ac1118dfd0392035c1fd82f903023d9a06bc37505e2035c0818395074e14c206bc0d7043608740b140d789820ffa035ca4509221234151816d12a6253413d826716da33946948d2f1a4a348c61e820309a6035c1c0806a880b072477243ff9a7234c465084f71a6d060e54881a907a200a4039851f0306036c0b682111a010f9623781c103ad014e029852087b720ec4c282fd096e12fc82a40e1835203821d3c485094e139c01284d685bb0b7413143a38b620dda139c273053d09d60188f8c828308dc13a814085530aa41074277853e0aa413b436583020fea13bc11d04ee050217ec3db06ca0bf44a4436587b6409450f420382da0f94101434f89d239da19dc64b08d50cc62ba8e6481a303446f3836d06d2241a17ec3ab0762250a0b1c1631ae502a62d983ba814f029c0548026847f0d9419d823e80530744014428787a613ea042c085050e122c132828f01090b7e5308aab052a271a155c2cf165d00a6014816d0556073c0f981f5038a0b7c10f84c11b710b7e705821f09823f3c2ae8c1f196218144a98447008237dc5a742ab83a2073c0f981c5098206f60de8ca700823052133c9a71362099a0dec43b098235bc6538c15088e06f211fc4ed123a0d7c48f416588720592014c1d103e6018425484ab080a00a20eec9b5051629220c8c4c11b45062614289a880530f4401440d19bd22a22014c1d1038a064425484ab039e07cc0f681f5048a114c1e683d70aca077413182ab02320f5c0308245125a00a4094823f07fe06245908e5301a20da4805418985be382c21d81b30982087c3058331183e174c0c442ab874e087c2a141dd8aca1584030849b05560d3c71c83a308323d3c0ee8eed05fa31f428144199076018425e82dd200a00a420c8d8285bb37f44b240bd86ae02f4378419187a2073c0f980610aca07441bf837d05f60b741a380090aba3d6c0c8455d8982133c2ae453594b60a444df44cf8982133a20cc9af0832076473a84b713d60a2c4c945259d4e282225fcb3d1ced123e1b786e8874f13046d4434596420d1211fc48f074d058e11f8c5a82bf058c0af811c840f14d454641dd8ac2077410384be88a7074417f434988a60772194c4c10a490b7e26083288053140c8258b7b00510b5e1be82df06920d0416b455d99ee08646b94543898235a221dc43d087610c46dc4535921a0db4555416580f6059228ed0411ae50a1e1438a648733042c1d3858507310b7617f82dd05f50e662c6859307310b7616e837c8a0b0284064448f8b1a164c2cb83988563123c15843e78a0a0f9a176ca0504ae24f20c7c18f0a6a0bb217ac5430ad5018e002811d00c602f40134209869e3a7a045c08b04110bb60c7851c839b037c0e640bf85ea0bb400a80bf0de20d52211c42312ae09245194345868a04722abca6512d6093451f416f8b4205ba224c55704aa11222acc21f1a7d155e8158a62812b062c04a408d811a04722a8c5570aa225722abc25704a629ea2a8c2551319153e0ca88c68a9b29c453683b112b1152e7d290028a7b339c10c8d3e8a6b0794213431b863634f44528d348a63410469c452b92ea148645f836712d911962608d22831b1194285415b82b60d620c1c183031a)) (q (ReplayFast.packedGroup 6 0xcae46b8e3f13a501460288679048a0cea184c5b31f1626fa17bc1a1016a0bdc24486ff074a15bc2f089d70ce23b7c03442f786720ca2178c9bf05d711dc1ce42e7939a16ac7f3907b09062cbc4ee842b1ede17647e242d387a20d541bf42cb88de0b62019c03b0066152a136c1a904d90b261ae8362857324ec12a893083ab37cc83540c5868e0b9a01eca7709720eb401e402f805e03120bdc02f08cd05660178a3a81e700bc0bd40d3805e1722055c02f0bdd020e01786028093012478e4081800e039a026c341009a034a019c0ab025204bc041402f886a00bc2148033005e10d45d28bd10d0619ac0f48b490102177a017c0f300660564017808915f900be21a802f0aaa02245e44159886a0bac0ac802f05720b4a0acc2eb02b22c32079c033006f00dc0b380e51f4a03ca019c03303aa2c7215cc3090cce3fc20eac033164600d4019843517a2170c10e8655162e2c9478482b915da07545934033859610d417584210836109401982c885970b2c17882f7066e0cac1e3837e86570f7c54242f7886a0bc45c08ba485930cdc16442f185d62ec4175843500660b4e2aa8be085970bac165832b17610b2e21a843307c60f8416582f705e20cac57b8b9900860b4c13ac2750cc90b2e165832b17590b2e195843507c20f741bc8af705e62e641658ba886f310d422183e107ba182c3498fd117510cae21a80330aaa0bac5f0838b0c9e196c1958bbd05e22f7415c8bda86572c3c1958bdd05ee2c0a165c51305962c3a15cc3e107ba0ae45ef42eb886a07cc1758029043a2dba175c21f0869034e1bc80d307ee0baa21ac4c1176d0e2e21a8fc086570f8c1f0838a86130cac595415987c60f7c23f832b06120564337444b8342418a028c10b00a215121dcc3b918950ca646b89cd06ce2752115c32904550246194809081170ca40454431865213420a0c32902810236194808c82bf0ca40af439986520e621a2c3290689073619481cc80c70ca4031440b8652141a1fec32907f909be194826e87530ca41d442eb86520baa002c3290009045e194811681070ca4041404f8652013a0d8c329036106be19481ae82eb0ca40ba40db8652036a08ec329023910060d084b5016a122c235419f833e064c4e943f5832a065c47c4247848e25421f8c2530d690f0e1e1822c86e304ec53540dd892a0372070c32901c23e9a105c4470415051e0368071028d0af615e807d07e10d3e1b88dd1069d0ee610c8953185d0e062d58ea28377111c0dd432386460cac1978c6706460cac6dc8323065607c410f8d6e864713046ce42179eb60c8a0d6c0610359039610b80e482e3085c0b840fd8b2603f20adc59302b50cce19982a987da0aa20ccc1990701063e0d2818e817f115405f43b786da0d84549433d865e2b1a181c25d08b505ce0b986ea82a302d409d830302a217c43388697067a15d435040d581aa39c21cec2610a5d0d761fa836906ba277a0c6c47503190dc60c98195032e22f21a4c2e306920dc41cbc3d101a10dc652d8a8907ae26fc24d852486930f5c29a433588e214ba16ac02d03662d2c302836705a9037621884c3066a03742914327842a0002127c0c70dd908de0218f831ec508ae21f845108f20d24205421783e23d6c1158001042e2e4a115cf5b0432087c5ab420b8c1e3f1a0f3c53f04163bf20e5c0310395077606f85411e2d06b60a38e52821b043420040fd8b0a08dc0a440c58b560a8412784f30d7211aa061c31311ad02f60ee8291050a26aa04ac0bf017a3bb203cc095076e0902032c4470359015e0f98d00800300046908d0f006a10dc75d80568003343c000802919e900060008c9f00ca347c0e98c0b006a015c30585d303ce346a032c0570c0e16f4305861b0002327c3718c0b039e33d44958d1a80af3ef468740018002071c6054001872e072468f8b6916ce0ee40328d11038a015c74c8cf505c6000469040658886181432d802d08620aec22280431c2e0c9c1158fc91ec6031406185a3096a13c41d780fd00f21b6c359907b08fa0194300853706e101e6345817b00f20e721dcc1c507710e5e0e48d1f038a33d40e38c0b0886181c2de8396877330ec0f88d00845710c4021844a8003015c73583390002031c1158d148003072468f84430c16174c68d811f00010e5e0e48d1f086211a468d428f89fe0e5a115c22b1a26343c31084a0814b01ec6fa85db0d923da4052828f09c10d9617d834105fd0bb6176825504a6252217ac0610b5e11b423982f486b3032c570833281c7038c53643578b0a1caa15fc0311ef23b720c5c4b50919056e0c5815a84d732a410c8c9a8287164c22c8358802f0afc00b401d890a0072092c3030905035635481771cf901fe12c85a309e20ebc25b80b303360a9c07e83e120223cac32286490c8217ac344817b0c06049479e807f07720354135805d00be050a00ec37505b600741b28356891b02d40cd835f04b24044245ce770c92179433b8f53019512161ba82db0b0e164c78341f983f20bfa0f0c48103c1008681d8020880f101c536819d12e5101e0d2840687433d741d0446f9be60322229c06d0c25112e0168f80887b2a244808367150105460ca80a102a110ee49989c88873087c6d44419896e41421f5c9c914c62a840098aac877711041dd4371886e1b320c4c3eb05220622196c32d06e1) (q (ReplayFast.packedGroup 6 0x32bc0e78c191f3a18146fb8fc703a2369211bc21d1a6903c60e78c1881cf154407880e705da18bc47f41b7885e32240db8515046d039e15c825701cd0af61b480248577128c18c427989460092051c64d04f1000e00180a2854706840cb88da842f10b42718f008283050410b428f93ee0764505427b876e10f2136c9b313963b044e142518b5e0bd43c5407f877e01fa123cf730c260ea2115c2e3045508fe09781aa846f323419b8db48413146469f4203898236ea0fec27f08ba080a0fdc1d10809006e00d856a82e70a5c0b941f98c26147c13641f597ea30e438041c38b963be40fe41738b3e05cc79341b99e323a7a027c04f08a6070a0dbcd5f04f610ba0cfc29705d1030e19780c282a310dc707413586be1002093c36102a1031622b80c482070aec11b4101824214f2043c335010d003e090800e81ff12b482840eb82761baa017c4b70599009607f802f12f22564075828912aa25041418025080e25cc4ba875f210e178c45f40ff804a1322075c959004a25cc4ba8e4f117d0096012824512c603ac23b84cb024d03ae081802480a708041da4025804a00bc4bc83d300a225645fa86490c7e17dc14a8963210222fc19c801d12de3abc02983c712e2004c09d8e9701d6027405882bc81d72fd4324863f002604ec74b82c3013a040415e405387a60144017897912b20a548408ec101fd0096017897907a601444ac8bf50c9219dc14a80eb117e14344ba859d12da014c0cf8489004a3f9c597809d093e3952075c97707a60144017897912b20a541e384e501d503fe1e3897081e70f4c028402f917e0f5c028897512b216ac1488e8d0c921aac07983d112e61324017813481e703cc4b1402f805e2502079c0f312aa1d741a4829b073503ce4ac83d112e603cc1eb805081e70a1474286490bee0f344c38970805f12dc4ac8977005e088c0dc84c4805f12dc059895903420a844bb85a70ebe09444a8846b1e563a1c225802f0c92190403d8487005638ac2e581b700ce0a942e680ff211203ca0dcc4b70166169c28c846108d63a1c2258641005638ac2e58041071a3c8a0c9c0e50a9506460f88f5682eb02cc4bd906b08be1a8c71582c703ad03c64af825304aa263a01ec47705fd00ee07780f1007600f40ba834f048a108c27f830309f63d0c29780d108be07240c88ee50032094c0c94175807a00ec077824506fe16cc21184ff0a5900f601d80ef089100ee0ba803b05c600f410e86f8807b091401d817505c6003401e8375078e0c741ed403d86b603bc01d8039048a05d417182d711fe0bb4059894d01e20d3c2a8837d20b20f6c1b2803d08be0fbc4bd86a91be2032c05082b904a626e20bac0ef048a040c16b80ef0206049c27f82451e8603bc081812701e2034418183e6824f1ad41f8824681cf24ec12989ba807b154401e898504aa094c11f40bf89fe11cc0ba4035806a00c46304049824e012205ec2e306fd02462018497068901ae036806a8117022c0fb406b8122039a030c01b084601842b480bd00d6112400d40bd8aca15841ea81b880c312ac05e81090ad201842548209038e02fc1cb8184817f39b41bf40bd8ad201ac23b828e803702fc05e83d705c60d2400d856900c20a8c0fa83d1085e034421d8183188a06be050890a817f006c2b4806105460b4a05ec01b0ad2018415182d30ad20b8c1d180d1030902560c78353136d006e00d835508ee006e05e85650ac206bc21f847908be126c1e883cd07ae10bc1ea81fb017e02541a88f4f1aa6350c1c98a9513822a5c00d8a8e82c30df40fc415d82ba058408e425988ee132a0cfc95912ea22fc4ee896c81d725644bc80eb12e1064e74189450042262a091c4310815048610e832680a714ac029897f06c22322061c437057d02f61e8837e809b0bcc02640b588262fd203ec19304ae048a028c07d00a2273c05e89b5016a274c1d580c313a902d603e89b5017a169c46b81a1056a190c37083d113b20e5427283c7095e274203ec9b504aa02f2028c9bf017a235c03e89d3136a014449a825907620c4c4ea407d936a014459e80bd0b4e24d412c82b50c8e1b5c324867711ae00744e680b507221e4c4ea8329024212d483d8e9b1fce2cbc225847f08c2118c1678f6300fa3c5432f865d134a19ac2048f85005d02f64ea80bd05ce24d417889a5136a093412f86490d56067c83588d6833f26d4173893513aa02f417889a5049a097c32486ab137e0fb40cf85a913ae0eb44e783f306b60b24599907485e3275405e82f106de235a178c9b505e20b9c49a80bd04a6076217bc3bd1c890bc605e82e7126a0eb46fe89ce85cf0bc44eb412191ae27542d589cd0652122205ec9d307a2275c4e982f713aa0e5412e89a5017a24d44da824504be191c36b86490cee19142f580fb11ae26fc23b819d0242016c02f831511ae0b9c4ea42f793ae0b5c4df40bd861201a6130905b05ae0dea028c9b500d201444eb4069936a09542d388d703420ad432486ab00d2274c71f89d480d309540348be900b6235c17b80bd139901a603480bd803a26fa034c8d713aa091423586470dae192433b85e50b4e06844e680b5165e3f9c83d82cf1c9626fa028c8d713aa13f403482cf017a06a482d835b132e0c2425b80b3139a0dec028833e817b274c19586af0c96235c2d59065017a0a0c3c985e3132d) (ReplayFast.packedGroup 6 0x202052c4bb093102460478053006604a40d483d301220f4427d409180520e9c086809103ed024e590834505ca0472029c08f014a03ec1e982450126014403383810c8a18ac54581390276294454283c9151a014c2a440a584c2023a049c06700a203ec48085350b5611ea047c00703520f4c099861303f2029402883d1011e024c2d980b514722a344808195203e294418f827c81273eb4786828d076a024a047c3d107a60294028852f011d024e54689011516024c54240a58352001c0558133020e02941bd80811e8614bc27c815b062e0b1a055c3d1014a0fdc0d480070a3e036c00481f90c260dec1e9830d09f602ac6f683e9068607a414f8149050214441dc83370a7902ae0448190814b001c1e9905b03f200241d1830d09f602941178c48814b0144047ca8d15160fd41e38e511509006e0d789c8800f06a400381b10262074c072801f1e7e01ac1bd801b030602f45454007830e001c047814701ca0f4c00481f707a20a7a039c58706ee0d2c1bd406780560f4401ec02b01e60fd401e8a7114e600ac1e38e5114d500f601583d311f200ac52d806700d200944fc80b30222014451a802b07a200f2033c02b07a200ac52d8375034e01442d98f8b004a27e447c80b3022228d401ec39502f60f1c1b8402b93f2038c53788f914da068c41382a70166019c0128073007a179c01580cd023602aa01eca6d11f229bc3578e3e805729b4033802511f2209c53780e300e6296c82b854d09fa12dc05985a90346189c2f38e430b960d64066807b008200ac23b8ac114e600f435186d117e23d64095813d159900f65368067004a23e44138a6f01c601cc52d9057007a19c45978a6705b6050a039c4b701660a9c0d18ff30172143c4bd80570d461abc02e805f1c56390c2e5848100f602948448073045902960ac80d31f8e03e430a40738166042a033c11914de12dc47c80b314da16a407181a3104e01cc1f98add1fc6019c56d407394de23e42ad8a6c807b0b3c08980a506fa01cc01e4113859e29bc25b88f901660a9c53680e30346209c012811302863fcc05c850f00ae1a8c02e805f1c56390c2e5812b0786135409e80d28287050c5364113804a0b3c47c8a6d14de038c4138113028715341889056822712dc05982a703463fcc05c850f00ae1a8c02f80991c56390c2e5848109aa034c085c139026e070a052c33911f202cc5368a6f0232029405c897b00ae00ac08940a58232038c5378a6d11f2029428684b7016616a430c8add1fc6050c56d40a595960e1201eca6f13f2038c53688f9014a00f452d8a6702160b3c17c410b896e02cc2d481a3177d029653789f9096e23e405981190346209c7f980b90a1e25ec02b80678d4610ac71586371c86172c2238041090201ec0158067054a17342e886bd0c0202940f381e0807b01cc52d803d070a042c00f84cc80e701cc52d417d92423fcc2bd83d882f30dbc1d584f1073e05dc02b416d82da00a41ab82f5158105b6004825082cf094c374414388561bca0a0c5e307e5042608481b88223097412c40e18282073205fc1a102cd02f600483da816b037c0bc4095826a113a046c369149901b614a80b480c311b405f405786de0754570404f86a6063c13d8094803701b407d40098052015c05e80610012037c10884170052006c0d4804e80c302f4030801b8012037c10884df005213747a1894d005205b40f9801a80c3002406f821109ba103c20e8417041e00a416480bd05c63d0c0d48fa9048e075c0a3840f03da07cc0fe400985c600a405e80e103f202340c284cb03820024030816c801307cc004802908920a1c23240e1838e023605e8029030a0384046858504823a7c0888f1d03ad0386104816d005202f40c2817d02fe0604120858d03ae038410981ed03e609fa046c029017a06140eb8049017a0fec1bd802904820f4c1e380df011a077c00f814284130f4405e4185805208dc11540b986de02e483540bd817a0b8c068802903e606120dbc1b70a26082213dc1a111b101b613d843d06be240a003c00700d902fe00380be80d7001c03542d3800e0eea166c00705ed029e00380a6828f001c0a3418d800e063203cc00700f1009e0038026810f001c04342c9800e0e62054c0070151018e0038062803f001c00f4009800e0022163c0070b6d0b0e00384bc820b001c082424f800e109a117c1f1083d07d68138a02818f130460a4003805a031c001824e832f358c10c8cf281ab03547df416783460b0c1e98a5e81f703ec1bf890901f62a945a982c681f703ec54f83d3138e0f445448aab14c2004e0cb801303ea0a541978ec081f70f1c53080fb079a0f3c16f40fb92122a945a98e82810703ec27a808309b208ba019c167006501c62608d6e80db01c40d4806d07f90b1e2608034803716c400d42c3832a06844d94273882e07044a9424391aa23dc48681f5120903e607b80f90b8902de19880b682bb04740ae827304850afe14d830485730a4c74141d9958a07645374257a076131a11bc4ff1e8508ce1918dcc81e3128c07f4035806a335c0f484391ad100d601a8da701e207cc6b440f1806a369c0148256806b00d46b48257046e03c201ac233086e07c463080351c79095e10d8d34846f36a411b8c6103e2087c6b44237805a08cc21b8e3c846736a413282191a0e08dc78b82230466)))) (q (q (ReplayFast.packedGroup 6 0xf344cf8283144a03ac5094045804e28bc02283d7133d01165168027145e0f4451388ef016a009c51783d1144e16b412a8ea30c921aac47781a107e5009e022899f07a6289c1498553011a01144cf8299028a3bd4012806d13d2097427f8baf01f6021c2c5802680db01b44a388ef0342093436c86490d5602e4762404580da251c4778045142501b650988ef01da267c050806c811b02140468a07050a02345038a2f1c9e23ca046c08501660234477899f0be602d61b58a12811b021404680b5081a264a046c18f010a14ec468808c8167021429d80b711de23840598289011b023447240b7834602dc5018a1306d63b14357864b01da3cc44a340b78346021429d83ed016a00ac819808c816b0a247274015816e0052042c08513e602d405b80bf13dd02d64f8808513e6237c1e889ef06de02d44f54085817a02144fa40bd817a02fe1e889f5017e0f4c4c840bf91be27c44f58ebd13d902164f589f111be0f4404289ee817b27c446f89ef06de0ae44f54015804a28c2006c00d002a078c0d640bb81760f5c4d040bb940a0a4450280b11c9e28b203ec2ed017e02f405880c10b4a24f41d88fbf044e1a9c35189e50bd619c41eb899300fa02ec07a89fd13ee1424501870313f60aac78a40c1940a02fe05e82ed0dd102f605880b986d60dbc50940b7804a281c0588a2f06de02d612a86e8816323c447788e104aa02c4467862d11c902c601283d711e5009601280b301622392059c1a511c102c601288f111de0d34357864b019e2382012c025145a28141498e4e804b02c4012894703b6280a012c0b103460fb41b780250f7624f41d88fbf0d4e1a8c373867105da0e3c18780d502fa16fc14789e513fa118c230857b09de39d424e85fb0cc63d84597905913f500961b780b1034608f401284a305761ba428a80b6816303b405885531326267c4118e4e816305cc50981731d66019a030c94b125e3af4012401188ee07441ea845f01f6108c0fd8061046e001c19980b105263a2c12980130022259a058c0fb11ee27dc52f801912f5015623b81c903a607ec1608055074102ae033802503b240f42d5814b1575029682681b28147078c013409791e60a4c470409385860302044c59d06da128c044404381ae238201fc2a5007e010c1cf409181ee040a047c121032d022632686db0dee3a22009c8bd0112024401288c9118e0da404786e90026039a047c8c9004a02444638369011222dc0cc8adf1171004e00988cd011222dc0488199004a2324463834d0d4a365c35186970012023c462816d057e0a0c45d833d02a902461e888cd0027009404788c5011222dc00988bc811f232404783c7057a231a047c8c9079a233445c8089116e22f414a82791d4d02261e78089011e09e4464408f87a6231c46482bd118a14e41e988c7117a0ccc1498e2481130f5c46640699f1601a2042c16d0506393a041c4b7034216ac159841900421904215820b044901fe14b816a80f70d1c80c4053898233640328c948083130400b4007805e2aa4029800712d5006e00d804080e70284282844b015e02c401682a480a7014c1298a6480a7014c0178aa9078e2a8c48680fb14ca11ac32086490bca0a840cd8a0d016601ec08d80d3027601ca03dc90d040e1a72039c3d31395014e039890d01f629942d5820700a501ce53280fb141a12dc486846b0c8238ac2e586450c623cac2d582a70336213c103830b1cee10ac223848100e6143410580831e0101ce07d890d141a3cac0cd84b7040e39dc240846b0c8238ac2e5830b088e10ac05986490bca032c03d81b50c86191402e805f005e2aa44278aad078a01fc51f8fc71536185430883c7022a171407c84091546080409f838701b100be532808512d6243407d8073048a155c017805b023e05d4506402f810a03ec486836f07da00bc0a980b901662832017c90d01f63b940da802f1419021607680fb0b5224341b781a3109e29947418283010a0504506407381f624341b7838880b313cc1b782d900ae1a9c0bb8ffc80a7067415a86450bd618cc743404d87ca031a020c0b1019900de49e80ed132500ce02780ed066500c624d8dec802f005c0e9801e802f007c018814d032630fc01981e9199234dc0048d3d1a7600dc2bb8edd0c0a005c69f4037888e0102019c2b11a4500c600f8031006e30fa018c01f0066025c004805903ee05a40188097001234ec0298051009a34c422281b703dd016621780090aee34ec029804d080634c419c8d37088a0e4c13a82d080a734f40618d328083071c6504033803e00cc01a8d3b01f6130c0048d3c8067071c01a8d3b05c634f4261857719423e8c06e86bf187e1b240f58cc902a2022418d401f8982303a00dc03f008208c2003c3d1011e00cc029802907a6001c2d983f703a20c941e083c700360faa003c09107a6023c14f8129000e0c04141803300a600a412281a906ee0d6c049849301c20ed412180bf01f6007c25189cb0146299200fc0bf09d6028413640078122023c0198053025200a40d483d318d20fdc003858d0b1e158c13b801f06f5001e1e88053011e00cc01482b701220ffc63483f7000e0cb42b683d302320a7c0f4837b014a01640e880e104660b4c1da85131fbe0fac05089c880b3023c014803300a631a41bd809107a60a7c00381c51e26031403980590d76) (q (ReplayFast.packedGroup 6 0x7c1e881f9053e112413280188023037c141852f07aa00440a485b308ee007e26080148033332469e8527187d004623b800907fe072422f80171dca015411b8a750066004407d801f085e0064260800d194234c416a802080372fec00d8c1c804b0b6c1be4023802e319c5fd80651859006e7b48c00800300042898d0c802f073c00d8023004a009c2608016804f01bc11d80df014d009602d8041043608741718c5b0406147419b8d728047006c02d8041024205a411d401d9a1a30cc0e58c9c80370074098812d003605c4082401780b6005c10d821519ed006e00e812d0092002400d801d03d2008c0e981c70012110426081310072016c00b830d00d601e2011c1d31571006e00d812d0262041200ecfa703be012478e804702bd006e0b8808a802b0dfc068803480270ab47f082a2801b004c006801512790036009801b140a2384501806706da00341e881f50046264c4fb82e3078e27fc09389fb003a0dd44fe83af1ba5008e1e9800c8037004c4708a0300ce00341e881f5140e16740118069127a066c012801b0ce60034011801300ce280c47081a707960dd44ff812513f5006e6cb801a804b0f1c4c9804300fe27fa011c01313ed006e0098067001a0f4450388e10036028414b815680370f4c4c94015802623840068119006e280c1e88a0700ce0a5c044400d8026006c006828311c2280c2d48025002a0a7414d899300460212012c013004e004c0128a0700362384006808d0532264c49e82690079009600d801311c2280c2d4800d05060f5c14d8993010a04e4375802a801b006c0068553011a0094016802f09fe09745d782cd01463cba017c553002623844c98173007900b600d800d005a0aa4009893d005e27fc00988e114060dbc76286a51b2e067c4c986a30ce200944f289f7049211dc2a9808d00ce04944fd8383094a27f481782db1fde043a017c01311c20f3c4c9826900cd00b600d800d004a004c013c2eb13ed003600d8013001a02144708a03140e16a41eb89930516008e09c86eb00cd00360098a07002600341eb804300cd003600d8013004627940068dfd13f900360b6807d002602ec0068a0311c20dbc0d183ab02f2015c16582cf015a016c0df80808047006c0b6807d0232004c05d8a0311c20dbc0d187bb0012088c279824b13ee008c4fe83ab00b2015c1658205015e00b401f40238a8e3bc4170853303ca0634220824e80372804009c013005e094c013825f0c8a1b9c027801b07a2008c46789a113460c3c4ca899b003a26640c5805080470f4c00dc013005e0464011802700c223b4027899d04a6097c32485e50c8a18c40ce8a1106da017404f809b008a017c4f3801b00d9017e009802f0232008c50888ed004e094c09a807314310116009829300890176009802f0232008c476802704a604d450c836d009e267412f86490bca1914064835900be0174057807300da0f5c1774073802600bc08c8023004e0184505804f133a094c12f86450dce416450e830f008901b6009802f0232008c3e780610dce18c412989e707ae13cc2808229145606ec208404f802600bc129802704be19242f285f70232008c0ce8291009e23b4508836d014239bc1ac404f8026009c1e8804f00da23c2027c3d1005e0a44129802704be192433b85e5033a0efc02788f31442283400e8a1b06ce277404a8b2f0dfe3f9c04c809d0121013e017802700ee1134043402f805e013c03983d11046233c059805080e700bc02783d1104601cc03a8a1707a223cc01385ab04aa02d41574075804e16ac017804f07a2208c0398255055e190c370807709ca01d4043c3c7141d01ce1e88013004e23c44d0806d94623af450a404f8026013c030ca2901760052027c013004e0954027848f0161013e0178255009e009c47687cf133a284423586490bca16ac1b68073026e11ac32485f7052202840a7402f81da00ba022c3d7002a28aa017c01300460f4c4a2402380fa0052009c0230012004c01388e3008a2654759802f057e062472740458026008c076893f004e238c1b781668047008c0098a088047008c00988e28047008c01384a303420db414980fe8047004c00383d11415004e011816d002601140308a2b142e0f4c411808680c301b4022802700260684011816d05263a2c32486430bee1b8404b806907a6021c0308051033e283a04bca110c2e288a036c3cf0026008c0b68823010e01141e38a10808b009c009836f01721ba2009c06d11da0694011816d11e6009c17580131e621924355804480db008c0b688f308ee16cc08888dd012e0dcc175852911d2004c27c83d31ba2233c4728f55016e237c4a982c511d501a62d9806880470a0c011806d0506008c01388e506d23fdc05cc24505ad01b6727802680470a0c013802311ca28441e983c7141e16ac83286490bee1d6c02840238506008c286806d0b660f4c088808711e6233c46e80b7078e23aa05bc027094614e474a841511ce09347c58012810f009c0d0836d010e009c2d59065016b19241b6864c8167009c1b681a1010f03c44d1406d8506009c51588ed0f9e128c0d0836d04ae41442ba84b10966085c0b7402388ee009c2d583d10a5e0bac1eb8245066635f432486ab00da25144768a1100462672036ce3f008b0d34472402791de009c51783d1144e16b402283d702da) (ReplayFast.packedGroup 4 0x403c0e280df0982006c003816505f6414c07083f70b6a08fc130800503ba1b0c0128116800f1304004904d0366182c2e9800704c60464094812f01de2f5c7c980631955001e004844101520052001c169001200440e88441002e000c17d816504b6037c07e800b000e0a6c6fe807b0031001e00b801103a2000c17d816504b625f436181c504ba08d406f80fd003e0fe40ae400382d200440f4825d04b6088c0e281d103e209140048283040203a400183d1053626046fe841d079a0b7406883210ada02aa001c00d002e382c004904d0366182c30d85dd0c0a1af41228283053e09940038f5f0046006c00180530766149c6dd400381f6002482680130c8a18ac11084e51216272405080030105007e14f820d12fa16d40d580e10126048a00cc26f053d004600481e900223c5c13280208023004400f81c91dca00241ff80df002e13040f881e91c1600640d982650c0a26040848dff083a13745d78169053e25f407483d1079a058401d8321067234f461f80311a6633347cf402183e2130400c401f802e00440eb827302c6004400b81d70982012c004823903e207a400c826502d2007a00cc019043a36ec635852719b5007e6fe829f18e609ba008c0110012130400f8f1704ca09c418681f10031007e00881f103d205a42608009002e))) (q (ReplayFast.packedGroup 2 0x5c18382fd2026002c19b8c8900ca32d2005c003002e0c1c3569012800b133c001c003043e00140e881c50982001e00b8db9183e01946584003800a07440e280030982005c0de40058006130415882671ae5000e00b801103e2382c00481d1209a06cc30286bd00063c5c14d829904e209944a9841d082e) (q (ReplayFast.packedGroup 1 0x600281c503a2000c00b800103e20134038806504d5000601481d1002e382c0e280a50c16186c00584c10006001c10c80010039002e014904d0006) (ReplayFast.packedGroup 0 0x80031a02000400481f10006003c04781ff0201))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20550 : (runProg 6 (evenMask 217) (s20550,get4 s20550 0) p20550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h74 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u106 (R u74 Z2169 74) 106) 110)
  have u98 := (R u110 (R u106 (R u74 Z2180 74) 106) 110)
  have u122 := (R u110 (R u106 (R u74 Z2181 74) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R (R Z5460 u87 87) u96 96),Z1235,Z1235⟩,⟨(R u49 Z2512 49),(R Z6783 u98 98),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3465⟩,⟨⟨(R u1 Z213 1),Z4676,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1499,(R (R Z5753 u36 36) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z7020,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u127 Z3056 127),(R Z7587 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3883⟩,⟨⟨(R u79 Z744 79),Z5034,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2095,(R Z6491 u122 122),Z2095,Z2095⟩,⟨(R u63 Z3247 63),(R Z7711 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4514 u36 36) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z5498 u87 87),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u113 Z2536 113),Z6861,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨Z262,(R Z4710 u120 120),Z262,Z262⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5781 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2765,(R Z7333 u98 98),Z2765,Z2765⟩,Z3756⟩,⟨⟨(R Z586 u10 10),(R Z4889 u72 72),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1922 u102 102),Z6068,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3096,(R Z7632 u122 122),Z3096,Z3096⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u15 Z766 15),(R Z5100 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2235,(R Z6543 u98 98),Z2235,Z2235⟩,⟨(R u63 Z3268 63),(R (R Z7747 u98 98) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4556 u36 36) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R Z5623 u102 102),Z1392,Z1392⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),Z6973,(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3614⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4743 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2870,(R Z7413 u98 98),Z2870,Z2870⟩,Z3799⟩,⟨⟨(R u15 Z634 15),(R (R Z4957 u87 87) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2004,(R Z6291 u122 122),Z2004,Z2004⟩,⟨(R u63 Z3140 63),Z7652,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u84 Z952 84),(R Z5151 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u110 Z2329 110),Z6592,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3323,(R Z7798 u108 108),Z3323,Z3323⟩,(R (R Z4334 u87 87) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4612 u102 102) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1440 84),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2652,(R Z6994 u98 98),Z2652,Z2652⟩,Z3647⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1799,(R Z5857 u120 120),Z1799,Z1799⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z7482 u108 108) u122 122),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3847⟩,⟨⟨(R u74 Z709 74),(R Z5010 u96 96),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z2034,(R Z6412 u98 98),Z2034,Z2034⟩,⟨(R u110 Z3211 110),(R Z7686 u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩,(R Z4088 u102 102)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5179,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6667 u105 105),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R (R Z7848 u108 108) u122 122),Z3392,Z3392⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4474 u36 36),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 Z1245 26),(R (R (R Z5464 u36 36) u87 87) u102 102),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6813 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3491⟩,⟨⟨(R u65 Z227 65),(R Z4684 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1504,(R (R (R Z5758 u36 36) u102 102) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z7028 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1892,Z6019,Z1892,Z1892⟩,⟨(R u127 Z3063 127),(R (R Z7591 u98 98) u105 105),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5049,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2104 u42 42),Z6497,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z7722 u105 105) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4520 u96 96) u102 102),Z35,Z35⟩,⟨Z1356,(R Z5504 u87 87),Z1356,Z1356⟩,⟨Z2541,(R Z6883 u122 122),Z2541,Z2541⟩,Z3564⟩,⟨⟨(R u86 Z290 86),Z4718,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5785 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2788 86),(R Z7352 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3761⟩,⟨⟨(R u74 Z594 74),(R (R Z4898 u72 72) u120 120),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1928,Z6092,Z1928,Z1928⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7637 u105 105),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z791 79),(R Z5128 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2240 u108 108),(R (R Z6551 u98 98) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z7753 u98 98) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4580 u36 36) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1397 26),(R (R Z5654 u96 96) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2606 49),Z6980,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3618⟩,⟨⟨(R Z376 u24 24),(R (R Z4748 u72 72) u120 120),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1735 u36 36),(R (R Z5814 u102 102) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2883 u24 24),(R Z7424 u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3813⟩,⟨⟨(R u79 Z658 79),(R Z4964 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2010,(R Z6311 u98 98),Z2010,Z2010⟩,⟨(R u127 Z3162 127),Z7660,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5155 u36 36),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u110 Z2377 110),(R Z6607 u105 105),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3327,(R Z7810 u108 108),Z3327,Z3327⟩,(R Z4350 u87 87)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4620 u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1465,(R (R Z5719 u96 96) u102 102),Z1465,Z1465⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6999 u98 98),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3663⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R Z4807 u72 72) u87 87),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1813,(R Z5869 u120 120),Z1813,Z1813⟩,⟨(R u26 Z2983 26),Z7569,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3861⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z5019 u36 36),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z2044,(R Z6447 u122 122),Z2044,Z2044⟩,⟨(R u110 Z3223 110),(R Z7690 u98 98),(R u110 Z3223 110),(R u110 Z3223 110)⟩,Z4102⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5440 u87 87) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6680 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3403,(R Z4434 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4492,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1285 u90 90),(R (R Z5477 u87 87) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2528 113),(R Z6824 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨(R u65 Z238 65),Z4694,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1512 26),(R Z5764 u36 36),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2733 113),(R Z7035 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3729⟩,⟨⟨(R u79 Z555 79),(R (R Z4870 u72 72) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z6028 u122 122),Z1897,Z1897⟩,⟨Z3083,(R Z7604 u122 122),Z3083,Z3083⟩,Z3955⟩,⟨⟨(R u79 Z757 79),(R Z5090 u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨(R u127 Z3255 127),(R (R Z7736 u98 98) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4538 u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1366,(R Z5508 u87 87),Z1366,Z1366⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6960,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3575⟩,⟨⟨(R u15 Z305 15),(R Z4726 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1629,(R Z5791 u102 102),Z1629,Z1629⟩,⟨(R u63 Z2808 63),(R (R Z7361 u98 98) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩,⟨⟨(R u74 Z605 74),(R Z4910 u96 96),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1936,Z6244,Z1936,Z1936⟩,⟨(R Z3122 u108 108),(R Z7643 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2261,(R Z6563 u98 98),Z2261,Z2261⟩,⟨(R u127 Z3293 127),(R (R Z7760 u98 98) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4590 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,(R (R Z5663 u36 36) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2621 113),Z6984,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3633⟩,⟨⟨Z406,(R Z4756 u72 72),Z406,Z406⟩,⟨(R Z1786 u36 36),(R Z5829 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7429 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R Z4982 u102 102),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨Z2024,Z6344,Z2024,Z2024⟩,⟨(R u127 Z3166 127),(R Z7666 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4070⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5160 u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6627 u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3353,(R Z7824 u108 108),Z3353,Z3353⟩,(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4634,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1478,(R (R Z5723 u96 96) u102 102),Z1478,Z1478⟩,⟨Z2687,(R Z7008 u122 122),Z2687,Z2687⟩,Z3680⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4811 u72 72) u87 87),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1850,Z5968,Z1850,Z1850⟩,⟨(R u63 Z3024 63),Z7575,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3873⟩,⟨⟨(R u15 Z731 15),(R Z5024 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2051 u36 36),Z6452,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3235 63),(R Z7695 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4110 u120 120)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5451 u87 87) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2477 u46 46),Z6704,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3451,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4502 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5484 u87 87),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u113 Z2532 113),(R Z6841 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨Z249,Z4702,Z249,Z249⟩,⟨(R u86 Z1534 86),(R Z5777 u36 36),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2750,Z7320,Z2750,Z2750⟩,Z3735⟩,⟨⟨Z565,(R Z4877 u72 72),Z565,Z565⟩,⟨Z1917,Z6056,Z1917,Z1917⟩,⟨Z3091,(R Z7625 u108 108),Z3091,Z3091⟩,(R Z3974 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z5094 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2198,(R Z6535 u98 98),Z2198,Z2198⟩,⟨(R u127 Z3263 127),(R (R Z7742 u98 98) u105 105),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4546 u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1382,(R (R Z5608 u36 36) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2549 49),Z6969,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R u15 Z318 15),(R (R Z4736 u72 72) u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7396 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u15 Z621 15),Z4917,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,Z6264,Z1977,Z1977⟩,⟨(R u63 Z3127 63),(R (R Z7647 u98 98) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4028 u72 72)⟩,⟨⟨Z935,(R (R Z5145 u96 96) u120 120),Z935,Z935⟩,⟨Z2314,(R (R Z6568 u98 98) u122 122),Z2314,Z2314⟩,⟨Z3318,(R (R Z7767 u98 98) u122 122),Z3318,Z3318⟩,(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4604 u102 102),Z139,Z139⟩,⟨Z1413,Z5694,Z1413,Z1413⟩,⟨(R u113 Z2634 113),Z6990,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R Z429 u10 10),(R Z4764 u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1791,Z5833,Z1791,Z1791⟩,⟨(R u49 Z2930 49),(R Z7450 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z5003 u96 96) u102 102),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z2029,Z6408,Z2029,Z2029⟩,⟨Z3199,Z7671,Z3199,Z3199⟩,(R Z4080 u96 96)⟩,⟨⟨Z1023,(R Z5164 u102 102),Z1023,Z1023⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6647,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3373,(R Z7831 u122 122),Z3373,Z3373⟩,(R Z4366 u87 87)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4644,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1494,(R Z5741 u96 96),Z1494,Z1494⟩,⟨(R Z2694 u120 120),Z7014,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3688⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5992 u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u127 Z3045 127),Z7579,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3879⟩,⟨⟨(R u15 Z737 15),(R Z5028 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6472 u105 105),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3240 63),(R Z7704 u122 122),(R u63 Z3240 63),(R u63 Z3240 63)⟩,Z4118⟩,⟨⟨Z1141,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1141,Z1141⟩,⟨(R u110 Z2495 110),(R Z6712 u122 122),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3458,Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4466,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1236 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2514 49),Z6806,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨(R u65 Z221 65),Z4678,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,(R (R Z5755 u36 36) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2712 49),(R Z7021 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3701⟩,⟨⟨(R u15 Z531 15),(R (R Z4860 u36 36) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1873,(R Z6007 u105 105),Z1873,Z1873⟩,⟨(R u127 Z3057 127),(R Z7588 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3884⟩,⟨⟨(R u79 Z745 79),Z5043,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2096,(R Z6492 u122 122),Z2096,Z2096⟩,⟨(R u127 Z3248 127),(R Z7713 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4516 u36 36) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,(R Z5499 u87 87),Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R Z6868 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R Z270 u22 22),(R Z4712 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5782 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,(R Z7338 u108 108),Z2767,Z2767⟩,Z3758⟩,⟨⟨(R Z588 u10 10),(R Z4890 u72 72),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1923,(R Z6079 u105 105),Z1923,Z1923⟩,⟨Z3097,(R Z7633 u98 98),Z3097,Z3097⟩,(R Z3998 u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z5101 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6544 u98 98),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z7749 u98 98) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4568 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,Z5628,Z1393,Z1393⟩,⟨Z2594,Z6974,Z2594,Z2594⟩,Z3615⟩,⟨⟨Z354,(R Z4745 u72 72),Z354,Z354⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5809 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2871,(R Z7418 u108 108),Z2871,Z2871⟩,Z3800⟩,⟨⟨Z643,(R Z4960 u87 87),Z643,Z643⟩,⟨Z2006,(R Z6292 u122 122),Z2006,Z2006⟩,⟨(R u127 Z3151 127),Z7653,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z969 u87 87),(R Z5152 u36 36),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u110 Z2330 110),Z6596,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3324,Z7801,Z3324,Z3324⟩,(R (R Z4336 u87 87) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4614 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5715 u36 36) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2658,(R (R Z6995 u98 98) u105 105),Z2658,Z2658⟩,Z3649⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1808,Z5858,Z1808,Z1808⟩,⟨(R u26 Z2972 26),(R Z7487 u122 122),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3854⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R Z5012 u36 36) u102 102),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R u110 Z3213 110),(R Z7687 u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩,Z4092⟩,⟨⟨(R u86 Z1057 86),(R Z5187 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6668 u105 105),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7852 u122 122),Z3395,Z3395⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4478 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,(R (R Z5469 u36 36) u87 87),Z1254,Z1254⟩,⟨(R u113 Z2525 113),(R Z6817 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨(R u65 Z232 65),Z4686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1506 26),(R (R Z5759 u36 36) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2727 113),(R Z7029 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3722⟩,⟨⟨(R u79 Z545 79),(R (R Z4866 u36 36) u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1893,Z6020,Z1893,Z1893⟩,⟨Z3068,(R (R Z7592 u98 98) u108 108),Z3068,Z3068⟩,(R Z3931 u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z5051 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2105 u42 42),(R Z6511 u105 105),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3252 127),(R (R Z7726 u108 108) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4522 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1361,(R Z5505 u87 87),Z1361,Z1361⟩,⟨(R u49 Z2542 49),Z6921,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3566⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4720,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5787 u36 36) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),(R Z7353 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3762⟩,⟨⟨Z599,(R Z4899 u72 72),Z599,Z599⟩,⟨Z1930,(R Z6099 u122 122),Z1930,Z1930⟩,⟨(R Z3119 u122 122),(R Z7638 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5129 u102 102),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2248,(R (R Z6552 u98 98) u108 108),Z2248,Z2248⟩,⟨(R u63 Z3273 63),(R (R (R Z7754 u98 98) u105 105) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4582 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1398 26),(R Z5659 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2608 49),(R Z6981 u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3619⟩,⟨⟨(R Z377 u24 24),(R Z4749 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5824,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2884 u24 24),Z7425,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3816⟩,⟨⟨(R u79 Z660 79),(R Z4965 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2013,(R Z6312 u98 98),Z2013,Z2013⟩,⟨(R u127 Z3163 127),(R Z7661 u105 105),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4052⟩,⟨⟨(R u84 Z1004 84),(R Z5156 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u110 Z2378 110),(R Z6608 u105 105),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3328,(R (R Z7811 u108 108) u122 122),Z3328,Z3328⟩,(R Z4352 u87 87)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4628,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1467,(R (R Z5720 u96 96) u102 102),Z1467,Z1467⟩,⟨Z2681,(R (R Z7000 u98 98) u122 122),Z2681,Z2681⟩,Z3665⟩,⟨⟨(R u74 Z496 74),(R (R Z4808 u72 72) u87 87),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1814,Z5890,Z1814,Z1814⟩,⟨(R Z2986 u42 42),Z7570,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3864⟩,⟨⟨(R u15 Z726 15),(R Z5020 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2045,(R Z6448 u122 122),Z2045,Z2045⟩,⟨(R Z3225 u122 122),(R (R Z7691 u98 98) u105 105),(R Z3225 u122 122),(R Z3225 u122 122)⟩,Z4104⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5443 u87 87) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6687 u108 108) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434,(R Z4436 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5478 u87 87) u102 102) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6828 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3501⟩,⟨⟨(R u65 Z239 65),Z4696,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1513 26),(R (R Z5765 u36 36) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2738 113),(R Z7036 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3730⟩,⟨⟨(R u79 Z556 79),(R (R Z4872 u72 72) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨Z3085,(R Z7611 u122 122),Z3085,Z3085⟩,Z3959⟩,⟨⟨(R u15 Z759 15),(R (R Z5091 u87 87) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2191,(R Z6530 u122 122),Z2191,Z2191⟩,⟨(R u127 Z3257 127),(R Z7739 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4540 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R (R Z5598 u36 36) u96 96),Z1369,Z1369⟩,⟨(R u49 Z2546 49),(R Z6961 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3577⟩,⟨⟨(R u15 Z308 15),Z4730,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1630 u24 24),(R Z5792 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2811 63),(R Z7365 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩,⟨⟨(R Z616 u108 108),(R Z4911 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1937,Z6248,Z1937,Z1937⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7644 u98 98),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R Z4018 u72 72)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5138 u36 36) u96 96),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6564 u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3296 127),(R (R Z7761 u98 98) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4318 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4592 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1406 26),(R Z5668 u36 36),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2622 113),Z6985,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3635⟩,⟨⟨(R u1 Z421 1),(R (R Z4757 u72 72) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1787 u36 36),Z5830,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7433 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4989,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z2025,(R Z6348 u122 122),Z2025,Z2025⟩,⟨Z3177,(R Z7667 u105 105),Z3177,Z3177⟩,Z4072⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z5161 u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6628 u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3357,(R Z7825 u108 108),Z3357,Z3357⟩,(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4636,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1479,(R (R Z5724 u96 96) u102 102),Z1479,Z1479⟩,⟨(R u84 Z2688 84),Z7009,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3682⟩,⟨⟨(R (R u74 Z506 74) u90 90),(R (R Z4812 u72 72) u87 87),(R (R u74 Z506 74) u90 90),(R (R u74 Z506 74) u90 90)⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R u63 Z3025 63),Z7576,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3874⟩,⟨⟨(R u15 Z732 15),(R Z5025 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2052 u36 36),(R Z6456 u98 98),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3237 63),(R (R Z7696 u98 98) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5452 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2478 u46 46),(R Z6707 u122 122),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3452,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5487 u87 87),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u113 Z2533 113),(R (R Z6843 u98 98) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨Z251,Z4704,Z251,Z251⟩,⟨(R u86 Z1535 86),(R Z5778 u36 36),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2753,Z7321,Z2753,Z2753⟩,Z3738⟩,⟨⟨Z574,(R Z4878 u72 72),Z574,Z574⟩,⟨(R Z1918 u102 102),Z6060,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3093,(R (R Z7626 u108 108) u122 122),Z3093,Z3093⟩,(R Z3978 u72 72)⟩,⟨⟨(R u15 Z763 15),(R Z5096 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2199,(R Z6536 u98 98),Z2199,Z2199⟩,⟨(R u63 Z3265 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4166⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4548 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1388,(R Z5613 u36 36),Z1388,Z1388⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6970 u122 122),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3593⟩,⟨⟨(R u15 Z320 15),(R Z4739 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7397 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨(R u15 Z622 15),Z4919,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1978,(R Z6272 u105 105),Z1978,Z1978⟩,⟨(R u63 Z3128 63),(R Z7649 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4030 u72 72)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z5146 u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2317 u46 46),Z6572,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3319,(R (R Z7768 u98 98) u122 122),Z3319,Z3319⟩,(R (R Z4327 u87 87) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4606 u102 102),Z141,Z141⟩,⟨(R u84 Z1428 84),(R (R (R Z5708 u36 36) u96 96) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2636 113),(R Z6991 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3642⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4765 u72 72) u120 120),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨(R u49 Z2932 49),(R (R Z7452 u98 98) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩,⟨⟨(R u74 Z702 74),(R Z5006 u96 96),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z2030,(R Z6409 u98 98),Z2030,Z2030⟩,⟨(R Z3200 u46 46),(R Z7672 u122 122),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4084 u36 36)⟩,⟨⟨Z1037,Z5167,Z1037,Z1037⟩,⟨Z2401,(R (R Z6655 u105 105) u108 108),Z2401,Z2401⟩,⟨Z3375,(R Z7832 u122 122),Z3375,Z3375⟩,(R Z4368 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4646,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1495,(R Z5748 u96 96),Z1495,Z1495⟩,⟨Z2700,(R Z7015 u122 122),Z2700,Z2700⟩,Z3690⟩,⟨⟨(R u15 Z518 15),(R (R Z4855 u72 72) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5996,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z3049 127),Z7580,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩,⟨⟨(R u15 Z741 15),Z5031,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z6476 u108 108),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3241 63),(R Z7706 u105 105),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4120⟩,⟨⟨Z1142,(R (R Z5456 u87 87) u96 96),Z1142,Z1142⟩,⟨(R Z2505 u108 108),(R Z6721 u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3460,(R Z4458 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4468,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z1238 26),(R (R Z5462 u87 87) u96 96),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u49 Z2516 49),Z6807,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3488⟩,⟨⟨(R u65 Z225 65),Z4680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1501 26),(R (R Z5756 u36 36) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2717 49),(R Z7025 u105 105),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3703⟩,⟨⟨(R u79 Z539 79),(R (R Z4863 u36 36) u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1885,(R Z6008 u105 105),Z1885,Z1885⟩,⟨(R u127 Z3061 127),(R Z7589 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3885⟩,⟨⟨(R u79 Z747 79),(R Z5044 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2099,(R Z6495 u98 98),Z2099,Z2099⟩,⟨(R u127 Z3249 127),Z7716,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4518 u96 96) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1349,(R (R Z5500 u87 87) u120 120),Z1349,Z1349⟩,⟨(R u113 Z2538 113),(R (R Z6877 u108 108) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨(R Z272 u22 22),Z4714,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5783 u36 36) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u22 22),(R Z7342 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3759⟩,⟨⟨Z590,(R (R Z4891 u72 72) u120 120),Z590,Z590⟩,⟨Z1925,(R Z6083 u108 108),Z1925,Z1925⟩,⟨Z3106,Z7635,Z3106,Z3106⟩,(R Z4000 u72 72)⟩,⟨⟨(R u15 Z768 15),(R Z5118 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2237 u105 105) u108 108),(R (R Z6547 u98 98) u105 105),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7751 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4574 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z5639,Z1394,Z1394⟩,⟨(R u49 Z2597 49),Z6975,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨Z364,(R Z4746 u72 72),Z364,Z364⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5811 u102 102) u120 120),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2880,Z7420,Z2880,Z2880⟩,Z3810⟩,⟨⟨(R u79 Z647 79),(R Z4962 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2007,Z6304,Z2007,Z2007⟩,⟨(R u127 Z3152 127),(R Z7655 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5153 u36 36),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2347 u105 105),(R Z6599 u122 122),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3325,(R Z7806 u105 105),Z3325,Z3325⟩,(R Z4340 u87 87)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4616 u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1447,(R (R Z5716 u36 36) u96 96),Z1447,Z1447⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6996 u98 98) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3651⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1809,Z5859,Z1809,Z1809⟩,⟨(R u26 Z2978 26),Z7567,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3859⟩,⟨⟨(R u74 Z714 74),(R Z5015 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z2039,(R Z6428 u105 105),Z2039,Z2039⟩,⟨(R u110 Z3217 110),(R Z7688 u98 98),(R u110 Z3217 110),(R u110 Z3217 110)⟩,Z4098⟩,⟨⟨(R u86 Z1058 86),(R (R Z5432 u87 87) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6671 u105 105) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3397,(R Z4430 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1274,(R (R Z5472 u36 36) u87 87),Z1274,Z1274⟩,⟨(R u113 Z2526 113),Z6818,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u65 Z233 65),Z4688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1507 26),(R (R Z5760 u36 36) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2731 113),(R (R Z7030 u108 108) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3725⟩,⟨⟨(R u79 Z550 79),(R (R Z4867 u36 36) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1894,Z6023,Z1894,Z1894⟩,⟨Z3071,(R Z7594 u98 98),Z3071,Z3071⟩,(R Z3939 u102 102)⟩,⟨⟨(R u79 Z752 79),Z5052,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2107 u42 42),(R Z6515 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3253 127),(R Z7731 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4530 u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1362,(R (R Z5506 u87 87) u120 120),Z1362,Z1362⟩,⟨(R u49 Z2543 49),(R Z6922 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨Z300,(R Z4722 u120 120),Z300,Z300⟩,⟨(R Z1627 u24 24),(R Z5788 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7354 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3763⟩,⟨⟨(R u74 Z602 74),(R (R Z4901 u72 72) u120 120),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1931,(R Z6100 u122 122),Z1931,Z1931⟩,⟨(R (R Z3120 u108 108) u122 122),Z7641,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5134,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2249,(R Z6559 u98 98),Z2249,Z2249⟩,⟨(R u63 Z3274 63),(R (R Z7757 u98 98) u105 105),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4584 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,(R (R Z5660 u96 96) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2609 49),(R Z6982 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3620⟩,⟨⟨(R Z378 u24 24),(R Z4750 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1737 u42 42),(R Z5825 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2885 u24 24),Z7426,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3817⟩,⟨⟨Z671,(R Z4980 u96 96),Z671,Z671⟩,⟨Z2015,Z6316,Z2015,Z2015⟩,⟨(R u127 Z3164 127),(R Z7662 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4062 u87 87)⟩,⟨⟨(R u84 Z1005 84),(R Z5157 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6619,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3351,Z7815,Z3351,Z3351⟩,(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4630,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1470,(R (R Z5721 u96 96) u102 102),Z1470,Z1470⟩,⟨(R u84 Z2682 84),Z7001,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3668⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R (R Z4809 u72 72) u87 87),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1815,Z5955,Z1815,Z1815⟩,⟨Z3018,(R Z7572 u105 105),Z3018,Z3018⟩,Z3866⟩,⟨⟨(R u15 Z728 15),(R Z5021 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2046,Z6450,Z2046,Z2046⟩,⟨(R u63 Z3233 63),(R (R Z7692 u98 98) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4106⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5445 u87 87) u102 102),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2454,(R (R Z6688 u108 108) u122 122),Z2454,Z2454⟩,Z3437,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5479 u87 87) u102 102),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2530 113),(R Z6829 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨Z244,(R Z4698 u120 120),Z244,Z244⟩,⟨Z1516,(R Z5775 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2743 113),(R Z7297 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3732⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4873 u72 72) u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1912,Z6052,Z1912,Z1912⟩,⟨Z3086,(R Z7617 u122 122),Z3086,Z3086⟩,(R Z3963 u120 120)⟩,⟨⟨(R u15 Z760 15),(R (R Z5092 u36 36) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2192,(R Z6531 u122 122),Z2192,Z2192⟩,⟨(R u127 Z3258 127),(R (R Z7740 u98 98) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4542 u96 96) u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1370,(R (R Z5599 u96 96) u102 102),Z1370,Z1370⟩,⟨(R u49 Z2547 49),(R Z6966 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨(R u15 Z309 15),Z4732,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1631 u24 24),(R (R Z5793 u102 102) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),(R Z7390 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3769⟩,⟨⟨Z618,(R Z4912 u102 102),Z618,Z618⟩,⟨Z1940,(R Z6256 u98 98),Z1940,Z1940⟩,⟨Z3124,(R Z7645 u98 98),Z3124,Z3124⟩,(R Z4020 u72 72)⟩,⟨⟨Z917,(R (R Z5139 u96 96) u102 102),Z917,Z917⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6566 u98 98) u122 122),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7762 u98 98) u108 108) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩,(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4600 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1407 26),(R Z5671 u36 36),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2623 113),(R Z6986 u105 105),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3637⟩,⟨⟨(R u1 Z424 1),(R (R Z4758 u36 36) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1788 u36 36),Z5831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2926 49),(R Z7443 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3828⟩,⟨⟨(R Z695 u46 46),(R Z4993 u102 102),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2027,Z6404,Z2027,Z2027⟩,⟨Z3195,(R Z7668 u108 108),Z3195,Z3195⟩,Z4076⟩,⟨⟨(R u84 Z1016 84),(R (R Z5162 u102 102) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u110 Z2390 110),(R Z6631 u105 105),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3359,(R (R Z7826 u108 108) u122 122),Z3359,Z3359⟩,(R Z4362 u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4638 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1480,(R Z5727 u96 96),Z1480,Z1480⟩,⟨(R u84 Z2689 84),(R Z7010 u105 105),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3684⟩,⟨⟨Z512,(R (R Z4838 u72 72) u96 96),Z512,Z512⟩,⟨Z1854,Z5988,Z1854,Z1854⟩,⟨(R u63 Z3031 63),(R Z7577 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3875⟩,⟨⟨(R u15 Z734 15),(R (R Z5026 u102 102) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2061,Z6460,Z2061,Z2061⟩,⟨(R u63 Z3238 63),Z7697,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4114⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5453 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2479,(R Z6708 u122 122),Z2479,Z2479⟩,Z3455,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5495 u87 87),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2534 113),(R Z6846 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩,⟨⟨Z258,Z4706,Z258,Z258⟩,⟨(R u86 Z1546 86),(R Z5779 u36 36),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2755,(R Z7322 u98 98),Z2755,Z2755⟩,Z3739⟩,⟨⟨Z583,(R Z4879 u72 72),Z583,Z583⟩,⟨(R Z1919 u102 102),(R Z6063 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3094,Z7630,Z3094,Z3094⟩,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z5098 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2212,(R Z6539 u98 98),Z2212,Z2212⟩,⟨(R u63 Z3266 63),(R Z7745 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4168⟩⟩,⟨⟨⟨Z88,(R Z4550 u96 96),Z88,Z88⟩,⟨Z1389,(R Z5615 u36 36),Z1389,Z1389⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6971,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3595⟩,⟨⟨(R u79 Z341 79),(R (R Z4740 u72 72) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5804 u102 102) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),Z7411,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R u15 Z630 15),(R (R Z4955 u87 87) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2001,Z6284,Z2001,Z2001⟩,⟨(R u63 Z3136 63),(R Z7650 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4032 u72 72)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5147 u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2318 u46 46),(R Z6579 u105 105),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,Z7774,Z3320,Z3320⟩,(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨Z146,(R Z4608 u102 102),Z146,Z146⟩,⟨(R u84 Z1429 84),(R (R Z5711 u36 36) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2645,(R Z6992 u98 98),Z2645,Z2645⟩,Z3644⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4800 u72 72) u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1797,Z5853,Z1797,Z1797⟩,⟨(R u113 Z2953 113),(R Z7460 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩,⟨⟨(R u74 Z703 74),(R Z5008 u96 96),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z2032,(R Z6410 u98 98),Z2032,Z2032⟩,⟨(R Z3201 u46 46),(R (R Z7681 u108 108) u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4086 u102 102)⟩,⟨⟨Z1038,Z5168,Z1038,Z1038⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6663 u105 105),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z7846 u108 108),Z3378,Z3378⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4648,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1496,(R (R Z5750 u96 96) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2705 49),(R Z7017 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3691⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1869 u108 108),Z5999,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z3050 127),Z7585,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩,⟨⟨(R u79 Z742 79),Z5032,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6487,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3242 63),(R Z7707 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4130 u87 87)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5458 u87 87) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),Z6723,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3462,(R Z4460 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4470 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z1239 26),(R (R Z5463 u87 87) u96 96),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2518 49),(R Z6808 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨(R u65 Z226 65),(R Z4682 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1503,(R (R Z5757 u36 36) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2718 49),(R (R Z7026 u105 105) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3706⟩,⟨⟨(R u79 Z543 79),(R (R Z4864 u36 36) u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1886,(R Z6012 u108 108),Z1886,Z1886⟩,⟨(R u127 Z3062 127),(R Z7590 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3886⟩,⟨⟨(R u79 Z748 79),Z5047,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2102,(R Z6496 u98 98),Z2102,Z2102⟩,⟨(R u127 Z3250 127),(R Z7717 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4519 u96 96) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,(R (R Z5503 u87 87) u120 120),Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R Z6882 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3543⟩,⟨⟨(R u86 Z281 86),Z4716,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5784 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2778 u22 22),(R Z7343 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3760⟩,⟨⟨(R u74 Z593 74),(R Z4892 u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1927,Z6091,Z1927,Z1927⟩,⟨Z3115,Z7636,Z3115,Z3115⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z788 79),(R Z5127 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2238 u105 105) u108 108),(R (R Z6548 u98 98) u105 105),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨(R u63 Z3271 63),(R Z7752 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4578 u36 36) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1395 26),(R (R Z5653 u36 36) u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2598 49),(R Z6976 u105 105),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨Z366,(R Z4747 u72 72),Z366,Z366⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5812 u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2882 u24 24),Z7423,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3811⟩,⟨⟨(R u79 Z656 79),(R (R Z4963 u87 87) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2009,Z6308,Z2009,Z2009⟩,⟨(R u127 Z3154 127),(R Z7659 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5154 u36 36) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6600 u122 122),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3326,(R (R Z7807 u105 105) u122 122),Z3326,Z3326⟩,(R Z4348 u87 87)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4618 u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1464,(R (R Z5717 u96 96) u102 102),Z1464,Z1464⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6998 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3661⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z4805 u72 72) u87 87),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1812,(R Z5860 u120 120),Z1812,Z1812⟩,⟨(R u26 Z2980 26),(R Z7568 u98 98),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3860⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z5017 u36 36),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨Z2040,(R Z6445 u122 122),Z2040,Z2040⟩,⟨(R u110 Z3219 110),(R Z7689 u98 98),(R u110 Z3219 110),(R u110 Z3219 110)⟩,Z4100⟩,⟨⟨(R Z1075 u87 87),(R Z5439 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6672 u105 105) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3399,(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u90 90),(R (R Z5476 u87 87) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6819 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨(R u65 Z237 65),Z4692,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1510,(R Z5762 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2732 113),Z7034,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3726⟩,⟨⟨(R u79 Z551 79),(R (R Z4868 u72 72) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1896,(R Z6027 u122 122),Z1896,Z1896⟩,⟨Z3079,(R (R Z7596 u98 98) u122 122),Z3079,Z3079⟩,Z3943⟩,⟨⟨(R u79 Z753 79),(R Z5054 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2108 u42 42),(R Z6516 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3254 127),(R Z7733 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4534 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1364,(R (R Z5507 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2544 49),Z6959,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3574⟩,⟨⟨(R u15 Z302 15),(R Z4724 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1628 u24 24),(R Z5790 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2806,(R Z7355 u98 98),Z2806,Z2806⟩,Z3764⟩,⟨⟨(R u74 Z603 74),(R Z4906 u87 87),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1934,Z6236,Z1934,Z1934⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7642 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2252,(R Z6560 u98 98),Z2252,Z2252⟩,⟨(R u127 Z3291 127),(R (R (R Z7758 u98 98) u105 105) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4587 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,(R Z5662 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2610 49),Z6983,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨(R Z379 u24 24),(R (R Z4753 u72 72) u87 87),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R u49 Z2914 49),(R Z7428 u105 105),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3823⟩,⟨⟨(R Z692 u10 10),(R Z4981 u36 36),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z2016,Z6340,Z2016,Z2016⟩,⟨(R u127 Z3165 127),Z7665,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4064 u87 87)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z5159 u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6620,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3352,(R Z7817 u122 122),Z3352,Z3352⟩,(R Z4355 u87 87)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4632,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1471,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1471,Z1471⟩,⟨(R u84 Z2683 84),Z7007,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3670⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1817,Z5956,Z1817,Z1817⟩,⟨(R u63 Z3019 63),(R Z7573 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3868⟩,⟨⟨(R u15 Z730 15),(R Z5023 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2050,Z6451,Z2050,Z2050⟩,⟨(R u63 Z3234 63),(R Z7694 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4108⟩,⟨⟨(R u86 Z1112 86),(R Z5450 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2476 u46 46),Z6703,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3445,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5480 u87 87) u102 102),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2531 113),(R Z6840 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨Z247,(R Z4700 u120 120),Z247,Z247⟩,⟨(R u26 Z1519 26),(R (R Z5776 u36 36) u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2745 113),(R Z7306 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨Z562,(R (R Z4874 u72 72) u102 102),Z562,Z562⟩,⟨Z1913,Z6055,Z1913,Z1913⟩,⟨Z3087,(R (R Z7622 u105 105) u122 122),Z3087,Z3087⟩,Z3967⟩,⟨⟨(R u15 Z761 15),(R (R Z5093 u87 87) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2193,(R Z6532 u122 122),Z2193,Z2193⟩,⟨(R u127 Z3259 127),(R Z7741 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4544 u96 96) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1371,(R Z5606 u96 96),Z1371,Z1371⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6968,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3589⟩,⟨⟨(R u15 Z315 15),(R Z4733 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1659,(R Z5794 u102 102),Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R (R Z7391 u108 108) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u15 Z619 15),Z4915,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1943,Z6260,Z1943,Z1943⟩,⟨(R u63 Z3125 63),(R (R Z7646 u98 98) u105 105),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4026 u72 72)⟩,⟨⟨Z934,(R Z5144 u96 96),Z934,Z934⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6567 u98 98) u122 122),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3317,(R Z7766 u98 98),Z3317,Z3317⟩,(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4602 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1410 26),Z5683,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2632 113),(R Z6987 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨(R u1 Z426 1),(R (R Z4759 u72 72) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1789 u36 36),(R Z5832 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7446 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3829⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R (R Z5002 u36 36) u96 96),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨Z2028,Z6406,Z2028,Z2028⟩,⟨(R Z3198 u46 46),Z7670,(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4078 u96 96)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R Z5163 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6644,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3372,Z7830,Z3372,Z3372⟩,(R Z4364 u87 87)⟩⟩,⟨⟨⟨Z194,(R Z4640 u120 120),Z194,Z194⟩,⟨Z1483,(R Z5739 u96 96),Z1483,Z1483⟩,⟨(R u84 Z2693 84),(R Z7011 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3686⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1863,(R Z5991 u98 98),Z1863,Z1863⟩,⟨(R u63 Z3037 63),(R Z7578 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3878⟩,⟨⟨(R u15 Z735 15),(R Z5027 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6464,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3239 63),(R Z7699 u105 105),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4116⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u110 Z2494 110),(R Z6711 u122 122),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3456,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5497 u87 87),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u113 Z2535 113),(R (R Z6847 u98 98) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩,⟨⟨Z260,Z4708,Z260,Z260⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5780 u36 36) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2764,(R Z7331 u122 122),Z2764,Z2764⟩,Z3741⟩,⟨⟨Z585,(R (R Z4880 u72 72) u120 120),Z585,Z585⟩,⟨(R Z1920 u102 102),(R Z6064 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3095,(R Z7631 u122 122),Z3095,Z3095⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u15 Z765 15),(R (R Z5099 u87 87) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2214,(R Z6540 u98 98),Z2214,Z2214⟩,⟨(R u63 Z3267 63),(R Z7746 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4552 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1390,(R Z5616 u36 36),Z1390,Z1390⟩,⟨(R u113 Z2568 113),(R Z6972 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3613⟩,⟨⟨(R u79 Z344 79),(R (R Z4742 u72 72) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5805 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7412,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3795⟩,⟨⟨(R u15 Z631 15),(R (R Z4956 u36 36) u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2002,Z6288,Z2002,Z2002⟩,⟨(R u63 Z3137 63),(R (R Z7651 u98 98) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u84 Z951 84),(R (R Z5148 u36 36) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2319 u46 46),(R Z6580 u105 105),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,(R Z7775 u122 122),Z3321,Z3321⟩,(R (R Z4332 u36 36) u87 87)⟩⟩,⟨⟨⟨Z152,(R (R Z4610 u102 102) u120 120),Z152,Z152⟩,⟨Z1430,(R (R Z5713 u36 36) u96 96),Z1430,Z1430⟩,⟨Z2647,(R Z6993 u98 98),Z2647,Z2647⟩,Z3645⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4801 u72 72) u87 87),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1798,(R Z5854 u120 120),Z1798,Z1798⟩,⟨(R u113 Z2956 113),(R (R Z7478 u105 105) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3842⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z5009 u96 96) u120 120),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z2033,(R Z6411 u98 98),Z2033,Z2033⟩,⟨(R Z3203 u46 46),Z7685,(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R Z4087 u102 102)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z5169 u120 120),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6664 u105 105),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R (R Z7847 u108 108) u122 122),Z3380,Z3380⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4674,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1497,(R (R Z5751 u96 96) u120 120),Z1497,Z1497⟩,⟨(R u49 Z2706 49),Z7019,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3696⟩,⟨⟨(R u15 Z524 15),(R (R Z4857 u72 72) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6000,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u127 Z3051 127),Z7586,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩,⟨⟨(R u79 Z743 79),(R Z5033 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6488,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3244 63),Z7710,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4132 u87 87)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5459 u87 87) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2510 49),Z6729,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463,Z4462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20550 ok20550)
