import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 7231970434992514236436) (lf 57349)) (node (lf 92484965266054652776169490) (lf 105557948629008) (lf 7969885260326791331908) (lf 92484965266054652776169490)) (node (lf 7584096333) (lf 1080963973644025910) (lf 7584096333) (lf 7584096333)) (node (lf 68727329300533) (lf 122607492333618) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892968591) (lf 102265520603152) (lf 107756703383588) (lf 13892968591)) (node (lf 66524279136309) (lf 819740900531290140) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1135020364117164104) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 972886377539240006) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 927841589735833654) (lf 108858899480614) (lf 14698111115)) (node (lf 1564859) (lf 1135009369000722476) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 1135024762163822678) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 801717702841630732) (lf 8657838145) (lf 8657838145))) (node (node (lf 1581217) (lf 136350381572192) (lf 9003001997752602951730) (lf 1581217)) (node (lf 129206375243915) (lf 1080959575597514798) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 990873288258060308) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 891789699013197836) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 7969885233938512265236) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 112155823800336) (lf 990899677409542212) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 927843783457488954) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513076) (lf 1098976173398679602) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 136350381572112) (lf 1098981670956531748) (lf 14161436819)) (node (lf 102816351084699) (lf 85767544700956) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 136347495694408) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 122609103339594) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 918841539252813888) (lf 93465468141610) (lf 103914386186381)) (node (lf 1614019) (lf 131948912115756) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 12818645087) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 945832893064986636) (lf 3350935) (lf 3350935))) (node (node (lf 10847144907794593103878) (lf 1134992876326060048) (lf 107759119401016) (lf 10847144907794593103878)) (node (lf 59929625469003) (lf 8043645206227906461748) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 108858027065380) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375425) (lf 76973062553612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3309941) (lf 9003001981259928535060) (lf 11476787339)) (node (lf 64325255864357) (lf 981902372551442448) (lf 1098989367538319434) (lf 64325255864357)) (node (lf 64327135158341) (lf 1135012667535720512) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 134155384815672) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 98966985670700) (lf 990907372917112868) (lf 1237015)) (node (lf 68723570860077) (lf 9150566931048665137180) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555817045) (lf 8855401037858544992332) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 118754235899992) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615890572) (lf 131952334995528) (lf 891806191687614506) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 6443139116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 909804096918732812) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 6936777489418304241676) (lf 3522845) (lf 3522845))) (node (node (lf 24741897609229) (lf 981880382318559248) (lf 115455969345592) (lf 24741897609229)) (node (lf 121509793800333) (lf 927840485727911988) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 93464864047142) (lf 16040911055) (lf 16040911055)) (node (lf 3260743) (lf 81367618863124) (lf 3260743) (lf 3260743)))) (node (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 972870983906312228) (lf 81000834017453136196747268)) (node (lf 134153036538004) (lf 918820090991181852) (lf 1098999263142969436) (lf 134153036538004)) (node (lf 48934106587207) (lf 1135012667535917120) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1004413780731969604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777813) (lf 136352529055788) (lf 846770192460890150) (lf 1777813)) (node (lf 139100906021045) (lf 981883680853491756) (lf 139100906021045) (lf 139100906021045)) (node (lf 105180088500219139439820828) (lf 9298140911126400680014) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023663) (lf 134148204101727) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 1080977171206242382) (lf 97863514652722) (lf 1564827)) (node (lf 7047028805) (lf 819750794525327406) (lf 7047028805) (lf 7047028805)) (node (lf 6912794663) (lf 122605478920212) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 7231970430594467725324) (lf 3244331) (lf 3244331))) (node (node (lf 11142328850567594852366) (lf 864791188308672528) (lf 7969885255928744820796) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 864791190456238134) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 801734198536060970) (lf 16443662547) (lf 16443662547)) (node (lf 3277139) (lf 7748434233061047418900) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548869) (lf 3408225) (lf 7969840197942238478356) (lf 548869)) (node (lf 100617462112403) (lf 105559559241744) (lf 909834883848290372) (lf 100617462112403)) (node (lf 6510157841) (lf 864793387868880954) (lf 6510157841) (lf 6510157841)) (node (lf 112434676557187077582258228) (lf 1004410480989077554) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3422724115) (lf 13086818320) (lf 118753161838628) (lf 3422724115)) (node (lf 1405189058262908980) (lf 7527109337371195686940) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332287348809) (lf 131948912214088) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 108858631249990) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 7248609318) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 105558753935404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 1135026961187078234) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 891789696731217932) (lf 17249018097) (lf 17249018097))) (node (node (lf 352291) (lf 1117024659922944112) (lf 882808885621522488) (lf 352291)) (node (lf 8043708269824413548682) (lf 7084369478396991160372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 81371108990996) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 909804097791148044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9002920916466635718676) (lf 4630683653)) (node (lf 31339638579221) (lf 1135019264605519888) (lf 8117540278809540624454) (lf 31339638579221)) (node (lf 1089990970954113218) (lf 963872581281824826) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982748852) (lf 122608700391480) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 990899676335603748) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 1116978477548503068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 1135043453861691464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 1099000918181838922) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 981890282822516800) (lf 7453331375972059414570) (lf 103914654638229)) (node (lf 1613893) (lf 112155823800364) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004384090159480844) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1098955282677284876) (lf 3375377) (lf 3375377))) (node (node (lf 58827026571307) (lf 4832198672) (lf 990900775847247928) (lf 58827026571307)) (node (lf 7315497029) (lf 918833285130944564) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 115455096930340) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 801722100888141844) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624500363) (lf 3408249) (lf 93461307244580) (lf 13624500363)) (node (lf 64325524299797) (lf 1117012562409111568) (lf 9003002015344788996178) (lf 64325524299797)) (node (lf 64327672078421) (lf 927847082797678656) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 972880879981101116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 10939334700) (lf 990910671452045348) (lf 5838921751)) (node (lf 68723839311925) (lf 1134992876326617116) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605909) (lf 1080976068271931468) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 1098997064119607384) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 927853686511222860) (lf 972870985248866346) (lf 221207)) (node (lf 1035945575865442498) (lf 981902372551442476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852630117) (lf 972854491702034444) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 801717706734059532) (lf 3490079) (lf 3490079))) (node (node (lf 59926403964941) (lf 1135002771930857488) (lf 118754504278072) (lf 59926403964941)) (node (lf 120960038027404) (lf 1135006070466052148) (lf 120960038027404) (lf 120960038027404)) (node (lf 1974385) (lf 107758515421222) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 6567806583544469602324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112160656171146) (lf 3506559) (lf 1098971775351734308) (lf 112160656171146)) (node (lf 31339772698647) (lf 783712103512260636) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 963882476215304264) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 1004421477313478724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959660571) (lf 819754099167117364) (lf 1098976173398310950) (lf 3959660571)) (node (lf 139101174472861) (lf 100060390408236) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733389981) (lf 981902372551442516) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958079) (lf 6272559594774731063308) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 117660831105108) (lf 8117414167024857743410) (lf 1826967)) (node (lf 58829979639883) (lf 8855274920576303972398) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 846758100181942292) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506477) (lf 846753702739410956) (lf 3506477) (lf 3506477))) (node (node (lf 16040452239) (lf 100062001020944) (lf 9002920938456868274236) (lf 16040452239)) (node (lf 6510207053) (lf 100061195862070) (lf 6510207053) (lf 6510207053)) (node (lf 16846315731) (lf 1004406082405629994) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 801722104780570644) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 9002857866071852417044) (lf 155659)) (node (lf 133602810945683) (lf 113254932742160) (lf 945863680867319876) (lf 133602810945683)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1004421476105519154) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 10939432976) (lf 134148203675684) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 864776895194464284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769429) (lf 117654187327560) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329366109) (lf 1098987168514957382) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 927843788759089210) (lf 801734199140040746) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1116998268757737516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 1135039055815114848) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 990868890009763852) (lf 3187075) (lf 3187075))) (node (node (lf 10773132750418740527108) (lf 837755296490422288) (lf 103361072824376) (lf 10773132750418740527108)) (node (lf 1679437) (lf 7084387492795500675124) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 1099000914557960212) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3309881) (lf 9002956940865608237068) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1138699) (lf 3244397) (lf 945837292856688660) (lf 1138699)) (node (lf 64325524299827) (lf 1080977167783411728) (lf 108858899759174) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 1135009369001033786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 122609640030264) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 89620667236380) (lf 972886377069330468) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 963856087936303132) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733373595) (lf 9150512914241415659596) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 1004423677276291154) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572181645) (lf 1135012670153392192) (lf 846770195413827626) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 1080976068271767596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 765688908842614796) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7231889365801174908940) (lf 3178773) (lf 3178773))) (node (node (lf 129205167055019) (lf 119852807585808) (lf 945866977925742648) (lf 129205167055019)) (node (lf 7315496973) (lf 98962489540660) (lf 7315496973) (lf 7315496973)) (node (lf 7449960495) (lf 120952655151140) (lf 7449960495) (lf 7449960495)) (node (lf 3195205) (lf 891794094777729044) (lf 3195205) (lf 3195205)))) (node (node (node (lf 24740152582149) (lf 3539321) (lf 6979633188) (lf 24740152582149)) (node (lf 103915996995733) (lf 138546787385360) (lf 990910672257384536) (lf 103915996995733)) (node (lf 64327403610133) (lf 105559559405632) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 122608163815484) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 113262784528428) (lf 120953259130916) (lf 12282159251)) (node (lf 33538661785629) (lf 95662343831596) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057749) (lf 981897974504915022) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 120953527591004) (lf 2105595) (lf 2105595))) (node (node (lf 516111) (lf 112163273048140) (lf 93465736970282) (lf 516111)) (node (lf 1035945575865442498) (lf 1080983764853276716) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 76972794044428) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 891789696731381772) (lf 3260709) (lf 3260709))) (node (node (lf 59927477723149) (lf 98960878764048) (lf 1098999263142838328) (lf 59927477723149)) (node (lf 5302214727) (lf 1080962874132398132) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 122609640030246) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178833) (lf 7969759133148945661972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1171471) (lf 10939293740) (lf 891810587452260388) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 810733700471226396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1117004865827602504) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 122608700686404) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 927840490224205876) (lf 120952453529638) (lf 6107389979)) (node (lf 1135012671898730652) (lf 100062001020972) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 121510666272924) (lf 1117012562409111636) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 7231790286609372577804) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 138549404860500) (lf 882803390747803698) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 963865983540854830) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 891794096455729172) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 7453367388276404027404) (lf 3506479) (lf 3506479))) (node (node (lf 1974447) (lf 864793387331960848) (lf 972880880853516348) (lf 1974447)) (node (lf 7583948873) (lf 1135007169977581622) (lf 7583948873) (lf 7583948873)) (node (lf 68727597867123) (lf 1004418177033715754) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277145) (lf 891794094777892884) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 8117450179329202356244) (lf 1597579)) (node (lf 6863008549520194945170) (lf 131948912115728) (lf 972885278631592004) (lf 6863008549520194945170)) (node (lf 102158438020456222141603906) (lf 1080966172667084858) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028021) (lf 97863783407666) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 10939531280) (lf 972880879511109668) (lf 12013723795)) (node (lf 103916399648939) (lf 864776896805077020) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987498056) (lf 1080983764853276744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 114852675792889672658419804) (lf 1004421477716131914) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 1116994973108994106) (lf 882798990016839722) (lf 85837127663781805736230924)) (node (lf 565315) (lf 5637734444) (lf 565315) (lf 565315)) (node (lf 942187) (lf 105015306608690) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 765688905285812236) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044026257412) (lf 85767544340496) (lf 909834881834975288) (lf 88255274414894044026257412)) (node (lf 5167996941) (lf 864790089333997620) (lf 5167996941) (lf 5167996941)) (node (lf 68726792429613) (lf 14965735460) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440955) (lf 9002983962463372509196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 972858890620960788) (lf 9597722763)) (node (lf 33538930286629) (lf 6443139088) (lf 990902975675990090) (lf 33538930286629)) (node (lf 48933972369429) (lf 981890277923422272) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 14966128696) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 981874339434151964) (lf 972888576092618788) (lf 12147925139)) (node (lf 33539064504365) (lf 1134992876326518812) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 112156629172300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 122609640243282) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117288054694580748428) (lf 117660831105096) (lf 7969876238833885413418) (lf 8117288054694580748428)) (node (lf 125358017388738) (lf 113256140750892) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990851) (lf 882782499154460684) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 765688909446594572) (lf 3375389) (lf 3375389))) (node (node (lf 1053937981793255562) (lf 138546786959376) (lf 1098989367538040888) (lf 1053937981793255562)) (node (lf 59929625468941) (lf 8043699249423435006004) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 7248535588) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 81370840072212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957888517) (lf 3391869) (lf 846770192460890148) (lf 24740957888517)) (node (lf 103366241173652) (lf 810733698323677212) (lf 1098997064119681112) (lf 103366241173652)) (node (lf 64327135043605) (lf 981890278326222912) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 1099000917242314812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563860629) (lf 10939531308) (lf 134148204068900) (lf 14563860629)) (node (lf 106115557187765) (lf 864790088797028396) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556749) (lf 1135020364117213262) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 7248609375) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 113260637093966) (lf 891810587452309554) (lf 1319055)) (node (lf 5973286983) (lf 136347495694380) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1098955282677751820) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 990868890009927692) (lf 3211559) (lf 3211559))) (node (node (lf 1433647) (lf 98962489376784) (lf 7305793462074738245692) (lf 1433647)) (node (lf 131405532717199) (lf 837769591081353270) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 14966128678) (lf 7852679219) (lf 7852679219)) (node (lf 3293521) (lf 9002776801278559600660) (lf 3293521) (lf 3293521)))) (node (node (node (lf 3154239495) (lf 13086588944) (lf 97863514603556) (lf 3154239495)) (node (lf 135252682399922) (lf 9297969746852769595420) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191327264458147414166) (lf 981897974504865864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 1135006073083625524) (lf 990895278289027110) (lf 14698127515)) (node (lf 516155) (lf 918836583665713196) (lf 516155) (lf 516155)) (node (lf 138553297830044) (lf 138546787385428) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034785) (lf 666609717912698892) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1117012565295038554) (lf 909824988243640370) (lf 6509830161)) (node (lf 129206509478091) (lf 927837187193028654) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 945837291984273428) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 882782499758440460) (lf 3309875) (lf 3309875))) (node (node (lf 1466419) (lf 102261024309264) (lf 9003002003250161090620) (lf 1466419)) (node (lf 7583948817) (lf 100062001266742) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867093) (lf 93465736896554) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539291) (lf 990873288056438804) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 7305757411287486660628) (lf 90117)) (node (lf 92487031301390908245950482) (lf 927847081589604368) (lf 891820485338775620) (lf 92487031301390908245950482)) (node (lf 6510190609) (lf 1116992771199860790) (lf 6510190609) (lf 6510190609)) (node (lf 68727329169461) (lf 846774592856358962) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113261375774858) (lf 105564055535632) (lf 108856349229092) (lf 113261375774858)) (node (lf 66524816023607) (lf 8855256896282189807644) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 117653516222536) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 1004421477447696454) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 100066497658934) (lf 111057654333478) (lf 14698373275)) (node (lf 1564855) (lf 105557948629036) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 9150666042126304673878) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 76969572335628) (lf 17249050873) (lf 17249050873))) (node (node (lf 1335331) (lf 136352529055840) (lf 97863783481394) (lf 1335331)) (node (lf 129207314800843) (lf 1116988373153349678) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1004423673115541524) (lf 7449960523) (lf 7449960523)) (node (lf 3408183) (lf 891789699281633292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 891794097059708948) (lf 2483134469)) (node (lf 1482805) (lf 112156629106704) (lf 9003002007648207601732) (lf 1482805)) (node (lf 133605361377491) (lf 927843784262795322) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 1099000916571226162) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7748434236364146507923) (lf 138549404860432) (lf 891820483057057828) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 981870486714122268) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626206978123) (lf 138546787385416) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 111057922941002) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 927847087293972544) (lf 93465736577066) (lf 121506572230797)) (node (lf 1630403) (lf 136347495497772) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 12818677855) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 972854491231862796) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912192639614982) (lf 98959536521232) (lf 107759387836472) (lf 10847144912192639614982)) (node (lf 51132458688525) (lf 864790090944610356) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630434348) (lf 122608834625572) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408193) (lf 1098955282677825548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3342709) (lf 81371109064724) (lf 13624270987)) (node (lf 64325255864341) (lf 117654187327504) (lf 972892975481421906) (lf 64325255864341)) (node (lf 46734814781461) (lf 918839883542921280) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 882808887433527356) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 100066497314860) (lf 115455700910116) (lf 3691175955)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 9150548943038434689100) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 122610042863704) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 131954482479176) (lf 891806191956049962) (lf 270363)) (node (lf 98531217821732469624815622) (lf 131948912214060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1004413776973873164) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 7231925394598193938444) (lf 3359007) (lf 3359007))) (node (node (lf 59926403964965) (lf 95663954444304) (lf 1098993765584617528) (lf 59926403964965)) (node (lf 120960038027460) (lf 981883680853753908) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911023) (lf 122606955348006) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 846758097832951828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 990885382684229668) (lf 81000834017453136398098436)) (node (lf 1499191) (lf 85768349777948) (lf 134148204101736) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 9150666030031676768320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283609) (lf 945863680263340100) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1777825) (lf 138549404860460) (lf 93465736462374) (lf 1777825)) (node (lf 139100906021021) (lf 98962489376812) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726917660) (lf 1080977167783559246) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023647) (lf 134155384815724) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 1117005968225271886) (lf 97863783088178) (lf 1826971)) (node (lf 57730333745221) (lf 819750796135940142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 7305757406889440149516) (lf 3375405) (lf 3375405))) (node (node (lf 11142328850567594819598) (lf 100060390408208) (lf 891816087292264508) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 8855301946572114755638) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1004400584847409194) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 7969795161945964691476) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 8117414150532183326740) (lf 90119)) (node (lf 133602945179827) (lf 1116998268757737488) (lf 909834884116725828) (lf 133602945179827)) (node (lf 7583899665) (lf 7527136375461634375738) (lf 7583899665) (lf 7583899665)) (node (lf 112434528969722038816768052) (lf 1004413779524010034) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 112161125400592) (lf 120952453529636) (lf 5570207763)) (node (lf 1405189058732695604) (lf 837755298235498524) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 66526963769431) (lf 136347495596104) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 122608834904134) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 134148204101670) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 963875879145439276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510321753) (lf 9298239996915272777818) (lf 6510321753) (lf 6510321753)) (node (lf 17249018049) (lf 909804095509135372) (lf 17249018049) (lf 17249018049))) (node (node (lf 417827) (lf 1135039058432458864) (lf 909830483788398648) (lf 417827)) (node (lf 8634004080183119200394) (lf 819754093060210740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 122605479493652) (lf 16846250187) (lf 16846250187)) (node (lf 3178809) (lf 7969939272735994298380) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 7969939277134040809492) (lf 4630814725)) (node (lf 64325255864371) (lf 113255335444496) (lf 972886378143219782) (lf 64325255864371)) (node (lf 981902380672499858) (lf 981886979791339578) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 122608834625592) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 107759119400996) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 1134992876326420508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 927853679062138956) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 972892974609006674) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638221) (lf 105564055797824) (lf 7748479281151949111338) (lf 103914654638221)) (node (lf 46734412161093) (lf 963882476215304236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 76972189581324) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 6567806579146423091212) (lf 3408145) (lf 3408145))) (node (node (lf 58827831894059) (lf 112155286667280) (lf 108858631045176) (lf 58827831894059)) (node (lf 5167947789) (lf 927840484519903284) (lf 5167947789) (lf 5167947789)) (node (lf 7584211051) (lf 122609640030244) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 81367618846740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7453250302387237781643) (lf 3424633) (lf 103358119854116) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1135026961187029008) (lf 115455969525842) (lf 64324987297813)) (node (lf 51133264076821) (lf 9150512907644345892928) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440295513) (lf 990895278490615868) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237139) (lf 13086818348) (lf 118754235842596) (lf 1237139)) (node (lf 35738221912093) (lf 9298239962830412316700) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294557) (lf 1117004865827766348) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 1099000919121363032) (lf 974943) (lf 974943))) (node (node (lf 221199) (lf 112155823800355) (lf 9002983978956046925866) (lf 221199)) (node (lf 117661570228418) (lf 117654187327532) (lf 117661570228418) (lf 117661570228418)) (node (lf 7315693637) (lf 1004421473555382284) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 9002812825677532119052) (lf 3178789) (lf 3178789))) (node (node (lf 33538124849165) (lf 819754091852234768) (lf 1098997064119550008) (lf 33538124849165)) (node (lf 990904631520952460) (lf 963869282746941492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946281) (lf 122608700391462) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260747) (lf 765693304271880212) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13691363466) (lf 3539327) (lf 97860293378084) (lf 13691363466)) (node (lf 30239992635415) (lf 6862999529118679597084) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 981896874993221704) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437720) (lf 990899676537126980) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6107144219) (lf 837768497676632116) (lf 103358120001574) (lf 6107144219)) (node (lf 139100905971869) (lf 918834384642424876) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766813) (lf 117654187327572) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 6567707499954620760076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 119857706909780) (lf 846774593728774194) (lf 1564815)) (node (lf 50033081278475) (lf 864786790799114286) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642313) (lf 1004406080929234964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 846753703007846412) (lf 3359023) (lf 3359023))) (node (node (lf 131403384971407) (lf 1080963973643681808) (lf 8117513251714218213436) (lf 131403384971407)) (node (lf 7583948877) (lf 100062001168438) (lf 7583948877) (lf 7583948877)) (node (lf 16846315699) (lf 882798991828877354) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 9002812830075578630164) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 5637734416) (lf 945863681135755332) (lf 102816619585683)) (node (lf 50033618231379) (lf 927843783054786618) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 1004423675128807474) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 117658683621392) (lf 882808885621522468) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 7527136358968959959068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 1080981565829988424) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 102265520816186) (lf 801734199408476202) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 1135012667535654956) (lf 12953559201) (lf 12953559201)) (node (lf 942181) (lf 1135043453861691488) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 76972793561100) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927599370608674) (lf 864776894657298448) (lf 103361341259832) (lf 10773348927599370608674)) (node (lf 5167996997) (lf 7896044232040197341236) (lf 5167996997) (lf 5167996997)) (node (lf 68727060930637) (lf 14965588004) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326265) (lf 8117540246923703418892) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2885787659) (lf 3260781) (lf 9002956945263654748180) (lf 2885787659)) (node (lf 29140480991253) (lf 1117005965339246608) (lf 1098987168515063878) (lf 29140480991253)) (node (lf 51133264076883) (lf 918839882200711232) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 118760074313784) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371454885892) (lf 918823944650850332) (lf 108858631045156) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 981870486714220572) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003407855819) (lf 9298086866831360507980) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 115455701016658) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121508719730837) (lf 113262784528456) (lf 846770195682263082) (lf 121508719730837)) (node (lf 97926681115943859833552900) (lf 1117004865827602476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1004396184787566604) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 7305676342096147333132) (lf 3277077) (lf 3277077))) (node (node (lf 129204361715851) (lf 6442811408) (lf 972888576092618808) (lf 129204361715851)) (node (lf 59929625468997) (lf 1080962874132201524) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 122610311200804) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 945837291111481364) (lf 3227973) (lf 3227973)))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 7248068644) (lf 24740957921293)) (node (lf 134702859460787) (lf 1117024657037197328) (lf 990910672525819992) (lf 134702859460787)) (node (lf 64327672045637) (lf 1116998268757901376) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 103361341546556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 10939433004) (lf 120953527566372) (lf 14429642899)) (node (lf 68723570810925) (lf 95663954444332) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555767837) (lf 113256140800078) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 122610311331932) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 1080976071694614604) (lf 1098971775352242218) (lf 86441664369572614215221262)) (node (lf 4899528773) (lf 1117012562409111596) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 122604942589964) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 909804095509299212) (lf 3309861) (lf 3309861))) (node (node (lf 11068532865973856059428) (lf 927840484519739408) (lf 7248609336) (lf 11068532865973856059428)) (node (lf 7449731147) (lf 1116991671688233012) (lf 7449731147) (lf 7449731147)) (node (lf 17181843694) (lf 122610042732582) (lf 17181843694) (lf 17181843694)) (node (lf 3211601) (lf 8117333085738890510356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 3154255887) (lf 89620666875920) (lf 909824986230177828) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7896017197248293535772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1135019264605519944) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 107759388057668) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 981883685752750132) (lf 7248216102) (lf 10537361555)) (node (lf 1135011022429913244) (lf 1116992771199516716) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 138553297944732) (lf 1135026961187029076) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 7969660049559096819724) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 117658683703382) (lf 9002893911361545863218) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 95663954657326) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196222757368004680) (lf 1004411578487455764) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 7748515293456293724172) (lf 3522863) (lf 3522863))) (node (node (lf 16174817455) (lf 102259413696528) (lf 9002983988851651575868) (lf 16174817455)) (node (lf 5302198289) (lf 918834385984782390) (lf 5302198289) (lf 5302198289)) (node (lf 66528306159701) (lf 990885382885965866) (lf 66528306159701) (lf 66528306159701)) (node (lf 3359067) (lf 909808493555810324) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 882786897804951572) (lf 1335443)) (node (lf 8929061901273753084066) (lf 136347495497744) (lf 972885278900027460) (lf 8929061901273753084066)) (node (lf 102157552558725185994768402) (lf 1135009369000837178) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205941) (lf 122607492759602) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 13087014928) (lf 990895278289027108) (lf 14161207443)) (node (lf 103916399648923) (lf 9298023790048298139676) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885015) (lf 1117012562409111624) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419772) (lf 990902975072010314) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 1135009371618508858) (lf 909820588183715882) (lf 86322065875085)) (node (lf 581699) (lf 117653516124204) (lf 581699) (lf 581699)) (node (lf 942147) (lf 105015977697340) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 801717702841647116) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 981870486713761808) (lf 945863679390810168) (lf 30239724199943)) (node (lf 51132458688581) (lf 7527136372163099492404) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 122608163455012) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506491) (lf 990868890815528972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 9002983966861419020308) (lf 10403029131)) (node (lf 33538930286613) (lf 131948912214032) (lf 990902975944425546) (lf 33538930286613)) (node (lf 51132995625029) (lf 105559559307328) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7248535608) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 89620667432988) (lf 111057654333476) (lf 99516339626131)) (node (lf 33539064504349) (lf 963856088607408156) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 1080976068271833164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 1098993765584724050) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939732) (lf 119857706909768) (lf 882798992432857130) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 1117005965339246636) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 765688909715030028) (lf 3391773) (lf 3391773))) (node (node (lf 1053944578863022218) (lf 837765192095219728) (lf 972892974139195448) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 918833286473154612) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 14966161444) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 81371108507668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 882798990016725028) (lf 42334217805837)) (node (lf 134153036538034) (lf 837755296490553372) (lf 1098997064119713880) (lf 134153036538034)) (node (lf 102762974708232082422267924) (lf 9298140903429819285568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 113643749955258445950943288) (lf 891820484734795844) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1777815) (lf 13087014956) (lf 134148204101668) (lf 1777815)) (node (lf 106115557187741) (lf 98960878764076) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 963883576398102606) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 14966161512) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 981897979403911246) (lf 945853783786061874) (lf 1826977)) (node (lf 7047028807) (lf 138546787385388) (lf 7047028807) (lf 7047028807)) (node (lf 7047274567) (lf 1099000914021089292) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 76972793724940) (lf 3309863) (lf 3309863))) (node (node (lf 25841409253391) (lf 1080962874132037648) (lf 7969876248729490063420) (lf 25841409253391)) (node (lf 131405532684431) (lf 8855274924974350483510) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 7248535590) (lf 7718199347) (lf 7718199347)) (node (lf 3342673) (lf 801722101290909716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 5301985295) (lf 95668450738192) (lf 97863783039012) (lf 5301985295)) (node (lf 1107989974220161174) (lf 819740898920677404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 113256140750920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 909835982755938374) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 103361341259814) (lf 12550627475)) (node (lf 516151) (lf 102260219002924) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 981902372954128470) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 9002677717688710758412) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 9002920932959310135346) (lf 6510092321)) (node (lf 113813212455051) (lf 9150512897748741242926) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449976939) (lf 1004418175557320724) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 882782500026875916) (lf 3326259) (lf 3326259))) (node (node (lf 32439284441139) (lf 1080966172666970128) (lf 103361341620284) (lf 32439284441139)) (node (lf 6510190665) (lf 1135007169977679926) (lf 6510190665) (lf 6510190665)) (node (lf 68727597867061) (lf 122606955888682) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178845) (lf 81370840236052) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7453331363877431509012) (lf 155653)) (node (lf 92487031319405306755432466) (lf 105558753935376) (lf 7969903274725300846660) (lf 92487031319405306755432466)) (node (lf 7583932433) (lf 1135007169977778230) (lf 7583932433) (lf 7583932433)) (node (lf 112434676557187077582389332) (lf 1004406082942500914) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 107215269134352) (lf 111055640920100) (lf 1224996691971784716)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 119852807913544) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250203) (lf 990900776048754758) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 115455969345574) (lf 1286173)) (node (lf 1564847) (lf 918839882200645676) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 1080983764853325914) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 846753699786424332) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 138549404860512) (lf 1098976173398753330) (lf 303139)) (node (lf 120410416439435) (lf 1135002771931267118) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 81370840555540) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 8117477196528920117260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 33538930286643) (lf 1080976068271767568) (lf 107759388131396) (lf 33538930286643)) (node (lf 120410953375891) (lf 9150512904345811009594) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498612) (lf 122608163455032) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1220629) (lf 138551552344080) (lf 945863679390810148) (lf 1220629)) (node (lf 7010609527555859234970) (lf 85768350007324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 1117024657037197384) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 122609103372362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730843) (lf 927848738507571264) (lf 1098971775351849002) (lf 121508719730843)) (node (lf 1663171) (lf 138546787188780) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 134153237332063) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 76972793577484) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 100059182366736) (lf 1098986069003108408) (lf 1400875)) (node (lf 59928551710733) (lf 8855301945472603127860) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824868412175078228012) (lf 111057050353700) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440961) (lf 1098955282677858316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476885643) (lf 3252619) (lf 1098959680724336660) (lf 11476885643)) (node (lf 33538661720085) (lf 119853210615824) (lf 9002984000946279481426) (lf 33538661720085)) (node (lf 64327135158293) (lf 9298077853035035983936) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1004413780195098684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 102265520603180) (lf 115455969345572) (lf 5838659603)) (node (lf 35738221977645) (lf 1080949679992864796) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057755) (lf 981896875395989580) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 118754504335448) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 138549404860488) (lf 909820590197129258) (lf 270359)) (node (lf 98531217821735768159698950) (lf 136347495596076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 945832893937762316) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 7969795157547918180364) (lf 3408159) (lf 3408159))) (node (node (lf 33538124898317) (lf 1080959575597105168) (lf 990910671452045368) (lf 33538124898317)) (node (lf 990904631520952460) (lf 98962489638964) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 122607492284454) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 81371108524052) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112710479093899) (lf 3359103) (lf 93465468026916) (lf 112710479093899)) (node (lf 31339772796967) (lf 1080949679992438812) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 927853678659469384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 1004418178778546244) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118757994446996) (lf 95668450951214) (lf 97860293378086) (lf 118757994446996)) (node (lf 106115557138589) (lf 1135006070465789996) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715324264476) (lf 1117005965339394126) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023615) (lf 666609713080860684) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 1098976173398360114) (lf 1237135)) (node (lf 7047159881) (lf 837765193034842158) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 7748479264659274694668) (lf 3391789) (lf 3391789))) (node (node (lf 11745452175) (lf 100061195714576) (lf 891816087560699964) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 918834384642572342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 93464864161834) (lf 16577880275) (lf 16577880275)) (node (lf 3424597) (lf 8117369114535909539860) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 846758100785922068) (lf 155655)) (node (lf 102816485367955) (lf 1135012667535654928) (lf 7969939303522319876164) (lf 102816485367955)) (node (lf 7584096273) (lf 864793388674187322) (lf 7584096273) (lf 7584096273)) (node (lf 112434676543674628493180980) (lf 1004418177570586674) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422773267) (lf 113260637044752) (lf 6979780644) (lf 3422773267)) (node (lf 1531963) (lf 837755299040804892) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 138546787287112) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 108858899685446) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 102265520717882) (lf 801734195918815274) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 981890277923356716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 9298276025712291807322) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 945832893064970252) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 85764859985936) (lf 972880879511109688) (lf 1400995)) (node (lf 8634058123378647646346) (lf 819754094670823476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 8117513225325939146764) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 8117513229723985657876) (lf 4764917767)) (node (lf 33538661834789) (lf 981897974504865808) (lf 972886378411655238) (lf 33538661834789)) (node (lf 1089988771729391762) (lf 1080966172667281466) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 122609103093816) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 837759151358033948) (lf 107759387836452) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 918820092333621276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 927853679867445324) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224522429) (lf 1004421478253002834) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682637) (lf 107215269396544) (lf 7969840210036866383914) (lf 121506840682637)) (node (lf 97926681115943860034904130) (lf 981896874993221676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 122604942032908) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 765688906225369100) (lf 3457297) (lf 3457297))) (node (node (lf 90068884532266470469812234) (lf 113254932512784) (lf 108858899480632) (lf 90068884532266470469812234)) (node (lf 7315628109) (lf 98961684234292) (lf 7315628109) (lf 7315628109)) (node (lf 7584211047) (lf 118753631862820) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 846758097832935444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3449251) (lf 107756703236132) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 131948912312336) (lf 1098993765584797778) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 963875879145603136) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440295481) (lf 1004423675799896124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1499287) (lf 112161125400620) (lf 118754504278052) (lf 1499287)) (node (lf 68723839311917) (lf 9298275991627431346204) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605901) (lf 1135019264605683788) (lf 68725718605901) (lf 68725718605901)) (node (lf 909407) (lf 120953259155548) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 112161125466188) (lf 990885383489945642) (lf 778267)) (node (lf 126457663250626) (lf 1117010363385823276) (lf 126457663250626) (lf 126457663250626)) (node (lf 7315693605) (lf 990868890211549196) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 846753699786588172) (lf 3195173) (lf 3195173))) (node (node (lf 59927477723173) (lf 837768490630152208) (lf 120953259130936) (lf 59927477723173)) (node (lf 120960037978252) (lf 981883681256456244) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584211049) (lf 122608834625574) (lf 7584211049) (lf 7584211049)) (node (lf 3293515) (lf 6936741465019331723284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112160656171146) (lf 10939293712) (lf 846774590507466788) (lf 112160656171146)) (node (lf 65424633258023) (lf 7084360458003596869660) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 112156629106760) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754200477912) (lf 1004423676336767044) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3959644179) (lf 864790095440904244) (lf 108856349229094) (lf 3959644179)) (node (lf 864795044787683484) (lf 927841584031383596) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 139103053652125) (lf 1117010363385823316) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105473) (lf 666609714423037964) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 10939531348) (lf 9002857882564526833714) (lf 1826959)) (node (lf 99740291233317385855918146) (lf 864786792409727022) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820872) (lf 882786897200971796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408175) (lf 9002857861673805905932) (lf 3408175) (lf 3408175))) (node (node (lf 1071961176664260750) (lf 1116992771199516688) (lf 945859282820808764) (lf 1071961176664260750)) (node (lf 5302231057) (lf 1080963973643829302) (lf 5302231057) (lf 5302231057)) (node (lf 16309182643) (lf 1004410480452206634) (lf 16309182643) (lf 16309182643)) (node (lf 3178841) (lf 846758097833099284) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 7748515297854340235284) (lf 1204363)) (node (lf 133602945163411) (lf 119852807815184) (lf 9002956971651933814852) (lf 133602945163411)) (node (lf 63228026216531) (lf 963872580610621498) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664576181) (lf 97863514972210) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 119857706909712) (lf 891816085010481188) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 864776895999770652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 1117010363385823304) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329235005) (lf 1004418179181199434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 102265520914490) (lf 9002812842170206535722) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 112155286896684) (lf 17248559293) (lf 17248559293)) (node (lf 876647) (lf 122605479125012) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 76973061996556) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 85766739034128) (lf 1098981670956531768) (lf 10773348923200854310916)) (node (lf 6241755211) (lf 837768493180338228) (lf 6241755211) (lf 6241755211)) (node (lf 68727060930605) (lf 122606955348004) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 972854492306014220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3342701) (lf 8117540251321749930004) (lf 5033271307)) (node (lf 64324987412517) (lf 1135020364117164048) (lf 8117540281008563880010) (lf 64324987412517)) (node (lf 48933972369477) (lf 927847081589669952) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 122610042732600) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645553156100) (lf 927831143905607708) (lf 108858899480612) (lf 10182981059645553156100)) (node (lf 35738222026781) (lf 85768350105628) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675210) (lf 963882476215369804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 122609640210514) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 10939433032) (lf 9002857878166480322602) (lf 121508719730829)) (node (lf 13691822274) (lf 1135019264605519916) (lf 13691822274) (lf 13691822274)) (node (lf 1925315) (lf 122604942196748) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 7969759128750899150860) (lf 3293461) (lf 3293461))) (node (node (lf 837765199679471754) (lf 131948911886352) (lf 111057654333496) (lf 837765199679471754)) (node (lf 51132458639373) (lf 1116991671688036404) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 6980100132) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 972858889278357524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 801734195516096548) (lf 42333143965709)) (node (lf 134702322573461) (lf 1135039055815114768) (lf 9003002018643323879512) (lf 134702322573461)) (node (lf 51132995510293) (lf 1135012667535818816) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 122608163848252) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 117658683621420) (lf 1098999263142838308) (lf 14429905047)) (node (lf 68723570810909) (lf 819754091852234796) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 1080977167783460942) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 1098999263142862940) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 1117004868713644108) (lf 1098971775352274986) (lf 1319067)) (node (lf 48933166964805) (lf 1135026961187029036) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 76973062479884) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 945832893065134092) (lf 3326245) (lf 3326245))) (node (node (lf 11068532865973856059404) (lf 98961684070416) (lf 134148204068920) (lf 11068532865973856059404)) (node (lf 131405532717255) (lf 1135006070466150452) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 122610311200806) (lf 1990771) (lf 1990771)) (node (lf 3244369) (lf 765693307493105684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5301739535) (lf 107212852920336) (lf 972875381952888868) (lf 5301739535)) (node (lf 135801968418967) (lf 810733701276532764) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 113255335444552) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 122608700719172) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 98966986031156) (lf 134148203675686) (lf 10537361547)) (node (lf 1135012671898681500) (lf 864793387331960876) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1135028616763637916) (lf 131948912312404) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 8117234002149041668108) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 117660831187030) (lf 891810590002561074) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1080959575597318190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044872) (lf 909808494965243924) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162419) (lf 7969876222341210996748) (lf 3162419) (lf 3162419))) (node (node (lf 1974465) (lf 102260219002896) (lf 990895279094595644) (lf 1974465)) (node (lf 7584096335) (lf 927841585239539766) (lf 7584096335) (lf 7584096335)) (node (lf 68727329415221) (lf 1004423674591936554) (lf 68727329415221) (lf 68727329415221)) (node (lf 3391835) (lf 945837291111645204) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 882786898073387028) (lf 1597587)) (node (lf 8929043885775664726162) (lf 138546787188752) (lf 9002983993249698086980) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 918836585008037946) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 1098976173398417458) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013756563) (lf 131952334995472) (lf 103361072824356) (lf 12013756563)) (node (lf 103916399583387) (lf 918820090991411228) (lf 103916399583387) (lf 103916399583387)) (node (lf 16644776150) (lf 1135026961187029064) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658288700) (lf 1004423676739420234) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 105564055601216) (lf 972870983906426922) (lf 103914386186389)) (node (lf 614467) (lf 119852807815212) (lf 614467) (lf 614467)) (node (lf 942115) (lf 107764958093380) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 846753699786440716) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 85768349646864) (lf 972885277557686328) (lf 56628540203047)) (node (lf 59928551710789) (lf 864790090139303988) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 107758515421220) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522875) (lf 990868891083964428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 990873288862040084) (lf 11476770955)) (node (lf 64325524332597) (lf 136347495596048) (lf 111057923014730) (lf 64325524332597)) (node (lf 64327672045651) (lf 1080969471201968192) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 14966161464) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147990677) (lf 1080953531236483100) (lf 1098989367538040868) (lf 12147990677)) (node (lf 68723570860085) (lf 981870487116922908) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 8043744298613848326220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1099000918718709842) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 10939531336) (lf 882798992701292586) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 117653516222508) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 891789698409218060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 9002776796880513089548) (lf 3440925) (lf 3440925))) (node (node (lf 8633913991695749628042) (lf 95662343831568) (lf 990907372917112888) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 9298077846437966217268) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 134148203995172) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 1098959680723779604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 891806189405683748) (lf 81000834017446539126980612)) (node (lf 134152566751380) (lf 864776894657429532) (lf 120953527664732) (lf 134152566751380)) (node (lf 102762974726246480931749908) (lf 1080969471202164800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113643749955258445950812216) (lf 1004411581708681284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319061) (lf 131952334995500) (lf 801734195516096550) (lf 1319061)) (node (lf 139101174472891) (lf 918833285130780716) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718491165) (lf 8855401038958056620110) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 134148204068959) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 113260637192270) (lf 972875381952938034) (lf 1269911)) (node (lf 57730333745223) (lf 1135043453861691436) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 81370236092436) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 76973062160396) (lf 3326247) (lf 3326247))) (node (node (lf 61026049810471) (lf 1116991671687872528) (lf 882808888037507132) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 864791188845625398) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 14966161446) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 7231925398996240449556) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11745222795) (lf 98966985670672) (lf 1098976173398310948) (lf 11745222795)) (node (lf 135252682399894) (lf 7600878299267658596380) (lf 135252682399894) (lf 135252682399894)) (node (lf 9076798002144061472918) (lf 1080977167783411784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 1098981670956531750) (lf 14698111123)) (node (lf 516143) (lf 1080966172666970156) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1080981565830070358) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 76968364376076) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 131952334995552) (lf 972875383295377458) (lf 1319069)) (node (lf 129207314784459) (lf 95663954755630) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 972858889748545556) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 9002893890470824935436) (lf 3375413) (lf 3375413))) (node (node (lf 63225610018867) (lf 1116994970222805008) (lf 1098981670956892220) (lf 63225610018867)) (node (lf 7583932489) (lf 963870382258569270) (lf 7583932489) (lf 7583932489)) (node (lf 66528305913909) (lf 1098971775352168490) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244381) (lf 81371108671508) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 7748479269057321205780) (lf 286725)) (node (lf 102816619602099) (lf 981890277923356688) (lf 8117477227315245695044) (lf 102816619602099)) (node (lf 7584096329) (lf 9150666024534118629430) (lf 7584096329) (lf 7584096329)) (node (lf 112434676557187077582389300) (lf 882803389875388466) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 10939334672) (lf 115454224302116) (lf 1204243)) (node (lf 1405158271937331252) (lf 837755297430192156) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526426882133) (lf 6443139144) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 1004423676470984774) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 1116992774085738550) (lf 118754504278054) (lf 33537050976269)) (node (lf 1581121) (lf 927847081589604396) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1117012562409160794) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 882782497342259212) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 138551552344160) (lf 1098976173398786098) (lf 319523)) (node (lf 8634058124478226456770) (lf 9298239972726016966702) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 122605479460884) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 909804097522712588) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 909808495569223700) (lf 2483200005)) (node (lf 31339638579237) (lf 1117004865827602448) (lf 1098986069003436100) (lf 31339638579237)) (node (lf 133605092909203) (lf 102261024522298) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980596) (lf 107758515421240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190509573) (lf 89620667007004) (lf 972885277557686308) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 1080949679992668188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1135039055815114824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 1098989367538212938) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88521223348365) (lf 105564055699520) (lf 7231970447087142141994) (lf 88521223348365)) (node (lf 1728707) (lf 927853678659469356) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 666609717040283660) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 76973062012940) (lf 3326221) (lf 3326221))) (node (node (lf 32438747504683) (lf 105557411594256) (lf 972886377069330488) (lf 32438747504683)) (node (lf 6241755205) (lf 9298023803242437673012) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623227781164) (lf 122609103093796) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3473729) (lf 765693303332306964) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624369291) (lf 3375481) (lf 1098959680724369428) (lf 13624369291)) (node (lf 64325524299813) (lf 1080983764853276688) (lf 990907373722501202) (lf 64325524299813)) (node (lf 51133264076869) (lf 927847081992372288) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 1004418178241675324) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 105564055535660) (lf 1098993765584617508) (lf 5838659591)) (node (lf 35738221977629) (lf 1116978477548699676) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555816989) (lf 8855419052257054507084) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 122610042896472) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 927853684363739212) (lf 7969939289228668715050) (lf 778273)) (node (lf 127008023109831) (lf 138546787287084) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 1004418175020449804) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 801717706465624076) (lf 3473695) (lf 3473695))) (node (node (lf 59927477723179) (lf 1116988373152940048) (lf 118754235842616) (lf 59927477723179)) (node (lf 112713499443340) (lf 1080962874132299828) (lf 112713499443340) (lf 112713499443340)) (node (lf 8855513644349823500462) (lf 14965735462) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195211) (lf 1098959680723795988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10470137994) (lf 3383707) (lf 93465736462372) (lf 10470137994)) (node (lf 31339772796951) (lf 1134992876326191132) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 112155823800392) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477940) (lf 972885278027612228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269787) (lf 95668451147822) (lf 97863783039014) (lf 1269787)) (node (lf 139101174472885) (lf 864791188308672556) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766861) (lf 1135020364117311566) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958111) (lf 666609713215078412) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 1135020368882270286) (lf 7969840214434912895026) (lf 1564823)) (node (lf 1663051) (lf 837765194645454894) (lf 1663051) (lf 1663051)) (node (lf 135255904018630) (lf 122605479067668) (lf 135255904018630) (lf 135255904018630)) (node (lf 3457325) (lf 7969840193544191967244) (lf 3457325) (lf 3457325))) (node (node (lf 16040452267) (lf 981884780365135888) (lf 909830485801779260) (lf 16040452267)) (node (lf 5302231113) (lf 927841584031531062) (lf 5302231113) (lf 5302231113)) (node (lf 16577880243) (lf 122606955462698) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 801722104512135188) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 846758101054357524) (lf 548871)) (node (lf 133603213615283) (lf 112155286896656) (lf 8117513256112264724548) (lf 133603213615283)) (node (lf 12396716473472877428808) (lf 864793389479493690) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 112434676557187076642734132) (lf 972875382422962226) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5570453523) (lf 113262784528400) (lf 7248216100) (lf 5570453523)) (node (lf 67623924949035) (lf 8855274910680699322396) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287332425) (lf 981902372551442504) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926889492573) (lf 122608834936902) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85835946946058649289785356) (lf 918836589504331834) (lf 6936777505910978658346) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 105559559241772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 1117024657037197408) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 972854491231846412) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 810733698323546128) (lf 990895278289027128) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8855256909476329340980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 1098959680724262932) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 945832894541742092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 945837292588253204) (lf 4765048839)) (node (lf 33538661834773) (lf 113256140750864) (lf 9002983994349209714758) (lf 33538661834773)) (node (lf 1089990970752647314) (lf 1116994970223116346) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 115455096930360) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645553156114) (lf 864780749122306076) (lf 1098986069003108388) (lf 10182981059645553156114)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 8855365009061525962828) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 990907373118521426) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 8117414162626811232298) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 112156629106732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122604942049292) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 6936741460621285212172) (lf 3490065) (lf 3490065))) (node (node (lf 102816082649227) (lf 5637505040) (lf 1098987168514752568) (lf 102816082649227)) (node (lf 6241755149) (lf 963869282075738164) (lf 6241755149) (lf 6241755149)) (node (lf 7584210991) (lf 122610042732580) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 882786895388770324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 15944059559941) (lf 3473785) (lf 115454224154660) (lf 15944059559941)) (node (lf 93091568025198314593337364) (lf 136347495694352) (lf 1098993765584830546) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 981890277923520576) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122665) (lf 103361073111100) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1761431) (lf 113260637044780) (lf 1098997064119549988) (lf 1761431)) (node (lf 68723839311901) (lf 864786790262095916) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 963883575726997582) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 122610311299164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 112161125564492) (lf 990885383758381098) (lf 778263)) (node (lf 126458200121538) (lf 119853210615852) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564549) (lf 1004423672578670604) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 882782497342423052) (lf 3227941) (lf 3227941))) (node (node (lf 59926403915789) (lf 864790088797028368) (lf 120953527566392) (lf 59926403915789)) (node (lf 1695823) (lf 9298140896832749518900) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 122609103093798) (lf 7584194665) (lf 7584194665)) (node (lf 3342667) (lf 7231889370199221420052) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13691486349) (lf 89620667195420) (lf 882803388063301668) (lf 13691486349)) (node (lf 65424633159703) (lf 810733699665920028) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1080976068271767624) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200461528) (lf 107759119622212) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3959644171) (lf 918833290969448500) (lf 118753161838630) (lf 3959644171)) (node (lf 1135012671898730676) (lf 100061195714604) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 138553297944780) (lf 119853210615892) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067577) (lf 6936642381429482881036) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 13087014996) (lf 7969876243231931924530) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 95663149350958) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 7305793435686459179020) (lf 3457327) (lf 3457327))) (node (node (lf 1581231) (lf 1135007169977434128) (lf 972880880585080892) (lf 1581231)) (node (lf 6510207049) (lf 1116992771199664182) (lf 6510207049) (lf 6510207049)) (node (lf 2007157) (lf 1004413778987139114) (lf 2007157) (lf 2007157)) (node (lf 3211609) (lf 882786895388934164) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 7969876226739257507860) (lf 1335435)) (node (lf 133603213598867) (lf 6443040784) (lf 8117540277710028996676) (lf 133603213598867)) (node (lf 50033618214931) (lf 102261024423994) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 122607492726834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 119859854393360) (lf 909830483788398628) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 7896071240443822080028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584173128) (lf 119853210615880) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68726792364093) (lf 972888576562495562) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 1080966176089964602) (lf 846770192461004842) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 113254932742188) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 105013293342740) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 1098955282677268492) (lf 3252619) (lf 3252619))) (node (node (lf 10773348927598900822020) (lf 918820090991050768) (lf 891820483057057848) (lf 10773348927598900822020)) (node (lf 7315497035) (lf 8855274923874838855732) (lf 7315497035) (lf 7315497035)) (node (lf 62129722466349) (lf 122607492284452) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391803) (lf 972854492574449676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 972858890352525332) (lf 5033517067)) (node (lf 64324987412501) (lf 119852807913488) (lf 972888577434910794) (lf 64324987412501)) (node (lf 64327403610195) (lf 105558754000960) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 6980100152) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 89620667334684) (lf 1098987168514752548) (lf 10537312403)) (node (lf 68723839311931) (lf 1116978477548601372) (lf 68723839311931) (lf 68723839311931)) (node (lf 8191345281055680184474) (lf 981896874993287244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 115455969452114) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6936696433977169445004) (lf 13086916680) (lf 7305793452179133595690) (lf 6936696433977169445004)) (node (lf 15302435010) (lf 981897974504865836) (lf 15302435010) (lf 15302435010)) (node (lf 1925283) (lf 1004406080392364044) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 8117333081340843999244) (lf 3326229) (lf 3326229))) (node (node (lf 1053944579064422562) (lf 136347495268368) (lf 111057922768952) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 1135006070465953844) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 14966128676) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 990873288056274964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217707533) (lf 3375485) (lf 93462246801444) (lf 42334217707533)) (node (lf 134702859460757) (lf 1135043453861691408) (lf 118754504409176) (lf 134702859460757)) (node (lf 64327672045589) (lf 963875879816708160) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 1098981670956818492) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237141) (lf 119857706909740) (lf 7248609316) (lf 1237141)) (node (lf 68723570745373) (lf 837768490630152236) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057693) (lf 1117005965339295822) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 1099000919389798492) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 1135019267223158860) (lf 846774590507515954) (lf 1319063)) (node (lf 57729259987013) (lf 131948912312364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16376438980) (lf 122604942622732) (lf 16376438980) (lf 16376438980)) (node (lf 3162407) (lf 972854491232010252) (lf 3162407) (lf 3162407))) (node (node (lf 11068532865973856010252) (lf 981883680853491728) (lf 134148204101688) (lf 11068532865973856010252)) (node (lf 113813078204559) (lf 7084387493895012302902) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 6980100134) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 765693307761541140) (lf 3260753) (lf 3260753)))) (node (node (node (lf 3154239499) (lf 10939105296) (lf 990889780730806308) (lf 3154239499)) (node (lf 104465887019158) (lf 8855247889082935050268) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061571270) (lf 963883575726948424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 1080962877555081268) (lf 972880879511109670) (lf 12550643867)) (node (lf 532543) (lf 102259413696556) (lf 532543) (lf 532543)) (node (lf 1135028616763637916) (lf 136347495694420) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034801) (lf 666609717644263436) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 119857706958938) (lf 9002902918560800620594) (lf 4362346513)) (node (lf 120410416455883) (lf 1116988373153153070) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860028488) (lf 1004413777510744084) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195187) (lf 8117450174931155845132) (lf 3195187) (lf 3195187))) (node (node (lf 16107700398) (lf 981886979388424208) (lf 990895279363031100) (lf 16107700398)) (node (lf 6510206993) (lf 981884780365381686) (lf 6510206993) (lf 6510206993)) (node (lf 68727597867109) (lf 93465468461098) (lf 68727597867109) (lf 68727597867109)) (node (lf 3490139) (lf 972858889278521364) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 106663500726410) (lf 3342691) (lf 9002893894868871446548) (lf 106663500726410)) (node (lf 8929061900174174208146) (lf 927853678659469328) (lf 990899677141106756) (lf 8929061900174174208146)) (node (lf 102158438020455122562727954) (lf 9298077849736501100602) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 1098983324385181746) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 131954482479120) (lf 103361341259812) (lf 14161240211)) (node (lf 138001394393259) (lf 927827290380369948) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 131948912312392) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 111057654505546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 918839888039215168) (lf 990885382684344362) (lf 121506572230805)) (node (lf 680003) (lf 6443040812) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 118760074371160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 882782497342275596) (lf 3326211) (lf 3326211))) (node (node (lf 10847144912193109418018) (lf 1080949679992307728) (lf 990899676335603768) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 7896071253637961613364) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 122608700391460) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3277173) (lf 990873289130475540) (lf 13624254603)) (node (lf 31339638464533) (lf 138546787287056) (lf 1098989367538286666) (lf 31339638464533)) (node (lf 51132995624981) (lf 1116998268757803072) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 134148203995192) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 1134996726765027356) (lf 972892974139195428) (lf 98966516703378)) (node (lf 33539064438813) (lf 8855419025868775440412) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 963882476886474828) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 990910671653404760) (lf 1056879) (lf 1056879))) (node (node (lf 8117414155484147122316) (lf 13087014984) (lf 9002893906963499352106) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 119852807913516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 1004411577950584844) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 801717703244398604) (lf 3490077) (lf 3490077))) (node (node (lf 33538124898341) (lf 95663149137936) (lf 115455700910136) (lf 33538124898341)) (node (lf 121509793849485) (lf 927840484922605620) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 134155384815652) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 801722100888158228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000834017453136398098442) (lf 3473789) (lf 945849385739436068) (lf 81000834017453136398098442)) (node (lf 1098981675319574676) (lf 85766739165212) (lf 1098999263142936668) (lf 1098981675319574676)) (node (lf 1761367) (lf 1116998268757999680) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 909834883244310596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942549) (lf 136350381572140) (lf 93462246801446) (lf 14563942549)) (node (lf 103916399665309) (lf 98961684070444) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121531399715726983244) (lf 981897974907617358) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056415) (lf 134155384815720) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 113262784675918) (lf 990889780730855474) (lf 1269903)) (node (lf 5973286981) (lf 810743596881182766) (lf 5973286981) (lf 5973286981)) (node (lf 7986798631) (lf 122605478903828) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 1098955282677432332) (lf 3162411) (lf 3162411))) (node (node (lf 11142328850567594852390) (lf 1135006070465789968) (lf 882808888305942588) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 864791189650931766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 134155384815654) (lf 16846332147) (lf 16846332147)) (node (lf 3227987) (lf 7305712375291212873748) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13892706443) (lf 100066497314832) (lf 103358120001572) (lf 13892706443)) (node (lf 35737953558581) (lf 819740899725983772) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1117005965339246664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 945864779774967878) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 100066497462326) (lf 107759387836454) (lf 12550627467)) (node (lf 1581247) (lf 1116994970222805036) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 1117010363385905238) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 765688905285795852) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 131954482479200) (lf 9002983983354093436978) (lf 12953329821)) (node (lf 120410282221707) (lf 963865984212058158) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 1004421474092253204) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 7969885229540465754124) (lf 3424565) (lf 3424565))) (node (node (lf 32439284424723) (lf 1135009369000722448) (lf 1098981670956924988) (lf 32439284424723)) (node (lf 5167980561) (lf 981884780768084022) (lf 5167980561) (lf 5167980561)) (node (lf 68727329300565) (lf 1099000916034355242) (lf 68727329300565) (lf 68727329300565)) (node (lf 3277149) (lf 1098959680723943444) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p32627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf403981e0861f1bcc17b817b059a0c3a982c6f506194c0e18c83a90a960cba980c5490d26169297fc7750e614bf633c87030dd50d4619185090a0e0d423bac8530ee94bee97d85950b2e333297dcb2f0b262d6a97cd2f90aa2153491352f9a15a152485752f7814210c2139c2fb04e54aee17b92ba842b007c944821504f54bd601f8388a5e7141c945801f01e605ba978c40d07ea287a977c7a10ed7219c3b552e990121cee42d873a8cf319ec33c853ca5bb00fc1c543e18a1202041f052cb807e0e3295ec7a9101f204440752bb82f60c42957c67701e20a528e5c5b50dd5447628283010d121baa3f0c5ed014208720a0c5dd0a7a18d4312413f827e05540a0475f8a8e065a3abc247039a0662337c12f017d06560ca91c68cd719bc369866a8e231c14358451da2da144428dd2d70e9d0cd634883b90b49065695791cb0a52149c29285211c66065400a8031066a145c28c851d0bae17648dd915d2112472495e851b2366012401f911d1eae008c965874b0e221d5c3af81ad051a43bc1108263034600bc8d3834f08e611c413e451b832a472484492bd255e472c19a85d72376146c28c8031002a14fc2938525085e127c1cb85cf06e64a642d0471d800e1eba27bc13500dd0cd68e49089032a13dc19a47198a3e20b4429881489ef15fc1cb92ba866b46cc8778195007e3d5c0118049223a16049578557257a061429f85270a4215748b6874b0e22205428f831b234e0d341bd8334832b4abc8e5853f0a52149c2919089030a4ba438e919d2392007c27b8ff7004e4b74877855d032a1d2c3a887110e32205441f8831238a1f8418e857f0a3d1f868d983bb0fc14b762eb85d9237602848ae48318d22115c30647e18fc20e3227bd0ef255e472c84492e90a52149c38e919d003e02548ae8087030a176429f91c910621d2c3888097237613dc21e91c5102a0c7c2ae851f0afe46cc1dd83349063061438b8f570326073496c918c8e2f061401181cf033113de18f874b0e9e1d4438887170e321f74418883f083e183496e849f0d1a1a448c691c5026613dc1c883c107763d5c8d981cf0b9e4bb62bf85a0a5d314a4293824b046a3fdc8ae8095003d1c7697687530e3a1edc844802b06324abc8e5853f0a52149c00f92e91fee11641b08330a5d3021c3a9871d0f6e1d2c38887dd06324abc8e5853f012a025c8ae91bb0bb2110420e833108be4ba2976d0890056061429f8196a5d716040e485a0a5d3149c2908357069e469a973c18101c94b960be80e4a5c70a740b752e1865e169496fc7b325af21144184195830e4abc8e5853f0a52148c84491c9032a065c0e181cd046a4b5c88e52dd848e4b3e349860ca55f472495790890aaa4674015853f259e45b2962d2c50ebd4b6e0be818105d94b3e96790890aaa46740158185239214fc2948523039e070c0e68f57223a46340dd829922ba065c1198ff725b304bc03352d78376463414c915ca5ab070c8b652cfa11215548ce802b0632472429f92cf25aa4afc19752d5a112472495e8555233a00ac29f92d38f6e1c74968c75322d94b3e1ce83b7236600fc7ab52af8ea61c743db90890aaa467401583190a7e4abc1d4832ea55f155495f919c8fc31f8422b8445238a12ac8dd47e18fc220fc957860d0d224712966c719107e1832965c53f22d94b2632180d504f54b1e3a5916c8f8b1f14962c8530f5d4b0e3d9871710624b062e785a0a57f0d848e352bba392422495e91c70a7e1484018831d0b9e4aec2d0929906e14af60e181cf223a00f47ab52bb80320f3c1e8834d234d4ae606e80d702dd4ade2a7802908b20cca19cc3c106714ad6222808b01654ace2a8824b03314ac632180d508f54abe24f84ab23760c7c2eb808b083d1cce3a888370e654aae33e84b88b4f00f40334009872e00222d1c325255514462d385110b454ab62bf83a10b494aae2c7804907154a9e28a85708123024c048816e800315740008573254e1d5a1f0c5c507c149ee28485c507c91aee19083348d731ae436886ba8eef063c12a927a8013002400187768ebb14241f047218e421d72954c8530f891eee1908338800f1c443dd4001800e00042ae81a0a54f214c410529786424a5a952c8530ebd4a8e3de87c6a543033c0b747938e421e4a94fc7190fc14a7600480011047156c1a047138e26208a3dec7130f791dde2bf8370866f0c8419b47598eb221543bb529b8b4a4a663e2885310594a5e2aa8338a52b025405f47cd8e3a1f32949c8530ead1e2e3ab88530f151d864228760a52315742b9528f812e02fa946c80d0e5b20f4396528b81a6007a944c0d1003d4a1e065801ea50b19f407c84b8a50714141bb83e082a305440a58675052e1a7c940c79510ce215a93fc2f7061d49f602081e5037918a602980848c4718a42928622a4f702542f1821ca4f349e48db83b7233149e61d2839f234549ce1b291dca2db06140ca4231846245b493952759e823c1411a8f6ca2db49d4850822722d908c6118823d044a08e483e52778db21b4407b82a8a4eb08ac120906ca4e749cc118d2750462091c8355275a12208b48b25273a0fe455c11a9194a4e346442e79192a4df31b42068a0ea4db101c1f88caca4d7327c2018a18a4d30fec1ff83e7145d499e21a844720593e4e7c98f97076a494a7c9c3b707663e4a932c17b0619) (ReplayFast.packedGroup 6 0x1c0493f52e9a5d2045298ec0eb02294c6e0748114a62f00fc03653158d7a49fa0f1c5b303c54c2e94f87b4a60b19cc25352e1906e2022959c3cd078e0ddc27947678ece075a932c153103948762dc85d2a3971bcc26b850c90d702842f6821e90d31a742a4869e90cf063c9a4421586060852432c31925c1216e815921c90b31be498548318a9220c219ac549066918a60b8862890ab13fc9b24853874a4c72426c3b72635211633d91ca907f0bf499b483d85ee4c12411c1852629204618c9316900b0c6c41147f7804e4aca3afc1850ebd08060c58200832306140c8431185ee0c420f0c2fd03c106b60c481ac86eb0c741ba433f86360cfa1a1c31b0685068e0c381a2833f061c0cf41a1830e06820f1c2fd03c50dc618e837084e30bec138429385f20a4a0efc2fd03bd065e0c28196832706140c94199830a0662102c18b04091eb617b9264861b0bdc186430b85ee0c2a184c2f706110cbe18c832e865b0c64196433386320cca20ec31f08390d0618d8340868b0c6c1a24419863e1062210c31f0841106e18f841a895313fc25447ab8f5a1eaa3cec7ad0f391e263d687888ee71eb43b941539022054a39fc8110e7d1e7e40887f68e5f204439740138f3e004a3aac79f0ea91c9e3cf87268ef71e7c3bd471b900a1c6a400c80510011f6640287d88e4b2014392483b907a20ea3b7c83d0edd1d9e41e87668fcb21343f2477f909a1dfa3f4c84d0fd120de42d88588feb216c3fa479790b61e5a3b2c85b0ec9206e433881a8e3f219c38f47f390ce1fca3cac8670f291e064338780903f20dc41f47ff906e1ffa3f8c8370fe11e3e41b878e8ffb21143fe47d5908a1f523e4c8450f911c8e42287228fdf21543f747d390aa1f4a3c6c8550f19205642988148e1f214c38747dd90a61f72367c86b0d9d207643486ce90372194367451f9036147a40cc8190a3d205e40b851e902b205428f4749903e147a3a3c81d0a3d054e3a481528e871d1c0a9471f8e86054a009c71f00251c6e38d80128e2b1c54009470f8e1e004a9bfc3cd07191d5e0c285490ead0a4617c8290852b0be414a429785f20a5a253c4ff094d118e280846288cb1404232526d87fa49b21b7c31d06dd0dce18e837286db0c741b6441f863e107a286c4fd0a19499e2279266a6eb06349ba536b82f64daa99fc301267d4aae28292aaa67b0bfc99e433986420ce2990c50726414d460c69350a6830c049a0534d864e4d3295dc70125754c662c29318a5eb0c9497a52f78bda4bda965c32525954ade18c92b68e2f153438b52af85f24aba96ec32525b94a16275928483db0c140f643e58a120f920dac18d036906e60c681b8836f06340db44b58a0a12d21c7c325071d0e261928388870f0c941c343df8a120f7a1eec50907b90f8e28483e284f30c0c13c427d860609f2214c32708510ab618082ac854f0c0415342a586020a920ddc18d037549f60c6927c8433063c10c421d831e0872218c327086110ae193842a869f0c8c1a7447f8a0e11fa23ec50708f911ee283847a84ef0c0c13b427b860609ea110c18f0441086e0c7821a843f063c10f41bd831a06f21a6c32306990d26191834886970c8c1a5438b864a0e2a1c6c325071910be193842e88ef141c23b44798a0e11e218bc2ff062d4df62dc9282897b141425e44b98a0a12e225bc505096d12ee28284baa68f0c9c9a35331831a4cc2958c50725611f860c787e0a5930c0c96447458e8a054a9bdc11d02dd4de60148330a6ef1e1c3f5c8110fd51e1642687849083182c19887b710814dd60f2804103714dce39a8840a6e301f400f433186320cc29b7c3030c72033413d536b89fa1c0428652f188024bc2815d02b086e11442269014a41b0ad49b5502ba05611142209016a05740ac22c920c885b0c9c216536d85964dae2699352a6d303a40895367888a483a3a0c7ad0e814d4e0bd9352a6cb03c433b8413094d4cfe33f82a6a1534cfc8528faf087e42a29b1c491090e315a9b0c50709394d7e2db85b50a794d7618180cd04ed4d6e405884b909a212a924c4fd02ea134c286521da03e487421c9214a4474104911844324914d6636986db0d614d5e18c802901624c3c198442d8bda10b29aacd911d7a110c73c442d814210b29a9c4fd0e02143495e927ea6a30c942c7853c85530c04154534f82fa057409d534d812e10ba9a5cdb31b5610cc6d753498442007c0d780ff05554d1e28285070851080e0c58202a68b2d342098b52a6870c9c04b842ca68319fc154533fa67e3ecc21d8fb6a67f115422190c0a3971c148e5533d8e0e0c5a99dc32708594ce617f818105ce0c5a99bc07303c50aae18082aaa66b0c0433f82aaa66703dc09e53318b1e01240dd532f8dde17ec34e532d8a8a15ca995c5c30b7e14f2994c189006606b2962c1c925894c9e5278053158d3e167c293271eee0e747ce53279f0a4c9c1cd8f7aa64f0e847c2cf891f0a0ecc7b853258db61b4433653238de21a72990c0cf08f54c7e18085df0bc60ab298ec3a3073e488298dc025262d4c660c4803703594c5e2a58332a58b0edc2a58581063206240198025035a4b1419947b7900a1eda98ac08b004e092c22292b326271ccc0584735900a1cd2988c6af0c454c3e3dc87378f3e1cda345c52b0a5a1a2a986c0a902254c2e248850ca6131c1c35b53078b5e)) (q (ReplayFast.packedGroup 6 0x145c10154d3872201b2398c70f0e61534600a806aa99f16042d052cf888a175c9674843a91a210aa65c02b0ebe1d4c3db94caa99b022c05854cb86c20cc2a64c10500cd531e0e7916c866b160419a54c589420dcaa61c361065d5306111875ea97f146c2d052a38ab6173c95154bd80c2133c95652a386b615c294ec6590ae500261e8800925464a72a5dc55b0ae152e62f0933a90cb1a44432548f8d2e523aa5bc197275a0cbaa5ac241032d52ce389856ea96312ac21454a9805652a40cb54af8ca62772a56c5330c4152ae9e1856ea9531d34389945aa7ab4f540cb54a780660172a52c7130ae1528e2c78049037952863f5881ca93f0e5c2d0549da78615c2a4dc58110294f162a3823f278916162c28370a9331d2c0cb54958a8608dca4a54978a8e4f169e2875ea8c702241199462a92b1764a3b5425a84a49a463d83ed142d524e9a694918a4a0cdaa47c54d0332146c956548d8eaa065aa45c131262d52262d088350eaa064aa43c74b0ea61d3c954872525ae0dc402e83f90b41521601a94838ea61c9403054818ab60cfaa3fc4ab259551f6233834ea8f700dc2c28372a8f30f0435d54778ca2114430554758aaa0ce2a39c751103e181aa38c5e10c3d51be05085ed0441167e96b859ea8d30644a34805ca8db178c10d546b80660182a34c7230e9d519e09880bea8cb00f40da546381621ccc3af54618a2a15baa2fc02728a951763998196a8b70d5c2ad932ca8b31ba436c85d3060a0bfc0fb545788ce4d0aa2ad313032d514e305881f0ea15146164883ca89f513ca288c7b07f2285aa28c40d07ea2842a27ca1918fa0fdc64f544d80564b4c19645e78bd6179aa25c6750d3d084610880a30bc20972a24c0270321511e0ae84bca88b010c01c83c6a887040c34484b8a5c31bcc9705349a6920c42a20c0e90cea0a529dec2d7034e4ef2a1fc7850f3150f63aa874884bf17bc12f54398aa60cc29d2c2c327494a26944801f041209ea97dd43925f62d5aa1dc4cf099633e2974c17501d6131c5edd2e90a192f665ec856b17b550e697d8d110b363322a1bd43723a6195493154378ca219648eb54358b2a1a8a91dc62d0cb9481e7c28853240e0edc91d409f813e026c0b74f939f26485aa19c0f705be04da9dcc6f50ce613349dc5431860203dc0b7542f81ee0aaa66bccd707ee28f2a15c6fd0b2a19cc262869e938f271ca1553e7837216f49f3542d8b8a02041f1542ba856293c5298407143550aea15840d08163282a15cd0f08123292025c07f0095501e0649406a7470acc0d393a2a7db103465053cf87c202042e293cda66207b299bccb124fd4bbe0bd81a7056619dc0789337052e32c63cb87a2989707dc617c17f05d24cf25bdd3ed065d28ce97781e0944f0b8c9e749fd82f64cda4e3c70503e207d46178b7b141626dc4e3817b27c628cc03d83e9144e13b42e986dd0d6e0abc171933713fa4f343d04c25846a44925bdcc2f07ee100c0fa81f10e0a50b45bd8c4b2856309433f82e30d6e13b490e8cb0989748746254c25a43a30925bdd21d16f550b690e8b3aa85701cc61781790e0a0acc0d3933728531e843b581e10b52174a9d9c4e7276530be0fa81f10e0a293c62f8b59170605dc03993e319ca0fb466584ed0ba61b8436e86b7055e0b8c1758c2f13ba069c9e3876d0ed61e5c3d0927f06121af413f8293180607e413c5427a84e293c67283f31941509ea138a3307de286aa13c40907ee31faa12c3e908060fec508542381ee4d024f6c27f13d950862f18624a61b03ac265930ca83f057c9ba82aaa83b19dc9835417a82e03f410c54178fc2505c10d541b8b1a06eaa0cc6730d3d505e2f584b8a82b09dc31e821ea82707ec957541183f60a52a07c795255d503606a847ca817033c23e52e18a1a4b8434e4151834e05429fac327064a12da983c1a7260e4fd414b540981ee04eaa03c63104e550161bf81010975500e1bb93fea80303f40b753ff8da21b549fec4bb27f7057c3ae53f98e8204529fbc73f0f354fd63cb876ca74b03a433a93a502294fce07584a6a7e3057c25d53ef8e4e1ee29f6c57327d71c4c3d853e985964f5a9f3c58f0eb94f962b2834ea71b19f49c653e38e0a48729f0c0cd01c94f7e29185330c494f760be813aa7b71adc9ecc6dd0ba54f5e93f81150e7e1ea29ead3ad06614eee07493baa7a703cc07a801ea7770b0c9dd53d18bc24d0a9e7c0f726694f360d3876b278d4f2e36986db0d6d4f2631d86ea8bcf179c37553c78b6607829e2c57327871c4c3a653c185ae3daa9c9c2cf27254efe0d29306a77b03a49ddc675052d4a862aa833697a7141c95049dd93ba2f4a5dac6f5277127764ee840917694ee693f869f276f20dc3d153b5834e0a5a9d9c67d276303e49c653af832e4eb63aa87b8a7574a2413e53a98d1212f210bc68301f6085c15653a78e761d129d2c69f0e831d0443153a381e219dc14b53a19e6a073c8a453818ed61e549c081e0a73f02dc00f539d80e202129cdc0cd04f94e6639f8786a72f16ec2e95395a69249fa9c9c6f524fd4e4607c84ba895303ac267867309514e3e3cf8860a71b0ddc25d538b8a9a073c38b851b0b49012e1bd804aa7130ddc1f041518cea1a7c0a888570ed607829c3c377270b040c34484baa7071bfc93f53818d8a0a5a9b2c5a903c14d2639787a8a66f) (ReplayFast.packedGroup 6 0x122c6744417894233c220ac095043d0f16aa28e86873f3a741cf95331d620ce437386d70a0e141476983a50ba6173c6638cc1082632ea1cfc04d07910cee02683392542385c6ec8e6d078a0e7c01283390a8a54d47588035063a141c2828509165632d465b8cab12960ccc20a841706d21ebc387881506763a2a595cecf073e54d475885070a0a2cb42098b2a9d9f36cc0e78ed29bb3385ca9a86df07463b0c7678545004a3b6c1b0832f0f66376475c4edb88765442767c3a32a6a141473284a11cea2cb40e78d9e9d8701341e24e179d4a54d474a8e9d1cc210ec1da804d1c2e0f2c5944dd98f921c8c6ec4e7d8a0e3a5474c8e9d0866142c67584612a8a39f275ac02322d93a862a380230331376696b8dd89d1715641a88e869ce3178c04a8255043d385e0e78da69bb300d42bf94c506e637640e78daa9bb300d4a5e4d878aa653d266ed46b27de20423e6c3bf25e91c560178561068110c62eb937325690ce676d83391ce2152c37386d70a0e14142e987152aae3b0c2188eb5064e4bdca9a953308564d1c70b8edf1b0e021c296823706a24d5c1a98e8a88633b6c19c8e710a9610c4750839d19ba10546ec87af10220cb4014955b0f99376676d83391ce2152c2188ea1073a15fc18e92a906e20f447458dd906a2061c2ac88149d871c542188ea10a120dac7618cd28e2b0ce4738953b1b0e54cc75a84350e29354e36f86d70a0a0f0427784f1026a1aca19cc6e70dae174c19c8eb519ba354c20985091d9e334c67a83f914713b3e37386d70ba60ce475a8cdd1aa6104c76783f52abb0fdc51d4ecf8a123b0e66a840d1455354e19c8eb525423b7caab8445086e1f366c3871581c23b0a19ec69119e50ce6a998d8708623a849a3852d0a4a0d44745833d07a24a8476f8edb08623a8436f86d70a1253ec6a983391d9e1ac422b869119b10cf62828507268e14b41a88e8b0a4a1eec9508edf2a66361c19092f71c2e08dc04485d903163b6c2a484311d4215fc18e8cdd0f961f343e4881f0e8e20c419e8ecf0782354c01a80210e29556eaa283551d155566250843d2aaf1414aaac50919de54f666883f7146d38e6296821c9b6f0ccc9d694f4866b072419a44318a0e14142188eb50a1236dc1c78015085536de2188eb50a664d1a218c5050a1210c46a992f51db60e441df83bd1d9e39c42a5843b2a7a361c045802906661ee439b80b11b6e08fc71c553d99ba142428284311aa600fc1c7852b01c2141c2848ec3069254f255cc505157233cc2638cf8aaa7141428495518092163c1c744318862361c66e80e12aa139462f1821e88633b6c05284311ca239c49508edf088a554caa5c3bb2a95554e76f804d0dbe1b5c0ad81631d9e04e4358869115713946010808b063e110ca6d884c886314140828109020e3b3c72884311dbe553e35784f2886304247678105088a553c21855519d861184aa28e8a8863042476781050a0a13c40848ecf07220eec7388431048638e2aa7c5052a9b1a34279554b8a0a14241c385230f7510c628385050052153c95b87b90f6a1cdc40f80b10c1a021c04585d508623ad2aa4c29905dd551e28385052a61551628385090695550e14c82eca9d300aca745541876a0cca9b9d3730c1954fe2f18626aa7b118474553c780f64f1a66ec6e70dae141c28485d319b91fbe3f787b0946701ec2d98a32aa7711642218edf2a6a3ad266eccdd19b633f41f88c9099bb141c2848cdd07ea101c63b4cdd8a0e142466e83ef192554b60bd87010ce613141649451276f4edc34e4d3f9aa654ec6a5953d2a76352ca9f945b1a7e354aa2dc4352a66351a69fcd3f0a8a516c41487b72a5a0cc2a9fcd532a7634a40148d3f0a8a352c22783310f621c4ca2d8d4b2a7b196469a553b9aa634fc2a280e11a5200a4a9b83310f621c4ca2d95398c8e4d82a99c5070a0a54caa9bc4590886356c6a395358bc24d1aa99c097085554c619392f6aa5f092c0cb552d805634b269fc5070a120d5c69f545b8a0e1424a2d8d3f869634faa95cab92a53131455955278d12040c155535b89fa13442fc885926b61972a92c2e12681548e384866ca7d74fac2b8552186c6151494e54778a8651daa8fc28d0375531601a83a329891fde0e787f6aa3b1e5c14a5487806a15fca4352d18e4a4b42a8dc73501591476348851caa331c2433295178dc2174a20ec41d001a0d0aa8ac1cf2a11544e38c92c0aa23104425f84b509420e8c65b550f8a8e45b2a86c24b0ebd542e2c7838caa1315049519507a78645b2960c3b12581541638486eaa8c314442d085f928c1540e27780f909f1540607c84bca93f15fc2e7949ea9f700d42bf94faa9ff16040e49328a9fb19fc35954fb874a0dc2989d3130e2d208e0e78822a9f3033c23c54f78c3a1acaa7ac02b03314a6e01a857f074a4a6c1b854f389564d32a78c5530056065aa6bc5510bb2065c10187750e951d66a6b874b032e144c28782030eb2067aa6bd2930eea535aa77d39329db1c7c3d053d782e64f5aa65c55329954ebe2a9802b275d5176a2e80b2a9cf023ca7354eb8aa600ac8b654e9a5a60ccaa73c5db083d539601881bca9c7022405554e184ca0a22a6fc55d0b9e15baa3fc7ab10a11dee1df947e8e9308143bd8748a9bb1bec18854db8f721cdc05654d98a4614cc30f52ffa5fe080aa6bc19f29ab))) (q (q (ReplayFast.packedGroup 6 0xb4694833903fa067c19a8d6f1bc635dc6b094c1001232aa6b0c5cf0a8e33c4a4e433583fa151c2828509005653043a987b7065e0e441ce92f51aed07f66b98dd90aaa35ba0cfcdfb0672357c2a3818519e200b469483350a4615546b783190056386c6bb839d065e1ebc3dc9293102a1d5472c8d632a1e07346b58d61032e00f40dd81b903b20a646b281fd033d39662a392d49c371414284803f071d37ee2bf85811aee554c6b14dd99ae60cdc6b74335866a357c0168d2906721b9c36b85051bb235bca3a8d831bc635dc25085d30b9e32626f1c5050a120ef497a4dd98a8e1414284802b1bb235dcaa992f51ac60e440e192c3065d37660c2854719e20c7c015839d065e1ebc40a85d50f621c4c99686470c491d1e40c874725ae1edc2ce85f90659368e28385050bae17646bd95311ac9350e2e783d118f9342e69995531a852b2e0c48541293521367718ed70d2e39623a4c12f05e91c9e10e82ac8c9f3a942508eb8870f342c565433f811e176c3a4402d805a0cfc6af4335aa6a35ea016c387067e00b419c86e70dae193c6d99533066a36bc9a585d30b9e142c67a43358672554c6ca864f1b660cd45578d9e866b0ee42c081c90066150418c8025066a36fca998dab0876213496287af0f721ecc14687dd0e4e4b5c73880610b4a365c26794e695fb133c532c4d719dd193eaa98d952a96367c1db80250a82530c2c081c900660edc012864e866b0c64229833525be21321c3cdbb067f00b419c8a6515fa362c1c3833f2a663ae21c3c55d1bb90cfe2828509030a151caa98d7f1bc637642bc83870722001c6d1802322da1d4c3a687250e26529c2b895451d1e0fe4206833f19be37a62098cd29bc7554c6bf80230a8e4b1a6ecc31f254a205499485db0bae0a3470d8e711dc5368eaa2835b1d1d35ceaa283571ae52bf60168afd14c9342e68584c71a212bf619c85812aa635fc2a392c10046151c7454a65805a554c6bf83390dce1b7c36b81631ac637ec6d18de31bb20aac6f485d30b9e299457e82c30576385e288851b0e2d3766aa980231afe37ec19c8da31bc6385c6fa8dd90a8e1b9c36b85d30b9e39f42888e8b906a1d54a634e7d8a0a133c26b8d049c2f0ce42a395532a662adc6f88dff1c2e0eec6f6844106c2513270bc50509e1378e2828391077213c46fa4dd98046151c28285091bb1368e01185472aa6141428481051b4604cc6fa83b91bb345b43a9874f0e4a4b5c0308031071e15e49604da3820a008c2a39553009a1b7c0ad8163027a0aac6f48da30ea61c5c3ab822d1bfe39c46f14da3aaa61c943db8da307220eeca618dec9b47554c282850907120e1c018852300c21eec1db8dec9aff073c0e08dfa9a2b0fcc2048b38998f072c1238ea0955f4a8466047eb87a21c52327c505198d181e416839fa55253ea016c02d073e1fac3038d15074a15fc01a864f067215045578d7f1b461a3494d83d11295368e016839f0fd6181c19c85410c9e345401a83a50a0a13cc08280610e4e20d4a4f4aaf8a0a1d4c3a78725155d35fe19c86070c9e1504a634d158c9e0ce430385411b4e3454a6383390ea61edc6bf92a11cc135fe2a083b729853456a998e950672150475485d706721b5c28386e30a0a38b43338653048245b49a29452998f1ee43d98727155f4b5c03085a5020a5532327c0231b4e008c303864f0671181e30380231b75181e19c86070e96543c6dd46078c0e4a4c3ba8cc7067205a43718dbb1c7a09f46ee8aaf0eee15740d182651c35331e30395331d7205a4371800d1c7a36ec13e8ddd155e1ddc70d82270bb60994101481d8a8a530a303c2232a663ae419c8e3d0c0e09546dd8e1b1d42023c2ed874b0eea080c1328ddc8c0f38f411195331d720ce42828ee30a86175c3298dbb1d421d4440f86070d1a02f427947eb805a0e7c40e87eb1caa072c6dd47ebaa663ae419c87eb0a0a04cc55b8ee30bae13cc3468dbb155e150c1118e3d2982194ca394ab782661414aa74aaf9c7a0ce436b86e31dc6199c329824113b920760e78da7039e0ce440e894baa8a368a40ec54107a253ec3e3871325451fae0118dbb1b4e193eaa28da300130d6c004464983e206da2c1c55d0ae10e8e0bd870106224af49b5439f9aee32ac19c86e70dae14241e8835b1b16174c1b4c5cf18f90cee2e7859c805b013419c815b02c60cec1cf8d831aee04e44a58ab7195636446c18d6f08a6150c01295410f5e4aa41d18035009a056c0b18139090200b41e8836e805b33c42298543004a55043da881f0f5e001c18e8d150a0e13ec28284a1094635ec19392f71aca062c2ec8cc70c92193c40a858306d220743f58aaf08c611941ab802d06812abe283850919b6131c5574cf18aba3582663c5d90c1608ac6b34ab79b22360c6b7845306721b5c37185051afe19943288ab719e1252e4a5833896572cac55bccf7098e2ada4a5c4171af612844a58cabaa8a35ca4a5c5050a120d6c1e88c78882f52449a3439f86760e7c655894b082e330636b86e30cce4d8220bd5330dae1b8c2828665082e3304250843319e1330675e8cbb8892142c67b44178a0a3b2c756843d082d252e1cf833b195654cca9c85070a0a32ec7658ebd0866252a65dc3390ca255647564cab9956038474c4cabaa66120473e441d8a32145420e4b2b8a0a33c24a5c4a119de) (ReplayFast.packedGroup 6 0x41ba7d8d0b71f6208dc83854a9807652a2a6bc1350785531e6e982db0b4d51cea3990ad07563c52a62c4e70d6128c608182ac944b28c452683e91449530e31792f6a98311bc1a754958536087a39ec77f0e792c4637785fb0cb92bcea4a8af304fe2c42a5ec2991ba552a60908066a93f1b54370861b0ccd526e14e81baa92b0a041428ae6a6d7025410e52bda6d64af43d654918ca6496aa44cadf168e17ec5a2465f802a019a031c62f0cbd017e031800300bd521e07b82a8a5bb0efc96e4b01a90e0b241588b00a90f2bd415e8b12a8e70ea41d88f06a8d700f40354b5d8c0617f45ae546381320872a2ec361260508160448204a8ab4fac197545381e6028a19fc31f067d513e2a69488a627008c989544d872e521a10ac539042937ee2a68dfaa883008ca8a52cf84924b3aa1dc23529ad4bde37792f6a58315049605435804e518aa06c5452951500637894349b6f154c6db4dc7898e371a9f7c023298d181e01386069aa715146a947f7830a1fda9f4c55d2a414a8e2a092a2a7ab1504a4f53b1898e50ea42cc4fd10b14d862a99360a7270b0ca20538d82e64e4a9bbc4e727194dce27493b08f5b1c043d653398e0e4ce2942c50525094d86015832ea6b70d6c1b090a2a6af063c0c6935585de0bd407b82aca697154c22a8db6886311142185345812202fa996c64328194ca611394e0a5ef12449ad4c798c5e09ca516ca2d192e28541fb8c78a5ab0fc4a2752c781f212e2516ca2d08120fcc66f4a2d948a0fbc51652c382ba055c09c43f1a5860fc41f9840b19c50fc69618a2f07e22932962c587071d4b0e204840707de28c294dc4e9085d49a62b1834c943f49a450f8a2307e632b250fc40907de287a8bbd1770812101c1fd8a24a2ef45dc52683fd144545de20583ff1991312662483f318752fd65fa83f317d53b7e2ae81a09db73b6c11a823320493b6e7ef824b22ed3b2e765918504963f9a765c23504664112750c5e7043d1ff6064863104fe07ec2329377280d1f7e3fe87de9d1f13f42808cfe9cfb104c265902c94eb0ac415a8a7494e70ac415a8a729cb307ec1274e0d8b1e012427684eb071937fe2de853c9bbf05d438093e89bbb178c30f4db7805636da6e9c03d0375374636a86dd0d61373e28294009b9b05fc18b4dc781d6371a6e5c1750225371e0ba81148863009c12584309b8b3aa4aa98dfe9b8717641014d65849608dc6cb4d5386ae4de2697c08b01123832670c4c7146d3356013945c955f04bc2d34865aa562ad2420c2991ce1181e11f81968bab3354aae8cf4883b373418d835102d21b8c2ea802d033e34bc6c99533030a151c6e88607083a210413e87771b8a176c4328dcb1d42065c6ee874b1cb22052432c5d5033e00b469795331ba2107495088419bbe110421e8dcb1aa6375220ec41d0baa067c6c986070a8e37349508dcb06ae3a849ea441d883a374c2ea819f1b26181c2a38dcd1bbe371c32994a9155e372a303c6071bbe09046e3460782d21b8c6e3827d044e35922eacdcd0c0e3b2c2ea8dcb0a8a0d5c9ab8d93047e371a27ac68d09e9175695085d51ba2181c6e685091bbe150c2eb835b1082373c1e88c749083373418d83512aa6378c6e18d2f031237740e485812a251756303841d1ba6373420b8dcb0a8a3a841ab84171b96141c282832725ee371424e9535268e191c6ef85d5046e210220ecdcd06ba10746e58e7d0a0e1424016819f1a5e54cc6f18dd11b9e11841e88c76883b37341ae83510a8a3a84747819f1b260614670831b08c210d419887af000e1f7420e88150bae176c6ef88651b893a3e75085451b9a0d74283860706621ed440f8e8f1ba23b3e2308c829d1f141c2828e8e9d97141c282808b01123744a988dc49d4300ac6c94e8f864e4bdca9a8dc5292a377a73ec6071b9a0d7424086d70dc64a843328c8b1bbe19446e946078c0e39f47508e8f047e38a4a9a84431c613a3e75095351cfa151c6e685071d96113c2218e8f1d593b2e75095351cfa009c2a386071b9a399421c8e69032e54e43a687130a8e0d441ad85729d43181c6e58e7d0a8e181c0528dcd0a0e141422c844f26aa3b2c19392f71c4608cc747d4a90c8e127273ec6071cfa367c22c8dbe9cfb39f4745d5351b5539f630384431b3d181e19b85250aaa4d1c3038dbf088a36aa303cdcd066e14949a385551cfa354caa58607088a377a303c5471a8e3a5475c83d10c0e37ea73ece7d1dae11147584e7d88ae10fc75e46b585c61ad272cc5790afe386c6e74e05a93a065a6fdc1cf293d3736aa28dcc9bb3009ca974da3811610e40584d8b888a182a6b9c7750316205410285792a3d35963bb8dc49ac7009c04594549ac31b9c36b85d29a7f1ecc678d2d70b390d462ae855b1b9a15641a84ce1aa663742668c02b27a932ae01e81b890cb05a4371827d0eed1d1e3a38227047238123a3ce25045a380219dccd109a2338219ac3931d3907f669f8d3a833f362c19c8d5f0a8e00b469485050a1237ec0cf8d9103fa35dcaa992f51bc6358c1c883bf1ade070c6c18361005621920fec19f1b22368c6fd83391abe151c0c28cf1005a34a418e881925ae07f46b98d6f1aa6360c34883a1067507f66af8185033e0ce42a3802d1a5237ec6788d911b460c7440c92d7102e1c4c1cb85cf0ada16743a386911ade354c6c1419f9abe)) (q (ReplayFast.packedGroup 6 0x32527b8c195066d0e661cc83a907620e5c7b855e3abc60ea41d88f4eabc7468c1d58f5cabc3073c82b5199872e4662a34c02328d1575e78295e2a4db482c24895f8a417321c645848b19053cc679881cf0392416a798cf3103863c1a782d26d1e09298658295e114c13e2686b95f31f410e667c483990756482a7c4cf7b07263e22936c1d1038e073477f4f05a4da3c140e18f2ea4db073caeb4cafac3a49b41f383ef195d58968f7836123b5588e42d902b089e10d48195621a13a3da40e09130ac3f314454a84c7189d587693683e71991338e1a9836123c50f9e93683fb07ce338ab0ac56307aa0d32a5bc553005652dab00d615037e072c79853a1a74258047de53a1888211647d95149a7424522b0cd6192c2d586e84681c32241446e2bf85812235586682b81c91e05585e8478f5d0382448aaebc1c903a241629d0d3a120c207247875149a2923e5c0e090cc8b0b575c6374037806e1612b0ad05b038a3c1ab09cf672132070489650c1a1823edc22290d4ac2310d4863560f9fde3ffc2208ff49b0f361c9d69360ac1b1acca3a86b6ac17151c931560988863352b03c54b0a8a435ab02c5470a9a154c9125603ac06116422191c2ac074694222919aac03110c86355ff8bb21832afec5d70c1957ee8528faf088a42baafcc487192157de30e95f6a9ef1b7436a86b329ee57de30a935eabd70ad4af555f5abea0fec2038952abeb253c1fe897cabe707048a853a183864e828efd0ad227a06fc8ef49e193c2486c9138437242527864f08435089a493a4f0d25b0882490a2f6c5ed13c151a601981c128d157c62a68196a23344640e19080abdf18742ab55ed994a0a0c5f655eb81d24f5aaf4d1d3039e4232af3c36106b6465aaf2cf69039e4272af1cf6b2266070484f55e1856a0b2c57c55df857e302aaeec1a7278d40b681684412031372e07584c71b95576e2a392d0abb3131c49d46ff8dfe0c42a53c553294d575e1fa8c6483bf069c0ef55d584ca0a42ae9c83b0ba1574636a86e12b9f186433355cd8aba525a968c1c125a1118e3168462ab9715ac2e855c996420b2c5534c3198620adc1678a8c986330c415a8ac8894f19cc07584cf094d571e30192e0ab8b264450647838f0631e2ad5c6e90dce16240de95ab008205ba3c4c2f90c5e0a040fd86cf0f121e74a8ecc79240f052414a4f858bf2124426892e090a73e14903885307720ed490549d393a60fbc4e84c3587ee30d24f8d47f1621264e01781a2932326444c982c313e11e0ea8e8782ab8707ec61455c18e6e20aaadac6fb2b692de603a807316f1264615b82cf132156fe1f68ce2ab7b17ec3778177050a5144ab8d47f2475282eab88b1093db3fb48ab823320fd2786050842e9397272c4f08a0a939727b41428283139527b64f689dc941f509450f8a0eab7717ec2fe8a3e946b0fbc51a4c4998922822adcc01700d155a636e86e12ad152ee1ab94baab6f3ed40118ef2ab6b1bbc63051a7a34e471c1ab919cab67474c7ad83b7234156ae02295aaab631bec18655af9532303c1618c60950f0adc54355ad8bc60872ad5c58903792fbe26384d319092e5e2b18348951f0a145f74a77951e29dc15a8b96951f0b1c1588a8eab53161c1c555a7807600e40b752e38dd21b9cace956d25c556962c481b8ab4707eca0355a1808a05ba681d5a11a06122465255a1892a122c649421782fa02f409d80f301ea007c0c78258803b007400d821726bd49563299254ab3f030413d4bb989aa13145dc55738bf61be4ab9559d8b1206da39ec0e90bfa02a472c873d021d521e16f820f290d566ea3f87aca61b0b1c9865599812a519aacbc173059e20f4a3f958c8b8f14b429985c695af13b46e84a5b94b6296415a8ad694b70b1c1588a5aab2b1884118556589b65592ac7c6ef02ea563a19fc18b067d564e07b82df040e0aa2ac8c18f04f1563e16a84d70bf655ceab9850c9bff17046ff558d8dde17e432e558ba06210d480e558985aa2972031c56b00c5561e36a86e10c26199aac2c327064611da470c8df11c214f246dc8d911b614f2031c28300c5082e1058278ab0708dc83a55818cee03c42534b4dab022d642448b4cab0312542468b4aaaff124c628557d81f204e2abdc5f90d3955e6041816eaaef05d44c95575935a0fbc4d455739016202442588370cba55c6361932eaadf0ee47ba556d808206e2ab5cca9191a17f45db5569897a057423f55678ce603acab2c69d0e82044aab1c60313b9555e42588370bf6555a93cc6ef0bf249e2ab0c4eb2721557e14c81b6aabb015452f555b882211faaacc0150105553e06484649f633b9477d82351dd53b2e7658fb12a9e4362aabc69b0d861972aa7c237049641e2aa6c3532155552e37984d10a1940de26b82cf2579408680b902106ae40daaa0c15d04f54c6e0ba82bf263554ee25d84b501fa4cea7d8cecb1f713b6e76d8fb0aa7300ac199552f84ba0834178527989b21a8a7a9d2791eba3d3c1ce8f5281ab035413e552b880e26caa90d151227a0d5c8a154a78056529a2cfc59f0e9d547e05e8066a92b0274a4a55158fea1e8aa53d2d326c14b4601192d1294d017e01192d100bd544e07593f92831544614c825c823302a408bc11702860462a7dc02722d953de36e86d529ed53d61fb8bd0a9cf0a6417849e193c20a044e754e184ca) (q (ReplayFast.packedGroup 6 0x1a4427188030eaa4fbab30c4ff09fa13a464b565d9aa2008c76c81cf076259741dd8e9f289a597e38b82411c6d59766a88ed90a0613fc76683c909be3accb2e8a9f06ee2a8ab2ec1091b0a025c9a6837f003d1fee2ab8db51db214fc1cf84ff09fa1fec1c883c1077a3b3474f869106da1f2c95487ff105a138c95681050386169c6fb47fb9b6a3b64291839f09fe13f403781052cba597c766869100d6138c018803f0ff63a7c9548372acbf13f409a92cf1c9e1a4c666565d820a0eb41cb8ecd1d3e1dec09881351d66361472786930861596e2e78e6eacb307349804e919d2201a2a79c50109fa194424b8451086e35b4a798e62872b0e441d783951a72594c72f5657887a115c73194571ad959560708d6caca700fc0355651874e3b42667c7af0f62001c3e98d592c3a3b4475b8e8d074e114c76284670852140c2808cb507860ddc667561d8a0613f41d485cf081d534e9b0832d08a636c265ac5011969524e23394818a420d3a1b7c4670851000e3df80070f921ebc1b78003065d4c2e2338cea8fdf140427e844d0ca20cb43f78496a59f13fc27e84eb1989106e28184ff0835349e6a28d271a7a515c6a44ee188b23b5276ec0e11b093b5627f8c8498d7035c06e85290a4e13fc27d92b90122007c02395a702020f1c6354e3f89fe13f471f4ebb88823aea764d4571b593aee198930b08313a9e7688d551d461dec75b441989fe14042eb84189d2304c409a8d6d259e390a3efc421010e007a26fc4ff0a02175c21e84df0fbe106226fc4ff09fa1a4421e84de9cef00fc00f4e578bae13fc28093ef0e961f7420c843701c2399a6c7c24b1b1d38fe34884de9bfb11646c7c0e11ae10e7e1cf8d8f1cee0ea47704d8f873e34961c886ba8fdb0e443dd445b8fba1fb21cfcedd1c7e0e7c22d8d8f0a0613f477085cf0a82103c69287da9b7b00e401f875c86db140c27f857f06d935662818501290134963aa86071b79106e01a836e873f0e7cb0e8e76873f116c6c78d251dc20e7c6ac94931d920cdc290853f0a463b746de835b004e3a441a784671d76106c94f948b038607346fe8e570b4e4dd4095812117a5106e20d843f0d760f0476a439f88b6363c770850309fe140401083370d763b74290853f1b7a0d6c1b281cf1d223b241a784671d76022ca45929f0836108421f85191daa4b041dd882d073e3a9aa45c75122d9106e27f85010116106a22dcedd08b63a9ca69850309fe36f4770857f06da4aa441693d51bf6070c0e68d591bfa2abc72b445ba91639dc22d83bb0d75116ea458e7708b61aeaaadc097003d116e28184fd08b60ddc0708ec918f6524e1b28edc88b73b8476a948b1cee0c840528d250a0613fc27d81470d82140427e8cfb19be25dc677837b2516524c2408edd0b9e34142dc85d30da61c143868d0918b2136c34b927f157a395c3d2811d02521f940b7845b07ae556aa49cec90866524c75d54d3aca2534c7535651872e3b82a69d65129a63562b28c3b11dc1534e01f94d302623b541d68ee0a917522cb0ec3611db9522eb0e83ab29163562b0ecdbd0a0213f49b087b50fe2038471f8ec90932196476e548b87220e9c1c98ed529163a9a3d9c50309fa1eca1b9c57f06e5319624d961c941f283ca128c6d07ee3192b27d59d29461d72b26c6110c2e37fab25c3030c721baaa85c0492a15592631b8666ac8f005c0355641ac82092c11a8fdcac8b3dd47bf83571f29557602b955cac8718fc23e541b853e506ab20cfaf046e41bab1fc5e7043555aeab59563175a17ec64555638bf2558ab1ec5e90bca1baa3d9d3610f66103a940d281052d4eee377867527764a0434e47b38faa1ecab1dc5df0bba1baaab8c1770df655c4188563982e20b5c0298114ac6f19fc1565635a5961a1c2c782aaac6705dc166927eac6305dc159927e9c6b340415b8c2883c70aa405186890d0610a203dc07b03c538ce71a8e3302dd58be39d87a3061158b631a86330a7958ae3858782a79f4f3c0fb56298e061ac2b13c473069d587631b847cac0f0b3c9eb55af85be50ba66ec3b719b9544e2b286eaa50b4a1433e93d10d6103d605b830526e205bc07a939ea72b05dc93f521f86c252da908c027032e1cce39980aaa40f487c21f9210842314e41084bb782ee4e5404242118a76084400f4a498a42291e1a783dc940f178421449f78e5e0212465c8cb15b62c0c1648b249197232c5cc82cd176d232e16282d31881232646488cb003d279e0e3909c93af05c416b80532a251e0e1728dcc828b05140a1878293831e943d087850f2a481c13949b18cfa279c52495af140e270433f89f70cf61b4436d8667136206dc35286a70c32069c6e68a3713ae29144cd84d3057644ba4f3c67d2b5e281c0fa96070cfa56bc5038a470cfa4ce44eb81810dee27042d7867f13ee19ec33886db267a0abc4d881b7034e37943c489e6ac0f19f4ad78a070db64ce44eb828113cf4e6c4f355af860e1b7436885d303ed107620e8338816b154c2218d62815f02d400280ae986330c4ad755f99a0a34442678ac4abe7328c61d82cf1549579eaf391a106a646aa218c55108614b3e2a492ceab6b154cb0355618df256d29f7c54d27dd082e31e820aa90f1a0ca4354618cfa558206ac64301a9508e1719422a4db150ca30520b9eb63d441ab8f4e992b482c9368ca10906) (ReplayFast.packedGroup 6 0x1f1428084fd1cce398c1b28651086e116c24b4419873e000c2e785430a0613f420c83650ca21084271840e8843000c2e7841906ca13841cf865100ba150c1d683b10842397c7358d390ef614cca7987f1104e15da210c391068910661cf800300ba1f14733405d8b9e150c1b083a92c3a1ecc27087ef0fa21f4c00387b10fae4adc19693030882009424c84211b5a0cb4220845309fa37f402e8eaf077e31b202ec46729a613fc28083bf095632f2001c39f0a8601741c887c51ce60d843f78ec50832114c2208eb70fbe119c7468d59000e000c3d78ea3065e00943ab47df8a0213f464844198a8639cc1b083910fde3b1428084fd065a1ebc00387dd0fae1064746930b1d6d000e28184ff00051f5e1ad8d588f9713fc280846706960ddc67447c5800a0cda22dc45b0831106e3ea87be80bb01741a2c0050f7501761a2839f0a8613fc280805d0f8a0eac01287ef08363aec1978ec51d463adc3d787cb000e3b446ac84ab1d1a119c65e47c5868a01741cf85430f8a3aec0158db88f8b150c3e28ea307261fbc7628c6708b21f5a3e5c5430fde13fc25f8453065a32d46678423196d1f1675b8d550a861d5c25f83a708a61fbc1968ccf196a14cc21192ca8eaf0d9c75b8ed11d4e12ac299934d1dc2362220dc02508361f1419744999a8a349c69e852d1a9110866a68e9680bb0e7c1a28d9d00ba399c32884fd0cd6328202ec39f00ba398c0708d6d1a561d2c0038d59011e396a02ec05d073d0d16002839f06c20d6c1b287bb1cb6399c6ce808f1cc6017602e84452ca9023ea3e84670a5a10b49a1933b1b92381c6b68087004e50ec1328e2680bb10643f187551a565952002c39f0a42155c24c80051db20d6c1b28e8d1d8a51f475b86bb1b723b6429f839100ba3b441e083bb1aaa3a8c011841b0f9e1d54a5a8e3a80bb10f420c87e30eaa34ac3eb40058a4a148c29f852109fe13f40028db500ba3b041ac8e89069a1aec04783bb06ee3b342248cee80bb1aec0028db50a4a148c29f85030a020e4404783bd0776354476681cf0046137c3488eb32cbe1d2c3a9874f000e1c9440092d71c7e169428884570a2a102c6c2805d28ae002c1a28e88811f0e4474f857f06da1f3c3e592a90eaa4a7c3ff882d2cb2393c0478eb308423b341e486911c7e4ab422b81c31b0a37dc9a693851ba510861e08d510eae4a3a047c4ff0a02175c3fd841908423b342228087011e361470a813304a202fa002c53f06b60d942e787df10621fec35d8391000a3a6c6d28e97078235044118d4d81c235d2002c5d709fe14041b68d8f0f9e1f2c3aa929f083210842228603000a57c46d680e11ab920c62e785230a7e14846be86bb072220c46d0836d1b1e4aa4348882d1a9a37ec1e08d3d1a9351f46a44da19d2e51f473d4d8f8afe0db494c859c9a9b3a146a6834e90630e442e78e931cfe15fc1b6834d25520f844168dfb27aa16746a281c30d220f046558df28fbf0d941ad8ddb0fbe1aec2908d7d0a4a14fc1dd88309afb36846d6947d1b5120c61c885cf1afa0d341bb88310bb20d3c6a68df91d5617b47074d7d9a7a3a0474281cf0d22363c70b4831869e35346fc8d491d56073c011934d291635f440f824b106137e634885cf08ce35140e780230a2220d43aa94b51c5d353675784671d7d1f7e6ed835b0a52149c29f852109fe14042eb87fb0d760eec6a68db11d0a073c011834d29160dec94f87de9bb70ef435d4d2b804e54323fdc3ad09bd138628184fd072e0db420787d30f8d12661cf85570ff6138424c8651090213f466387d91941331e281850109fa336c74788038b721f6e38485d28fb31c2431b866489331fec1cf85570932173c27e8c9e89c313843ec8dac89c3148c27084990b9e1f643ed9663075a0e5c75f8e9709ee00fc3bd8e4900d23aac3498105026210c46be47db8a0613f41c883bd081e3a5c3e892a906d91f6624c85cf09c2148428184fd0d760e441e083bd081e1f4400392a91ab20db473d8e9b069e137c2338e9289c71f6441485768933138429f849909c63b123ebc0e11b11126632884990fe2209c2b9855d1bb5138e27e80e11b121aec1e08ed108ae321a24cc6510a0213f424c44e18a4a14fc69584e30b9e36e469284fd09c2598463644e19aaa041476887d709fe13f43a58753000e20046ac84e11d1a115c224843d1b123b14a2b8eb68faf008c663965d1ca6088c12582351b12386404a821f053237e40e0916c89c71aec69581050a7e140c27f84fd0722103cb3087db0fae1d543ff92911006355476884e309c2180cb2e480389fe13f44018ec91a994a4627f84fd1b7236c4764c69109c534ae292850309fe13f49488db91a56173c1d8840f0fa21f5c00392a90ffe356420d8da11b4a598c1dd8db109be1a442718e3f1b5204242248ec91ab9598e27e8c6ca52314849488d550b9e140c27f84fd0d760e4420787d1000e4aa46ac836d1a7a35041a68377192d4a4629f88032cc61d343898e3b1bb6194c94856638a7e200cb2e8223049608d46c492951c315976011875e9007140c27e85cf0762073c20787db0fa61f643aa882f10521c5c2d085110a2a17ec2b647fb8aae0e7c3fd88030d754a3e38b87f704464a3c6c2475780461fdc3ab8d850266393a401cdb51aa23b641d885290a4e149429f84ff09fa597408296611d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc27d85f90926342468f87052c79106e20d8ec10776113473747bf89fe13f42808cfb083211c464b805d00061b5467784ff09fa199476084931a0d106627e84ff192e140c66f850119f60c9c02e841907c61b84a05441989fa13fc4bb850319be140467d805d000a0594b21847d148a1b8431d83ff07ba14f41bc8cc480bb140c27f850109fa017420c8cfb19be1efc23383dd0b72161a3dfc7d1000600141cf840f9d661104207477b87ba0f7c370856d82ca11fa22dc15f097910662b6805d000a140427e87ef0ef60c9c3f884191a0226143df44198ada01743f7877b0fe216e4193800509fa1fec3f184e708b610643df47fb80ba15b43f7877b0fe216e43e88003000a0e7c28084fd08ce324467e83fd197e139c20d47f18a0213f43ae83dd02be119c5218d0119220ffc9bb8cbe8ef71fbc2b6805d000a13f43f885f306461dec3ae868102be261433e84bc8ef715b402e87ef096a000c00284fd0ff6328c27387bb0ef631b23fdc05d0ada1fbc25a84fd0ff6102c40b84e714a1205e2dc91768ff7017436e84bd01fa04042b685b90fde1fc42f9832309fa25f400f47f1896a140427e8d01192219f427384bd197e057c1fe875d0b7233f23f7c56d00ba140427e87ef0ff6127464887f10eba057c25e88018db61b4433347fb80ba1fbc1cf80050fa215b42fc84fd0be60c8c3fd88170d011fee1cf87d10bf213f43fd849b19411fee3e8856d073e17e4400840b0ff5205e24d8980900316e427e849b1a1d1fee27e849b149d1fbe002800300ba15b427e83270fde119c21183dd0b7237fc3fbc93d1132102c4be47f18b72290c2058cfc8fdf13f4280849d085a4dbc5fe8e151c6e09946eb47e387ba0f7c36e93f0896b12d425b86dd27f515b628184fd0a02336c1cf87d10ada339c2fc849b19c91f7ea2687168faf040c9d4456d8a0613f40018005073e15b4273942519590f9e28184fd195a257c4ae84fb18f61eec1f3832b0e0a4d7c3eacd1d0dd51f4627f84fd19de140c27e8cd3000a01743de84fd0fa20f74191896d0d011f462dc84fd0f97321c67a87c1881628e23dfc4231bfd1ef628084fd19d51dee74f83931cdd1a061ee875d08ce0d1c0af8593097917ceab483dc8b271a04342853c893316e43ae43458b263b4202ec49900ba000c1cf84fd1d9a0d1473783a708a632e21a2c345093312641bb805d000600141cf856d8a0613f420d8cd2893301740018005073e13fc27e841b19dd125e74483531cdd106e7668453081f0cdc737405d89fe140427e805d081e33ec281850109fa0ddc66d440f80ba13fc280841b081e32f222dc50109fa32fc64883ff1485106e255841b00ba00143dd8003073e14047598e891cde11041a98c828837017428084fd197e017419285030a0213f420d84af08b6336c64883d5092e12641fe8cfc8933140427e8973000a13ec24e962d2a09125e0018d2088b714ac24b441b80ba13fc280840f991e0ffc520405d8006001402e841b00ba000c24c405d88b601742b6840f008e0e3c1cf84ff09fa33bc22c84410ef6119c2f9477b82be0f8c3abc5b909fe13f42c3cd050b0e325a2f9c0e11af1165e37083d508fd15b6001845b09fe13f41cf8cef08b215b22c3c40b148915b606f8d84881f116c28184ff09fa337c20784670ada05ac37483e28adb116c207846b08ce0c941cf84ff09f613f40b7804312ee33bc22c8c9706a6556c6b8440f88b6000c1cf840f09c511be23783d702dd138e27f84fd19dd116e1cf800308b612ac207839f0006116c27184fd19720ea476c44e38956140c27e8377081e334a22dc00308b612661dd8e6e883357d449e408f87fe28e202ec05d06fa0e0c04784190752116e001800508371eec73744198a0613f4656405d80ba023e0018ed880bb1064047805c8833140c27f84fd06f2337a207c4411d65023e27f84fd198a165c5a7405d8b0e140c27f84fd1a0a337c2e9870506f213ba001c39f09fe13f400185cf00ba1064207841b0f8a023c1c883970762397c69c845b093250941c18c9707fe291226fca1f141d12662378d1d09f64b7496583d7096205bc096806e88b7397c22d92dd07aa140427e8ceb19fa331c2e985f90e0a340222dc52b08b6125e1c1834888b713fc28084fd19f5023e3e2841b081e10641cf800300ba023c69c805d08b6397c01f83bf1a3a140c27d806901c6036c9678135024605bc72183d70d2632ca22dc05d1a3a173c2a184fb1b1e1a4c721813500ce038c06d95a6811f1f141cf800300ba023c72f836d255220b46fd8d9c811f1f142078419073e000c02e8d9d00ba116c6b68e57011e398a22dc05d039e0c8c2e7854304961fdc3a7874d25ae1c4ca678deb031a012400f926d0843021ca2f441b8f8a103c20c839f000601742e785430a0213f473583ad09be1a447318d8f08ce397ca3e852d2cae1f2c65f440f873e000c02e85cf0a0613f4210845b0f8a39ac72d83ad1ab2106c207445b873e000c02e800508b510861cf800300ba0014210845b86b6116a210c39f00060174002842108b70cdc72d44218006173c270839f00ba150c002850309fa0c6c2ad8d590f821efc00387bd103e1f54410840f0ada0e441d88421066e398c72f8d39007e3a42210c543066e397c69c84ab0ef617b476a85791c0e17cc0c5881688330e7c001805d0832) (ReplayFast.packedGroup 6 0x33ec4ba89731d1e208c68080f917961fbc42289810c4e1fec1648dcd18ad260628084fd0bc6177c9b782a917fa30a415e81fb1c0521160b384fd0a0213ec00184ff19f625d44b98e8f10461fbc68082af0ff6189c2ef84fd0a02059c747800309f613fc67d897512e6208c68087ef055e1fec31385e326de2ff45e593732a0232fc1c18141106233f42dc963b223a570c68c48318a0213f440bc3fd19211fee001850109fa155440b8cc719fa1fec75b84431ce51fbe0be84ff09fa140467d80f91d1e000c27d85e1085a4cec313936f0136148c6638cfd0fde1a241569431010255b2411c67d2c9a185c30c946107060504a2c86ea902f000c28084fd0aaa331c67e87fb1ce6362472993d102663adc21d8ed08ff713f4280859516951fbe28084fd18522f2c5fe821b03f638542e78e1889b31a7425f84d9197e1f661bb833707851f5628084fd1a020b345a5463b89fe13f4522863b192d1f4e00192a10655059e27e84ff02ce325c0b384ff09fa291431dc40b243a34121cfc31128fe196a1b6c32500061f543e24167873e059c1b68419095e000c27e929708ee174c259cc6d142e101464f44af8db611c4213441982d6059427d86eb095e0c8c1a383d709fa10642c984230ba61fda257c47f09660f7220cc94f127a0ffc44c436d82ce05ac27d8003073e58ec040807f02ca057c1c8837726ee0f741b6849b0c6e1bac23d84ad25420f0a1b6c0030c46187c111853f0a4615542e9841908ce1f5c0de8497095e397c7378d9d1bd60db42e781c3255220b4a6744af895e0d8475984431db912be27e8c9f0c76173c1b68e9e892f39cc76c921f1b711066001855509fa0cac64f83db1ce652dc6dc43db800615542e787d31cdd0e7e0b381650dc20f6c23e849b0dc2059c0b283db08fe1094001832700fe057c1cf93770fdd0e7e370816702ca0f6c23f80030bc20c9c1ec85b909fa45dc63685b909fa108c6ff897d080a22620b3c39f0832059c00184fd092e119c23687d90eba0ddc6369297095e39bc2e98e730b9e3322257c4fb06c23acc690843b0dd612bc76647f189fa333455684f909b60b0c7578e6b1c96110c12b8d808fb3059c20c839f092e119c00184fd0b721f643f887f7a2ee31b23f8c6dd07aa12f407e8101096a0c8c27387ef8fa2007a3ecc49b02cd125e00184fd07be0f8c1bb8c6d252e125a002c10100091f562aa83948fa314a429d861e872b0e5473583a91da10e7e1c88003252e0e7c20c84fd019e1f442dc84970b2e327c25587d48fa310641cf816707c611b43e3c3950eae1ece68e83a91a450e561d383948eaf13ec37584af1d9a39ac7688db10b9e0d841d487b2883310643ab875c8833059c00184ff09fa4a8420c846708ee325a3dfc5c1068e0f8a24bc3d508ef125c1b0835b1cb5106627f84fd192e13f427f80cf0b2e1f42207c4fb019e165ca2c963a82cf059c00184ff09fa4a8464b832b8f8e1efc7334167800613ec27e84190eba0f8c192837707060d1c23b87bb081e059c29e832b1cce24f43dfc3651cdd0cae27e832b1279059eb1d85e102cd103e1f183470eba0e0c1bb8325000613ec27e87bf0fb214f420781678bba059c23d47d989fa253a3dfc3250bc2253c29e4477800613f42aa85d3083611dc7338e6f06ca173c64f44778006155420d83a90f8e598a20dce731d8a10d42238eb709563b4220cc00309fa1ba42dc841b0832155423b837709560f543df8c9f18da1f5627096511ce513861d4965a8833000c20d85e10dc256142de85c1083214f223bc0030aaa108c23b87d31cbe399c73783650b9e13823e9c7c70c760db474f8da50b9e1eca3e3c36106be3b0231dd2a90f5e1f1c3e9961d26c236d223bc423000615547398ec51db20d842278c6b1b11108e0018555073f0e7c75183931ce5106e37087d508ed10662dc84fd0fed103e2c986eb0eba18ec1c1853c873f0e5c1d48e5e80bb14b429883470f89001607e801e800713f42818003081e31ea001c41900ba00141cf84fb0d8213f400183270836108c207893d190e37fc3e28471068e164c29e838307c21d745b9815f02d612ec3758a170fb2327c2028c6d2cc24ddc65185f919421c2c61d95f3272a1e842c8876b277d1f6627d84fd108a1c2465185f919411f166ff83dd07c60e0c0b296430a791efe3df8e6706a63a023dfc35906be396a20dc50109fa3244207c7c50835000e28084fd0f7e000c002839f081e33aa3dfc41900ba11dc3df86e10fab1b741ea944708f51efe067805d08ee0d1c1918419000a13f423d86db0c76109c3ae838306ee14f43dd841b1279109e0af83d70979106602e84ff0a0213f420c8cfb192e109c3df847b0da61f46522840b0ba63412213c05d0832109a3dfc4ff09fa14040678cfa88ef11e423b81650dc20f8a213c4ff09fa140467d86e12641106e02e80031d820d7c737441980ba00141cf850309fe140427e8cfb19be325c20c834708e2106c0b5807f148a102c68284fd09fe25dc2808cfb064e13ec00f84270a7a33bc4228d090bf21f64683441b8f7e13fc27e850119f610642388c9700ba00141cf841b198a0ff468287d119de0cac9a687bb1cce11446b647d189fe13f46628c9709f617a43e88cef0f76341c19587090fa9106e28184ff09fa337c3df875d00ba000c002839f083633ba3e8c4ff09fa)) (q (ReplayFast.packedGroup 6 0x32fc411839f8e121c1430f43458a0213f402e80030aaa1b040a3814d0d8e0db40a08345197e0e543548d01084633ac1cf841a868b1b442f7940306ee4dcc25f86a9078e2aec680804d0fde33f4386960718ad05061b6820b00ba1b5436880030cc60504a0183770d520f7420794930c3d0506001805d0cc6082c27e8141068a187c38287f6868b140427e8141197e0d1423380030aaa11dc636434589fa0504001805d0da61b4436a836d0cc6140465f8cb90db2103c1a283d7252e31b40718bd322ee03e40818705083230721cfc59b16950506001805d0cc60db410584fb073e1aa4a81861f084612ac24e86d50da605041a2439f872a1fb4001436d89fa13fc2808cfb06da03545ff436d89fa13fc02e836d073e325c323820b00060a0c1408c590e0e1c34684861f1a0a13642aa83fd092d0e7e27f84fd192e0db402e84ff09fa12bc2378d090e0e1c1462c839f1a0911be257836d096221443d588470f02017436884ff028e053c27e84d918b211bcad844d980ba13fc27e870d1a0a16545a744af86da12c4427883b00ba000c2f786cd0d8e13fc0a3814f0d8213f425795cb1a0912be382870d1a1212bc62c44b1800617bc36586c10cba0d9432d44af8da2211c42488510f0220dc3d5869b08df514415782cf056e2f3455e8c2b24ee564c0fc8c7917fd0e7e00185ef0d96051c36085cf073d0db602e84ff09fa341c384858684170db400185e100ba1b4c27f850109fa33ec99084fd06da13fc02e80030d96051c331820b254211ba105c6630e0a1c341058c5888df13fc27e8d07192e000c2f08d050ad639bc75980e119de110c6c2420b9a12341c2408cef0c46082c5ff816705062af4ac6948710a230ac3d582b72b610db6237805d0da21b5400185e1081e0ddc1b69297072911be02e86d10daa000c2f0840f06ee0db4a2192c709720574369850109fa32fc65c8c1d08f6198c94b8c6d22ee1c1420cc7f10c450db602e80030d521b4436a85e1081e0ddc36381470d82140427e836d197e13e44118d0119d614942f787090e1a188c62b94871c6a1362207c3dd084e1d721b6c05d0006178436a86d10da613ec1a284270eba12c41bb932102831aa436c814109f10d162b683e2828305f4237405d800613f40a0834500ba177c2f0836d0ef6138c213875d0b721f2a1b6c00300ba1784207834480bb0d140a084fd0c7612bc02e896d06da37fc340838306ee14f431f84190f7d0db627e814106da18ec90e8cf50b2e0ddc65c84051471165e0018555097e17bc363814d028e13f42118cb909d2139c1e38ab519f201343ab82d7168101760a084fd00ba12d4643405d868a18ec257814109f613f44b6805c895f0c9c19283230be501766ff805d0f8a164c29e83830eba05ac25786ea86db050427f84fd06da33ba25ac0030aaa0caa1b6c345028213f41b684b50fc6119c3e98c8686db0d140a0800309f613f41bb859702be05ac1ec83d72c76106436d84b908d225b41b68cb88b2f0ddc1c183450282000c27e87bf0b2e1b6c36e85df0bba14a44a787bb0f8d1776192800309fa14f42aa87c71971165e27d8003068a165c3df837707060c940a084fd0bba14f42aa8395197117760a084fd12d9165e2f084b902ba05842cb963a868b05043de41678506565a0a0c1410c8e059c00184ff0a0213f467d87d50bba0d1455d88170c3e15541ca8cbf06ee0f0a40bc5df0bc24b1a1a2c50109fa340426d921d0a0213f468084ff19f61b1c0a6814719fa205c1a28cbe902f34042f78377270e12d461485e10586187c3ab85551d8517760b3850109fa1f5468084ff19f6000c2f786c7029a051c2ee8555243a33f43f78817197d1fbe25f837709d20f1c55d804d0eae0abc1618c290f67040c3eb842d13011d5e9fc93228bbb12fc0a0864700061f540b3850109fa340427f8cfb0bde187c2f085dd197e0ddc9c484e90fae2dfc55d8c2905864eec0d38b4a8bbb000c3ea81410c8e187c25f839109f21eec27f84fd0a02059c67d80030bc2177ca8085dd0f661d5c2dc88228fab140427e816709fe33ec3ea87ef09ce32fc90e883119f9208e40b8cfc8fdf13fc27e850119f619f435b47d589fe13f42808cfb0cfa000c35787d506ee32fc1ca87ed8aaa1fb23ead53b0bc212d20a0c167000617bc36384ff09f605340a386c10a0213f467d897512e63a3c3ea8abb0fde2f2c0548823055e5594680867d2c9a184430b86af10c654ec9e883831a2e0502431c67d2c9a184430b86af255654ec0b083830283050437548238a02059c27e87d515761fbc5e580a91d1e13fc67d800309f6208c68d8d6927a2261406e8862930b13fc27e850119f62ff43bb8e0303f630a408189818d120aa2431c63926de03342f1841502061f5c88e83d902dd208e16388628fdf14040b384fd0faa2aec74780030c32340426d87ef10460b3c431cc57108b060418b482382ce3a3c27e85010faa2aec00186191a02136c3f789750c2625cc30d8dff09fe33ec2f786c70d821a74725886309f21eac1bb875d02b20c5c521939518ad1fbe28084fd0006186468085ef0d8e053436082af0d3a218439f8b4b2c72290a3eac4fd02ce1404747897312ea13fc67d80030bde1b1c27d81470d82208c68087ef0c3658ac62b87d509b313643fdc8630f5649fa3f7c1670a0213f427d800309fe) (q (ReplayFast.packedGroup 6 0x588a442cd19125e24b4664892507ee221268dc2c102a13466496840d110933261918325198d225e174878090eb21d466488969a2f435483b822b2115334605486032ac9333e92384432079260e193848f092612144c187e712e9332607c93f4998f16e41ee4cc5810249ea65ec17d017a04ea65bc1f1037132d665892ae9967401480584a1200d32b6728886b013a4aaa05dc0f3017604ea647d51104c1320e0be943098f305f4abe4c6b856e3e12629c495091e314a615d57f18bd30a694d8138983f033c24d80e4983b186c3354bff819a2ff613e85650c860d3a5edd2b902712e5e15b944a96ff159431b834e969716e493444d9ac82136259ad5a72af124862a98920962340ec7da82351fc52be6129866a95d71c0c3364abb8a4652b2520d0a7217e110c7da4a1f847e113c3f740d381a620c2507c5e1085d261637086d50cd92606b0295b5215a150485549738c22185c29e492180564b4c198491fa196194c8674863a922495a427c17d01ea0392424c70729f9211e2598f8b08823e62421c58d055120f61d58025065d20c631b847a9047377412c481780520cba402c5450aba51523fbc55d21e11fc6846865121211fbe2a98cd08fdb16e45cb47e7819e18dc24d847a89b3136485747e3895617b23efc68705590af615e81fb282650fca0347d58aba4a723e9d55d13511f1e024858f03711f16b1e842e8f7f092c98947bd8aaa189a3c4c5e1095610ba1a2c4130d8a0d123c2c63927351e0638588448efb06d403f964e8ef7148c29986268eaf11146b1471d83f6455a36cc50727911b362f382208d9708c44ee46c788ea0d22360c091017e03649bd429b8536088234cc6f501d6133c9eb437d86fa54ea340c67f261118ee6af8d651b7d17ce290852d0c4d030e15e80c28bbf06d402095a08bbb12b421444af8a9a12ba2e5d6032c1d161e2c38fa507523df22d2c921123e007a2cbc3af075a3dea2c3c3ab0762489a2b6d1dd06b647622a7cf15037e3cea281c7d104b50cd61d4833489c7074478144e189c22cd415b8af889c30b341598c1e89b359048b98233203d12d62a585450a9e498a259c435089a3e42258d19d2376110c7fb44af8046073c3ef4497831a07b223bc1cf04e10826104827688df4f4c09b44239e6244f485681c11ef5107ea7f92a50e964fba20dc021020e01821f3c54d297e4fba1e2caeb160a0a0c599433587560e9c7ce411fa68a047c95c427184e240e490d8443248509c6ac5844f0872484a126c5810b4900266d983c5067209c419a8e6d1bc63a741268ed30012542219ac553005609c412685050a120ce48b687530f6e0f9c197839125ea0cd21f3c35707890f6e2e492d484e3353caa28e871da64fbc3a6871325460ce2126c3c504e21074017833907b60934736802b2aa63a741c983d1103a1c7440243db849a39b41cfc36106710936950824d04e30e7c6fa424d9dae554c74e83e704e2353c01a824b004e09342a881852932554c74e831d0e1e375401783c484e33b5c1f3824b049a0f6caa98e9d063a09c42a8803d083e384c211841b1ae5108e12580270aa2526220fc03d0496009caa98e9d063a09c42a88185053206ec2bc841b102a526220dc351067110662a888432bf90f9e1ed8d83005a2abc6a743db9c9a0734769439f83863b4a126c08b01120932138c5d90bae093670995471d61053e37a8285107a1e94aab87a2828b022c22280ed8bae107a061c28103f618bc33a86ef0bf60e7c3be884710ae39641268b110cb61a7434d844b0a82030c3cc9393052a0a4c07681c3004e45b4a8d8752818717ec33a86ef03f60a041cf88570d361a7431788470cb615043be8e591622112c240824d004e02944e08145107a1e141388c790aba03040a780c30f12172c1ed92e718a10f6e22584d7092a02b4ae08570828b0a040fd8144873f1e043ca951c872b135c0ba92e086db1a6c36285d0868b132c9f9432b85ba4d02105c7f50fcd053618285c30dd5050612b80e480bb05d45ed400380ba05340a08003069a14b4105839f25a9082e02e814d041613f42818c7b069a14b49348cd30a02336c195846d08ce050427f8cdf000613ec1a2861f0cfa0f9c27386eb02c24aaa1a2c05d041613f42818c7b0656140424d8cda8417050419b414d80064a8428184fd00ba11dc63d4147a7f21a720a0c0030aaa148402e850309fa31ec1a6847680bb000c0a686c109fa0174368836d0282082c2aa84b5028e1c143868c3b068a4ffc21184bf18da4dcc1e38aa52be601349eb43458006082c0a084b500ba0d142aa836d0da60ddcb31839509564c820a3c141041612d4001855506da13f464f814706ee31b4270841b190d051e0a0820b096a017427e8c9f000615541b686d10bde1b1c0a681470d824ffc21184bf0d5231b464383db19464dcc1e38ec50d3239cc20c804d10c2113c39f8110841713f4237820b22ee12ca105c05d04160e7c001446f80ba0d141b6820b0daa1b4400184fd28060ddc9b986a907ba1d74207861f0c4e0e7c239815f02b21c2c3e5846f1a22328c2058a5088df13f402e84190da2000c2f786c7029a051c360846f014a095412b9565055230c2237c14101c9106655283fd958a102c4ce434582820db402e86d50da2000c1a283770eba103c0ac816527a203921a2c3450a0213f4105805d0006) (ReplayFast.packedGroup 6 0x22bc45681a70d3e19d437a8b9712862ed212fc2a50a061c743e8849704be242c074853884bf0a9431085030e3a125c0c6938d0f521e843d1873f0f2a1d949de891904be072478281c3022e56e484d83c1122a244c849844f26a5097e38e84970a064e343d087a30f2a4ef441b87a90e7e0a94310818f002e1a842f780671bd6097c93a88ea92330a94310871d123237ac0ea49198e3a005c0c6869f80ce3c1229cd3bd0f361cfcb1c88828a6b25c426b8918854b1c7429c85030dea063c0c682a5054e19c407b81030c42005c0338d8f1e0a1e8c41b869f0a6a25c645c84c5117514d634f85351233133c4bb4539831e063415280e701ee37ec08186210a061c743e8849705fa005c49488fd115e13fc267888300ce14e40298d6d1e3a09ac7a046218a061c743e8818f031a0b3416b89711a4e22ba281c8a3031e36944848e070a06125c38e87d1031a24c448c891b0566069c6d289091c0e41640c7910f0a7614a431088f9046a44d26d2c4970e3a1f440c689311232246c15981a7031e443c8708265222d24663e8893102ee125c039871d05fa063c00b818d02060a946fd80f712f6039c4848067117e13fc16580531e3a3d04132826b29da0c2247dc8fb1c0e246241fc9fd272a2262137c7a10ed61ea417e807302ee20fc13781529b1f1bd49ca938d10e51c763e8818f118e238c37a8da51c26229c0b9938d0f4620dc38e88c104b2096c05285ef1b1e235c08188c50cea03a4ab288d28e3b1f4446388e31b4a384c453938d0f4620dc0c782311c1e17bc9b78d8f1186235c38e81031189384e70988c50fa2238c6d288c7031e36244608e0f0e3a4dbc461471d84fe1c72709c18f031a349a6d2c8c7031e06346d282cf054a03dc4534e0f8a76063c29482232b29097e0c781170d42029412f4e07831e4dba6d2cda5118d380e315959e9bfb18b440d4dfb831e063415382a50db655026fcc497031a069c16090e09bef230446f80c311891f460c78df704b61e043e84df783ea37e46fb88f69bf314ec0c7852904621e043104df790fa37d620688f49be7063c13c82770da6055c18b4deb915a014c4404ddd83024cf26ebcdd71bba231416888ac9bbb0ae415d88a69baf230447582bf115136ce0c7935c98cb033c632487b9f7608a483d449790f6375c6d9849707ee07c444e4497892e07c44b04dd790f607c46d9897c84db0a3c135826d24c922464488dd58922552a65ec2eb1979372637a96329b73245408189769b6b1c142e94db390f6125c6d98da99b5222626d9c87b092e36c620683f912b936b62698958924f13444934da987ea22326d2c2b7118936866d088a7056a23126d0c2b3059622b237fc1770dfd25c646389310582242a34cc96b116e234c493897100a61a626cec3f308162582473c05305ae1a62472c2b72729125e04085c5092d082e105885490f7239c472840910f536260c78d889b1f133c1934d89817a09626c2c18d1a7f41fc88b81c3232521d60c78fdb046a3eaa081c10310e933260c7818d05c24cfa351c37727f91a8635186bd0d41261e2e295a892ff0aa4152858d1955118e17b86fb0c5a528423149678cc2198c375495f8a2a34fa4a8cca3154a133c64b493f88aa110c8de49338aba151c2b9489f8052227a496cbc5081a2752492c40d080226aa468c6350acd2296014808b113f536c198489b975a10244ea485ba056216c4928966911f1bd49db830a9113576449e48858996136c2698d0890f305d40b98171141121d60c7818d0d120ab229cc17302e2220a29ac4d70d3d14be25e84b70cfa13e2293c01902ca01fcaad80e4864718c44994019803224fc1918d89113d0c8e49f8409081625fa00cc5390a4e14d4297801910f2236c66483f711a1006600c8323130e24b44524323910a0c8c166888910ea226a444c93f081233241f9895e803300646c2893f113e226c66483ef111d006600c888907fe24fa444c88912a136166c2893e910b24fc4428d859b0a3626203889a910b221444f888912fd3616205893e9b071c243334d818e06573a6bed337255d1e363c6874c9af31c2c38481f69aeb0bdc07594ee9ae718e413e4889881222226b8c6f30a1935b603993a72c7135a616d8dcc9acb17f414295709ac7060438382dd062d24fe444893e9abb014c7c644658c5e0a04ac64149882611940a4930498d718bc141865c9287050c94043258cea05ec6354321856a49fa00cc32506420f0c27683c70032019a499c4132a9d222644483f7081a24cc66489429ab3566c91d4d558e1a1e0a6a8c2df2811353e16193689a9b10e49074983886640524bac2cf0d3125be0be813712d30574072493786ca480a191c32312d224fa191c3230912120c49b4969930625ba49cc2dd0f010c8e240832312ea25a424789389a93424489281c11ebd0c9e33986f50d390c8e191832729f1351602993d69a83073c84c4d3d908e3dd269cc25705e934aea679299006d349e07b82a49a4747841ab91ee86eb0d4c1ba47cf811648421bac3612455004e00987cf06e93486900835b2431347e0c2854d0afe50f40cc4d1d8aa653a268cd21724520d5c92849938ac2264a4b3d03b088649124a4c667125f1b6c359492d80320c8419283f7080633244a48967078624b41e34875a6a612fc26b84c510e922160fa8884925b13b403349258902)))) (q (q (ReplayFast.packedGroup 6 0x9bc3b58837116e0a34081807b278e22e421781a90ce61324a0c881b10d207240e1855f1e020cfc78648c7911a231c473c96507e62512463c88d12c2239c1f98013055e256c08188c70f52363c44683f312c22472463c17100260abc39f8d75118e24a402984cf263935d6137805312ea24ea4adc2f10025239e446801305e2040c46788b512ca248c473895a92c322346688d7503ea25826bac3f303ea2502519c013055e125c0d38a3324fd2236446889907de221a668cdb11b51235e3398cd111a518ae462810311ad13fe4718df7118509be00982f10206125c03982fd11ae229c47188cf118e13fc33980eb02e24e342d986f51aea1e84060881b0c5609bc13e88c29adb0d547c0498b83ea0bd24a9c497031a254c48b898b0b36015c0d38f3a975f2ebc5d884831759275e26789d6976b250c09c4b978da24f624f8c1791f09222600982af1162247444493d68aef1b8436a86668aeb08e40c9450f8aee143c2ba45638ac6544a4d8d2931dbe1c3c0ec94e48417082c191484f850a27c4a2840198032213a4b9c01912e525c600c955a92d7006473b45938032164a002c019000911be00c846e928700649e94919803258b207ac01901e9244e00c93aa92170064b264903803257da480c01929ed085e00c821691fb00646ff48e580324a2246fc019273d235600c932a915b00649af48678032219a44ac01925f921be00c92f28cf3006433c483f80324a1a3e8c0192515007e00c801e8a7b006429e473d8d22144238ec18f26ba23f237ec36110791b1e0e181cf1e311a7e481887f07ee2402347cefd03924122310c4c71bbd17a687181c11e4d17760c696188b6323d426288f28b53125c48e893d25de24ea188c1770621166637a88e48a73151ca5a41dd83ce07720edc53b03b5140e9ab801289fb159436342a58bd2177214dc09d05350a5e2a3860684130344104428f8032076424b937084bf0a0439e4215899e559a0eec58925c5076e31e821480c71bec031419b82e64c32046c54b0b39014624b88eb034e2302009c49704be0a3c0d3819b031a004c44c81db129e591c02b8f2e80270a3c00981dd0e0a097c046849703b2014414b84ed0d6e26c40fa92ef11050a5e028849704be0a3c0d3818d0336077404680131116591c0fa8f2f11060ebc977912f09d62252028c49704be0a3c0d3818d033641640c7910f21c207742e4840903b6591c79780512262151c2ae8571222e20ac113948c83b7004c0ee870503b60232147c8d910ee0a3c1fb88ce851f07749f1801284db03c4a0e425f892e0764136825f03ed09b60098705011a06340c7933f118a066caeb964703b713b49ed419b83b609b415982b103362302136c25f03b6231c15c819b11d9076e0c7818d00264cfc12f890b0336076a12fc1f503bb02340098c2f01f1076e47582c51189066e6c4808c81df006c05f408d81de02340c7818d00264cfc6eb8da12672231a046c0ef11b213f44538175031e0634009933f118a03a4046849705fa066c825906d03ba076c14788dd0dfa09b44618df304bd0a3e0c7818d00264cfc462906d051e125c82581db03ba0a5c46182a509fa125c17e818f0e0227f43d487a102a6380c40d4297892e076c0ee84fd05fa140a12fc18f09fa125c17e88c713fa1ea40a980c104ed066e07788d9114e05d40c7818d00264cfc46280e9011a125c0d5801710ee019c0cd85c904be0a5c7a0805507ce45aa14bc49703ba21dc03984fd05fa0a3c14b88c30a0709b438082a583ea231a14bc4fd092e0bf40c792c911aa07d4463870113fa381c3d08dfd11bd097e2e4801700ce21dc4538f1d00aa0f9c87d40ef811a063400b80ef00ce575a077c18f031a004c99f8497034e22b41658dd72672242a046c0ef011a07d40cdc8770297236420688dc81df023446c80ef011a063c0c68013267e125c46388a710ee3684074807313fa4e043d040f9892e07640fb40ef811a063c0c68013267e2312046c18f031a004c99f80ef122a03e4046890a81f3063c0c68013267e220420681f5122d03be0c7818d00264cfc00b8067011a03bc45780f92672375a07cc18d2bad03be0c7818d057e43848878f2f00a6220c6f9887f04ca3612046c01700ce063c0c68013267e3684aeb4013892e063c00b8183031a1f4438e85030c420a9412f80f90a72019c78285350b3216a424f86f51b1e069c6fc86750f421e8c88790591e5e1dac3ca883700464f1c9de82970d3621bc45a814b011a03bca1d837703c2066c89485b1002516a645684d71229166645784d71255050e495888307ee248a07cc5390fa2125c0ec818d0e3a18842cc81a703ee097c25f85030a76050c4958883098a142c1fb8929225a248c07c85b91225050e24b871d0b32069c0c686210a721f440ec95d7226607dc281825f0d1e013433a84bf0a7620fc3d487a10e5e1dac3ca93c727460a5c0a5814301ce07842d4869f09a2142c896895912d6244e9be837707ba056425b945702751a7e04288988a731c74310818d0a711666152850304be2454268891284bf0a9412f8915110210244864539ac8e575a12fc25f0c421c7424b818d034e44bc899818d0c42125c38e81a720b2063c88781050a0614ec00d8f050b3204c47e680890466591c1e0929b224e5824895425f854a1884281871d0fa2125c00b818d04be) (ReplayFast.packedGroup 6 0x67627483c88297226443b81f5110601ec18787a9101e052c40188a0829705ec448401b81de004c00d81f502960b946fa88f6829707d40d580ef0026125c07c819d05b2052c378826f11b9052e24b814b035209be45e891712fa014c9de93f7263506a600982af092e16bc2ca840d02a224520cec68d002623dc46082f311521bc42ca810313ae23ca07cc01700ce01ec25f853506ee0f2200dc1ab0d1a03bc03d8013003603e417881030a6903e600980f902060b7c2d840f981f224f4268893481f312fc07c86f502ee004c157927f0f421e540ce826f081225da0cec5290fb103e6493892a803703e40d5807b04f2006c27494030339006e00d892b0812247200dc01b12ee102449d401b82ee1bd400982af24fe1e843ca81a905be006c137c49704de10249d189148037006c00b88c90b5224320d4c1a9243909e603d827911761024458427980261a34178810304f2014c149892b12521bcc075840911110a4e00982af031e063437a8d4501ce0ab4368921c84f314ec00d8529002e14dc29888db081223220d5d647052609e400982af092e063420188d9035624ac2cd8f3b02ee4ee40d38db884f307d4346840504f10a4e34680ef00260abc24b88ef119a0a4c0fa82d905ca09e448788b30cea03a4983429380f6004c157849703b2006c00b81f70b4a16e40bb86f524fe1ea440785d30e1225544a78dd5129909e607788f7092e076400988dd2c8e07dc16c895284df102446c40ef844603bc0ce81a98e1a06a20d5c8d900ae253a0d4c6d10e0a140a0ced21d00f5050e7818f5f046a3cfa077c1a902860a4c009818f01f20c540778d6905d206748b290910b6608cc27f826e833b050c0c7819d09fe21d411b824b20d5067614981430abe06a424b818f030609e446188c510e2238c0fd81ab0bea18048358f3f21ca458c0ce943d27dd03be00981a902860a4c00b8067083e0b742d980ef118a37ac2cc8f028b67063c0c691651a92230c0fd88c4883f005c03382930286157c111801305e60a342d9909123ae107c7af45b38446004c179828d002e019c0a1862b04f316642ee40ef8abe088c24b818f034e230c0fd80ef22ca41ac136c24b1fb5085633e94c48353098c0a182150526125c29d818f0a5214dc298818d1c0e23842af827904ee069c36d815d055a23ea0a1c215035201ec00982af092e14ec0c78529002e14dc298818d0286098c9b7827904ee262436d815d055a23ec470826d0b6625e4b23937300cd050e10a8293092e063c0c68869110e050c46e87971209221e24b853b031e14a429b8531031a241c470879783f6069c3cb824120a9050e009849703b207dc18a81a90526063c29488870cd6199c0708b7f066e136476d83570285221e149818f0cd60384765486990d218ae24b81a900260abc0ec81f711ba231431582db05ba229c471817101d61bc446b48698352125c0ec801303ee0c544438d6910d1221e00b80670b6521a648b840d122916ce0c7818d0b660904115876d9e021c7682a81c920f516ce14987970b66070434fc1c921b516ce149818f10d23d2a10ac1a90026125c0c7818d042a0a14140871d062a1db434f85fb048208ac12190551f52069c27f8db30b663c0402988aa8d3f085414082931b662414140869f0ad623fa434c2930452089c7de84ff1e2d1e5e0c7818d222a089c834476d831e4d74461469f831e461411390d889ff004c00b92d8842b08542fe869f11a50856149869f0352125c0ec818f22ca424411981f70446063c27f935d00260abc46e88c3114e1bdc0fd8171118a18ac10a82dd11c513fe323818f26ba13fa34fc2930026063c00b818d0d3e45948488d490466019c0978ffe8d3f125c149801303b207dc2af81a7062a005c2fd85990b66019c2ee45b3802635a4174891a8b330a4c2af8013031e005c0e0823504963cfc96c88748abf063c0c6910d184a415a0d4c1a9113913fe00982e905b613fa19fd03524ce4062192c6370cd90a4e1498325100601ea192c2230a7614a43124293835225044be8409113906a60d48899080e221a0d4c40b0287103449e407b911a01ec66881a903ea050a137c18f1f7a3fac1138ffe80f72234668807b035336744a0407b8352223424b807b00e6004c157826f05c60a4c467895d122227f40d387a10ed64d946da42938352004c446807b04de0b8c24b8177055e14ec29485370a620fdc46d8915034e28cc9e386bd0df61db44e387971c0e0a4c0fd869e84df0c1c1118b970a0506a603d888d002e019c0d488b507ee22ea0d4c18d031e0c1c111801305ea0bb4b1b80e7002e14dc081838f003606a41e484bf0d5e02fc13788d912da014c0548fb084df004c15783f70e02351446741a98352251c1fb894e83530fb4201895c80f7223403d88f107ee23d203dc96101f22584446801300f6332417581a9116a248c48888cf01d2014c4ae8dad1bbd06a644683f304de24340a1888d07ee05dc0d4426f8036005c46441a980260abc24b8a33034e1af49e3876d0f2e4ed407488ba80f72584446801300f60b7c47381a9124624444ae826f0e12258c192895884df22344678923092e069c03994290b3106a644683f70286236448a81770dea28ca03dc961111a000c00982af092e0bf429d818f0036005c46388b5115e22fc2d986f51b1e1e843d182f100ce)) (q (ReplayFast.packedGroup 6 0x10fc28386e314a2276452182e313f21ff49cd89e8861b02b42828509098228b214ac295082d02b62829555015a0cec13482790a12128c25280c5018e0c3c174830c861f142415ecc4707ee281214ad5351c61031e06381db977e0fdc4ea40c7855e08fc11987ad0f421e5495780c707ee28fc17189f4818f33641718c20818b0abc51c8bc519f208fc11982e305d2309c628829502ee32c418440ad8676009c0c2831d04d207fc25f816302b607f409c806504de09e4082850709f6141428484ff14722f146698cef19d608fc250836b094a076c628830f018e031439880ac83b7141c675850519de0b6c61382bd17f2076c9a38e3089ff1a3414944cd8a0a1424a9e433b83fa067a134c1fd04f209a4129953505d6088c0828339033e107419d84cd09bb151c90844cd82d21b8c13d85051b2e36ac6cc843f04ca2fec5fb84c517f1107e013949684d33304134441783fa067c22b843f08aa3af420b8e788827141c64a8495067b1234675433b8a0e1414043842b1a5d09a60ad81fd02d203920fec27904de54cc09780a5097e1b7c36b8505005a0cec0fe8269066e15543588d5b067a355a0fec4bf03f90ceea9980a5005a351c21e843b1ab64a8469d430f85ee01d46e4817729d909be137833b09920c3c373850913662ce45ad83f91b6a2d5a19dc30f0a0a2d3a187c26f04f2141426884c1061e2b84209833b16aa0ba458644138a0e14145a4430f85d60c3a19dc26f09061c042608279055e141419d8b530bfa0a146ac433b8a0a142459b86e707ea1f6c5a8426f8a0a2cfc19d8b4704f20abc1748b090a0e2cf41758adf16821c041718afb0cee05ec1378aef02d21b8c13d81f91af90cee2628b40861f13442608b5484f309e425f815b02c604eca9986d705260c3c723841306762d0420f8cf888271b5c2828b4f1a120b4c1668bcd0f06316219dc5090992339c52883f91ac23442187c2790526141c2828509061e337c6f48cda861f09e40b184bf03fe0a4c187815b027a0194282841319de28e425080ef099a0cec34886951ca913365a086d71c8a107e16082cd184e35a4628441385260c3c28284c9148a0fe46b08d04867712fc37385050a120e3c3ed94d910990c3e28385051a0234242098cf88527142414984c1098a0c3666c83f7147d0a4e282850905220fdc19d4291946e13445254279897e1b7c36b86b684df18c413f81fb13820c32134c26904de554c6bf8dbb03923652137c64f039e099a135ce451c1604bc1198d7684d3355c6968d470386128468542679b4e12846d542038a0e1414a999547140e18ea0fec15b02c604e40fe80a5005907fe28484de835708d46cc41a980a22ef20cec24b1b4d060e75e824b1b55054e2eb85d91cca551c704414b892249220a4c60309b61a7208ac6e10daa17042de80c10cd1043e5438a90820721843cf885d0fd2052207cc6312a9d03be1fb83f919e9030630d86130a7901ee09585a680ef0efc27b405987f253d2028cbb9177613345e6401b81de004c157849700360144451887d05ce33241758883110221cc43b817301d201643cd87a9262a4ed202cc49700f601dc03c805101de21f4009801b11460bac4398cc9110203a443b81a705ce220c0b9801700ce21b4157818f0306063439f80c101f201640ff8db310fd03e6028801b114603bc43e8877092e332444081a7031e063482a81cf222501660c180510036228c00980ef10fa21dc1758873031a063c157886d002e019c173888302e6125c6648881034e03a403d807900ee030402c871b0ef21d6c387874b01f2040c0cb85130406585c13290e2820703bc028887d0036228c43b8497199222040d3818d20cd03e60c681cf2092177413294d50345030677f8f2b021e009c044870f1e761d2caf8407b80a203bc43e80130036228c17588731992220407482e710ee06a424b81a7110605cc17e818f031a01ec43f80c121ba378407c40c1892e0bf40c680c10356054a060c18d1b8209946f2407b80a203bc43e80130036228c17588731992220407482e710ee06a44418173092e0bf40c792c904ee224c060850102a5014600d80ef00f6125c17e8013031e005c0c68073022a230447c810311da0b74174805111d622a403380e902e2014c0d48f2b1a62054c79680c104ce09dc474410382061c0447a4103860e230400982af272a1ea43d0873f0f2a052c45482ed00a6040c4798dc711e9052e460849700260b8c47593a311e64ecc47a840311dd0456009811505ce125c03d81d927c607da08ac01b002604540bb817112620b9445f41158036004c0a5891b02060b7c16c88bf11c6125c039862912f622fc07588e300a6004c157872b0e76045426586988297006c471849700e601ec00981a7029603a407888bf12f60b94498819d0e521cb43b587a703c21afcb18419d892e01cc042804d00ae255c1bb819c8297125c0d380730352000c24b82fd031e054c060814b04ee24220a5c18d029606ae133826b21bd06a624b81a700260abc3b8879b02a3078436293b48297004c157849705fa063c0c6829121ba1e6c07cc15304d2443200dc01b0296125c0ec81f7029606a4445889d10ee165437884970b5e03bc43e8013055e0b64172888101f205420d4c89d10ee165437884970b5e03bc43e8013055e07640fb82d905ca220443984dd02a1) (q (ReplayFast.packedGroup 6 0x260a9802d02a600d410180091a52516c0708d4a8013054c02c80090a0a067c09884f10722054c0cf803506720d840b180e1296e054c01a81ff086a36ba101c03502c608b410194cb0671080e01a82030a8a0ce2101cd93006a0ce41b08269065a1ebc003820304cd08b66968d57006a00ac2a980590012054c69495331a8e0ca40b18505075220446db87b5039a070c40f8d371a662adc09995531ab60f1c27a95fc8017146428b837100160d020c1c5cf25d5054e0a98035005208b498183390a8a207441e83310726060ca9b4269806a0ea46dd422d8f621c4c1168153006a0ce41a885450ae2173c6dd42679b4e1fac4a5422d806a0e7c0b1803529e21d4c3db855300524c0c41e94b71aae0e4c0c1c2031d49054e1cf803584ce054c02c800903060f041dd8035045a36ba01ac267006a1b5c28386e3067219941b28c9484cf00d466041838d76054eaa28e5d02a639841e881831ce906ae09a806683071b9c36b85090672174c1ad836882a755140d580351cf2054caa982031bda39d469d81c90b020ce41a88acb0305043e2448cec806b4a8401a8d3b0406398437386d70a120ce4aa28e751cba174c1ad8d42806b4a8401a802d0042099a01ac0350066043a133d5352542399404595451cba10740178e290672061c18f870f0e960a5c6cf422d82c63b1c74c84af1a95080e02c80090a0a14243e641ff9b5654cc6af41fd8a5a18920d5c319063639720cec1cf076e529a0c1c82d258105a60f781b482c7058c0b48e41030638041118059001236641258d67005a0254a338d3482db00540dd416982c6060c700822300b200240b485070dc6141428485e3067209f43bb821b043a00540b68d990d5e0a646f3953f0a42148c2aa8349071e38a471e8e2b1c5a0e740e18357294d060e0b18183045a36620c1c18302c608cc6cc41838306067c02c8009156e058c0d58e40830738940b1c6e302d209f40b1816d00b200240c186af2a6a088c28284f3033e041409a823f045234b46d58d970042178c313821b0aaa36ec14c8d9f1b2a110c0e48cdc8307060c6df82431abd060e11f82411b21058e371816904fa060c0b1805900120294111802d033a09046ad95991c450676052802d00b2002469695991b2d060e02c80090eee2adc3a38d97044a366a0b6c16d0306359c11c8d6a830708fc1228e2482db36646af823b1b35058e11582271b7d03162a9823f018903b61b9801101d9056e2a882352bfd043e73095531bd9031e12381cd03261d443a7881f25ae183428c9300818b4ebca9c40ad9342266c262899c811b043c555405982b6038406286e302d209f40b180c702b6060c056850500b212fc36f86d70a0e067c24e86190c22023435b823f045209fcb0f82dd0436365a0b1c18300b2141453f8bf7098e2fe2063c339018e38a42a28319018a54d4718815b083a061c0c180592a8a0384715819f06ae354c0178029011622943d7870f021200c40338d3482b7060c0fe819d0826031406386e302d209f419c818302da141c0ad81630a1239a471980e50eee0d2c7088daf1d06089c1ab87ee83fb1b5c371866c83b753c42a993ad2a7106760c18059165503be0778cd2830703149508183087610cc21f8d6f01c239a20c1c0c52a6a031c7328455088e35ec0708eac818f4a84062c6d70dbe12fc35880ad80b203140568ab8818b141444280c50982132456440c58a0a221456184d1157902b602c8505015a54a455a40ad8a0a2bf2046c0590a0a2f145e184c714e101662848269015a105c02c81db1789016602c80ad011a3aa40ce833a811b02b420b8059067607fc25f816302b607f409c826f020a0e44aa98e1b1bc614cc9a380c5011a031c0458df103863ae2046c4bf015a1b5c36f86b1082e36ec6df869105260232063c0290aa654e43dc87370166092c6e281c31dc5031673c8e651cea367c3488430815b016419d84bf02c6056c0fe81392a6a02b421f84551d2a378c73240ad897e058c0ad81fd027209e4a9a8059067609a41378509015a023426680c5018e080c3278e1b03061dea101c5090386060c3bd8c551c36531c6f7418385d20af2062c4bf02c6056c0fe813900b20cec13481ff0722369c6dd8e1b1bc6148c2998d9f0c4a00a42a5864706661ec419c871306a20d842b9408d80b20cec13481ff097e058c0ad81fd027209e408283910a0a142451c8cd319de33e427282e30ffe309c419867701e20fe40628da71b76386c6f18579011a367a056c4bf02c6056c0fe813904f20164134826f055e1a343bd8e1b1b4e3a9427f81c3178a37bca5e826a80b302b402c827b04d214240c1820303b5060e056805904f60d9c282850904ce54f2056c05904f60cec1348505178a33bc25080ad0406060a13dc33b087e3a2c20b40ad80b20d9ca9a826680b3141428480ad00b213245164059867602b4225843f04d212fc0b1815b03fa04e40268279061a016413d8bd5047e0a5213dc2af02d2141c371850505c60ba46078c5918ae2e8c11f8233255e1e643f4832317c209eca988e3080b30abc2828509061e05dc02c8cdf19ce2f04171823f0466308c65a830880b3112c37385070a0a0fe402c8cfb179a34146b287db1a0d01661e983d100ea112c21f86e70a0e13ec251836b1796016423187db13b90dae0bb823f061227dc3d4430f8896) (ReplayFast.packedGroup 6 0x115c44549378df657aa1bac93706ea348249bc35f06b224da245cc69091631c2434c6e310d200ac781494d80523b924a5d13b03823de231fc35f257d159e31f8566928f0e9c1d58f588917122c6364945860205ba4a0c01312e61aca495c92b039a24ac0e19130927b1c142e986dd2c19232609788c905e912964a884a517de2aaa49dc4c1158517a62f49052926b1b4ca8b493180562012496c1c3039e3ce2495c9e720c924a6111862291930944464454fabae153c0e281cb20cd141678785051ecd249e25182f092471484296861e923b148c19b491ba24606fc8c94917907e007c04880e4922b0d4c21149118b1a06da487cbbb07462e6a281d1f10a064332486c1cb1eb924260e681cf1e99241e0e791a2920b073c86548ff9e26072483248fbac2e23ec0e495e091f73c0c0e18f2c91f3033c32244e189c2302c1608c4491ef1c1435948f5858a0b441698a9a91e70114a4d48f1802a06d2477c5910a7923b602281ba91d71be43778d1091d30a0c5b0439b873648da473c20705e1238e01f8590870f0e1c26b84c5157d238637086d50cd1236e36d88da90ef21dc18748dd8ca644ea14fc58d053d236e2c8888891b31a2451848d7a6b6553485948d38b4e00f416d81b4919f15742ad90ec80db0a5403648cd8b4e00f416f81b4853f0a7c0db48c9855a0bc2463c37b0eb923165d185fb18bd230e21983d702dd23067ca86531f310dae385836a84f709ec31285210c890d261a4885282cf18bc0b34237a12241ac11b8faa917f14b499d487fa11e21fc7fe48bd8c72360245dc45508b2435245cc455071122de1c4845924451b6636c863f0a7919de33b8c5e916b27a41418a0889ff2c4427f9583219d22c64588f6f06ba3de2459c83f042122c61b18d6c915f22bc851835d215522be1b18355216522ae0bc89f10d864bda454c4c918b1229e5028a3d05062792452c4c109a2316a148c2910982131451f48a392e615da450d4b10b2122762ca89de913328ac1fa8a3890c750dc4314895813e4cea449cf570ca23d6a448c89108aa115c8d24891a33e11648e8445388a63fe2446c0090699222e7fc91d1088a46f2444c6410c7a14f2182c1d9092e0c140d7829d107e05ba25dc0050975221e0dd88838a660882440d2f10806289243fc23322c50cc60be833090fb432c8538357216121de14e816e90eb2f741408c3e90e716fc46a9487037521c602080828f931f2443891fd0caa47ba438c6530cb247ca436c17d026d21a601286e2909b21348ee835d23b121361aa836323c515b6671856c903b33c44124819841a028a1b7c5e106dd1ffe6438bef15411ff648c86668fdf016c02b89948fb3014c54847cd81b2037c0b747c9a32a4644328918c8f8b00f44bf81b48f3700ec0334799a3ae473c22b8ffc8f2f31241f78a028ef3057c0ac813a8dcf1de43738a908ef30b341658aaa8ee304b4091816e8eb724b45e3400b800e4aa400588148e8f08fca2f473188b2092c3f7472b82fa2f4a394d19504963fb238dc91904591c6641f83228e1f265416b8a1c8dd7425c1e890948dcf0b5c62046e38a8a515236fc54527d620f236bc0db01c605ba366c24321411b1614a806a8d83250c0b746bf812a007a0a3c0eb0ce6051a34cc6991e2a150478946998a8e15347d046798cf21ac234ac83f25c91a164f18a1b0506280233bc28117c119965798ad515b2193e14189dc8bbf269c4d28283136d17762ee85de8c770bd4a73825c8c57001425c4613a8161332306c23f0486433a300c0890beb09943ac45e7a90606422eecd150bba2c5a2efd575136517761fb8b1e8bb315446ec45b3a89a4fba2d8c3bb1fe516a601181968b4b4fbc28d873c8b3330ec1418bea8b17073c2bf83e68ac7011c021826a8abf274c4ec426984d2087227ac4f50abe3e0c0e091428abf070c0e78f328aa71a5c288453593e6304c1fb8c168a3f278c1fb8be68a1330d450045078a0e339c1f98a508a0f102451a44a18afe0c742a485d70e324bb2076c5490afe0c7425085d71032147c3e4929f01d914160e6850383963e5a280c0ff003d13fe588824b046645fa27dc233047e457227acf09216a072482e44e5a0c63c440e490d2899b2d345918b1b09162c7a252c4d7098a2a8a251c0ff08eb03ec00f44638cd218cc10e445b8a2e17c42b744478e26143a219c47527c901a606b80dd00d110c6023838c86070c0c066816e83bf16bc0ef441daa4e17b220bc0b9051d0e0e1c1868508b60f92209d351078d01a600d829511be01a21e9c4db03fd0e7e14781ec87170354216438987120e2c819845320290e2e21d843d203d0e26816904086e301140b7436b8c72199a1b4c67505860e521a8c17f01ee0b6c09b434987160e242c584b8832715340c940098012158a1a0c00912cd0cee004963e8673002459a433180122f6a196c0090f890c8e0048c828033002400c431980121b02187c0090bbd0c3600486cc829b00240a6411f8012047a15ec0091d4103d600480f4852b0024ad34293801258f213dc0092c7509e6004964a84df00249a2426b80124ae2134c0090bcd099e0049430813f002404f422d80122252048c0090121080e00486ea82df00240b741ff8dde55ea0cfc173058e58bc0cd416382fa4b0c072415387c24f9a02cc02300423eaa01ac6252a4a187a016c7c72709)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16662cc8ca09397272c2048b8c975330cc638828517512a4e63f828317cd25764ae95df1525309649a939a92031c1448085d2953f2a941fb8a9e955329ec1418aa89847195432c8fa2984310245784c1b98a22fe41418cf6982713442608d0c971b19dc4ee8ba305062e325accccb091a32fa578cb0f16b20a0c5784c0380fe007a33bc67704fe0a146014be597ca30cc1418c70981707c465549e78b96279a599c4d3074521d643a8b3286e301041b84b33966627725c5c3fb07fe26ca599cb8b05062e6228dcadd16660a1458241938a22146c0c94c0999e21d3a5fdc065107d2fde06c89c1852a019a3f7c8d90f8e1f5a373c6e713811f4e3f787d297df1a9c1a048a3803616d42db88a28fb31f645004bdd990228741fb8ca297b7006c4be87da979b05e46b848918b022ee2229c8911fde114c7ff4bcb8a1230ea5e3d61b23a52f0e96f832e977f07c43e34b27965e2c9c1fb89aa92bf0cbc4af86e2977b43142218fba9777133c6834b17a232468a271c4e3162e34fa5dcc54d297e06625d3ca13190e0fdc63a451d8a9a14722cfc59f22d928de51b919923452e6e8da865123711e36145878d032d2e56af48f5a96ff026410e443383021c3418b43e588660f925b3c55528e12d862dc8b5f9b7a019a5adc58107cd2d5618a829f04052d4658f8b1909062c6a343c6870b21243682f8f0d039243120d9c1b303d917162e28cc501024f32228c90d1fde11448d24b4f825e01ba444c88904f92d3606a834a9693073c7ba4b378b8a2cda5a3c08904012cfe1ce9234967b070c89c4b37810207b259ac337078d2cae10180090c891a7e78b869f20d12c5e0e381cd20ad246e2a2854b23a52436226844f1ffd138e48d908e88eb138c23a890d211d242604c822089c711d448484e28c1f00fc1e146098c1e144c30449d78b2a1bc44eb489391263d7a589cc2f0c452c461bc83c295fb475c847824b046a3ff49b5916295f700f4579c1e72b492bbe2678a448e531ca483f4ae18132087a56ac70b1b9911d67a6907f039e464a153c2a7055206bc23a4983ac3e24ec4428a9892772214268893a80030004ae6444ba02e429c119916e867f499c19f844b13050cfe9338d4d067d2b2e0e58fa0920b3e544829256958757948fd4abf86ca0d7c7bc90ab039e48924a5cf6f038244da1a9c35b06a6252a345c68b069d2ae66208c3b098a30e2519d62506be49ca282c4c109a23272281c503146614122cbd1f10b9e47ba19ac3350b2d2ade20295be8b2f165c91083b11eed2ad69d095fa9557151c2ae8e0495472f8462c8c570416303a519c1d11a81259e2a892628a9f3c142a747ed8fda174a46dd263039e3e8a45cc8b9215d10de21b8f729173429c21b90a48d171a2c00448b792ce0f1a36fc15d0dbd04ae095812102dd22be37088da813302645194389916e0e2422b88b890fb22bc43e4a9b94ce469a547cffb211a08cc8b04a8dab5a178c4a2c09d0132251410d46678e06199a544c97309e52a1e657858494ff0d4c8114a799266151ca834a7585ae0b2c5d34a6b87be0f74a16815902ca56aa52cca590f8d299e53391a106aa46aa533c35d06c6465a521c02b148527064e08b0291c316341a044138a56148c2998412818303044704a5b8956281a52cd42d0b45239e13088e704b9253626984d115550096012894c9487008c0138ef081f7004c02480fb266124965988925165d16162c28c6c859f0b3c60440fb81f6007a4d2d5b700423c3a4add0bb22f208cc81346df82ae04da243c3610dbd116e2a1845a830715040c142d5890e35920a4c2d50291040e26481028a4f0564293446f802611ba07ac17d01e923ae4758a5a91eb23d44d248eb858a256a341c6fb18d5083e341820e8b7b1bdc475417582ea472a1c1c5bd0705052e37c814a871b00aca1c41e389560eec291838d002a149421740fb81f6078a12fc2bb04bd0f9e0e783e6947b13ac94248e5ab222392480c0131201107e2ae841e848f09141238ffe946f0ea41c991b6946b3f4422c914a946328c47f78439233523be00d88ee946310d42278ff493cf226c5e2429b84ba0a6c13049478bc6279a45cc43f11724852462c8c518c1244eac8891290eb21d413f8a8e875f251c51883af1e9d28ce04e816e841f083c153433d867a33da393c01501fe1c9a518c947233d28ae5158a3117460aec6074a3194ea0b1c5ca4a2b953229d454640c3970a2d8c5c18b5f01862d9a501cc53187e124461b47d18fa211ea4fec2b5183523be45688ee916f488c45b93670711043e2478495021d27e65818b23050a2b6a4fbcb2316060a0c57449f58c6e2baa36cc6d90405275657289d515b126964d295891625053e164814e93cf178405144ad895a13ba4bcc97913ce2c7c2498b5893cf123c2488b2293ab0b3c52c48f78cfe23da4e9c6dd0d6d270659282cf14bd269616482c714cd266e37d830a931302e400f46138902184a493c943124d25f62da85b7018215da4bdd443085a23624bccb19168a12545a0497795ae36d24b6c009069d0c7618e8d1e92cf174c90e92c4827b250c09e4965800a12da4b1c8f514da0b3453c4961857e29b24aec2b305962a224adc2b3059629aa4acd61312b23cd40df8f0e92b307140e5906088630014218495789ae2a824aacf81038245024a9d4ab0ebd254626283a2929f) (ReplayFast.packedGroup 6 0x2fda65fc0b70cbd24ce2858ca08f874fbc1f3874d0a2a52ca3b0c3370a420d3ca3e87e68e4700cc3b0872325ae53fc03082c30499011e02386d68e434b6401c826a832f15743e180070e421d5441081a3032e0a044994b3f967e494a65cc5e304aa091a65ac0b728a524be369892e996328842048cb88b3f15342cf4caf803653445da4c9d88da25b233cc52b0a464f7c33c46b190021ac264ac023290a3ad2645d41b03d6080a641c89703ed2b8e4d18ae308122b6a1f2c16507c904460888d3c98ef3d647cf82411e211fc63f886590caa4362243c0d701e910e621c844f090d10e685284391f5d31ae2e783611785316e3f09443282d298e5709559043d26364c68a6294bf18dc24d866c931b297c204898c98ab327c1d18c3c968b2d141014907a102241c7a745378a6e005c1c741ad8b0206b260acee91df2070c77240259486009248ac91509e90ece1d98f9293a704242f343b58daa274a1d9c3b32ade486a1d9c3b507663e5a19ec4550766076a128c2512529043e19e8c95021e31aa459c8b321010c8e0c6883f0645140606c80b702fa0634191804101ea1402191c1bb03720a3c1914abdaada1d721c5c38b083912ce59089a9081a2c7a21bc15f1579044625984371ef901560b8805502212d162c681b896872d0c2b58b4487430e849024b7187821ae252ecc3b05962a92475cc1516e2577463b4895963e4af458146cd98b64972322c6df061e1b7c133402d805a236215cc8eb05722974366446b88d622522f2c55d034511c623885650bca1912518c8df01c922e636a86dd0d651ca63948c5511711b0e361865a896328c42584843aada210c1874847a196173c8664437908e10da313c66b15d6189a394c729117115262a685488a5f10942974c81885a097263fc2c715bd2d76ab18b5d15c920762a085cf103a4a8a63acc3717d20a0c6454bf1995231041418bf098df447c84581c3239d316e86881c32299304eac3949f11f9301e5378adb17322ec49b68bac971f467c49f8ff88a0303640c680910f9a14041874b7f81aa1e1424e41fd8a4207f2583c67d2a75221e1418b068543011404c82a1110d09a604c826891eb12d497c45c791ea171a4eac9d514be0b1c58149d5858a0b44548494184fe0a14603464f8c9e2e3a1cdc3b30735171e4a089d484d32dfc2e38268982313d48a483550845239e47382f497ab06dc29594c095eb090ca574a5d95ea0aec52e42b985721b325ddd1cd1ff604247ad48838cb24952302c2991106557a2a1c5430c09152658090d70a924362580c5470a86150486d4ad9925647ea496c1d11e2523fe7c488ff125a3e224b3c1972be2259a302c6510c092b361cb8036958f327c67e848d1a1d2af60b280a318052ade3e3854e94eb070c79e49b183ca0c124b1c1c3224d1b16037812d0d89250653a896290e7006c00f887300cd09a65dd8268927700e40414641ac02424a0a6c6410299130e21f919a80a301445ea4487886a3eca0d4d19123123d34875855d090d01460d4805109862f3a461c1772692021220bc15902ca105c072482390460982459d4e1209921ce4a180a29093063443940ed874203b2063c693018d0cfe240833e83070ec40c14567956e2c020d9c5c10acd01f603e81b28b130b7442441eb8b1207aa35fc18f0d7d061e0c389b08a7714ec459427b8da609ea1a4c391069121ce43995a4828f133c0a340ed887a03b2063c549018d2266381894090cb1b9446145d590ca24ec55e45ab8b5616b440a416d95e605b2077c5d501de2262560c81f0c112a1689381c11ec129865308ac7159a131456040ef881a03ba2f3c0230bcd0ae616888eb05722a1255bc2c505720b4c6084a61956e135c2638d0c92c31034571495d812a4dac2f58218924b25745304729889a58420b6c16d040509264928249080610044da409d843a086c04e93348d9b23ac5c8896115b107ae0f5956c880b07a40fb4249936610145ab4247882a4dac0668322847b091c609823d0d9a3eb211ec23d04763ef2123c729048e42441248faa988b05e4abb4c13847e08e4120901097372e6c8d94991a3a2471432891cc856b57144c889ff056a2682374c16b0dd21d72551caa318a12e863ae83df0b820d3a4ecc9d9173f316c5d94b93910229ce60188fd0eb928be8bb8a2e948b2e4c5398b9e84172e445d08b8904162e7a148c291148921364268d2323b52f461c88d1c94ff0d8453f49db98060f8a4ecc9d913b610245e849d98816101c4ec4bbb8602086225ec0050979231e00f8c03118d2e7608f813694d7528c5354a45948a28e255bcbbb1a252a1e6098d130992341a522ca5109922912517cc6f24d610142008a16944b311464649fd973a303415d8a9491032a1c4408a24859f057c0ac8136811b02344fe82cf051a0b0c0464a25956e28bc1f58a2498df45dc9378c6e98d7124c2428cfe8acf0d1c2b342a5854a25b2634c0330835316e4e8840d1761315685f8441219d223e15b888e8bd717aca174c53820e3e6a4fec9fd188131162628c84986b05f461a4bd580a22f52454c8a918c12af656484c9157930d609f933308290cf619e8c94984f3c2ca3d8efe928b251410e433d821e0cf25f3ca13081a321a20ec41d28dd2f0e5e185a0861b0b643c0416d8b1a0a8c0b6830c977315fc5dc44bd8b2612f25c6c13326b1)) (q (ReplayFast.packedGroup 6 0x30ec2068c3c890f0d84806439991660a2215ac3990b821d7403f816502b20f741a385650dd20f84256848701ca01ac3b083c309ae019a046c2b51862102404644d781b213b42748d790d1512b626b85c107ba0d1c1cc8a2f0e121fb2243c5310a5a14844c480e10c4d0e661f084870b821d7403f816502b20f741a385310a5614844448399095a135a280c1c32249135e2908b34895b019c46f84ac87331eec0358399145e07d421a88fb11fe108c1b08be4895b127407244878b8214ac3e38abc87a34c944c28590874f42341ad908284c70974647946e8017002c80f84d704c612b42e485011f7a0f4482242639a4a407c8228fbd0a8e0ca4131902506c20e9c1d58efa874f0e447de802b208a17246c683a72082121c3a687130ae215641a780cf0d89121e3af84f70479098e7de901f005641142a385c906ae156ca5d86e3104220a4415839125261edc3aa838d2a1e1d7c11181f51f8e3ffc11e8993044e098c13f818314021f8402b84870711135e51784d70a030d8482244ef8a8e173c1d892a707cd118e2a3846289af0e448238fc7208a173c7de8931095b002c80f43d192623f1a005d0451f7a151c0c286bb072212b4812831b0ab60d6c26b8efb077a411c814857f25460f44005882089af41148128fbd2882411a256c6bb208a3ffc2568efb09ae4104277903b0cd60d9432c893289df3bec26b801b1b1a13bc36b84a307920e447de90452662411c7ec85cf16b513be77d84d71f7a0f241eb9047039e177226bc3911f7a41141dd90472052173c2c544ad8d76006c7de90451b1a0ef41e09047205212b41b2903b01c6036c14a806712861b5c09d84d71fb2070c9ea85dd105a0f3c9548acc89af07949ba94650a560a64a3e8872895b411482385cf0d760ef48148fc70aba3ffc00d8fbd0a8e36342b8882525ae4f540e181cd1fb2404401e85a700f652a441f869502de2ff43b081e511a651946478874890f13dc77d4463805e065c3f54439844e060a21acb2f1356102458a442b8abe0fcc2048bc0884f2cdc1a54387870e57e21f6c4d715dd0fa6ab588cb23290cce9e583b5045902ce01480b3261e0cca133c4391481036606c89850fb6099a1c2c439047e089c7ee84351fc1099e133817d01b203949f0866b264a05941c283d912de0d4418281f687b3006c5fd946a870b03dcad78500866301046454301964e0c044d983e913590c061f684031671099e06c801b090e099c31c8d790cd9099e07b80d9016e0e0c13380bd0cd64c9498f872684cf0c0407b80b70706099c01e804106610e0e00d801e84cf02f405b80d901ee04cc3c0878504ce07dc0988133017a02dc07b830102fa0a3c5ce42678e124c9415481378eee118a06cc0d9003604dc05b80f706021f3460184de826f036424d80f7060205f44bd842b095a04dca1184ef0d121f5c3f78385130e50b41a088651b0628ba09bc97b04ce50b46bc80d9095a05f44bd8267026e13bc24d842b0706109c3c283d8884f006c29285e30ff90f6618080d9095a05f44bd8267026e13bc344849b08561f5c52c95af0706006c4a283d906821aec2ab87fc826f03dc17184eb144e04dcb1a8ce684cf12b406c849b0602099c27787030cfe25b2133c97b093605f406c842b00361a243eb8427070a20fc13344ad82fa126c06c897b085603dc09c8d51027632bc16d82e3095a1f7c1a787851c711f7e0be8caf0936006c4b58ba107ba331c20244ada88612b43ef950b19cd1f7e9aa87df0dba4b2c1ee44ada886006c1a785210a5614b49658a72885703dc2169423095a32bc215933b0d1223649c8852d069e2962256c42d095a13bc25582ad07c2339c1a7852b2ada2e82673c3dd03d60f7a4bdc4df01b3036407b83010dad140654682ac81b303640408d790a020364040897a99bf535c1e3497b9ad207da280c80301b3036407b817d0a0204e40328cdf25a91406280895da5aa24d445bc3370aaa360a280c501026a13a496a8709288a22da280c50103e24b52280c17d01b203dc09b80650105036607b8301003602dc3e68c0301b213a40988501093603dc18087cd016e0a3c00d8c0312f602f4693878512b91406aa885010a462cd206cc49b01ee0c043e680b7051e006c601897b01b205f419c933292f704bc09983c900861f1c4bd838f123a0f3266fc1f1010533760fc936e82c305740b0887699b700142174cd98b9e4232668c2fb05ee2b9a664c02314f133062d785951a352b0629e88d500f9206e56f85f915c9175e2eb8d8a8e4715340e0802304721c8c3a781988e430d341ba464d9426319c2018c868af705640b280e484634adc1218ac10f69060e00d907d230a151c70f823106ca45fc07080e301b63fac8b2823f03063d2c14a801f010e53249084183a30a08c41b2917f22ca41f487480e11fd6151c303874d0e2615748c385cf0ade195c326874f25ae1d4c39a823f004e006c7108e1d095e073c0c183b122f64b042889115009215ec2be801f1036021c42b80b12422041c1e94231846241f48c2916500463d2c0138feb005645cc70f80e100d245fc33583c10cb224cc8c04231a1d246142ae907d0a8e1c847a591870b9e15c4415875504621d7a390d07d230a43a42ae85470e4215c4415875527de461a390d1850b9e461a118d07d1c3e4594118829729521c847f54bf781be) (q (ReplayFast.packedGroup 6 0x1f409893cb15fa08b203ecb450c22185c03e826d09da0ed43bc81ed06672bf4641426d802625cc617806b00722bf4136407d802614ac33d833309da01acb29807d11de320a5a2c0130c2e374c01e852b06662b86276806a8e8b4d3c570400380061d123a1c0030e851c7e001871e8d9f000c3674b438d561a9c10146df8dbe1abc96146158c2a187447e4b3f85d6098235ac67f0d691ac638186b0928b2514259840908162d5a399d2c302fa1ccc09c492f971a24ba59cd1d1211608d48af4b2fa39e173c8e6464d8c9a023e65883fb011d255ea9782f4929b25346518aa509b6321a4a6c94d12ae323257ec7090036184430b88ad0ba50e6e1cd8afc9657126c1a54b27859a1e5a58dc06b007700e401d86d6906739c412a85e30baa20cc17180d90c452c5665c85d4874308fc9a540478086011a1cdc39b0742486a57ecb3f242d23e60db82ff061e14ac29980cd11f1056e348844902b52bbe00d8db511020924601875d1c1a153a388cb970e212bae32c88fa95c31de43344acd887640c2560d5e7122a0f12399c15f0cd114e632994ab0a7106660138733033113ee0e681bf2a4112c6809835d20350e162588267070a089c27d8fe2957b006c06b86c0946305f400d816500fe28c2334c01b0d8118ce3198668956f033c36049bf96fa2dbc20489be950b335c67b4a7ba5ae4f520e4cc150392073c7d349678ebe259a539d0391de6073c7da426d94e607da11bc23704da002c119818284db08d41364a738b8607b2537c98d02e605c44d34a6586e2506a351c5b90d450f96a2c83e4866351641984909a8b22422199d4590665158ea2c8562808f51640234371a8b20dc2531d45919392966a2c8a628c8b51643224843a8b2210a150d459054109a6a2c826888d75164235416da8b205b2152d45905491a2ea2c868a9483516459549d5a8b22b8204cd459013104aea2c812a8db3516436c4877a8b221da4b6d45912d901b6a2c806c8daf516436b488da8b22232395d4590e551c6ea2c871a801351640044341a8b20d0219dd45906750ce6a2c8338865b51641964319a8b20c62187d459061d047ea2c811e857b516415e4295a8b20a52149d45905252706a2c8dce84df516413748e1a8b22f4a135d45904d5027ea2c809e90df51644374091a8b20242101d459040505bea2c816e8c4303ac310488594262c640298aa08f2f22143cb8bca910b2f2c2048c4890930a0c53d45d584aa4a520c6c03d1382547c0c643238baa4ec44428a6519e5063601e806728d627040c694d91ba600f419182df041a09620c6d459007a063430d85a702fa2fec06c80bd1092039447081ba938300f4311877b1ba6036403349b59f9608cc88649b3844e08fc7f38fdd06ae3f7a4d6c227047e3f9a4d5c2410015264e5a18b1891db23b4590454385a202a42a141bda8b20dc40de48ed80a62a9a333cb19163639f458e422d845a199a04ec09d267d08b6a2c86170e06006c575849b1216080c1168bef0cfe19ec468878103ee109c476927d0dad261e3c081f69217006c48592d48b7f036417740c18b7e03024bdc6150c3a14f248bd45906e2245a360d45902fa1b024b2d459122d258e0668018889b1134227800a88df05f42374205851a0812419cc3525292076a1687c719cd1cf680685439f5a121c800900f12c60e442e7854307760f04802858b1ddd150e4b18391201e3eb42a684872002402c39e8eef077a40142bf85cf12f6002c348859d105e1c4c419881f0d72004c40e90030a8640243f78cb312ca08f41308bce8a8711242a1497b890e4a84800473da01e173c4b183911f5a153424390010046073c8b6874f25ae1cf4950800a92c7121c35d900092630ea44984487890e3eb47e1900f07524034498c5cf1261257e0e194ce928b12cca9589b4923f275456d8b99059629ba0e5c91f039642840e791fe8397072c0e890da923f3c5c7d281cd1ed91706a2c85c0844b08e4112823b1f511af622294cc8d371af434d4911a3b647c40ce909891b31fc448f908883d751640f58b448c130a5c3a8881f047e194c22b86910c11175e3a8881f0bad234e2a381c11d69078e1dd81e2916715145bd46fd8a8a1bf2454c54518d522960f68b3724d1222623394b8838f071c0e681bf1fad071e7dd81c71f4d219638493968d871b0c8ef43df98060f7a083c10723f1042e432810b02123da2432cc5323e920b60b994dc820f042c0838f9e904b07347dc4645859e1912361c6c3039a258a361d05b038e424a17fd59d05fd0f963e3830f122256741f282028d7b1af436145438ca2150c28b856e8fdf524c19b44f7878213da0f1c1e30f751dc61aa8ece866304b4235877084f71b8413d4017802e2b020b5c16b066105860af81608fdb51645fb4247817a091a034d45900d11f7e0658cb487cb1b841f2468185ba1a02012c329004901f62df807c8f9b05ec62247618a82257a372c22315f9152e2a58bc285ff0bfc5aa427b8dca09ea374c8a511511b8ea2c89c0854f004c15346c592e658a2344c27f13c519065d88bab07ee27422e0c371037104f6009817d027915c686085711f7a10fc8634571887a115c7d941c58ae219041b081c48ae315c4b0081bf03960d8479c4571ac420d84542455f8de233020e2cf1320ca0714b104557956e0f1a298cc1d066d135e0be8bb4895b) (ReplayFast.packedGroup 6 0x1b8c4b883710a9e25e233cc781021d12ce2198ddd0cf210cc25946798cf21c3c2068aa505ae328a33ccca705ae2a9a333c5030965196e58f840d16411946219801301ae1b0451892d48c87004c34a419f839e067a320c937050d07863a1876f03c118fe46e913e8c4b06041da857b151917ae9f68ca48bab1f3443c8a988b63122c31f83652341167638382dd07c9161621c8d168917471c7b8919d2392422424590ee87d70fac1fc95da89872e3c49f84c282530474094816e884b10943ef41c9839230547dd81c11fad160e7ac8f551ebe05147814555843217ac10e42cf859e493422b902e8a6f0b3c9278457206114ce01381cd048a523a28bd4810f7514560e1889089df4fbc9e184ee8873090421c44cf9fa63edc0e1903e894350b453543498afe0d2224bc65f0b4e0e7a17cc2fb05ee0be45eb44898d8e17a2217cabd08dd0ec62a681cf19290a8e15181ba81db0d5c40240599ffa10bc7fd8ffd0a82173c1d88eed01da3fbc24485550016125c1de83c11fe63fe42bf86910b3a20bc3898fab1ff63ff42a085cf01da3fbc02c8fc0892f03b435d8fee891303b419b8fee80b301642c143b19f5603b47f78ffd07623fec2a085cf27de0f9c7e0874d0a2a0164a5240ed9ff63ff47d5848b1f8101667fd855d1ffa173c1ad83651fe23fdc3f792a11fea002c02c848916363bb202cc185072203b47768059039e147425085b11ff103b61e083bd1ff203b47f9448b86c224c2244cffb1ffa15042e783b11f5601640e7950f07ce51342c08ff31f962efc5984477853208da217c3910d760ea47f7407b8532374c01e853302c601ec4ea442b8b7e0bd220cc44d1469101635286a90405054607481a702a10db6378836d10961a6c32d885f0d92574a1b6c6f1107221741b643ed932e2a742048aac87ab05544b443b7885a03543f043b583024f821d9c651004e092c2ec94970ea2145c40f947684ab4a5c2f185d504aa13b43de438f84923edc12190d487034a8433543498a9a17643488c08867f122c5ac8489092a330a19ac01b118d0cce3a8851925990c0e2dc8377081e119c6634145804e0512180d39b0bbd02b605683ed1496131c52842cf887a10fc00541458bb21d4c39a874b0fba092c20c8145099e4ad213ac9cb10e9092611f89aa83d3250c19c419f876e34720cac42b0c8104ee09882bd002a058c04c40f388ea169c271401d98fe2c2200bc0f30f0a03cc30b86af0d4e178c129833728da1aac00e87e128c620c44b6829918b61ddc03e801702760cfc0ca8423182213d43b887ff142635745504195963226bc2048b40827745244c683b303d2092454d40f3803a094c35786ab0bc6063c079946d043a316c17182dd002a04ec31286790aaa005c1d982cf0606067a09dc2530bc6189412980f328da178c10e801505321abc62d87e10eee148c2aa8017067e25e421188ff26fe0d8c1e5885318cd03ce00e85e304a65254357813b029a2d0c13a80f30aaa10b495580d1002e2ff494a810f085a148c0ca8249059e263458c8adb0152199a167d1490532550c9ba831313a9092643e96451a32408411f810914e211dc4c641e996322c7c2699217294e43220a6c6e1273504ee3218b43003a4cb412992b110d61abc2f180a1085e4e141ea86a70d56223200ed2a10d5e005c1e680d104a6007417681f5145d007616e82992542005c35783cd066a0074129813b0f0a146c21187850a3623fc1b08ba882774a8435780170d560a641e688fb06024874124401d8276178c1299495002e1abc10e80150fc24a840a6834928da0b7414c8c5b0d561a9c068801d16860d040f485d3033e24542c2401d8bc6094ca4a80170d5e087400a87e1254205341a4946d05ba0a6462d877701a21a3416785c9003a185c0cf842311fe00941b08332859f0534440419f8cca26345828b2d15ba067c59441e988da29020a6c6ab243a28ba09dd2a1002e1abc1e640f38bc6094c312401784a61aac35380d10bc603cc16e865f043a07a40fb814d0276155400b80668277034432f806f0d5e063c09d41e98bc6034432f806f0d5e063c49a8b43115a155409dc96b078504ae54f899481e7178c12980d10cbe087a068c5e3031e01f407982e905d61aac35782e3195a087c10d801501a20b3c09d812b03d22d0c49a93cf0cf20e3a199c761100a17a20f4c1e906661012167c5e301e60bac171821b043e034413e80f305c6178c175821f002a086c068813b0256058ca6886af031e22bc2aa83c282c707940da413b81e60b8c73886af031e135a079c5e302c61874167821f01e639c40be886d027613b4a6843338b72020a181d37f0795093e162824e859f03dc51381630c3a148c0be937506062a320b1c5e3031e058c4568db482c7058c10b807d2841058e2768a2e827b006c456407d8c2e184403e86e1027a1864313407d80fa058c5a18935059e1abc308861706660f2405b801b17250cce03e82e905c62d0c0b186170e0618dc51e8935279e14dc48c80b707060e04440416380fa0b3c09e86af02c50b3e09e807d0c22185c097833303b209b424b8b430c6a005c34a426d83b2125c46a413d80fa1a9c1a08661114608b2098c1e72b3901f606c807d02621b7c1678668826301f400986110c2e1c0c098813d0d4a080c46a88ad190504c603e86e1279613b405b8aee80fb)))) (q (q (ReplayFast.packedGroup 6 0xdc405b8c03065a2d34996810f0916188cab58f992296433c0e089f8865b010c311832d2ad621d47af91d521ea46e424590911a920e94a1b8cc8865b272c245832d07e6125454243f399a60fcc51c432d8926123c67283f3149d09ee5018c2a81eb02dc05e817d0036038406b88df157a03d41b880431806289ca30863d04f60cb4087827509150cb6990847d269a14b41a6427b81ae1b4c36d86e1111a0cb423c827b125d18f69cd935d0c7a29623eec9111ecd1f26a1b88630915159e1b083a9100910f6286928d01090ec6157942f0acd0b16570806685770b1c162898c824f0aec09343a5874a0ec20a2c43d02891f162dc833483d701040f547438a9a257a239c6350cd911ae36d846a8137026c239442f85c61d0a012c025085d058e020816282c305540b0427782be09da0abc16502ad0fa631183e88a5f03f429747c3908605ba118c459046111ae3698a628543340c563427782aa0a820abc15708d5081e103827688ef11dc11e47bd8456090c7d4477991e61b5a3b8c00b030608a411b45eb8bd6286a3b7cb2b11a10e1e05684a508160e1a3b0c761207a406c21d902e8ec3481c22a8cce8b47527414b44d599b2423a239c473117e589a1fdc4df145e16e46da83fb0812100c63984d118cd0fee2d184d507f628722d1ca2909a228820a1c1430872168c78b475f936621f23a1d42301a223da218c4310dad1c3e47f8aeb22911bae00a803d073d1b7e36489208d9729ec3a746c98916113c02c46c780b209148c94487847e08e424346c5848609047dd46c180ca1a5465f838281232abc04846ab9162591234dcbe9186e09fc5d6468993d2101c4f5464f8d12280231ccc3d0812317220ad35d0c7a1052304c60917c62e941408c628c13250432745bb9f3a07048a745a384563c02228c45109150f7e00d83de8b1b2af405f458584d62af404980be8a530f5c15a834e8203158c4c44021804a10bc2c285692542008435d83bb066e14842bb852902020f72294c02512ba10ba010c025085e4a8419b86bb0a42148c294857710021b1401083c90fb616341bb92d48b1b0cdc29484d706450086010802700463bd2010cf1100423eda2c2c481004a0e042174569ab6e009c4d244478b8e0bd400c442f94863c1c0108fae8747328c1d18c4082a31dac3ca81508693161459c4327a5b2006c34a8066863b323461b8aa112ea3212151c6391225096e2dd85b92ab109562c682a2848f1bd43fd8326824f03a4a08411b96ba5222089c5a32a160f5c4e04107926a548a073c54d0f85029e223882e8123004c2d3803d0236049c35f801f0f8a0794048404b84aa20ca00cc0190e7a0cdc29092a1047a012c323866b0202029c8f2909f23f6156c013835b292d029e19b852100964a8433581010d76029c1dd92a10aee0064130823d01ce427484a86eb07ba0d6c5d541018fde1f9c1a740e7a54219aca3c8019047a04040738f69095e479a080cf4d095e462a073d4790d76191c00c873d07220cdc29f82970e9a1c4c2e792a30f861aac7b140a780321cf4950823d04c2012c40083370a46148444c853f0c8e029c08091f5231e039c84d41018d22115c5e440e780321cf401392a1066e14fc0258647014e098411e875f0c12175c3a591eb21f20edc34d9168814f47fc8ca91fd21420a5c3a6871329be43f2025c0192542098411e873d0d760e444ee87c900960ef41e0803b00ce1de407391ff2142029c0e1913502a60652073d2a10d76006439e823d04c2012c1de83c116e227741c8881b2ad6039c080840b113904060808af520fe462c1a4918e820342748f3834923e9029e8ff91fd214247a42e780271771012e950801904c208f44ee80a700961aea073d1fb15ea464a053c1cb08ea194c561404b84c208f439e839115b62b7c073881b15ca3db48ff90a100960ec44c691e9077604fa025c0a709b6012a073c8b91b6a2512025c39123fe041c8fe90a1077615a42b5944f23d2146418e40198d764a8400c824701c21f24335842f017e096c0fc80e1038a035c06e80a5002626242b183710792153c25f8a6f131a26dc02580e701fe04040898aff16a6503c39c404b86e2153c591804b07e62cea217c0b9012a1b2a123c0190443037406b86e280331aec0098221066e1494950801301c2035c123842f003221c42a785dc848f038405e82470f9219ac36546aba5423db43f78f650d56175e2eb85d88d57038439e469b8eea4a4c1328dc3001a179233dc73d13da08fc114906c8cf32b0c33c8acb21ad19e60e6892c89671cf44129042885f28c421741c5838a060400984b301ae194437144b389661e040c0865b8af60f54470810e896712cc21981810026071432880e517f628ba328c0690443019446f41c58cb610cc51781c5044219444b741c5838a24740c083170daa10cc009854f25aa4dd43ae866786f625920e2c181002607141ba841326ea07bc48b87c7019e2e841a544b383020c5c36a84330966140c32dc433128912ce0338dbd25a908860f78679091612cc0c083170da21b4c219830721324e6c8f790f70cb60f54072873d019608fc14b841f0ea21f243c7828704ca459c2f182210556169c333465b8026035c3718f670fa6196c187837109460aa44c492948cb73d9c84c912d12b2196caed467983020c5c3698781002619e499080cf01ca) (ReplayFast.packedGroup 6 0x245456083ff0bbd0c6e1a9942d1006118a0cbd5e711ae0c6c1a985b91b6a235c043837501c2065c10f8981256604149084353a5aa07c41ba8353087f006c06d80e3061e128c43886d686a7235c10f85dd06a610fa231c3eb03ed0c6e18d8374887f25541b0894a88732bb44438b3a87d707d410f83f1128a207448a431b847e03840cb421f86ea03840cb831b043e07dca1692d4843f0dd418d803b00ce25141f8881d11ae087c4ec82e509f615b218dc8d706ea03840cb821f06361c2490e8bdb0329065e53f81968637235c10f837503ea07c4af3803b00ce2c6c0528105003612745bf80db01c609d400f81e9128614ec0438cc706f206cc908853f0a79087e11f95e6832f404c1ad901a830f52e4640408b806e01b634f81cf14e901a63859648806f436c034803724c6006c070803b0016007c04391d70492532426e40378736498c0348fa5004600dc919831b06b6156c8eb910b005e118c0cb92410e2a006c07080470016092400f85a30c0e021c1fc83eb0e9627448aa858f191e061a01bc06901c201b4034839b066e14841a683cf2982148c35d83910016022c93083bb24820f848eb86070e964aa401b915501c61702045c06900da1fbc927800b01163e9429b8109043e3352212c16f013e336a10fc24923ad01b6931806d244e01a42c38361296e475c070824880db498c91388f500d2038406d80e3003600ec00591d7003e09240439211020a01b41c8921e80d3496c931836521b601a47d28023084a498c8eb87c922163324ae681cb0382088c124843922aa025414c821f2662149459a87ba80d31094034843f24b61f243358c71078224cc930443fa4c60d9492d4069a4c6442c2ae90db24b60e44034800b06ca009c93191d70f924f12212d0db24b6489c2128465087e0e44034800b143e475a232d25b06c6498a21fd0db244e00ac47a925b065e1ec438991d724c61f548854425a4c6161c92d922706c6436c01588f5065e1ec4389910b27d2475a1cdc54d2c150b7e51c8ce113310b4e33a888e858313a49c3428f8e061864b24427b862607da11bc2370ee209043de4273923219b20ffc0f50392115421141fb816e4f720a1d38d2a2a12a2081c5a70f360ab2078c1ff02862e8c07880b7020604d423e84e90bda0962081cc3b020609ec62881fb03fe4a8420885ef02862e8c00d80f11286317c05b817d042e32f46a882af04a63184ab08c0f0cea09cc03286c1003e12742128c590dd21a749c7958084e7310c58d9653073507fe0fd8143174630ec00d80f1020609ec95081ff042e094c3ef896b003e019401d839b188507fe078813503f64a8461d8143174602dc00d8b0f08fa01945fd84ed003e21cc630818d041a303c36182c106c22b620fdc143174603c40818c5f016e041400d8b3f18c20974130813503f6019400f8087014231442fc83890ae2002c19b853f242107ee0a18ba3016e03c40818c5f167e31845878c431636166c3e44143987628240a181fb08160ffc31c8977188507ee0a182231876040c05b88c5001607ec13d860d091507ee0a180b70206088c462800b161e318416981fb003603c401d801f014231440ff8b7f0ced07fe8ca91c3026a10fc8e8414383f6088c081814283f7040c11181fb118a02dc3b881fb0446040c31141fb961e30ec078810318be02dca118c0f26ba2f8433b81fb151e41ac2b58c5d10fe07c40e19465221907a600d81e88207282461d81030e1248743cb41d780fa1c42081c40b18b903c605b8479055e03c45d181030ff21e740eb80d9181e07fc62c8c7909d60bba0ffd2af282607e49b78be083af02dc3998c5f02061fcc42b80f11746314423c82af141202dc25f931103fe3184997867303ae31620ffcc5101e22e8c2fe8272820703c45d18c5108f2040c63081ff18be17f409286af04e713b462186bb0b0d07fe23c810318c20b8c6078c51016e1ccc25f84eb03fe3162081c0f108f21a342df810283ff2154ac08c5708221f9a081c12518a203c45d1868d08f20abc50480b718be188c08181d789d2310c587860300ae166c7af927904921d9c42f410398be11e409284bf01e22e8c62882af18b219cc997885d1096075c9b18c570c5a040a0ebc0f118be31445d180b702fa033c072848108ca03545f04125816e1cca078c0b70e6611e41758c61161e0b7c62882af141202dc0be84bf01e2307c3c28c5717c218c406481250ed21e1c43081d7188613a455184851875075e323822300ae166c0eb86a10bde17fc010825d03f21e34139412582fa02dc0788c1f18ae12fc23c82df181e31443cf885518b213a423e40f188f2049425f82eb18c20b7c6078675161e31441578c5f03fe218442b879f0f2a11f42748c5901e2560442a92af276a104462b81f916da1f7c147872a88fb310c50483ff187511e605b846e882b05dc50b43f38aee1f6a115c5e31211050e0688622823b10e40a1869f04561c7207ac4e50b76070c0e78f36817b50549cd40b781c202f40e280b7023a02f40fa801b01ea09aa1d2c41504f903d660192d4817b02dc07a80bd051e163207ac0f501c226143ed81f6865b05ec0a740f5820a02f407a862301c2006c32888df157a02dc60180d702fa0dc41968b4d265a043c1d283f32292046a1f9d22f06b649621d2c0e1020a02f407a801b0ca2237c55e80d702fa)) (q (ReplayFast.packedGroup 6 0x10d449a816504fa36d403f806b0d76006c0cb855b0a52164c23dc52708f5164e26f807f02ca057c35d850d00360384233859309f2166413a8819003d16668cf83611729164e0ac943304ea188c47d8477121d156e03f8081036a10d4211836111fd143638484ba81db172421184f501da122225dd21d09bd0eb647f914906ba13d21cad22522e250d480e43218ab60982164c42306c623fa161d2d90c1e2d3a110c01b097503e605b822080bb03a433a82c309b61bcc241850d00ba0e5440588071012014c3f487950e764e4c6a781f9088a4dbc07c8ae882f7286c4e88a17143a284c164817b09221344ab9430b875a1bbc18587a9101e2e5c2c38321142e05ecaa58a128b0f161c6364321897e033c34683210d46253405b817d18f207c40f443218642321c2648c96864317ec455952d19090bf62c98ca282e705cc1904207840e10a40fb41e185fa07822b2c429050a14262568a00840f103c066820708522ffc2e292d489730a1458144a1869e15949cd4285881e033421485eb050a27641038429279e4b52214cc25081f1a1420784290b3210341fb95ed27c62a4a214cbf1081e02ec5548685085212e4039938d0f521cbc25044b991d22dda250c62913ed02ee20780b702fa166405d812508f212fc1579353087b120432d40bb8b321a1400d80bb094219a205dc04d0b3205f420786f50d0a006c43a8071007210f400f84bf01760abc5db44a197f61282214c40f03e212e4af6440f881e2dac2d181f11879103e61f868500e6103c07885b30b761be45f884290943100c5f24429816e13a463c843d09a21192207c5a3187a103c3828599243a1422207cc3b0b4630f42148c39081e2d84284440f8d0a100c5f285a3187a006c2848b9706ee16e49be8cc7078e103c3f7852688532a445f88685187e1bbc21489f70dce12840a3865525d116ee61c868500e630fc07881790df216cc5f88ab90ce610f423c82af1f0a119221ec68502f2006c026840317ca1b04240843c8b67168c61e887505d70bac48045a38d0a103461d44b98d0a10342cc44a18fb2014c424441585060cb60fa8796829f053c1968414885305c40bb8a9087030e0411243e394c6080a1c7cdbd00d50e0659385dc869328c455b43358a8e254a117c6890812102c60042258a0e2f72109c67b044a0164122822f20d5050e07380df070104e64ca8a01143a050c50a40e781ce166c09c83370d764a842908525069215dc335849b0426005496a834f00360f8c5238377085210dc4c489d8842719ac24d857700364b541a789da8273039c2cd83370d764a8429085250d6215dc335849b02724b54523837708521f7c19141398d760cd496a40e781ce02dc94a833701c23072073d2a10702126c216859b0036191c19b86bb0d62148429283910aee20041a781390b6612e419192d513b611f4250820d0426276463b838f0dca422c8e68b2f01cd12862cd86b106464b5425085a28b6715dc0af83e325a904e61c083370a4a4a8406c813902be1e1448441398b36126c19b8521069e15dc35d813908fa4b522a8c5510bad168e07a8944873715441cd459b8702126c4ae92a10aee1aec19b83bb1491164e61d8a1719422ec4ade8c908b1b043c24e848a8b0f0fec9a9456d834a07522adc25d191e23c4302411193c204440e78728891317a4244868e8a8b164c315453787ae2072296d2a12a31147e4cd87a510961a0a280c0e10cd513fe01d806682d305a417844d988ea196433c448f97aa0c3a153c87b211d09be0e7887f01a708fc1138fe8817f098412e82d928dd025e06b80dd01c207dc96a801b0102245c59b4093816e1e040498447017e025c07080d3002a1e143bb80dd01ae1b8c1534093816e037406b86e30f0a1ddc13780bf0126025c07080d309b21e049a082b900321c0c992848f09f725b442644d9a682058a153c5c70be61dec1a7884d091e17040dd9325054d123e2a78b510fb9113626c844d09fd0ffe24783fe89d728dc01f95e289cb071c39e44c38986016226ec0230b65131617088f6896b121425a8a390816321a25ac485081a101c5094485947633d42048c8888bf285c50e84c51429094605b82508727128c155438b8aba22ca18ec88506390d5e28f8bea86871c0c4a441d7912e01f438181d725aa28bc27686b5279d075e19484ed03ad0ca69f184de811f023c6334273893627d20c7c49909bd060e06580a281571c2c13940118a02475a006c0290e6e02ac00680af08b2538c3aa80a5065253c4008818f03062ad422c842d08be119c25a88bb21b242dc3f183570ab60d0c1c990bc831f1d54a78818f0e6e02bc22190c3005243141c583610b9e2014827438b875243120c7c0110eaa53c401487370156021c006848529c652e4444845f031e41e483b90710a8a1e241ab855b068641cc00387af102e0e7483d418f80221cdc01480ab010e17840ab818f076e094c1c584a981c60dce1b8801e80231cdc057802908b2113c22180ab010e1d54a7890cf090a42fc507849f21921e2485c90cb002243341ce837325521ebca2e4393800e1ebc1c98816890b115405741a3845209940d1878b051111f61de83dc88cb306c1ffc8a7081231d21f5c2eb09da085a1a9cca30922323218dd469081622420cbc31b06a650b423183750b72006c4ed81972bce20741f5821f16fe) (q (ReplayFast.packedGroup 6 0x309402880490d32181c3a987b700da3c94793848902e64a84a2e8f1e82e702941118f2904c6194c2a88f2080db014434c80490c0e1d343898027184a02b415785c9040215742b785390cb205cc1298fa51f3201b40b1c0db01c609dc14c816302dd05ce11186070e964a4c3ba87530e6a1d443c7874d0e2617242ae856f0cae01e4052825d1e924a840b9420180a21a6402486070ea61cd40138c25015a23fc7d08201014a088c12982770532098c0b18f8f0dae368c7ca420180a21a6402486070ea21e3c3a987350e961dd401380a5044602b4157825d254205cc7a38f790112538c1329329067a190410041738c0e1d3438987510f1e1d4c3db87350e961dd494980270b9215742b7865700f251747a14079804e0224a7182650eb21794100828700f205443d0817284b7260401381cf0c0e1d2c3a987510eea1cd43db878f050a460c12d9108850b073c14286fd21fd0a160e780270b922aac12d836122e1096e04494e304ca014c1008287241a27a211dc0ad04a6088c02880490476009c058844f2542260430387510f1e0a240e7828521fe096c91242899e3e3de47a1825b8cb24ca211dc5c904761a647738eeb1dee15741328659051215bc3c78826847717240e780231f8a08ec82140b1804e096c0e78285286a022488487470162099428992fe850b1724873823b2305096e01385c90d32517c0448f1b1e8e08ee2ae86590669089605b8d38843f0c8413a4217a5422452103d0b31f02073c91841c7830223e20b2c29925b604ee14c813a815b309421980510092153c33c80ad085209d41b2850301b6038c070837104b2098457982771b6a1b5ca6c9374815b24d4028850d116e21942ab405180a202b400c804901f230940b281c7047610cc49e825b070209842dc8dbd28ea085c03341658b4e51ac1e08744815b309402481f503e202b44668afb040d02b602884f703ea376c0268049015a01bc27f865f0f8a2e5c2968797284e08842148415145a05943108bf51169059654083ef14f902b60f894a9044a11ec0f894a9044a16e4082805109ee07d46ed80f90092006c03286c1243a11f43e29403172e0ad43ed8db5254251f404382750b22088c29d853d08ca14fc2b892110016133c5438653059d014661281f5015a019c037865f00761f141c8805101f2012449a87972a460a1413a9427043e1c841118b4b069614846da932128e2218c46c81c30c7e10640ed40ad83ea01240b294a9026a07c411285b9015a0b163ed8428844b05f400d84df03d32fec19c40ad843e02b40be801b17f60f0c0b783d703d105960be81f500a203e40248165044a084c12dc27510060652112c5550132096c103c7db04e9059602481f517b6081c07c825900a21b0c07c8465083a0d84259892b0886492a028c0f90092169c01e946b03ea32dc57d85230b1e24d41e187db1b6a4e6c09a882304e901260248051015b11ec26f405180920144a5480ad0e0a07c490e893b0dae1c1490e8b97126a2234a91940b0b1902b60248051295207d40268165015a1b5c01d807103e2019c0dc8083026a487463794030dda03c455c88c308bd03c6038804d0522102446180f082cf11f410f40ad80920144a5481f501f2006c36080670b4e197c0f887c5172e0bd45ed82f1009a0ab412980ad078216c42288ba6815b501463784a5015a260c53084092ac22de4461416580a207d4024801b0b6a059436080670b4e0bc401f868682cb148c024805101b6038c01d8067026a07c40f483371621014602480f90036138c0798745007a0f6457d946b02fa250c65b81f107820b14274830f12fe148c3ed818d104611dc2f689e6809323ec0248b9500a207c440e835b074e0d9421f922d039e3dfa024c0510092241c0fa81f1103a24d421f88b707d2122a024c051172a233c02483910b9221a2028c8fb00a205665a587da80a307d45a5805102b20fa42458b971b6a05942c680e1009201442338303129a4acc279831d2542222a0b2c12b169a0894a13879706ae40dc0b38c8682b32d2c02881130916036c07180e108ea2e5453283e30e0a18ec1b092a1120d044e1b28b948093137c089815911f612640f8804927cd044e26f851f0a1a044c07084e10915044e2868051003623ec0898517069e14ac1a3815d02ca20fc19f80491ea50d1e1b88cb68227137c00d80cf068e039425486bb28fa044c7a9852f011e13c4261405188261aec47d84130a1a05f400d894303e21f1c7a98051067f1b5c470833f0915104e47d84750ab6148c19b84128ab705f49ba88f30dae2384245810f01b21922209c41311f5147e40e88fa87d31204270857b0036043c55b83e9126a502a1f4c8fb16960fa40f889351b6a1f1c9cd84990642248c1a643e9969636d417a83e889c3120400d80d701ba03e447d837112e2043c49a932081db03b447f447b8b720e3a028c1650a1a137c00d893500a2120423d833e80a324d40b284df010216e42e9870d04fa36d45cb807f00d6056435d850d086a138425f83fb199631b46218a23199a2fcc0cb8177059a18bc141851f07ae213c24588fb0bde4ff402880e1191e123a270c4df0b72174c3868435126a059413e8db5172e01fc035850d0ab60abc270941f08ea153c281852b085220742c9834e8ab7137c2dc85d30e1a156c2c38c328ab7137c2dc85d30e1a) (ReplayFast.packedGroup 6 0x47b42338a5a813700648ee80131ed20eac057873d213a00ac8fd8679079a0f1c4c680b11466065c0cf8443015247b418d84670fc6026c07d91308163004c8fd801923ba3da40ce909c815f00648ee80131ed2427404f819d23f5027e00c80b0802747ec009801923ba42741d4892b28d6169c048873d017202bc8fe844308aa113c8f691f523de1784274812d02460cc40ab85ed03ca1f0a00fc06b0b4d004e00c91dd213a004c0768a33032e00ec070801f0e7a038c8c880a3090e4b5405a91ed08ce14a404f40eda13a00648ee94eb0ea61edc015930323f502e68c8873d0032477422c80c5213902c60708a32815f03148c840ad8036169c1c940a3806a01fe017843517162c7c20189a8806b2ffc0ac8b4b03ea00bc49a8db50bba1f1401a842918420c0201ac06b0cbe032c00a8b9703e207d400d807f017202b4178892712ae083415680a3006a149c9f340ad80d6197c03f85c904b208340468019035101fe03585c905ea111c2e381a880d701fc0ac805b80d607d402d80ad005e1992056cbff00ff00bc2ee805b00fe16e40fa80b1058901fe02d802f03ea01ac28684291716146a02dc02f03ea02dc00d89350bba16e43ed807f08de135c15784bf00b6184c44a80b10d76065a02dc02f00b601ac0fa802f0bba16e46da80b700fe11bc17787db15c6006c2e483910f8a005408d86230e32424401b8f5f08ee0f5c88d83e680ff01ac01781f50bba16e43ed8ae3243a1bb46da8b97016e006c0268dbd071e20fc9b9866900e201fc078811b0c4608f409a91d080ff26a44618b0280d700bc035807f00b710d435d805a80ff02b41c88bdb005e25e4035848b01b6177405b8d550036057c03f801f07d62e5c1089373015e02c458e8b1f1606254459240b1998e16e40cb816707760492057c08717b600bc4bc806b09162e5c2ee8081016e01641e78223020a172429483d70366119c3ef820d0efa23bc29f8199211e42146959056815b2f6c017897900d6122c03cc0db0cd101ae01785dd0b7205f405b8bdb1aaa006c2148b8b00d615ec9f0875d0cce0f12035c02f17b63554214806b08122dfc2ef406b805e2f6c6aa8b7f15e1016e275806b2bc500be0888709243a01e4056805111fe00bc06d80e301d900be056807900a223fc0888709015e00bc02d8165009201b411f815918ca19ac48280b1089e4a845d79225039e22c2057c07900a223fc0888709243a02b405b80e101ae03743358141037602bc0d881f305d900be028811102b201e410390510ac200bc47f8709243a191c05680491f7207c40d1843f02e6041c3354111984a0444070804900a202b403c80e311fe036c00d81f503e20c3c01a8c8f04e905ce83c8f47039e460a088c1f500f202b4028804911fe07c40b980d701ba04442e0814127bd05ce0288079120a01240fa842902e612542498c1a82e7014403c8905009207d4214817302fa063c78983ff264d063e03c80510092016c036823f13b905ce2bd807900a223fc0f887c70036259400a818f0f8a509a03cc17303ba070403c8051009207d40f88c25043e044600d80d701ba0dc42e0846512e2148c19b811082e70704024805103ba07d40b9842883bb01e402882010116014407081dd0402108c0e4804903822bd402d82430ca6014403c81dd11ea172422c9473256e08c43da87b1103e1c4c22d860a840303840e08079009207d40f88c25043d07760ee81e381b6038c1b8891d196d077635d80e101c612040e08079015a0abc02880490b923094580848903921574045865315ea090c2b7805b03ea208441592a90f260a2c19b825d03920e44292829b08ca115c22280f5121a4d4c0f180a10bda30a4993849f184d070603c83f283770dc40579375060a06ea076c1f1015f0dc4041887680f302b40fa80af00f2035c06e822503ba36d203cc0af015a01e438480ed020f094c0b240ed80f214341c88051015a00840ac8647003607c405780350f8e07d402485c901da088c02d853110fa2604287882910561edc3c9832f073103b607681d70b7d03b617a92a10d5e0f2a03cc0af03ea3094024807904e900d614f816101b6038c25481dd0b820c3c4a383410a460a6401a40af81da038405740ed83ea01240768107085103b6028914925420b22057c1f500a201249508025084602bc1b08428815f01442868159072203b203cc0ad03e2095c129801b02c201e406d80e30952170418780a30a4602ba03cc0ad03e21f1c0fa80490852309412b805b0af64a84232887d04ce2d2c2388b43124612641a6405b815a014400d805b00f2094c12b823b039229cc06d80e303ba29941b8834103e232dc21f81b510ee148c21b80af85c251c203cc05b184a01440578079039102be02480af00a2006c07080d701ba02e433581f5003e10a41b8817386ca4522057c05b00a2006c47f806d01ae037405c837280db3bdc0e7904280b7309411180ad00a20124052806d039e016c47f807904a608ec8c180892542260412d945e80f307c4190405b80da073c0e08027014a309411180490b92151c02d80370ca614e42a8855d220a098c871405b80920a5c3a687130ea21e3c3a987350e961dd4949854700da073c0528c25044602b415785c904a608ec0b9855d0ade195c03c92a104b645c4057805b03b505ce0e790e7286a4a8412d406d804e))))) (q (q (q (ReplayFast.packedGroup 6 0x2672060c07d27bd006e00d80c0816b006c05a41a3803610c20cfc01b0a89067600d84a88157006c055419b803610920ccc01b12f5063e00d86c08203006c08041898036304a0c2c01b0c2905ee00d896282f3006c4be41758036128a0b3c01b1311059600d84bc82b3006c601414f80362a220a4c01b0fa1050600d86d8827f006c493412d80361a52095c01b0e35048e00d85268243006c4b540058036001208dc01b1231046600d88fc822b006c437401180224242088d1b50b9e46da069c87f01a60a9a083d02109620d541b1902281f7328c61d8247192d03c602784ad081a09fc5f540ed8b2a02ea06cc39d06c6529a05dc02d009d027e0158085875222a2037c35f1079016e11a916280af016c02b870500de0f0490e8b97111a065c016405b80ae13b419440579b6a1c1490e8dd10b6e00b4950834d032d00b60f8805b01da00b407882af013e036405d8307085203ec3d4872f101e12ec3828111020e05dc08a8b73163e31b4039805701090456088810702ee37543264111943a31cc2018ca2813f02ec06c830708520abc07d87a10ed6027c4de89a9020e2874382842f243a14d4aee8a10820f1a340bd409f81b203c405d830708520abc07d87a10ed61e944258107022204545ee82ef07460b0404f411581b21c142178db5243a2b5c2ee8195174e17bc16a868311d603541ab411182fa02dc00d83530e0a13b490e8733024207a2083c17d016e03c415780bb020e10f45d8868d01760364183842901f61e8c41b87a510960bf4505830b029d041e06c83070d1a05dc0788b97017610a415780fb0f52203c6ea8107257a027c9b98ba6820f02ec06c830708520abc07d87a9101e03c46ea868d05de142c0838ba705823212083c68d055e55ac12340f1817603641838429143627744e38ca905de509c650840318e20b0464d956b2a5900b6076805b017603641838429055e03ec3d4873f101e1e943bf82f505da1c1490e84bb0176036418384290256509c0ca8ba7033617f4054814b163e325c12784e703f200b2076c0ed00a203c207dc99b061205dc50d40f181da013405d80d9060e10a44d48b2315a21bec03988c281db016c05d80d9060e10a42e480ed0a9e2b6c59180f100263d3483f9193222e008c46980330b021d2c1f3859f254a0ee42fd82d3035903c656d83071196247c158842f15ed03b63e3847901b20c1c02d891f017610a42e48f4d20fe464c8c587d30b15016e01780bb00b603644d480ed0dea02ec183842906221ea4407898d163e25e40ba40ed81e203b40f880bb01b20c1c214801b01f62c7c5528a5d1942285c5b9882d00e61e840a88c171b6a240c26240fb8e0a02ec06c830708524aec3d4880f243a509c095814b174d03c617580ed805e2c9206cc1f5160607d405d8429009102ee5ed80ba813f027c64b80d9190d02ee03580ba81b3132465140bb817607d446580d90e12253417a80130f0a24d43368481180e4d4c50b8c87163e2fac552827f00a6150c3f68f4c81b31c2490e832c8177228c3ed405d830a06240e9404f8176121464f80d900ba30f40278ca703ae2a9c599848304e6324a027c0d9193e017461e92bb0f4620dc3d4879f0e7e203c3d287e501764b545178a19090a100c380801b09a22f34240848319261f9c2088349154e03b40788bb30152180c0a481170d4211742be8053009e152a02ecc9f143205e405d84850f02041c0858111055e324c55384d301f6329c5e6805d1012306439d830d176623b408c40fb993e12140888aa709a602ec0858c931432036449c933918322c843c288ed17662fb498d93992b45036664f80bb090a03ec06c80b703ae306465384d1022230f415b92d526a612042418a3107aa1cac6494111890a02ec0eb8ca709a2036460c8675143205e43c0962b020e0abcae38bb281f7327c50c81790176121455380fb0216324c0888bb326720c34653805d183104462428aa70152041c05d8781055e121455384d3143205e40f78b2111da2dd408b80730e721cec0a888091832552c49c8ca682171c2c52f410781761c2c242848109060c9464940fb993e121455384d3143205e405d8c3d0e0228bc96a80ed26a649fc24084830f52324c3cf80cf01e22ecc13f8d7317d903c600d80bb0fce149c208828f022a329c94184a7193103b6ae48c3c8177121465280bb154e03b461e8c9f09224db44a240ed890a329405d8aa7193e052c406872d143207bc5908b7500e618a205dcca5090a286464f817909220fdc63e80bb01e230bc0768ca729862fb2078cc9f090a315426884c107f6329c9d98c98817702ec6538c2f01da103a05dc485194a327c2488a1909a202ec15789f126a619d461e82db183102ee2428c9f143205e46528dd5101a1cb407680bb038a036c23c8669009a4e72076c17d016e03345bf80e48173508c17180d10d7102d638187fd0d622004b248293114102c62e78566815f4a841e3409f8a0a289204dc995081a2a9a009d1fb0032477484e80131ed206748c8809b0026027c09f867923f600648ee8f69213a121c25780b0813700648ee80131ed20eac04d83ed213a47ec33c80af0e7a042c05a84af1b0e02c605891e6816b00648ee80131ed20eac057809b07da1cf4054808e816300648ee80131ed20eac84e8a33032e027c39e80b9232208fc8fe8db70886) (ReplayFast.packedGroup 6 0x17643a792d70d760e4419b852502ae148c950854901c6166c0cd80a50142108412e95630a224dd447d40b58b9e04442578f5a814b1aec1c887ef254215240ce83df223623ec1ed85a0813f13541d380ba811f038402c92a10a92027ca3c80db0b36029426a9087088a12142c68935011d029612580a5236212bc7aa40a584961d5a04fd2a101c2016c95081450b9e12141f989350b1a036c047c0a308fd016e4a78058800f001c8db91d3211e151c02d92a1006e011c35d83bb01c2023c04ec24b00b1023e070838300b21e64210405b800e46dc84791d309160d94016808f00b24a840a1856302ce1afc01b87c900b62772047d1d309160d941d992a1006d001e8e9800709160d9401692a10cd61f242f54007a54200dc070908f00b2092c01385d90e961d4c0038735011e46b43f786bd2381023e8e9835b0fd643ca03ec5410d9645b203bc457046101d62e783e680e3000c33540558e06013c4ec921d0329013e02a95d10006200438182030c6a1ac42cd95ef025622f4017801d07c601c402780770b21013e02780030d62166caf788bd005e191c03880b50846022c47f84f5088250344864071803a0b9c001809702c60972027c481009e01564a281791b69013e017801d05ce075c24287cb081a007415780030e0612143e58a0508024d4c047821505bd008600186b0803b0d0c001c01d1b6a000a00ec6170c2204f4001c0030cc208b2001c9850c32184430b862702364c9403e800300ce169c47140038c2e0cdc6da8003079a28ba001c6110c2e093c00186a50d5e1864381890b04f2080c1a086370f02166c27d8b9f009e03c493840038d5e184430b800304da04f44c340038d5e1e0430b86a50e06080c08d85790c6e0d0413c86af003a184430c807d0d1a000c02a8071013a163c3d98a070b3609c42d38267004207342cf8961134501c630c807d0571015630c86a50e06080c31b800300fa0d0413c81370d5e01d41548a4505f2029425f801d01ba047c0388a2b0906027c0bb8a6d1712273c5c8820b019203a4273871f124a1ce402a409f803a186403e825b081a36d453b400380fa0aec001407582aa05740af811f01c9000e30b86a50e06080c08d8637068209e4357801d0c22186403e82b9013a06942c781b10f66000c1688a9700ea4d040ae81550126039203ac21d0cbe140c2418a98800726345678cd1134e29bc5738b0b161a01cc06480eb000607843fa8344803b186403e8263050601d415d8a9505a2007203ac0750d5e185c093870301de080c08d85790c32098c1a0863704f201f400981192326166c8c4907f01e6027a08cc59b09f61a6a03ac617024e1c0c07782030c32098c1a086370c6a09e4141861100fa1adc1578017023201d434d896d066e1d7a03ac0a52686067c03a827f13ca2fe42068935090901d60bb8a05152a2f7c6268c51189e09dc17d80c901d61ce438f8075081a311c90e84848233185c09380ef06821c0c10186350c6e1adc00b81190c224d0c0cf811b0af208cc8e6915f239e46f42a0848b2116062c19b919e8317176c18f818b06c60e343d787f7102908ce03e81270e0603bc101863706821ffc4b692a11535046603e8283024e1c0c07782030c6e0d0435b80170916185c02c8119140e09d4119915f22b60a14230896d22b10a166758ce9098e2ac213ac6370c6a422c3ff8337069e2a6a08cc07d024e1c0c07782030c6e184430b8275160e023c98b9297075d03be3088617027a046407742838c322bf43ad42758c6e0df408d424f827a36d2093c619024e2f1412781278cfe098c30c807d024e09d44fe427798a2313c6e58a94824f098c03e8177024e1e543d08b97090a1f2c9c1840d1409049e093826383ea12d2093c67d0cfe19c430c807d04c627f46068c4f024e4abc66e8bde84c701f4352867d0cfe1a9c30c8b97090a1f2c3ad826304eb0ac41638a8a84c7004c13185cf23ed098e20682de824f049ca098ab284b7263c90689cc849f186444d40bd819a02f20cec0db0339091e05b86428477075c24e412d816e04b2060c0c10ef504de04a8136846b2abc4644151857e0542118c54d0e2e0ccc9c5422f8392116404541c187fa101c0e04225954a014c50b417790f21f340bb85d4843f10b455a4211881a2872103c6f70ba1080630682491f6907e62d78ca3182e1bc468d41f396e610344de41e9846e27620efc893184623020eec9911106497c32a9250808b011436b41c18812267a0ddc40d098e285200dc5c3003506ce00c9092835b00ec02383c881e303c4327822f080e09fc50440f1881603c20a2d1cd23aa01648df8145211906a692b90cd2072107c883414b85b60ba40a583910c461dec32381ef0e1606dc24488ff024a04cc27480212542108c085838b0d16085a0a5c0b7252e00940f782e905b61dec0db88ff084602c4244406380c606b4428881313de06a452b8a5103661be4317865d147e56ec0a589df05ca2682031ca0d035a21444f781a914ae0abc5288a1d092a4af40318507097e0fec52a921d28060a420d6c9ef03520abc3d581ad141a1eb452841b3892228fa0d6ca5103ea29542038a1c8353295c140828313be28340d48a5705ca26844098a51029628fa0d4c28113be0b644ff82e5134203a40fa8a5513720abc0d481ef139106a63ce8773034e57540ef417782ee)) (q (ReplayFast.packedGroup 6 0x497422b846480472e5c02f401f80d6015c00591d30032004c0fa801f22a206fc2e3808d17b60a341079319254a1d2c2ba853f0c3e0e6a005c5c900fe0e4400c857f001600bca27400b8b9201fc1c88019005a004c2c5854d004608fc113824100624bb441a875529d6002c7d18ef71e8e012c7bc400b848208fc019800b2542406a019c223025e015c4c540318b9201fc1c8801900460904113823f044600b4009858b038600c488888ff1faa454c0fa80170e9100c6018806d1f4621047a34031955e01ec7f34023844600b4009858b1eb6008c0e1912100f62abc54740238a9a4bb40118834805b15fc2a681cd25da513c41a823900471d54a758034803301fc1c885c9005a004c01181cd006200cc00c91b51f0e08e41f3872303e2064c2bc9145036e06e4349937501fe48fc58a8b97055100660198023005a004c03f83910b922efc00c82391eb62d6c8904019977e00b40098023039a01fc1c885c9289e064c2c0869700320eec8a64033805a004c01181cd03ea01fc1c885c900ae00cc5df83bd007e00645cb80670b020ec4a274033805a004c01181cd0a9a46d42ba874f25ae0142018c02d0026008c0e6854d00fe0e442e48047236a409c11c8575004e513c3a9874f0a2a15e439292d7228a0144009807f07223e1c018841a804700b4009807f0722474c91e8239177e45440df8023208651243a98725006631a47d04033a8921d3c96b807f07220ef41df804926964972011c0231f4200fc0524023977e45440df91d3047201fc1c88023006606442f38753021a1edc92e83bb2c0a0184912402d80fe0e4402d91d3247a2efc8a8806f07760ef492e893511fe3e840198075208600b496894690736089c0259182805b07d48e988b7005a102406b827d15e101d611f89d280df016c91e91d300fe0e44912806f208608fc06294b708aa113c221845924ba495c925926309560dbc0cb406f80b64894b02923d177e01fc03a88ff1f4253ac3a987b700c301bc070925680b701fc1c885c900b62efc023806100ea23fc00c87430b0220d41f3875529d63de203ac3bf058500665df913b00fe0e4400c4061808e07d45df807f072217241dd83bd126a2e5c47f80610b02453479c802327de14743a7915325ae012c12b85110d1a4d52030c1f500fe0e442e483e7289e3d6c11188b727361992023cbbf00fe0e442e4804707760ef447f80610b020f9ca278f5b047e3bda030c8ff229a3f5479c810900d62632023cbbf0a9a01fc1c885c9008e0efc47f802522da1d3c96b94cf2276006600c94a6808f01fc1c885c9008e070c36691211faa44ec11f833c808f15340308743106a1d54a75804680c344848a68fd5074244ea02dc54d236a016c0e781c31f0e45140f89465155e0a3414c902712b645e4303874b0eea2d1c132910280b746d42a6807f0722172402d9027047e009c303944f0a2a1d2c28c8579228a1dd40f8955f036e08148bc405b80b648e403f83910b9204cc0f88b9703ea017c7c383e70af216048a288f32ada09aa02fc0570f3608d202dc05b204e07d425f807f172e0f2402b94a90469016e8da854d00fe0e442e4823f004e181ca2785150ea615e48a2872500fe0e446058f8702120184018c031196d014603f83910b92533c97685a10aa615e402883bf18164512028cc0b22990126912898100fe0e442e494cf25da44ec5df9208808f53ec80d40438086020a01ac007006a468402380bb0b9e468a023c049210216c496a80db145e468c4838b17039a13fc8c486690a6e337a01ac007128a00b400cc0a3032d001e003803500b601446ed86bb00a2122c1c883bb00320d9424a8493211a1f04047401980a20eec1c892a109161fc40ef81dd27de13bc3a891d5103e1124023815b018e01648b0825100310146028805f252e0144057805f89161fc40ef8b9b039e01d2028c6bb00be01ac32f87c500a2177202fc6bb0782191c24592d5056a063c02f92a1069e077403b92d50eba36f40af8123096e05249ac838680ef1b746e882210645017e1ee86e12816043a02dc00700b6122c02f811100fa46d202fc0071bb61aec02f807707220eec05d808f89160d945ca8f5b239a008c28e92a123a9017e03b854d091617242e78d25172a3d6c35d83bb165e142c047840b00be2eec0a18a4e811f122c597850b024a25340108ca080ef01dc245405b8916016c03bc4d500fa423202dc48b00b601dc0478b9480ef016c95081c3091619ac03b808f8b9e01f61b280ba80ef4754890807728d5016e245805b00ea3d6c95091d50cd61aec03bc3c11976473203ac54d09b9016e2e78365014e4f5201ac07500fa00d484686bb07220ef41dd8f5b239a011c0708058808f1a441258076806b01f42e78047254202ec35d835b07220ef41dd808f01c21fbc092838300b2016c04385830f7e00d40e081092115023e1d38f512352073c2d2407da54247542e780bb0d760d6c1de83bb235e3d7c8e880e1006a049402c8109038101d6950808f23aa173c03a91af06b602ea03ad2a12122038402c91b900ea3d7ca3c91d10a66006435d803b004e47543f7803501c6036c03e92d500220f844398299091d01d61cb857f00ea4752047c08f0d761fbc07092a1013e0f240d680a1014b01ac03340a1a5aa0f7c050825d03d1027ea3c87ef013e038402c824b016a) (q (ReplayFast.packedGroup 6 0x7bc0228313003a1c2c00081b5061e0bfc1f2804109fa0dd200ac0150cbe05a40ff400580d20074b15804504a60b64001870b000213cc04e8005002a03f40c1865f02d2042c1528216813b00740008131130a062427f9269042d001600e962b00d2000c27c84f30c361c2c0858383000a52e41bf816511a211cc3b785290dad01a600e870b000220040348140808b0074000804501f204d408880f109fe00ec09586630cc22b540cb809d00fa126c21340f1808a00744c2878100fa01ac3758246808b0004022850306ca19e2022c54f003a010457980e1026a044412a834080830104022409d854605b2035c0f9026a04442f1865f092e1b8436e939b10cd00760008109003901260488350803b0124204806a8003007405b8103003a02740eb80f1044601f40ec80ed020a03d40be8c1f01ce260407d80012086489490887cf0e62021c92594b9006d03ee4c0910921e63f1487f80270f9e503450f9497220a44040d4855928f903d600e8103013a075c078822301da414c86b8fbb0aba435c082817d01ce26048568573001a20aa078c1d701da029c46580b70856427c8c980af847e1cf204ec70b1ad258ac0eb80ed014e1e1405b802f28da034a00ec103017600742f78003013a2614051808d16be02bc1b380c106f21294078817702721b9c20680fa81e307bc38587c708e6053c07a409d8206007400184ff2542028c959808c803b040c05d85770cd613fc00e850101a20274088802d2a8603c42e788fe813b01f407680f104c2255c31d839e803b040c33584ff017607bc00e81f301c203b4078826105b2253404e40f1814e0156070802e803b1c2c0f7836b0cd615dc00e802d00aa1624078833b0239057659b808c81e303c42ce808c823b047447d409d823e02ec2af815c805f00bc847809d23ad05760fc840d13e5056e0d381d502a21d8a0abc1c3136a070c113823f1f9104d612c8213014d03de90d8b3d214d034612e8237014d030605183770119021658f8af706d2047a015c0c5015a30bc07c809104c603046e986230c8e17cc09a80a70256021443580d301a203dc0ab82271fce3f247ee8fbf038600ac53c947d1365055e09580f701a63ebc7dc80c906c203b207bc229047e115483740d181a208a411f907681a33f941138fb6810b03046e98135014e04ac8548761047e089c06880f72032133c7e9802b0b02021207bc12b026a03440608dd301ee3f3c0e180c881ef188c21d8fe10f0a51b2068d03f159a4072062c0a701f208dc04880ad026a04ac435838904c5010e1eb8042815b30bc07c8ad502ad0246056870b01220b6416d878509fe197c992879b0b4e019c15687272b5a18ca056c09105b202b416d865f0cdd02b60c080ad01220b6405382db0cbe05d4033812109fe08dc01c83b503de0c544708ba1018902b604882d905ba188a048c0ad01ee35a436882ab012202b40f780f71ad21b441558cab15aa0344a6c8110815b02b4368884482af188c088c23d04c2029a068c70705ba19fc359811101a2508a088c67f05ba02b2067c0cf0221052603e80d5047605ea0a2c30700f9050e1c294b9089905064b68196827b191c311413782ea0ab2099c035123601640119378825f23ec11f81c8825b383405c9330825704ac35d83bd011a0f8403e412ba54213fc09582e505b604bc0538237025a1b8419b85252736086a096c4ff02560b6c172812f25421aec0538237062a023423e833b08d64e6a095c4ff0d760ef41e0808d02561d740af81fa82571b546e64127814a0b5c08d4123802a04b432f40ed81da047e65182110175046e08d84090816011a08dc05f0233101c528411182fa02dc072410d97ce02ea084c40b080e293a004c00907c21abc0844031a14e432c42383610175002635286a90d5e000c051839107760efc01882230c3a02341bc818503320504004849d021e065c28180bb108e361c7ba92012432510490d40318146000c0fe84ed077e0eec35780312c2a10141a7846d021a25e408c855703de044208ccabf12f1044605d891f0b2e25e426c81028063028c1df84e70d5e00c42a780c8821b140c06441099bba01f2005c00b0a11026e005809a81cf002c07340978016025a081c00b0bd503fe005848481e7002c23140f1801609ea077c00b0c1103a60058c4a8193002c4a240c78016264a062c00b04d102d600582a0814f002c4ec40a580160702051c00b145d028600585bc813f002c9e7408f80160fc2046c00b25a9020e0058bd880ff002c97d407d801607da03dc00b13f501de0058ac480eb002c682406f80162932036c00b133d01ae0058a5280c3002c4f5405f8016295202dc00b1389015e0058b6880a3002c616404f80162e02025c00b150501260058d0e808f002c688403380162e1a018c81d2aa100be12486c521b500b6111804f00e1008e3648034803f0fdc21c4019853a05ba005c1f5003216e43ed800b0b9202ec1b08935003e00d2005c00b003216e40fa87db126a423400fc5c9017600bc180939b1841006601785dc8017007c00588ff00320d9c0518cc70bb9002e00f801906ce01fc1e3800b0b9202ec051923103c60d6492b401f83ea01ac00f805705ea0bc4011802d04a601ac5cb8102805b002c821802700ae007c03582f517b6088c8e9807f0722498c47389670ea61edc95b92250782) (ReplayFast.packedGroup 6 0x17401c87c9017e2384076885b021e006a007c223009200740c0933903de00dc1c883c70f8e003ca5b81971246010c1a6834f25660dec08a40378446007413082d9078e4cc401b40498c8e000406440378722003c0ed822f0191003e21180c8801b14c407180e6801707bc0154009801600846ee81050042023401b80050efa002417380a7001a012432f8095001d012638382bd029a0862004c08d0012028c08292a107860f3432f8120806f1a0400485888017001401580730002191c01080530146023402480bb023e03b420682d713ae056c60b8c9701224e1c01b810d05b24c440054049800a00ac0398001020a102c20481270236013c02481510cea215c1e980fe809f1024205805302e20084048811b020a049c04680a300020284323800501fe4acc24985f9028e01d406087d716ce072c7cc808b062a127423481eb00824f9a024cc170816014201bc053278100ae01b814516da01ac0158ddd00ad00ae0a28b6d00562b4c02782d70091013e035814516da00ac4e1804f0b2a02447b58053009329a405b804880d726fc0a28b6d0056270c02782af05b60b7416c8a69170a029c569805309b602a430181170e82500202bc037170900ae064802b185e4ce46ee802d038e015c032c0a726ba033405e83a5002e197c00740578056015c016803713862e0c6178a6900a605c499c80a716c6097c4df402d8c8e0002015c02b000602dc1da8001038a191c01b82e5018500ae0008057006e00b45c289c3009e29a40b880530b2a00ac9d2405d83024d74066939b061e1b4c18b82f304a608241c1829511f6016e04588ff0ca6000202bcb6500ae102c4dd404d85ca029a022d339014d00de019805b080e26f2019c40d081202ea018d62b014d00b637b86ef006500ae26d89be805308042454021800a01f200ec07d000a032200cc493147100561a58196801f022c0e4824311f5003606880f90239002e2fc8fa4800707bc00680030a9e05fc05b864480070b6c00580010006191c0e3400b80160b94053800d11f6022c12180b70391002e172800b027a0002006c1ef014601941c8809128ca03e4095817f020a2604046800f04461e0c17282610da61b0c272813511ca00a4a37822b02b2021c059800d2422110c3dc8bbd28ba430a007c12b1302028c032809128ca03e408280ad005600540d5805918de2f1c58b808708aa0d8444f400b81d20016007800303de0004323800503b200640059149120a15ac2458653005a008400e935d01dd00760008647229224142b5848b0ca600b4010801d0446095c5398569011200c486685f5220d00c65398569000224142458653005a00dc9508030806f073c078402184a60082016c8d9006e073c0ef402181de55240a49542803b037c83a400b803200140898019000a2afc00086590caa4a84005401b83b648642b580fe8033003c0018327011a00f459b400f8002000c00c800f00d5006626c8502801f063c0514003800a000c047400b91b64362002c1ef003a001400582cd023e0acc00780bb081a028c60b84ed0171003e05d840d14b90016005801d00320004323856501761bfc3d18765000a047c04680a3166e006c2b640058002191c2b28005091602ec00785cd0002007420686470aca1bfc3d583f905ee1bdc32586cf0ce631ec0519389192d003e00c80bb0002191c2b2801d0dfe1e8c3b2805d0f4e20ec0ec820706da16b42f885f700421d2c94985ab001e06848844021800217dc2fd801d0176191c2b286ff0f461d9400c8021034a0572010c1d50b52074a00eca17140202ec1fa8a11166e020400e82cb059a0acc4ca811f13e604b40d78152803b02ec00c8a010002191c2b292bb07ea284459b81a50f4620dc3b281d501464e2400d8a152856047a00cc0ed001600640e880a300370004323856513361ea4407801b003a02e404f808c803b013400086470aca266c3d4880f00360f240bb8225003a02ec06081bb0135007605d8001081a2164509401b800212fc2768177044a216444240198146023400580ed166e0f849c4812d0032285c50a86211329006605d80ed025a000437b840d192e297455280eb27ae132c3ff400582ba000e0f280e10dae055400181e5026a02640ce400383ca01e40f781e500061de42d385230b1e06c417886ad066e0f2c05140038082506c0f383e30006163c662808c800707943bc4001803a00140228019085600842cd800310021c0c139814100010066002801d00fa0114016813f013a079400c86d715f10066002801d008a00b409f801b00fa00040f280190dae0974298818d120a0d8490d8b49214d037e8be81cf1e89006e002807d003a120400d841703da000433580712542063455f4019800a01f40f2801d005a011412b80d70cd604a406f801905e103c67a286011e450276002807d0002023e59b808e80d329442ca806e800b000400280f9013a01a416480e1229101a604e800501f20114189801d0e1600040348257014e04ec07893250cda03d431b896c81eb2a6c43e86ab044e073c0b9917d06ba45d2078c2570cc205ac18c4069813a01a2055c2d9014d0276022831301ce0072002c045062600740738005003a01a40018001021617cc1a78196802b00ec1c14005803a01a4001804505b2186cb158263000a005404e81ff09fe04841e880aa813b)))) (q (q (ReplayFast.packedGroup 5 0x1c8674013800e4332008c0070365003e003821f01a100360e2807c800f0034053800f01f2001c00780f9001a029c008803700b200d43638027048a004c05890ea8023003c07c800d014e005c193803f007a004400d80210c4a055c069401b801a003c07c8049002e0c9c01f803d0022048c2bd94a9014e006c0c0862511c2028c266844b02862f4200dc00f002e0c9c01e80f90af6012403e8039114a00d42458a670dbd004600680a7049200bc0148059006a092c8ea91b90022036200bc049001e003401d84ff0356005c589801c802f2c6c1c884ff01f200340538249018a114c01a80211a39003e00780e1002e071400e4017802e003c00680dd01ae038404b81ef00360324000870f06e2010a00dc00f01c2032400081df039e1f2200bc00f01ae03849928d7300e219ac3bb800d016e024c179842b03de161409b877b2ad9003e00680a7000e0034053800f006e11d4064400f8036012400680a7002e15ec1ea800f03020c5431288e101a6007c002812f04de071c14f8d6312da03b44d9920a803f003405380170036003c312857b07aa060447080e50196050c02480c7003d003e00b804913020094010916d0ea61edc01c8035001e008a01cc021001a029c11f866509722ffc083401780360124012800d014e4c440718039009e07bc0928017025e01040214017801a2604053916d131a1d3c96b801700b200d40548d1c802f00340f78981014e089c11f80510d1a358c00b81c701a609347e44051801a188a027c07d024a0bb417a89b102ea005cb1b401b801a26040538249005e01641258f5f039e006c75a404386260c5409d81b9036a05841958aba80371d4c3db801a800f001c950824880730e440514023806a008c68e401b804a003405382492bc6006a01bc239015d007e4d68a8e8037003405380d1049200bc1db80350b962042006c00d003e001c06e80e101ae02dc95083370a461b8c04b81c505b207bc0de801a803f028c00680d701ba02dc3718101078d00560cb80150a520d3c5d0852b0345003ead9848b06c604ca006c0a3001e00341de812b0a62007c0c083d50af623845d0808c803f04ac1de8007004201f41f0818f092e1b849cd8301003e2bc2006c00f25420074007800d03de001c13082d9038e006e02d80c8801f0e44007801d267202440648005000200b4a32801b006e248c01c81c5000613fa01cc091000a5194016818104460b94a54806709fe197c01c88e1021e0d3c0c380f704e252dc0e181070886451a01bc22303b600d436182e504a613fc1ca80f70386196489d401b800a00b40008091267206041c8822304c20b94a54806709fe) (ReplayFast.packedGroup 4 0x2a0401b8040802f00745648c05016e0ed2007c0c9001200340008647001e02ec00b80b5092a033c03b4017803a032400780bb001a071400380010bf61a340048013002e102403b807f031e00f2007c0c9000216540078015803e008a007c0c90b2a004c006c01d0192000c004800d0176102403b400d803a03240048003001710340074007803a01140648015004a001c00084950922284a003c01d0016001c06480150002191c006804d015600fc01b80630026006c2ca81a700f5009600e804500d200b45278a1700de15ac012401f8cb2009200ac0c9000e00cc00e8009038a0074026800f814a2a92003c01d0056002c0228181001e0324001800109fe036c00a8029007e00bc2a788fb00b6122401392a1000e108c132828701061e440d387b70dfa007a014c01d01c2000c27f80ab026a153c014819c802b007433c88ff015600da007c01d001600b4018898d04c600d424d818101ce011424080e109fe003c2f7808500720054959834a80570c1c00e401199c60042006c1d900190016002802a8083088c032403f83b20172003c0070ed900f6111814a8077088c09d403983b203ca01bc1d9038d00d618680a6805f07641874029841a029a013c253014d009600390d68047001c8474021800e415a00fc0071dfd006e0039060802f)) (q (ReplayFast.packedGroup 3 0x240648001001a30bc005800f0916125400c400d8012003406480010016165400a80128017007406480030002191c00280090016003400780179bba358c01b801d000613fc47d400f803a03240008647000a002400382811bba358c01b804113d2101c4f1400d8232047a005c0c90b2a1a340648001000e191c49480548013007400680c90002191c00280070012003c00580bb038a005c6178d6300ee00dc24a804109160a0402540178812011a005c01d001e0324004800d0002005c00d8c2f0015006e08f8495091a2b240678d00802f007400681c5001e032400480010c8e0014003848b081a0a0400b8c2f1ac6) (q (ReplayFast.packedGroup 2 0x3e401d83ac800700740648001001602ec24a8647000a0024003800300da0034ac7801700bd003600e8181000e03240058009000601b416880bb00020a0403080d526ba4e6c25084ff0da6004401d821700b5002e00e800b01920004323800500120034617800f038a358c01b801313e6069c0104013803a) (ReplayFast.packedGroup 1 0x9001601bc00e80c9001602ec0008009000e1254001848b050206040e28061062a03541da935d0942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32627 : (runProg 6 (evenMask 217) (s32627,get4 s32627 0) p32627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h68 h76 h84 h86 h88 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,Z7118,(R u1 Z3 1)⟩,⟨Z1256,(R (R Z4849 u72 72) u100 100),Z7736,Z1256⟩,⟨(R u40 Z2044 40),(R Z5647 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2983,(R Z6404 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z346 79),(R Z4002 u72 72),(R (R Z7228 u82 82) u92 92),(R u79 Z346 79)⟩,⟨Z1398,(R Z5123 u112 112),Z1398,Z1398⟩,⟨Z2242,(R Z5767 u100 100),Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z6583,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4438,(R (R Z7368 u83 83) u118 118),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5362 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5859 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6904 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4714 u112 112),Z7629,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1907,(R Z5503 u112 112),Z1907,Z1907⟩,⟨(R u49 Z2707 49),Z6155,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z7006 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7140,(R u1 Z40 1)⟩,⟨Z1287,(R (R Z4869 u72 72) u106 106),(R Z7764 u118 118),Z1287⟩,⟨Z2109,(R Z5680 u106 106),Z2109,Z2109⟩,⟨Z3013,Z6447,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),(R Z7247 u82 82),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z5150 u100 100) u106 106),Z1490,Z1490⟩,⟨Z2300,(R (R Z5784 u100 100) u112 112),Z2300,Z2300⟩,⟨Z3202,(R Z6620 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z705,Z4520,(R (R Z7431 u92 92) u116 116),Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z5943 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6926 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z940 u20 20),(R Z4767 u72 72),(R (R Z7649 u92 92) u116 116),(R Z940 u20 20)⟩,⟨Z1932,Z5537,Z1932,Z1932⟩,⟨Z2776,(R Z6199 u82 82),Z2776,Z2776⟩,⟨Z3614,(R (R Z7034 u116 116) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3848,Z7169,(R u65 Z232 65)⟩,⟨Z1303,(R Z4889 u72 72),(R Z7817 u118 118),Z1303⟩,⟨Z2144,(R Z5716 u100 100),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z6492 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R Z4258 u86 86),(R Z7279 u82 82),Z512⟩,⟨Z1509,Z5185,Z1509,Z1509⟩,⟨Z2349,Z5804,Z2349,Z2349⟩,⟨(R u63 Z3235 63),(R Z6679 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z723,(R Z4578 u100 100),(R Z7458 u116 116),Z723⟩,⟨Z1788,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1788,Z1788⟩,⟨(R u49 Z2542 49),Z6071,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z6960,Z3458,Z3458⟩⟩,⟨⟨Z1082,(R Z4808 u72 72),(R (R Z7676 u92 92) u118 118),Z1082⟩,⟨Z1968,(R Z5562 u112 112),Z1968,Z1968⟩,⟨(R u127 Z2849 127),(R Z6235 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3647,(R (R Z7056 u83 83) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z272,Z3878,(R Z7197 u82 82),Z272⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5079 u86 86),(R Z7851 u118 118),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2191,(R Z5749 u112 112),Z2191,Z2191⟩,⟨Z3100,Z6540,Z3100,Z3100⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4308 u86 86),(R Z7296 u83 83),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1533,(R Z5335 u86 86),Z1533,Z1533⟩,⟨Z2370,Z5831,Z2370,Z2370⟩,⟨(R u127 Z3257 127),(R Z6711 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4638,(R (R Z7575 u92 92) u116 116),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),(R Z5433 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2610 49),(R Z6108 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z6982,Z3521,Z3521⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4827 u72 72),Z7700,(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5604 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z6299,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3703,Z7101,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7123,(R u1 Z7 1)⟩,⟨Z1264,(R (R Z4855 u72 72) u112 112),(R Z7745 u116 116),Z1264⟩,⟨(R u40 Z2048 40),(R Z5653 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2988,Z6412,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4012 u72 72) u100 100),(R (R Z7233 u82 82) u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5129,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2247,(R (R Z5771 u100 100) u106 106),Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R Z6591 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4466,(R (R (R Z7395 u83 83) u116 116) u118 118),Z689⟩,⟨(R Z1627 u24 24),(R (R Z5366 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5865 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6908 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4722,(R Z7633 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1919,Z5510,Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R Z6163 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z7014 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7151,(R u1 Z44 1)⟩,⟨Z1291,(R Z4875 u72 72),Z7787,Z1291⟩,⟨(R Z2130 u106 106),(R Z5694 u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3017 u106 106),(R Z6456 u92 92),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z478,Z4134,(R Z7253 u82 82),Z478⟩,⟨Z1496,(R Z5155 u100 100),Z1496,Z1496⟩,⟨Z2319,(R Z5788 u100 100),Z2319,Z2319⟩,⟨Z3215,Z6628,Z3215,Z3215⟩⟩,⟨⟨Z709,Z4534,Z7436,Z709⟩,⟨Z1712,(R (R Z5383 u86 86) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6032,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z6931 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z1027,(R (R (R Z4789 u72 72) u86 86) u100 100),(R Z7656 u92 92),Z1027⟩,⟨(R u40 Z1936 40),(R Z5542 u100 100),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2806,(R Z6211 u82 82),Z2806,Z2806⟩,⟨Z3618,(R Z7040 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3859,(R (R Z7173 u82 82) u83 83),(R u65 Z239 65)⟩,⟨Z1307,(R Z4896 u72 72),Z7839,Z1307⟩,⟨Z2148,(R Z5728 u112 112),Z2148,Z2148⟩,⟨Z3073,Z6515,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4274 u86 86) u100 100),(R Z7283 u82 82),(R u15 Z531 15)⟩,⟨Z1513,(R Z5189 u112 112),Z1513,Z1513⟩,⟨Z2354,(R Z5811 u112 112),Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6687,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4592,(R Z7481 u118 118),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5403 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2546 49),Z6083,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R Z6969 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1086,(R Z4812 u72 72),(R (R Z7680 u92 92) u118 118),Z1086⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5571 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2859,(R Z6255 u83 83),Z2859,Z2859⟩,⟨Z3665,Z7069,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3885,(R Z7201 u82 82),(R (R Z295 u66 66) u72 72)⟩,⟨Z1349,(R Z5098 u112 112),Z1349,Z1349⟩,⟨Z2218,(R Z5755 u100 100),Z2218,Z2218⟩,⟨(R Z3120 u92 92),Z6552,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4370,(R Z7331 u83 83),(R u15 Z621 15)⟩,⟨Z1542,(R (R Z5342 u86 86) u100 100),Z1542,Z1542⟩,⟨Z2383,(R Z5838 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3261 127),Z6886,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4652 u106 106),Z7584,(R u79 Z753 79)⟩,⟨Z1885,Z5451,Z1885,Z1885⟩,⟨Z2655,Z6127,Z2655,Z2655⟩,⟨Z3533,(R Z6989 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u88 Z1165 88),(R (R Z4834 u72 72) u112 112),Z7711,(R u88 Z1165 88)⟩,⟨(R u40 Z2032 40),(R (R Z5610 u100 100) u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2955 113),Z6308,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,(R Z7105 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7127,(R u1 Z12 1)⟩,⟨Z1271,(R (R Z4860 u72 72) u100 100),(R Z7756 u116 116),Z1271⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨Z2992,Z6432,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4022 u72 72) u106 106),(R (R Z7237 u82 82) u92 92),(R u65 Z434 65)⟩,⟨Z1468,(R Z5138 u100 100),Z1468,Z1468⟩,⟨Z2254,(R (R Z5775 u100 100) u112 112),Z2254,Z2254⟩,⟨Z3194,Z6599,Z3194,Z3194⟩⟩,⟨⟨Z693,Z4482,(R Z7420 u116 116),Z693⟩,⟨(R Z1631 u24 24),(R Z5371 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z5870 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z6913 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z885 u20 20),(R Z4756 u72 72),(R (R Z7640 u92 92) u116 116),(R Z885 u20 20)⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R Z2750 u118 118),Z6168,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3586,Z7026,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R Z7161 u118 118),Z194⟩,⟨Z1295,(R Z4880 u72 72),(R (R Z7794 u116 116) u118 118),Z1295⟩,⟨Z2135,(R Z5704 u112 112),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6472 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4150 u100 100),(R Z7260 u82 82),(R Z483 u12 12)⟩,⟨Z1501,(R Z5172 u106 106),Z1501,Z1501⟩,⟨Z2330,Z5794,Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z6660,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z715,Z4550,(R Z7441 u116 116),Z715⟩,⟨Z1736,(R Z5387 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2533 113),Z6043,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z6936,Z3412,Z3412⟩⟩,⟨⟨Z1064,(R (R Z4794 u72 72) u86 86),(R Z7661 u92 92),Z1064⟩,⟨(R u40 Z1940 40),(R (R Z5547 u100 100) u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2821 63),(R Z6219 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3633,(R Z7044 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z259,Z3864,(R (R (R Z7185 u82 82) u83 83) u116 116),Z259⟩,⟨Z1320,(R (R Z4900 u72 72) u112 112),(R Z7843 u116 116),Z1320⟩,⟨Z2152,(R (R Z5734 u106 106) u112 112),Z2152,Z2152⟩,⟨Z3085,(R Z6524 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R Z4284 u86 86),(R (R Z7287 u82 82) u116 116),(R u79 Z550 79)⟩,⟨Z1517,(R (R Z5317 u86 86) u100 100),Z1517,Z1517⟩,⟨Z2360,(R Z5818 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R Z6695 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4608 u112 112),(R (R Z7486 u116 116) u118 118),(R u15 Z738 15)⟩,⟨(R Z1817 u67 67),(R Z5409 u86 86),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u49 Z2550 49),(R Z6091 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z6973 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z1096,(R (R Z4816 u72 72) u100 100),(R Z7684 u92 92),Z1096⟩,⟨(R u40 Z1978 40),(R Z5581 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6272 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z300,(R Z3911 u86 86),(R Z7218 u82 82),Z300⟩,⟨Z1363,(R Z5108 u106 106),Z1363,Z1363⟩,⟨Z2229,(R Z5759 u100 100),Z2229,Z2229⟩,⟨Z3124,(R Z6560 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4390,(R (R Z7339 u83 83) u92 92),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),(R (R Z5348 u86 86) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5845 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z6891,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4670 u106 106),(R Z7595 u118 118),(R u15 Z760 15)⟩,⟨Z1894,(R Z5467 u100 100),Z1894,Z1894⟩,⟨(R Z2670 u20 20),Z6135,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,Z6993,Z3542,Z3542⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z4838 u72 72),(R Z7725 u118 118),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2036 40),(R Z5616 u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2966,Z6328,Z2966,Z2966⟩,⟨Z3729,(R Z7109 u92 92),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,Z7133,(R u65 Z30 65)⟩,⟨Z1282,(R (R Z4865 u72 72) u100 100),(R Z7760 u116 116),Z1282⟩,⟨Z2104,(R Z5669 u100 100),Z2104,Z2104⟩,⟨Z3004,(R Z6443 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4034 u72 72) u112 112),(R Z7243 u82 82),(R u65 Z446 65)⟩,⟨Z1478,(R Z5144 u112 112),Z1478,Z1478⟩,⟨(R Z2267 u12 12),(R Z5780 u100 100),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3198,Z6612,Z3198,Z3198⟩⟩,⟨⟨Z697,Z4506,(R Z7424 u92 92),Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5375 u86 86) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z5903,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z6917 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z889,(R (R Z4761 u72 72) u106 106),(R Z7644 u92 92),Z889⟩,⟨(R u40 Z1928 40),(R Z5532 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2771,(R (R Z6188 u82 82) u92 92),Z2771,Z2771⟩,⟨Z3593,Z7030,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R Z7165 u118 118),(R u65 Z221 65)⟩,⟨Z1299,(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z7812 u116 116),Z1299⟩,⟨Z2140,(R Z5712 u100 100),Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4170,(R Z7267 u82 82),(R u76 Z488 76)⟩,⟨Z1505,(R Z5177 u106 106),Z1505,Z1505⟩,⟨Z2344,(R (R Z5798 u106 106) u112 112),Z2344,Z2344⟩,⟨(R Z3228 u118 118),(R Z6668 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z719,(R Z4568 u100 100),Z7448,Z719⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z5393 u86 86) u112 112),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u113 Z2537 113),Z6063,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z6943 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z4798 u72 72) u86 86),(R Z7666 u92 92),(R Z1072 u86 86)⟩,⟨Z1944,Z5554,Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R (R Z6227 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,(R (R Z7050 u82 82) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z264,Z3874,(R Z7191 u82 82),Z264⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5074 u86 86),(R Z7847 u116 116),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2156,(R Z5743 u112 112),Z2156,Z2156⟩,⟨Z3091,Z6532,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4298 u86 86) u112 112),(R (R Z7291 u82 82) u116 116),(R u76 Z595 76)⟩,⟨Z1527,(R Z5329 u86 86),Z1527,Z1527⟩,⟨Z2365,(R Z5822 u106 106),Z2365,Z2365⟩,⟨(R u127 Z3252 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4622 u106 106),(R Z7569 u92 92),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),(R (R Z5413 u86 86) u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2594,Z6099,Z2594,Z2594⟩,⟨Z3500,(R Z6978 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z1129,(R (R Z4822 u72 72) u112 112),Z7688,Z1129⟩,⟨Z2019,(R Z5588 u100 100),Z2019,Z2019⟩,⟨(R u49 Z2921 49),(R (R Z6284 u83 83) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3694,Z7081,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z3988 u72 72) u86 86),(R (R Z7224 u82 82) u116 116),(R u15 Z317 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5114,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2237,(R Z5763 u100 100),Z2237,Z2237⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4418,(R Z7349 u83 83),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5354 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5849 u106 106) u112 112),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3270 63),(R Z6899 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4702,(R Z7609 u116 116),(R u15 Z767 15)⟩,⟨Z1900,(R Z5484 u112 112),Z1900,Z1900⟩,⟨Z2700,Z6147,Z2700,Z2700⟩,⟨Z3560,(R Z6998 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z1235,(R (R Z4845 u72 72) u112 112),Z7729,Z1235⟩,⟨(R u40 Z2040 40),(R (R Z5634 u106 106) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2977,(R Z6343 u118 118),Z2977,Z2977⟩,⟨Z3741,(R Z7114 u92 92),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,Z7119,(R u1 Z4 1)⟩,⟨Z1259,(R Z4851 u72 72),(R Z7738 u116 116),Z1259⟩,⟨(R u40 Z2045 40),(R Z5648 u112 112),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2984,Z6407,Z2984,Z2984⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),(R Z4006 u72 72),(R (R Z7229 u82 82) u92 92),(R (R Z349 u67 67) u72 72)⟩,⟨Z1401,Z5124,Z1401,Z1401⟩,⟨Z2243,(R (R Z5768 u100 100) u106 106),Z2243,Z2243⟩,⟨(R u127 Z3163 127),Z6584,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4454 u112 112),(R (R Z7374 u83 83) u116 116),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5363 u86 86) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z811,(R Z4716 u112 112),(R (R Z7630 u116 116) u118 118),Z811⟩,⟨Z1911,(R Z5504 u112 112),Z1911,Z1911⟩,⟨(R u49 Z2712 49),Z6156,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3574,(R Z7007 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7142 u116 116),(R u1 Z41 1)⟩,⟨Z1288,(R (R Z4872 u72 72) u112 112),Z7765,Z1288⟩,⟨Z2121,(R Z5683 u112 112),Z2121,Z2121⟩,⟨(R Z3014 u106 106),Z6448,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z455,(R Z4046 u72 72),(R Z7248 u82 82),Z455⟩,⟨Z1491,(R Z5152 u100 100),Z1491,Z1491⟩,⟨Z2303,(R (R Z5785 u100 100) u112 112),Z2303,Z2303⟩,⟨Z3203,(R Z6623 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z706,Z4522,(R (R Z7432 u92 92) u118 118),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5380 u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z5947 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6927 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4785 u72 72) u86 86),(R (R Z7650 u92 92) u118 118),(R Z941 u20 20)⟩,⟨Z1933,(R Z5538 u112 112),Z1933,Z1933⟩,⟨Z2777,(R Z6200 u82 82),Z2777,Z2777⟩,⟨Z3615,(R Z7035 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3849,(R (R Z7170 u116 116) u118 118),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z4890 u72 72) u112 112),(R Z7835 u118 118),Z1304⟩,⟨Z2145,(R Z5721 u112 112),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6495,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4262 u86 86),(R (R Z7280 u82 82) u116 116),(R u15 Z524 15)⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨Z2350,Z5805,Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R Z6680 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4580 u100 100),(R Z7459 u118 118),(R u15 Z726 15)⟩,⟨Z1789,(R (R Z5400 u86 86) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2543 49),Z6072,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z6961,Z3460,Z3460⟩⟩,⟨⟨Z1083,(R (R Z4809 u72 72) u112 112),(R Z7677 u92 92),Z1083⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5567 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R Z6236 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,(R Z7057 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z273,Z3879,(R Z7198 u82 82),Z273⟩,⟨Z1341,(R (R Z5084 u86 86) u112 112),(R (R Z7852 u116 116) u118 118),Z1341⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨Z3109,Z6547,Z3109,Z3109⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4310 u86 86),(R (R Z7305 u83 83) u118 118),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1536,(R (R Z5336 u86 86) u112 112),Z1536,Z1536⟩,⟨Z2372,(R Z5832 u112 112),Z2372,Z2372⟩,⟨(R u127 Z3258 127),(R Z6712 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4642,(R (R Z7576 u92 92) u118 118),(R u79 Z750 79)⟩,⟨Z1832,(R Z5439 u112 112),Z1832,Z1832⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,Z6983,Z3527,Z3527⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z4828 u72 72) u100 100),(R Z7702 u116 116),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5605,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z6300,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,Z7102,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,Z7124,(R u1 Z8 1)⟩,⟨Z1265,(R Z4857 u72 72),(R Z7746 u118 118),Z1265⟩,⟨(R u40 Z2049 40),Z5654,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2989,Z6420,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),(R Z4014 u72 72),(R (R Z7234 u82 82) u92 92),(R u1 Z415 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5131 u106 106),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2248,(R (R Z5772 u100 100) u106 106),Z2248,Z2248⟩,⟨Z3175,(R Z6592 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4470,(R (R Z7397 u83 83) u118 118),Z690⟩,⟨(R Z1628 u24 24),(R Z5367 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u40 Z2465 40),Z5867,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3297 127),(R Z6909 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4726,(R Z7635 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1920,(R Z5511 u100 100),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z6164 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3581,Z7022,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7158,(R u1 Z45 1)⟩,⟨Z1292,(R (R Z4876 u72 72) u106 106),(R Z7788 u116 116),Z1292⟩,⟨(R Z2131 u106 106),(R Z5698 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6460 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),Z4138,(R (R Z7254 u82 82) u116 116),(R Z480 u12 12)⟩,⟨Z1497,(R Z5156 u100 100),Z1497,Z1497⟩,⟨Z2326,(R Z5789 u106 106),Z2326,Z2326⟩,⟨Z3216,Z6655,Z3216,Z3216⟩⟩,⟨⟨Z711,(R Z4538 u112 112),Z7438,Z711⟩,⟨Z1723,(R Z5384 u86 86),Z1723,Z1723⟩,⟨(R u113 Z2530 113),(R Z6035 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z6933,Z3393,Z3393⟩⟩,⟨⟨Z1038,(R (R Z4790 u72 72) u86 86),(R (R Z7657 u92 92) u116 116),Z1038⟩,⟨(R u40 Z1937 40),(R Z5543 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2808 63),(R Z6212 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,(R (R Z7041 u82 82) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z244,Z3860,(R (R Z7177 u82 82) u83 83),Z244⟩,⟨Z1308,(R Z4897 u72 72),(R (R Z7840 u116 116) u118 118),Z1308⟩,⟨Z2149,Z5730,Z2149,Z2149⟩,⟨Z3079,Z6519,Z3079,Z3079⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4276 u86 86) u100 100),(R (R Z7284 u82 82) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1514,Z5191,Z1514,Z1514⟩,⟨Z2355,(R Z5812 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z6688,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4593 u106 106),Z7482,(R u15 Z732 15)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5404 u86 86) u112 112),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u49 Z2547 49),Z6084,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z6970,Z3488,Z3488⟩⟩,⟨⟨Z1093,(R Z4813 u72 72),(R Z7681 u92 92),Z1093⟩,⟨(R Z1975 u118 118),(R Z5573 u112 112),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2860,(R Z6256 u83 83),Z2860,Z2860⟩,⟨Z3666,(R Z7070 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3886,(R (R Z7215 u82 82) u92 92),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨Z2219,(R Z5756 u100 100),Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u116 116),Z6555,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4374,(R (R Z7332 u83 83) u92 92),(R u15 Z622 15)⟩,⟨Z1545,(R Z5343 u86 86),Z1545,Z1545⟩,⟨Z2384,(R (R Z5839 u106 106) u112 112),Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z6888,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4654 u106 106),(R Z7586 u118 118),(R u79 Z754 79)⟩,⟨Z1886,(R Z5454 u100 100),Z1886,Z1886⟩,⟨Z2664,Z6128,Z2664,Z2664⟩,⟨Z3536,(R Z6990 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z1171,(R Z4835 u72 72),Z7719,Z1171⟩,⟨(R u40 Z2033 40),(R (R Z5613 u100 100) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2956 113),Z6311,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,Z7106,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7128,(R u1 Z18 1)⟩,⟨Z1273,(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z7757 u118 118),Z1273⟩,⟨Z2084,(R Z5664 u100 100),Z2084,Z2084⟩,⟨Z2995,Z6436,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),(R Z4026 u72 72),(R Z7238 u82 82),(R u65 Z437 65)⟩,⟨Z1469,Z5139,Z1469,Z1469⟩,⟨Z2256,(R Z5776 u100 100),Z2256,Z2256⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4486 u106 106),(R Z7421 u118 118),Z694⟩,⟨(R u88 Z1646 88),(R Z5372 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2511 49),(R Z5871 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R Z6914 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z886 u20 20),(R Z4757 u72 72),(R (R Z7641 u92 92) u118 118),(R Z886 u20 20)⟩,⟨(R u40 Z1925 40),Z5526,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2767,(R (R Z6172 u82 82) u83 83),Z2767,Z2767⟩,⟨Z3587,Z7027,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3814,Z7162,(R u1 Z200 1)⟩,⟨Z1296,(R Z4881 u72 72),(R Z7796 u118 118),Z1296⟩,⟨Z2137,(R Z5708 u100 100),Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z6474 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z484,Z4154,(R (R Z7262 u82 82) u116 116),Z484⟩,⟨Z1502,(R Z5173 u106 106),Z1502,Z1502⟩,⟨Z2338,Z5795,Z2338,Z2338⟩,⟨(R Z3225 u118 118),(R Z6663 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z716,(R Z4560 u100 100),(R Z7442 u118 118),Z716⟩,⟨Z1737,(R Z5388 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2534 113),Z6044,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,Z6937,Z3417,Z3417⟩⟩,⟨⟨Z1065,(R (R (R Z4795 u72 72) u86 86) u112 112),(R Z7662 u92 92),Z1065⟩,⟨Z1941,(R Z5548 u100 100),Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z6220 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z7047 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z261,Z3866,(R (R (R Z7186 u82 82) u83 83) u118 118),Z261⟩,⟨Z1321,(R Z4901 u72 72),(R Z7844 u118 118),Z1321⟩,⟨Z2153,(R Z5736 u106 106),Z2153,Z2153⟩,⟨Z3086,(R Z6527 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4286 u86 86) u106 106),(R (R Z7288 u82 82) u118 118),(R u79 Z551 79)⟩,⟨Z1518,(R (R Z5323 u86 86) u112 112),Z1518,Z1518⟩,⟨Z2361,(R (R Z5819 u106 106) u112 112),Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z6696 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4610,(R Z7487 u116 116),(R u15 Z741 15)⟩,⟨(R u40 Z1819 40),(R Z5410 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2551 49),(R Z6092 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z6974 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R Z1098 u24 24),(R Z4818 u72 72),(R (R (R Z7685 u92 92) u116 116) u118 118),(R Z1098 u24 24)⟩,⟨(R u40 Z1980 40),(R Z5582 u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6276 u83 83),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3690,Z7078,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z3978 u72 72),(R Z7219 u82 82),(R u15 Z308 15)⟩,⟨Z1364,Z5109,Z1364,Z1364⟩,⟨Z2230,(R Z5760 u100 100),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6563 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4402,(R (R (R Z7341 u83 83) u92 92) u118 118),(R u79 Z645 79)⟩,⟨(R Z1551 u86 86),(R Z5350 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5846 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3267 63),Z6896,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4678 u112 112),Z7596,(R u15 Z761 15)⟩,⟨Z1896,(R (R Z5469 u100 100) u112 112),Z1896,Z1896⟩,⟨(R Z2671 u20 20),Z6136,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,Z6995,Z3543,Z3543⟩⟩,⟨⟨(R u88 Z1217 88),(R (R Z4839 u72 72) u100 100),Z7726,(R u88 Z1217 88)⟩,⟨(R u40 Z2037 40),(R Z5621 u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2968,Z6335,Z2968,Z2968⟩,⟨Z3733,(R Z7110 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R Z7134 u116 116),(R u65 Z31 65)⟩,⟨Z1283,(R (R Z4866 u72 72) u100 100),(R Z7761 u118 118),Z1283⟩,⟨Z2105,(R Z5671 u100 100),Z2105,Z2105⟩,⟨Z3006,(R Z6444 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4036 u72 72) u112 112),(R Z7244 u82 82),(R u65 Z447 65)⟩,⟨Z1479,Z5147,Z1479,Z1479⟩,⟨(R u76 Z2278 76),(R Z5781 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3199,Z6615,Z3199,Z3199⟩⟩,⟨⟨Z702,Z4510,(R Z7426 u92 92),Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5376 u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2521 49),Z5911,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,(R Z6919 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z934,(R Z4763 u72 72),(R Z7646 u92 92),Z934⟩,⟨Z1929,Z5533,Z1929,Z1929⟩,⟨Z2773,(R Z6192 u82 82),Z2773,Z2773⟩,⟨Z3595,(R Z7031 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,Z7166,(R u65 Z225 65)⟩,⟨Z1300,(R (R Z4886 u72 72) u106 106),(R Z7813 u118 118),Z1300⟩,⟨Z2141,(R (R Z5713 u100 100) u112 112),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z6487 u92 92) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z491,(R Z4174 u112 112),(R (R Z7269 u82 82) u116 116),Z491⟩,⟨Z1506,(R Z5179 u112 112),Z1506,Z1506⟩,⟨Z2345,(R Z5799 u106 106),Z2345,Z2345⟩,⟨(R Z3229 u118 118),Z6671,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z720,(R Z4570 u100 100),(R Z7450 u116 116),Z720⟩,⟨Z1783,(R Z5395 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2538 113),Z6064,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z6944 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z1074 u86 86),(R Z4801 u72 72),(R Z7673 u92 92),(R Z1074 u86 86)⟩,⟨Z1955,(R Z5555 u112 112),Z1955,Z1955⟩,⟨(R u127 Z2841 127),(R (R Z6228 u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,(R (R Z7051 u82 82) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7192 u82 82),Z267⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5076 u86 86),(R Z7848 u118 118),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2160,Z5746,Z2160,Z2160⟩,⟨Z3093,Z6535,Z3093,Z3093⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4300 u86 86) u112 112),(R (R Z7292 u82 82) u118 118),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1529,(R (R Z5330 u86 86) u100 100),Z1529,Z1529⟩,⟨Z2367,(R Z5824 u112 112),Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4630,(R Z7572 u92 92),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),(R (R Z5414 u86 86) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2597 49),Z6100,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z6979 u92 92) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z1141,(R Z4823 u72 72),Z7692,Z1141⟩,⟨Z2022,Z5595,Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R (R Z6287 u83 83) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3696,(R Z7095 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z3990 u72 72),(R (R Z7225 u82 82) u118 118),(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),(R Z5117 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,(R (R Z5764 u100 100) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3152 127),Z6571,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R (R Z7351 u83 83) u118 118),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5356 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R Z5853 u112 112),Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z6900,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4706,Z7611,(R u15 Z768 15)⟩,⟨Z1901,Z5486,Z1901,Z1901⟩,⟨(R u49 Z2701 49),Z6148,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,(R Z6999 u118 118),Z3561,Z3561⟩⟩,⟨⟨Z1236,(R Z4846 u72 72),(R (R Z7730 u116 116) u118 118),Z1236⟩,⟨(R u40 Z2041 40),(R Z5637 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2978,(R Z6344 u118 118),Z2978,Z2978⟩,⟨Z3742,(R (R Z7115 u92 92) u116 116),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7120,(R u1 Z5 1)⟩,⟨Z1260,(R (R Z4852 u72 72) u106 106),Z7743,Z1260⟩,⟨(R u40 Z2046 40),(R Z5649 u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2986,Z6408,Z2986,Z2986⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4008 u72 72),(R (R Z7230 u82 82) u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2244,(R (R Z5769 u100 100) u106 106),Z2244,Z2244⟩,⟨(R u127 Z3164 127),Z6587,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4458,(R (R Z7386 u83 83) u118 118),Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5364 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5863 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6906 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u112 112),(R Z7631 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R Z5505 u112 112),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R Z6159 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z7012,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7144,(R u1 Z42 1)⟩,⟨Z1289,(R Z4873 u72 72),(R (R Z7766 u116 116) u118 118),Z1289⟩,⟨Z2122,Z5685,Z2122,Z2122⟩,⟨(R Z3015 u106 106),(R Z6452 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z459,(R Z4048 u72 72),(R Z7251 u82 82),Z459⟩,⟨Z1494,(R (R Z5153 u100 100) u112 112),Z1494,Z1494⟩,⟨Z2304,(R Z5786 u100 100),Z2304,Z2304⟩,⟨Z3209,(R Z6624 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z707,Z4524,(R Z7433 u92 92),Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5381 u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z5951,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R Z6929 u83 83) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z1023,(R (R Z4786 u72 72) u86 86),(R Z7651 u92 92),Z1023⟩,⟨Z1934,Z5539,Z1934,Z1934⟩,⟨Z2778,(R Z6203 u82 82),Z2778,Z2778⟩,⟨Z3616,(R Z7036 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3854,(R Z7171 u116 116),(R u65 Z237 65)⟩,⟨Z1305,(R (R Z4894 u72 72) u112 112),Z7836,Z1305⟩,⟨Z2146,Z5724,Z2146,Z2146⟩,⟨Z3068,Z6504,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R Z4266 u86 86),(R (R Z7281 u82 82) u118 118),(R u15 Z525 15)⟩,⟨Z1511,(R Z5187 u112 112),Z1511,Z1511⟩,⟨Z2351,(R Z5807 u112 112),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6683 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4586 u100 100),(R Z7465 u116 116),(R u15 Z727 15)⟩,⟨Z1791,(R (R Z5401 u86 86) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2544 49),Z6079,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z6966,Z3462,Z3462⟩⟩,⟨⟨Z1084,(R Z4810 u72 72),(R Z7678 u92 92),Z1084⟩,⟨(R Z1972 u104 104),(R (R Z5568 u106 106) u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6244 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,(R (R Z7066 u83 83) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z282,Z3880,(R (R Z7199 u82 82) u116 116),Z282⟩,⟨Z1343,(R Z5085 u86 86),Z1343,Z1343⟩,⟨Z2212,(R Z5753 u100 100),Z2212,Z2212⟩,⟨(R Z3118 u116 116),Z6548,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4330 u100 100),(R (R Z7320 u83 83) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1538,(R Z5339 u86 86),Z1538,Z1538⟩,⟨Z2374,(R Z5833 u112 112),Z2374,Z2374⟩,⟨(R u127 Z3259 127),(R Z6884 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4646,(R Z7577 u92 92),(R u79 Z751 79)⟩,⟨(R u40 Z1835 40),(R Z5444 u100 100),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z6986,Z3528,Z3528⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z4831 u72 72) u106 106),(R Z7703 u118 118),(R u88 Z1158 88)⟩,⟨Z2029,(R Z5608 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6303 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3710,Z7103,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R Z7125 u116 116),(R u1 Z9 1)⟩,⟨Z1267,(R Z4858 u72 72),Z7754,Z1267⟩,⟨(R u40 Z2050 40),(R Z5656 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2990,Z6428,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z423 1),(R Z4018 u72 72),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u1 Z423 1)⟩,⟨Z1447,(R Z5134 u112 112),Z1447,Z1447⟩,⟨Z2250,(R (R Z5773 u100 100) u106 106),Z2250,Z2250⟩,⟨Z3177,(R Z6595 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4474 u100 100),(R Z7411 u92 92),Z691⟩,⟨Z1629,(R Z5368 u86 86),Z1629,Z1629⟩,⟨Z2477,Z5868,Z2477,Z2477⟩,⟨(R u127 Z3299 127),(R Z6911 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4752 u72 72) u86 86),(R Z7638 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5517 u112 112),Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,Z7023,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,Z7159,(R u1 Z103 1)⟩,⟨Z1293,(R Z4878 u72 72),(R Z7789 u118 118),Z1293⟩,⟨(R Z2133 u106 106),(R Z5702 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6464 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4142,(R (R Z7255 u82 82) u118 118),(R Z481 u12 12)⟩,⟨Z1499,(R Z5161 u112 112),Z1499,Z1499⟩,⟨Z2327,(R Z5792 u112 112),Z2327,Z2327⟩,⟨Z3219,Z6656,Z3219,Z3219⟩⟩,⟨⟨Z712,(R Z4540 u112 112),Z7439,Z712⟩,⟨Z1733,(R Z5385 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2531 113),(R Z6036 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z6934 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z1048,(R (R Z4791 u72 72) u86 86),(R (R Z7658 u92 92) u118 118),Z1048⟩,⟨(R u40 Z1938 40),(R (R Z5544 u100 100) u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2811 63),(R Z6215 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R Z7042 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3861,(R (R Z7178 u82 82) u83 83),Z247⟩,⟨Z1310,(R (R Z4898 u72 72) u112 112),(R Z7841 u116 116),Z1310⟩,⟨Z2150,(R Z5732 u106 106),Z2150,Z2150⟩,⟨Z3080,Z6520,Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4278 u86 86),(R (R Z7285 u82 82) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1515,Z5192,Z1515,Z1515⟩,⟨Z2356,(R Z5813 u112 112),Z2356,Z2356⟩,⟨(R u63 Z3244 63),(R Z6691 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4594 u106 106),(R Z7483 u116 116),(R u15 Z734 15)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5406 u86 86),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u49 Z2548 49),Z6087,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z6971 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z1094,(R Z4814 u72 72),(R (R Z7682 u92 92) u116 116),Z1094⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5577 u112 112),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u40 Z2865 40),(R Z6260 u83 83),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3668,Z7071,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z3895 u72 72),(R Z7216 u82 82),(R (R Z298 u66 66) u86 86)⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨Z2223,(R (R Z5757 u100 100) u112 112),Z2223,Z2223⟩,⟨(R (R Z3122 u92 92) u116 116),Z6556,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4378,(R (R Z7334 u83 83) u92 92),(R u15 Z630 15)⟩,⟨(R Z1547 u86 86),(R Z5344 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2394,(R Z5841 u106 106),Z2394,Z2394⟩,⟨Z3264,(R Z6889 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4658 u106 106) u112 112),Z7587,(R u79 Z755 79)⟩,⟨Z1892,(R Z5460 u112 112),Z1892,Z1892⟩,⟨Z2668,Z6131,Z2668,Z2668⟩,⟨Z3538,Z6991,Z3538,Z3538⟩⟩,⟨⟨(R Z1181 u83 83),(R Z4836 u72 72),(R Z7720 u116 116),(R Z1181 u83 83)⟩,⟨(R u40 Z2034 40),(R Z5614 u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2958 113),Z6312,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3725,(R Z7107 u92 92),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,Z7131,(R u65 Z28 65)⟩,⟨Z1277,(R (R Z4863 u72 72) u100 100),Z7758,Z1277⟩,⟨Z2095,(R Z5666 u100 100),Z2095,Z2095⟩,⟨Z2998,(R Z6439 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),(R Z4030 u72 72),(R Z7239 u82 82),(R u65 Z440 65)⟩,⟨Z1470,(R Z5141 u106 106),Z1470,Z1470⟩,⟨Z2259,(R Z5777 u100 100),Z2259,Z2259⟩,⟨Z3196,Z6608,Z3196,Z3196⟩⟩,⟨⟨Z695,(R Z4498 u112 112),Z7422,Z695⟩,⟨(R u88 Z1647 88),(R (R Z5373 u86 86) u100 100),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2514 49),Z5882,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R (R Z6915 u82 82) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4758 u72 72) u100 100),(R Z7642 u92 92),(R Z887 u20 20)⟩,⟨(R u40 Z1926 40),(R Z5528 u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2768,(R Z6176 u82 82),Z2768,Z2768⟩,⟨Z3589,(R Z7028 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,Z7163,(R u1 Z201 1)⟩,⟨Z1297,(R Z4882 u72 72),Z7808,Z1297⟩,⟨Z2138,(R Z5709 u100 100),Z2138,Z2138⟩,⟨(R u127 Z3049 127),(R Z6476 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4158,(R (R Z7263 u82 82) u118 118),(R Z485 u12 12)⟩,⟨Z1503,(R (R Z5174 u106 106) u112 112),Z1503,Z1503⟩,⟨Z2342,(R Z5796 u106 106),Z2342,Z2342⟩,⟨Z3226,(R Z6664 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z717,(R (R Z4562 u100 100) u106 106),Z7443,Z717⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z5389 u86 86),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u113 Z2535 113),(R Z6056 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z6941,Z3418,Z3418⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z4796 u72 72) u86 86),(R (R Z7664 u92 92) u116 116),(R Z1070 u86 86)⟩,⟨Z1942,(R Z5549 u100 100),Z1942,Z1942⟩,⟨(R u127 Z2834 127),(R (R Z6223 u82 82) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R Z7048 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z262,Z3868,(R Z7189 u82 82),Z262⟩,⟨Z1324,(R Z4902 u72 72),Z7845,Z1324⟩,⟨Z2154,(R Z5737 u106 106),Z2154,Z2154⟩,⟨Z3087,(R Z6528 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u86 86),(R Z7289 u82 82),(R u79 Z557 79)⟩,⟨Z1519,(R Z5327 u86 86),Z1519,Z1519⟩,⟨Z2362,(R Z5820 u106 106),Z2362,Z2362⟩,⟨(R u127 Z3250 127),Z6699,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4614,(R Z7488 u118 118),(R u79 Z742 79)⟩,⟨Z1820,(R Z5411 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2575 113),(R Z6095 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z6976 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R Z1100 u24 24),(R (R Z4819 u72 72) u106 106),(R (R Z7686 u92 92) u116 116),(R Z1100 u24 24)⟩,⟨Z2015,(R Z5583 u112 112),Z2015,Z2015⟩,⟨Z2912,(R Z6280 u83 83),Z2912,Z2912⟩,⟨Z3691,(R Z7079 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3980 u72 72),(R Z7222 u82 82),(R u15 Z309 15)⟩,⟨Z1383,(R Z5111 u112 112),Z1383,Z1383⟩,⟨Z2235,(R (R Z5761 u100 100) u106 106),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6564 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4406 u112 112),(R (R Z7342 u83 83) u92 92),(R u79 Z646 79)⟩,⟨(R Z1552 u86 86),(R Z5352 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2398 u112 112),(R (R Z5847 u106 106) u112 112),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3268 63),Z6897,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4680 u112 112),(R Z7603 u118 118),(R u15 Z762 15)⟩,⟨Z1897,(R Z5470 u100 100),Z1897,Z1897⟩,⟨(R Z2672 u20 20),Z6139,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3553,Z6996,Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4842 u72 72) u106 106),(R Z7727 u116 116),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2038 40),(R Z5628 u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2972,Z6336,Z2972,Z2972⟩,⟨Z3735,(R Z7112 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7135 u118 118),(R u65 Z32 65)⟩,⟨Z1285,(R (R Z4867 u72 72) u100 100),Z7762,Z1285⟩,⟨Z2107,(R Z5676 u112 112),Z2107,Z2107⟩,⟨Z3009,Z6445,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z449 65),(R Z4038 u72 72),(R (R Z7245 u82 82) u116 116),(R u65 Z449 65)⟩,⟨Z1481,(R Z5148 u100 100),Z1481,Z1481⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5782 u100 100),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3200,Z6616,Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4514 u100 100),(R Z7429 u92 92),Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5377 u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),Z5915,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,(R Z6921 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z935,(R (R Z4764 u72 72) u112 112),(R Z7647 u92 92),Z935⟩,⟨Z1930,(R Z5535 u106 106),Z1930,Z1930⟩,⟨Z2774,(R Z6195 u82 82),Z2774,Z2774⟩,⟨Z3596,(R Z7032 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R Z7167 u116 116),(R u65 Z226 65)⟩,⟨Z1301,(R (R Z4887 u72 72) u106 106),(R (R Z7815 u116 116) u118 118),Z1301⟩,⟨Z2142,(R Z5714 u100 100),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R (R Z6488 u92 92) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4178,(R Z7271 u82 82),(R u76 Z497 76)⟩,⟨Z1507,(R Z5183 u112 112),Z1507,Z1507⟩,⟨Z2347,Z5802,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6672,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R (R Z4574 u100 100) u112 112),(R Z7451 u118 118),Z721⟩,⟨Z1785,(R (R Z5397 u86 86) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2540 113),Z6067,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,Z6945,Z3454,Z3454⟩⟩,⟨⟨Z1075,(R (R Z4803 u72 72) u100 100),(R Z7674 u92 92),Z1075⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨(R u127 Z2846 127),(R Z6231 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,(R Z7052 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z270,Z3876,(R Z7193 u82 82),Z270⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5077 u86 86),(R (R Z7849 u116 116) u118 118),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2161,(R Z5747 u112 112),Z2161,Z2161⟩,⟨Z3094,Z6536,Z3094,Z3094⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4302 u86 86),(R Z7294 u83 83),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1530,(R Z5331 u86 86),Z1530,Z1530⟩,⟨Z2368,Z5825,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z6707 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4634 u112 112),(R Z7573 u92 92),(R u79 Z747 79)⟩,⟨Z1826,(R Z5417 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R Z6103 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z6980 u92 92) u118 118),Z3506,Z3506⟩⟩,⟨⟨Z1142,(R Z4824 u72 72),(R Z7694 u116 116),Z1142⟩,⟨(R Z2024 u104 104),(R Z5598 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z6288 u83 83) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,Z7097,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z3994 u72 72),(R Z7226 u82 82),(R u79 Z340 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5119,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2240,(R Z5765 u100 100),Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4426,(R Z7352 u83 83),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5360 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5857 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4710 u112 112),(R Z7625 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1905,(R (R Z5490 u106 106) u112 112),Z1905,Z1905⟩,⟨(R u49 Z2705 49),Z6151,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,Z7000,Z3563,Z3563⟩⟩,⟨⟨Z1239,(R Z4847 u72 72),(R Z7731 u116 116),Z1239⟩,⟨(R u40 Z2042 40),(R Z5639 u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2981,Z6347,Z2981,Z2981⟩,⟨Z3745,(R (R Z7116 u92 92) u118 118),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7122,(R u1 Z6 1)⟩,⟨Z1262,(R Z4854 u72 72),Z7744,Z1262⟩,⟨(R u40 Z2047 40),Z5650,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2987,Z6411,Z2987,Z2987⟩⟩,⟨⟨Z406,(R (R Z4010 u72 72) u100 100),(R (R Z7232 u82 82) u92 92),Z406⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5128 u100 100),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2245,(R (R (R Z5770 u100 100) u106 106) u112 112),Z2245,Z2245⟩,⟨(R u127 Z3165 127),Z6588,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4462,(R (R Z7390 u83 83) u118 118),Z688⟩,⟨Z1606,(R Z5365 u86 86),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5864 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6907 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4720 u112 112),(R Z7632 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1918,Z5507,Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z6160 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z7013 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7149 u116 116),(R u1 Z43 1)⟩,⟨Z1290,(R Z4874 u72 72),(R Z7768 u118 118),Z1290⟩,⟨Z2125,(R (R Z5689 u106 106) u112 112),Z2125,Z2125⟩,⟨(R Z3016 u106 106),(R Z6455 u92 92),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z477,(R Z4126 u86 86),(R Z7252 u82 82),Z477⟩,⟨Z1495,(R Z5154 u100 100),Z1495,Z1495⟩,⟨Z2318,(R Z5787 u100 100),Z2318,Z2318⟩,⟨Z3210,Z6627,Z3210,Z3210⟩⟩,⟨⟨Z708,(R Z4526 u106 106),Z7434,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5382 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6031,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6930 u83 83) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z1025,(R (R Z4788 u72 72) u86 86),(R Z7655 u92 92),Z1025⟩,⟨(R u40 Z1935 40),Z5541,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2779,(R Z6204 u82 82),Z2779,Z2779⟩,⟨Z3617,(R Z7038 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3858,(R Z7172 u118 118),(R u65 Z238 65)⟩,⟨Z1306,(R Z4895 u72 72),(R Z7837 u116 116),Z1306⟩,⟨Z2147,(R Z5725 u106 106),Z2147,Z2147⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),(R Z4270 u86 86),(R Z7282 u82 82),(R u15 Z530 15)⟩,⟨Z1512,(R Z5188 u112 112),Z1512,Z1512⟩,⟨Z2352,Z5808,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z6684 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4590,Z7474,(R u15 Z730 15)⟩,⟨Z1808,(R (R Z5402 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2545 49),Z6080,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z6968 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z1085,(R Z4811 u72 72),(R (R Z7679 u92 92) u116 116),Z1085⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5569 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2855,(R (R Z6248 u83 83) u92 92),Z2855,Z2855⟩,⟨Z3663,(R Z7067 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z3881,(R (R Z7200 u82 82) u118 118),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1344,(R Z5087 u86 86),Z1344,Z1344⟩,⟨Z2217,(R (R Z5754 u100 100) u106 106),Z2217,Z2217⟩,⟨(R (R Z3119 u92 92) u116 116),Z6551,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z618,(R Z4354 u112 112),(R (R Z7330 u83 83) u118 118),Z618⟩,⟨Z1539,(R Z5341 u86 86),Z1539,Z1539⟩,⟨Z2382,(R Z5834 u112 112),Z2382,Z2382⟩,⟨(R u127 Z3260 127),(R Z6885 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4648,Z7583,(R u79 Z752 79)⟩,⟨Z1871,(R Z5450 u112 112),Z1871,Z1871⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6124 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3531,Z6987,Z3531,Z3531⟩⟩,⟨⟨(R u88 Z1159 88),(R Z4833 u72 72),(R Z7709 u116 116),(R u88 Z1159 88)⟩,⟨(R u40 Z2031 40),(R Z5609 u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2953 113),(R Z6304 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R Z7104 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R Z7126 u118 118),(R u1 Z11 1)⟩,⟨Z1268,(R (R Z4859 u72 72) u100 100),Z7755,Z1268⟩,⟨(R u40 Z2051 40),(R Z5659 u112 112),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2991,Z6431,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u72 72),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u1 Z426 1)⟩,⟨Z1465,Z5135,Z1465,Z1465⟩,⟨Z2253,(R Z5774 u100 100),Z2253,Z2253⟩,⟨Z3191,(R Z6596 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z692,Z4478,Z7412,Z692⟩,⟨(R Z1630 u24 24),(R (R Z5369 u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R Z5869 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6912 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4754 u72 72),(R Z7639 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5518,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6167,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7024 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7160 u116 116),(R u1 Z104 1)⟩,⟨Z1294,(R (R Z4879 u72 72) u112 112),Z7790,Z1294⟩,⟨(R Z2134 u106 106),(R Z5703 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6471 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4146,(R Z7256 u82 82),(R Z482 u12 12)⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨Z2329,Z5793,Z2329,Z2329⟩,⟨Z3222,Z6659,Z3222,Z3222⟩⟩,⟨⟨Z714,Z4544,Z7440,Z714⟩,⟨Z1735,(R (R Z5386 u86 86) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6040 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z6935,Z3397,Z3397⟩⟩,⟨⟨Z1063,(R (R (R Z4792 u72 72) u86 86) u106 106),(R Z7659 u92 92),Z1063⟩,⟨(R u40 Z1939 40),(R Z5545 u100 100),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2815 63),(R Z6216 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7043 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z258,Z3862,(R (R Z7182 u82 82) u83 83),Z258⟩,⟨Z1311,(R (R Z4899 u72 72) u112 112),(R Z7842 u118 118),Z1311⟩,⟨Z2151,(R Z5733 u106 106),Z2151,Z2151⟩,⟨Z3082,(R Z6523 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4282 u86 86),(R Z7286 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,(R Z5316 u86 86),Z1516,Z1516⟩,⟨Z2358,(R Z5817 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z6692 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4606 u112 112),(R Z7484 u118 118),(R u15 Z737 15)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5408 u86 86) u112 112),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2549 49),Z6088,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z6972 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1095,(R Z4815 u72 72),(R (R Z7683 u92 92) u118 118),Z1095⟩,⟨Z1977,Z5580,Z1977,Z1977⟩,⟨(R u40 Z2871 40),(R Z6264 u83 83),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3670,Z7072,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z3903,(R Z7217 u82 82),(R (R (R Z299 u66 66) u72 72) u86 86)⟩,⟨Z1361,(R Z5105 u100 100),Z1361,Z1361⟩,⟨Z2224,(R Z5758 u100 100),Z2224,Z2224⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6559 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z632 15),Z4386,(R (R Z7338 u83 83) u92 92),(R u15 Z632 15)⟩,⟨(R Z1548 u86 86),(R (R Z5345 u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z5843 u106 106) u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z6890,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4660 u106 106) u112 112),Z7592,(R u79 Z757 79)⟩,⟨Z1893,(R (R Z5466 u100 100) u106 106),Z1893,Z1893⟩,⟨(R Z2669 u20 20),Z6132,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,Z6992,Z3540,Z3540⟩⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z4837 u72 72),(R Z7724 u116 116),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2035 40),(R Z5615 u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2965,Z6320,Z2965,Z2965⟩,⟨Z3726,(R Z7108 u92 92),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,Z7132,(R u65 Z29 65)⟩,⟨Z1280,(R (R (R Z4864 u72 72) u100 100) u112 112),Z7759,Z1280⟩,⟨Z2096,(R (R Z5668 u100 100) u112 112),Z2096,Z2096⟩,⟨Z3002,(R Z6440 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),(R Z4032 u72 72),(R Z7240 u82 82),(R u65 Z441 65)⟩,⟨Z1471,Z5142,Z1471,Z1471⟩,⟨Z2263,(R (R Z5779 u100 100) u112 112),Z2263,Z2263⟩,⟨Z3197,Z6611,Z3197,Z3197⟩⟩,⟨⟨Z696,Z4502,(R Z7423 u92 92),Z696⟩,⟨(R Z1655 u92 92),(R (R Z5374 u86 86) u100 100),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2515 49),Z5883,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,(R Z6916 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z888 u20 20),(R Z4759 u72 72),(R Z7643 u92 92),(R Z888 u20 20)⟩,⟨(R u40 Z1927 40),Z5529,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2769,(R Z6184 u82 82),Z2769,Z2769⟩,⟨Z3591,(R Z7029 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R Z7164 u116 116),(R u1 Z213 1)⟩,⟨Z1298,(R (R Z4884 u72 72) u106 106),(R Z7810 u118 118),Z1298⟩,⟨Z2139,(R (R Z5710 u100 100) u106 106),Z2139,Z2139⟩,⟨(R u127 Z3050 127),(R (R Z6483 u92 92) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4162 u106 106),(R Z7264 u82 82),(R u76 Z486 76)⟩,⟨Z1504,(R Z5176 u106 106),Z1504,Z1504⟩,⟨Z2343,(R Z5797 u106 106),Z2343,Z2343⟩,⟨(R Z3227 u118 118),(R Z6667 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z718,(R (R Z4564 u100 100) u106 106),Z7444,Z718⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5392 u86 86),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u113 Z2536 113),Z6060,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z6942,Z3420,Z3420⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z4797 u72 72) u86 86),(R (R Z7665 u92 92) u118 118),(R Z1071 u86 86)⟩,⟨Z1943,(R Z5550 u100 100),Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R (R Z6224 u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R Z7049 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z263,Z3873,(R (R Z7190 u82 82) u92 92),Z263⟩,⟨Z1333,(R Z4903 u72 72),(R (R Z7846 u116 116) u118 118),Z1333⟩,⟨Z2155,(R Z5739 u112 112),Z2155,Z2155⟩,⟨Z3089,Z6531,Z3089,Z3089⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4294 u86 86),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1520,(R Z5328 u86 86),Z1520,Z1520⟩,⟨Z2364,(R Z5821 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z6700,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4618,(R Z7567 u92 92),(R u79 Z743 79)⟩,⟨Z1821,(R (R Z5412 u86 86) u112 112),Z1821,Z1821⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6096 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3498,(R Z6977 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z1102 u24 24),(R Z4821 u72 72),(R (R Z7687 u92 92) u118 118),(R Z1102 u24 24)⟩,⟨Z2016,Z5587,Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R (R Z6283 u83 83) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,(R Z7080 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z3986 u72 72) u86 86),(R Z7223 u82 82),(R u15 Z314 15)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5112,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2236,(R Z5762 u100 100),Z2236,Z2236⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4410,(R Z7348 u83 83),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5353 u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u106 106),(R (R Z5848 u106 106) u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3269 63),(R Z6898 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4694 u112 112),Z7604,(R u15 Z766 15)⟩,⟨Z1899,(R Z5471 u100 100),Z1899,Z1899⟩,⟨(R Z2673 u20 20),Z6140,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3555,Z6997,Z3555,Z3555⟩⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4844 u72 72),(R Z7728 u118 118),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5633 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2976,(R Z6339 u116 116),Z2976,Z2976⟩,⟨Z3739,(R Z7113 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3774,Z7136,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1286,(R Z4868 u72 72),(R Z7763 u116 116),Z1286⟩,⟨Z2108,Z5679,Z2108,Z2108⟩,⟨(R Z3012 u106 106),Z6446,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u72 72),(R (R Z7246 u82 82) u118 118),(R u65 Z450 65)⟩,⟨Z1482,(R Z5149 u100 100),Z1482,Z1482⟩,⟨Z2295,(R (R Z5783 u100 100) u112 112),Z2295,Z2295⟩,⟨Z3201,(R Z6619 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z704,Z4518,(R Z7430 u92 92),Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5378 u86 86) u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z5935,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6922 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z939 u20 20),(R Z4765 u72 72),(R Z7648 u92 92),(R Z939 u20 20)⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨Z2775,(R Z6196 u82 82),Z2775,Z2775⟩,⟨Z3613,Z7033,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3847,(R Z7168 u118 118),(R u65 Z227 65)⟩,⟨Z1302,(R (R Z4888 u72 72) u106 106),(R Z7816 u116 116),Z1302⟩,⟨Z2143,(R Z5715 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z6491 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4186,(R Z7278 u82 82),(R (R Z510 u66 66) u106 106)⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨Z2348,(R Z5803 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z6675,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z722,(R (R Z4576 u100 100) u112 112),Z7452,Z722⟩,⟨Z1786,(R (R Z5398 u86 86) u106 106),Z1786,Z1786⟩,⟨Z2541,Z6068,Z2541,Z2541⟩,⟨Z3456,(R Z6959 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z1081,(R (R Z4806 u72 72) u106 106),(R (R Z7675 u92 92) u116 116),Z1081⟩,⟨Z1959,(R Z5559 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2847 127),(R Z6232 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,(R Z7055 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z271,Z3877,(R Z7196 u82 82),Z271⟩,⟨(R Z1339 u82 82),(R (R Z5078 u86 86) u100 100),(R Z7850 u116 116),(R Z1339 u82 82)⟩,⟨Z2189,(R Z5748 u112 112),Z2189,Z2189⟩,⟨Z3096,Z6539,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z604 76),(R Z4306 u86 86),(R (R Z7295 u83 83) u92 92),(R u76 Z604 76)⟩,⟨Z1532,(R (R Z5333 u86 86) u106 106),Z1532,Z1532⟩,⟨Z2369,(R Z5828 u112 112),Z2369,Z2369⟩,⟨(R u127 Z3255 127),(R Z6708 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4636 u112 112),(R Z7574 u92 92),(R u79 Z748 79)⟩,⟨(R u40 Z1829 40),(R Z5427 u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2609 49),(R Z6104 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R Z6981 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z1151 u24 24),(R Z4825 u72 72),(R Z7695 u118 118),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5601 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6292 u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3701,Z7098,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z3998 u72 72),(R (R Z7227 u82 82) u92 92),(R u79 Z341 79)⟩,⟨Z1395,(R Z5120 u106 106),Z1395,Z1395⟩,⟨Z2241,(R Z5766 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6579,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4430 u100 100),(R (R Z7360 u83 83) u118 118),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5858 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6902 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4712 u112 112),Z7626,(R u79 Z787 79)⟩,⟨Z1906,(R Z5495 u112 112),Z1906,Z1906⟩,⟨(R u49 Z2706 49),Z6152,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,Z7004,Z3566,Z3566⟩⟩,⟨⟨Z1247,(R Z4848 u72 72),(R Z7732 u118 118),Z1247⟩,⟨(R u40 Z2043 40),(R Z5643 u112 112),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2982,Z6348,Z2982,Z2982⟩,⟨Z3746,(R Z7117 u92 92),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32627 ok32627)
