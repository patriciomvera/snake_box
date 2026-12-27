import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 990900776048754758) (lf 57349)) (node (lf 270359) (lf 138549404860460) (lf 9002983975657512042532) (lf 270359)) (node (lf 1564855) (lf 8043564128240474112028) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 981902372551442516) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098951421956) (lf 3506497) (lf 6272631650169745866760) (lf 9740061028098951421956)) (node (lf 56628540153895) (lf 119857706909780) (lf 9002902924058358759484) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 102260219002920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 860285394758287372) (lf 16175177963) (lf 16175177963))) (node (node (lf 720655664502898824) (lf 3342701) (lf 7231970430594467725324) (lf 720655664502898824)) (node (lf 96218744414351) (lf 1134986279256424464) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1080977167783411756) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 860288694903832612) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252196339615170568) (lf 1008913529116033048) (lf 9002983966861419020308) (lf 84628054252196339615170568)) (node (lf 35737953558569) (lf 83568521216024) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 13825114190) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 882810542271004722) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1098989367538212938) (lf 1335435)) (node (lf 1564827) (lf 12886237248) (lf 972868784883367974) (lf 1564827)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 9150593984532266614870) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3195211) (lf 7969759126551875895304) (lf 10403029131)) (node (lf 2751782949) (lf 1008926174237950042) (lf 7969903274725300846660) (lf 2751782949)) (node (lf 129757137633420) (lf 131948912214056) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 1004418175020449804) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 3219847) (lf 1098955282677628940) (lf 14161207443)) (node (lf 7583834159) (lf 8855274904083629555728) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151174) (lf 100067235512366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710259286072) (lf 1004418176631062564) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7969822190145161576596) (lf 927848736091652124) (lf 765702101975515172) (lf 7969822190145161576596)) (node (lf 136351858475160) (lf 123155503644696) (lf 136351858475160) (lf 136351858475160)) (node (lf 16980353243) (lf 136354072559706) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 1004410481391730744) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 1098993765584617535) (lf 9463472261)) (node (lf 6509830161) (lf 864791194952532022) (lf 7969840210036866383914) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 113254932512808) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081639) (lf 860277697908342792) (lf 16712081639) (lf 16712081639))) (node (node (lf 86321394720907) (lf 3539285) (lf 8117540244724680163336) (lf 86321394720907)) (node (lf 102816082649227) (lf 684626311150501904) (lf 1098987168514834502) (lf 102816082649227)) (node (lf 53331750412305) (lf 1008901980485435436) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 860280997248581652) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321931657349) (lf 107212047712272) (lf 7231871355800711905300) (lf 86321931657349)) (node (lf 11289668611578869858322) (lf 981863889644453904) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348761) (lf 8855301942174068244526) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 1004403883113906214) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 105564055535656) (lf 7231970443788607258660) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1008889885857841176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 9298086860234290741312) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 1004418178241675324) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 1099008064269221996) (lf 10134560903)) (node (lf 417827) (lf 927848738507571264) (lf 8707709980683172020280) (lf 417827)) (node (lf 14564237449) (lf 1116988373152940072) (lf 14564237449) (lf 14564237449)) (node (lf 15906726059) (lf 972852292678778888) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3408225) (lf 7969732107153134878732) (lf 11745239183)) (node (lf 59926403964941) (lf 864770297587630096) (lf 9002984000946279481426) (lf 59926403964941)) (node (lf 120410953375891) (lf 963870381587218476) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 972882532805312532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282175639) (lf 1135014318145765392) (lf 882786896194338836) (lf 12282175639)) (node (lf 65424633258023) (lf 783709901133512728) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9150666020136072118318) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 1004400584847409194) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386186389) (lf 100066497314860) (lf 8707755005684329529380) (lf 103914386186389)) (node (lf 139101174472891) (lf 1134992876326158364) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1008919572671791182) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 990899682979577924) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 1098987168514957382) (lf 90119)) (node (lf 778267) (lf 878301994572759086) (lf 765703201487142950) (lf 778267)) (node (lf 4362543137) (lf 102265050841116) (lf 4362543137) (lf 4362543137)) (node (lf 7852630117) (lf 1135024762163740756) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 3195205) (lf 738665111048454152) (lf 10268778629)) (node (lf 56628540137479) (lf 131954482479188) (lf 972880879511273532) (lf 56628540137479)) (node (lf 15906611403) (lf 963875879145439272) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 860290892316508172) (lf 16980517101) (lf 16980517101))) (node (node (lf 87970662170760) (lf 3178869) (lf 7748479264659274694668) (lf 87970662170760)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 131948912214060) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 846766896274964516) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 1135014318682636312) (lf 6936723459416915230756) (lf 101715094462613)) (node (lf 66524279136297) (lf 1116976278525018136) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 131955220676686) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 122607492530226) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 122610042732624) (lf 7158066364012550996100)) (node (lf 1826967) (lf 1597524) (lf 9002956955159259398182) (lf 1826967)) (node (lf 1728707) (lf 1080949679992766492) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 9150593986731289870426) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3490127) (lf 8707691939896383438856) (lf 13624270987)) (node (lf 2751782921) (lf 1135026965952036954) (lf 945863679390908484) (lf 2751782921)) (node (lf 61028331806791) (lf 1008923970718318632) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 990896930777956364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 8707836057283482812428) (lf 7748434236364146507923)) (node (lf 7583670313) (lf 8265006115321614434320) (lf 7583670313) (lf 7583670313)) (node (lf 135804116164807) (lf 11677630510) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 990896932388569124) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 8707628904894762926116) (lf 1269787)) (node (lf 33539064487979) (lf 7084369463003828371480) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 138553498501216) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 1004418177973239864) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 990910678095855704) (lf 11074117765)) (node (lf 12953329821) (lf 1008913531129298998) (lf 7969876238833885413418) (lf 12953329821)) (node (lf 14430101703) (lf 131948911886376) (lf 14430101703) (lf 14430101703)) (node (lf 1974501) (lf 1004400582565707784) (lf 1974501) (lf 1974501))) (node (node (lf 9731940485) (lf 3490135) (lf 7969660049559096819724) (lf 9731940485)) (node (lf 1053937981793255562) (lf 8855121781696298680336) (lf 9002983994349209714758) (lf 1053937981793255562)) (node (lf 1513262256791076880) (lf 12482723884) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 1004403881905946644) (lf 16443662547) (lf 16443662547))) (node (node (lf 83572884127876) (lf 10939924496) (lf 9002758786880050085908) (lf 83572884127876)) (node (lf 102816619585683) (lf 1134986279256752144) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426865689) (lf 981880382318870574) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 1004411579695415334) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 119857706909736) (lf 7748479277853414228004) (lf 33537319477269)) (node (lf 35738222026781) (lf 8265105198911463276568) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 1116998268757901376) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 1062954528037240892) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 6051162634893771505672) (lf 13355835527)) (node (lf 1466531) (lf 1135012670153392192) (lf 8707746009480191049784) (lf 1466531)) (node (lf 1663051) (lf 12885426216) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1062924286098661384) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3514795) (lf 6936723446222775697420) (lf 11745222791)) (node (lf 4094009357) (lf 1008885487810969616) (lf 4094009357) (lf 4094009357)) (node (lf 981902380672499858) (lf 864793387331960876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250566740) (lf 1004423673115541524) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 107212584615960) (lf 9002893894868871446548) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 927825091356852248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 12214501430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 909820589593149482) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 10939433004) (lf 9002920925262728740900) (lf 88521223348365)) (node (lf 138551351550138) (lf 864776894657429532) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925349) (lf 8043744299713359953998) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 1062957271447494724) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 972888583004946506) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 981891932828155950) (lf 8707691956389057855526) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 131951865233436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 1080987063388209236) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3342661) (lf 6789149491433807593480) (lf 2885787659)) (node (lf 88859811120685952352403462) (lf 981902379597906006) (lf 8707836083671761879100) (lf 88859811120685952352403462)) (node (lf 14832672909) (lf 1116998268757737512) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 891817738975625228) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 3252619) (lf 9002857861673805905932) (lf 5570207763)) (node (lf 3154485289) (lf 113259361976336) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045637) (lf 1117010363385823276) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 891802892548751396) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 783715955829489692) (lf 8117315080136474017828) (lf 101715094446217)) (node (lf 66524816023577) (lf 7895990173451506008088) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 16107044948) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 990896933328093234) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 972892974609006674) (lf 2483101701)) (node (lf 1318945) (lf 16107462768) (lf 6936804527508742930474) (lf 1318945)) (node (lf 1459221259480481796) (lf 8265123215508996046876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023655) (lf 107764958093380) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 3293521) (lf 9002893888271801679880) (lf 1155085)) (node (lf 31338833158153) (lf 1117015865977405536) (lf 7969939303522319876164) (lf 31338833158153)) (node (lf 113813078204559) (lf 1080983764853276712) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 1098983321835044876) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 3383707) (lf 6936714443421567451156) (lf 46731190542357)) (node (lf 4362412049) (lf 927820693713305616) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571222) (lf 131953073193006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114393) (lf 1062939679261450276) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 801730898994544676) (lf 6107389979)) (node (lf 103916399648939) (lf 8265006119719660945432) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 864791189650931766) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 1062972119954849848) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 1062972122102333528) (lf 13221798021)) (node (lf 15100813465) (lf 927848738104918074) (lf 8707836073776157229098) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 837765192095219752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3391835) (lf 6567779557548658819084) (lf 1171471)) (node (lf 4094009387) (lf 7084252365015470014480) (lf 9002956974950468698186) (lf 4094009387)) (node (lf 50033618231379) (lf 14362001452) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 891817739512496148) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 878304191582781456) (lf 7231952420594004721684) (lf 1677910035)) (node (lf 837769598262853778) (lf 8265123208911926280208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709622509721) (lf 8265105211006091182126) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846315739) (lf 972882534013272102) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 131952334995496) (lf 9002857874867945439268) (lf 51131384569869)) (node (lf 68723570860061) (lf 9150593950447406153752) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 9150548936441364922432) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657969249) (lf 909834883244310596) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 7969624018563054534664) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 981897981551394894) (lf 1062950674377605176) (lf 88255274378863047984037892)) (node (lf 12175328519691862294538) (lf 15033172008) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792478765) (lf 1099000913752653832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3342691) (lf 765688907835981836) (lf 1187857)) (node (lf 59927477723173) (lf 783705503087034384) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076883) (lf 105558753935404) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 1098959680724262932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1253401) (lf 878304192119652376) (lf 9002920916466635718676) (lf 1253401)) (node (lf 135802102669479) (lf 1080947480969150488) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 12482936890) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 990896932791222314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 119857706909740) (lf 1062939679261327396) (lf 121506572181645)) (node (lf 138551351550108) (lf 1008892084880769052) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925351) (lf 9298122896727891165262) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1099000917779185732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3424531) (lf 1062960569982378058) (lf 1138823)) (node (lf 1564833) (lf 1135014320159031342) (lf 7748515307749944885286) (lf 1564833)) (node (lf 1153027620231119008) (lf 8264979100320919928860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 8265123247394833252438) (lf 1876165) (lf 1876165))) (node (node (lf 2885902347) (lf 3260743) (lf 7969741112153366380552) (lf 2885902347)) (node (lf 1035927981531652258) (lf 1080981571400237142) (lf 891820483728162884) (lf 1035927981531652258)) (node (lf 120959836651660) (lf 1080977167783411752) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 1004413776973873164) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 3449251) (lf 9002920912068589207564) (lf 10403094675)) (node (lf 4362461225) (lf 123154966773776) (lf 4362461225) (lf 4362461225)) (node (lf 102762089264516544363790356) (lf 1135030259721961516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305946681) (lf 1004413778584485924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119309428072601) (lf 878301993364799516) (lf 6936741473815424745508) (lf 119309428072601)) (node (lf 136902151184537) (lf 105563317338136) (lf 136902151184537) (lf 136902151184537)) (node (lf 12839492372788973043740) (lf 123159664394326) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007711) (lf 1098983324385181746) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1004423677276291154) (lf 4630618117)) (node (lf 6509830173) (lf 16912769148) (lf 7231970447087142141994) (lf 6509830173)) (node (lf 1613957) (lf 95660598984744) (lf 1613957) (lf 1613957)) (node (lf 16040911015) (lf 630578720997998600) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 972852292208951304) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 1135039060579942512) (lf 9002983993249698086980) (lf 90067113590792198824411146)) (node (lf 1071978770998050958) (lf 1135039055815114792) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 738671709124853780) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 7969732111551181389844) (lf 10182981044251920580612)) (node (lf 11216124835161132335144) (lf 8855364976076177129488) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53332287348821) (lf 864786791604420654) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018041) (lf 1099000915631702052) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 107214061027368) (lf 828752496758816804) (lf 14698127515)) (node (lf 138001394393259) (lf 8043708241229526974488) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 7896134310629814681664) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1004410481660166204) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 1062972122370768988) (lf 4764803079)) (node (lf 8265006124671490523280) (lf 981891933633462330) (lf 8117414167024857743410) (lf 8265006124671490523280)) (node (lf 1777863) (lf 963865983540641832) (lf 1777863) (lf 1777863)) (node (lf 7181262891) (lf 122604673957896) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3244381) (lf 7305649320498383061004) (lf 5301723143)) (node (lf 24741897609229) (lf 8855139796094808195088) (lf 1098993765584617552) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 16643981356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 1004413777510744084) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 963877532305375248) (lf 9002839851673342902292) (lf 5838659591)) (node (lf 8929061901273685835922) (lf 702645107438092312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272217) (lf 9298140893534214635566) (lf 15101272217) (lf 15101272217)) (node (lf 16846119099) (lf 1062972118746890278) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 138551552344104) (lf 8117450188125295378468) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 10469310492) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 9150666030031676768320) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 1004418178778546244) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 7748299118475156291592) (lf 9739988966106397196292)) (node (lf 125355399856260) (lf 1117005970372755534) (lf 8707746011679214305340) (lf 125355399856260)) (node (lf 15772377291) (lf 864791188308672552) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 738667311078342668) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5435957257) (lf 3178861) (lf 6936804511016068513804) (lf 5435957257)) (node (lf 3154468903) (lf 79170474704912) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 1135012667535654956) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105316) (lf 860280998322323492) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 48932092846089) (lf 963859940656201752) (lf 7969939277134040809492) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 819738698689380376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 123158187999296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 1098983323848310826) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 131952334995500) (lf 8707809048879858073636) (lf 8117288054694580748428)) (node (lf 516151) (lf 95667980976156) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 9298140911126400680014) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 945864779774967878) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 1004423676470984774) (lf 90117)) (node (lf 778273) (lf 138551552344108) (lf 8707854084876131860516) (lf 778273)) (node (lf 1564847) (lf 8855220867485170778140) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 1008923970718318676) (lf 1597603) (lf 1597603))) (node (node (lf 9731907719) (lf 3522881) (lf 6789140484234552836104) (lf 9731907719)) (node (lf 30239724199943) (lf 119859854393428) (lf 7969903270327254335548) (lf 30239724199943)) (node (lf 14832722117) (lf 1080966172666970152) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 1004400582834143244) (lf 16980484331) (lf 16980484331))) (node (node (lf 720655664502898824) (lf 3285391) (lf 7305757406889440149516) (lf 720655664502898824)) (node (lf 131403384971431) (lf 95667175669776) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 117653516222508) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1004403882979688484) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107210760) (lf 1080953530968047640) (lf 9003001981259928535060) (lf 84628054252200188107210760)) (node (lf 35737953558553) (lf 963853888912719896) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 117661569302606) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 1004410480989077554) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3326229) (lf 1099000918181838922) (lf 1597579)) (node (lf 1826971) (lf 13087801408) (lf 990883183661285414) (lf 1826971)) (node (lf 1614019) (lf 7896134290838605381660) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 9298167937122211463254) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3244363) (lf 8707628889501600137224) (lf 11476770955)) (node (lf 31338833174565) (lf 1008926176385433690) (lf 8117477227315245695044) (lf 31338833174565)) (node (lf 1695823) (lf 136347495596072) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 972882532268441612) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 3375485) (lf 7969939272735994298380) (lf 12013756563)) (node (lf 7583686673) (lf 7600923328666862616592) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 102266258800686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125068344) (lf 972882533879054372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7969822186296669536392) (lf 107212853379100) (lf 7748398213060121411620) (lf 7969822186296669536392)) (node (lf 1116998273120780440) (lf 131951596797976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853149) (lf 138553095848026) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 1004411580903374904) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 1098993770618060882) (lf 10000343173)) (node (lf 6510092321) (lf 927848737836482614) (lf 8117414162626811232298) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 5637505064) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974503) (lf 738665112055087112) (lf 1974503) (lf 1974503))) (node (node (lf 9731940491) (lf 3359063) (lf 8707836055084459556872) (lf 9731940491)) (node (lf 129205167055019) (lf 83572547584016) (lf 7969939304621831503942) (lf 129205167055019)) (node (lf 62127843434513) (lf 1080959575597105196) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 860285395295158292) (lf 7718199347) (lf 7718199347))) (node (node (lf 702645114753925252) (lf 89619861700624) (lf 747678907372978196) (lf 702645114753925252)) (node (lf 11289920815357227327522) (lf 1008885487811330064) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882073) (lf 9150449847353957941294) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 860290894061338662) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 113262784528424) (lf 7305757420083579682852) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1080947480969510936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 963875879145603136) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067577) (lf 972882535489667132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 1099008059235991647) (lf 11208302727)) (node (lf 1351843) (lf 981890282822516800) (lf 882806687403638840) (lf 1351843)) (node (lf 1613961) (lf 1135002771930857512) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1004421473286946824) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3440993) (lf 8117306059743079727116) (lf 13892722831)) (node (lf 4094009381) (lf 927820693310341136) (lf 9003002015344788996178) (lf 4094009381)) (node (lf 133605092909203) (lf 1008906378532012076) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 1004421474092253204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 7748515297854340235284) (lf 14429659287)) (node (lf 93694038668630720082395158) (lf 10200875032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 9298239972726016966702) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 860290894329774122) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186381) (lf 107214597963820) (lf 9002902910864219226148) (lf 103914386186381)) (node (lf 139100906021021) (lf 783712100156801052) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1080977167783460942) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 990899676537126980) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3440907) (lf 1099000917913403462) (lf 155659)) (node (lf 188431) (lf 927848737299611694) (lf 8707628905994274553894) (lf 188431)) (node (lf 96718788228421268288241696) (lf 105563585773596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1008926169741606996) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 3227973) (lf 7969732104954111623176) (lf 10268844169)) (node (lf 88859811120685952419553314) (lf 136350381572180) (lf 1062952873400860732) (lf 88859811120685952419553314)) (node (lf 14832722061) (lf 981890277923356712) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 882810539720867852) (lf 16980484325) (lf 16980484325))) (node (node (lf 87970662154376) (lf 3277173) (lf 7969840193544191967244) (lf 87970662154376)) (node (lf 1071961176664260774) (lf 9150368766067990708240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 136347495596076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 882810541331480612) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 89620666974236) (lf 7231871364596804927524) (lf 101715094462601)) (node (lf 66524279136281) (lf 1134990677302935576) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 14362001492) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 1004418177570586674) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3522841) (lf 122610311200848) (lf 1089541)) (node (lf 1564815) (lf 14362894422) (lf 8707836071577133973542) (lf 1564815)) (node (lf 1613893) (lf 1134992876326518812) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 9298167939321234718810) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3178833) (lf 8707709954294892953608) (lf 11476885643)) (node (lf 31338833174537) (lf 1080987066810892384) (lf 972885277557784644) (lf 31338833174537)) (node (lf 61028197556295) (lf 1080981565829988392) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1004423672578670604) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3506557) (lf 9003074034455920082956) (lf 1220629)) (node (lf 4362444817) (lf 8855301925681393827856) (lf 4362444817) (lf 4362444817)) (node (lf 118211661586583) (lf 117659421818926) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018101) (lf 990882084351082532) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 1080953531236483100) (lf 9002776810074652622884) (lf 3959660571)) (node (lf 67623924949035) (lf 819738700702728216) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 136355548954736) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 972882535221231672) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 990910671653404760) (lf 13221601413)) (node (lf 15100813469) (lf 1080971125167358006) (lf 8707746001783609655338) (lf 15100813469)) (node (lf 15503909063) (lf 136347495268392) (lf 15503909063) (lf 15503909063)) (node (lf 2040037) (lf 860288693024784392) (lf 2040037) (lf 2040037))) (node (node (lf 10537279629) (lf 3539287) (lf 8707529812508821061644) (lf 10537279629)) (node (lf 1053944578863022218) (lf 702640709391581200) (lf 9003002008747719229510) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 12885426220) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 860290892853379092) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 13087408144) (lf 7969759133148945661972) (lf 85771907383428)) (node (lf 133603213631667) (lf 8043744265628499492880) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 1008901980485746734) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 1004413778718703654) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 119859854393384) (lf 7969840206738331500580) (lf 33537050976269)) (node (lf 68723839311931) (lf 8855401009271242670104) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 8043744292016778559552) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 1099000917242314812) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 6272523563778688778248) (lf 11208417415)) (node (lf 1351717) (lf 113260637093966) (lf 9002893914660080746552) (lf 1351717)) (node (lf 12175328519692063694914) (lf 13825065000) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 1062972116733624328) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3539297) (lf 747674509326467084) (lf 13892706439)) (node (lf 7315365933) (lf 1080943082922639376) (lf 7315365933) (lf 7315365933)) (node (lf 1089988771729391762) (lf 1008908577555300396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1062930883168428052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 7748524305053594992660) (lf 14429642887)) (node (lf 101717107957927) (lf 83568521183256) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 131953610063926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 945860936517435434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 13086916652) (lf 945846087204864036) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 927827290380140572) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 8265105228598277226574) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062972120760156228) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 972888576562495562) (lf 1204357)) (node (lf 1319067) (lf 1008913530592428078) (lf 8117414160427787976742) (lf 1319067)) (node (lf 1153027620231151800) (lf 136349911810076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1117015860944044116) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3162439) (lf 6936723444023752441864) (lf 5033271307)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 8707854098070271393852) (lf 100617059360903)) (node (lf 15906414733) (lf 1135012667535654952) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 891789698409218060) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3375481) (lf 882782498147827724) (lf 5570453523)) (node (lf 4362461229) (lf 9664364560) (lf 4362461229) (lf 4362461229)) (node (lf 51132995510293) (lf 1080983764853276716) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1004411579561197604) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280490633) (lf 878297595318222876) (lf 8707610890496253411364) (lf 119307280490633)) (node (lf 66524279021593) (lf 8264925054926368129048) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 16643981396) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1004423675128807474) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 1004421478253002834) (lf 4630585349)) (node (lf 2214830105) (lf 16107724912) (lf 828755795293700138) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 9298140883638609985564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892551) (lf 118760074371160) (lf 1892551) (lf 1892551))) (node (node (lf 24740957921293) (lf 3342673) (lf 8117459179931387346952) (lf 24740957921293)) (node (lf 3825541129) (lf 1135030262339436640) (lf 8117513256112264724548) (lf 3825541129)) (node (lf 131405532684431) (lf 1080987063388209192) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952557) (lf 1098955282677751820) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 7231862348601457147924) (lf 10182728842672787832836)) (node (lf 7583834153) (lf 7896134284241535614992) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061472918) (lf 136351119769646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114361) (lf 1062972118612672548) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 10939105320) (lf 8707664933691781955620) (lf 10537361555)) (node (lf 103916399648923) (lf 8855301930079440338968) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 8265123229802647207990) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1098983324787834936) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 1098997069152944216) (lf 7231862348606289805445)) (node (lf 12953329809) (lf 102265520816186) (lf 9002983978956046925866) (lf 12953329809)) (node (lf 14564253893) (lf 864786790262095912) (lf 14564253893) (lf 14564253893)) (node (lf 7315742795) (lf 1004411577682149384) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3440987) (lf 6789140486433576091660) (lf 3154255887)) (node (lf 3020251149) (lf 702640712344371216) (lf 9002983996548232970314) (lf 3020251149)) (node (lf 63228026200147) (lf 14630469676) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315699) (lf 891794096455729172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 864780748316999696) (lf 828743700665794580) (lf 1677910023)) (node (lf 1089973376620322978) (lf 9298140877041540218896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711885015) (lf 9150548926545760272430) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 1004421475300212774) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 131954482479144) (lf 882795692287361060) (lf 85835946946058649289785356)) (node (lf 35738221912093) (lf 9150666008041444212760) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 8855446067257749012544) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969217) (lf 1004413780731969604) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3506491) (lf 8707493781512778776584) (lf 1122313)) (node (lf 10773348921001831055364) (lf 1008919577168183374) (lf 9002956965054864048184) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 16107044904) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 860268902083624972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957193) (lf 3424615) (lf 7969759128750899150860) (lf 1140957193)) (node (lf 59926403915789) (lf 9664036880) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369477) (lf 1008911876090232876) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110105330) (lf 1099000914557960212) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 945837291111841812) (lf 31337759285257)) (node (lf 135801968418983) (lf 1116976278524985368) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 138550948364346) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 1004423674591936554) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730837) (lf 119859854393388) (lf 1098968476817162276) (lf 121508719730837)) (node (lf 1564735) (lf 1080949679992438812) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 909835982755938374) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 1062972121162809418) (lf 1204359)) (node (lf 1826977) (lf 13087719478) (lf 7969876236634862157862) (lf 1826977)) (node (lf 565315) (lf 7600923335263932383260) (lf 565315) (lf 565315)) (node (lf 1876133) (lf 9150566962934502342742) (lf 1876133) (lf 1876133))) (node (node (lf 5033517067) (lf 3293511) (lf 8117315064743311228936) (lf 5033517067)) (node (lf 1035923583015338118) (lf 1117010366271782998) (lf 7969885260326791331908) (lf 1035923583015338118)) (node (lf 129755929673868) (lf 117653516222504) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 122604942393356) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 3506553) (lf 972854491232206860) (lf 12013707411)) (node (lf 3154452497) (lf 131951059927056) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400632852) (lf 1117024657037197356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070710259515480) (lf 122606553006116) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 119309428007049) (lf 837759151358033948) (lf 7231889378995314442276) (lf 119309428007049)) (node (lf 105565532897432) (lf 113259898847256) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305051) (lf 131955757547606) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 1099000916571226162) (lf 974943) (lf 974943)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1062964973599031378) (lf 2483200005)) (node (lf 2214797329) (lf 16912449603) (lf 7305757423382114566186) (lf 2214797329)) (node (lf 1630279) (lf 360488) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004379691844468744) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605194) (lf 3293523) (lf 990866690986868744) (lf 9887652997286160605194)) (node (lf 90068884532267570048622626) (lf 1135043458626453624) (lf 9003002007648207601732) (lf 90068884532267570048622626)) (node (lf 1071978770998018190) (lf 11677319212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 1004392886789505044) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 878285499884830736) (lf 8117306064141126238228) (lf 10182981046450943836164)) (node (lf 11216124835161132302352) (lf 9150512881256066826256) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 66526426882133) (lf 7896071250339426730030) (lf 66526426882133) (lf 66526426882133)) (node (lf 16711884985) (lf 860285396503117862) (lf 16711884985) (lf 16711884985))) (node (node (lf 12550627475) (lf 1335336) (lf 7969822192339821985828) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 8265069170114444247064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 8043708263219759530048) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 909832140706365500) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 1098999268176199772) (lf 2617368583)) (node (lf 303139) (lf 1008913531397734458) (lf 8707709977384637136946) (lf 303139)) (node (lf 14564253833) (lf 981880382318559272) (lf 14564253833) (lf 14564253833)) (node (lf 16040960235) (lf 945830694914506760) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3277149) (lf 7453223273088327909388) (lf 5301985295)) (node (lf 59926403964965) (lf 79167790317584) (lf 1098997064119550032) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 16912449580) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867109) (lf 122605479264276) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 8707709960891962720276) (lf 5838921751)) (node (lf 1499191) (lf 702645107706527768) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 8855446057362144362542) (lf 136904298930329) (lf 136904298930329)) (node (lf 9298289549712696230074) (lf 1098983323579875366) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 95668450738220) (lf 8707745998485074772004) (lf 85837127663780156267462668)) (node (lf 11658900736126696767532) (lf 864776894657396764) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 972885284470063172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 8707529810309797806088) (lf 9740061023700435124228)) (node (lf 125355399856260) (lf 1135020368882270286) (lf 9002893916859104002108) (lf 125355399856260)) (node (lf 14698504331) (lf 927841584031383592) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 1004392886252634124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907356971112272592904) (lf 3195245) (lf 828739302619283468) (lf 82209907356971112272592904)) (node (lf 25841409253391) (lf 1008885487811002384) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 113255335444524) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 1004396186398179364) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 963877532842246168) (lf 8117513229723985657876) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 837753097467297816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 131954281152576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 1099000916034355242) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 131954482479148) (lf 9002956954059747770404) (lf 8117414157133615939732)) (node (lf 516143) (lf 6715398554930970476572) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 8855446074954330406990) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1004418178912763974) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 1062958370959122502) (lf 155653)) (node (lf 221207) (lf 11678277678) (lf 9003074047650059616292) (lf 221207)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1080981565829988436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3547567) (lf 6936714436824497684488) (lf 10268778631)) (node (lf 56628540203047) (lf 123156241842260) (lf 8707773033276978577468) (lf 56628540203047)) (node (lf 15906463941) (lf 927847081589604392) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 860288693293219852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724123619464) (lf 3457393) (lf 7453331359479384997900) (lf 79724123619464)) (node (lf 131403384971407) (lf 7084333429808762830864) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 119852807913516) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 846766894127480868) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252200188107194376) (lf 1116982327987077144) (lf 6272640672762163413028) (lf 84628054252200188107194376)) (node (lf 66524816023607) (lf 1008889885857513496) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 119860592590926) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 1004411580500721714) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3424537) (lf 122609640030288) (lf 1335443)) (node (lf 1237135) (lf 13826023502) (lf 1062940778772955174) (lf 1237135)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9150666042126304673878) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3359055) (lf 828737103596027912) (lf 13624254603)) (node (lf 22542605918217) (lf 1080983770423492698) (lf 8707773037675025088580) (lf 22542605918217)) (node (lf 44535523139655) (lf 138546787287080) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 972854491702034444) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 3391869) (lf 9002956940865608237068) (lf 14161240211)) (node (lf 4362444841) (lf 864770298930003984) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215052822) (lf 105564793733166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130805) (lf 972867685841567780) (lf 16712130805) (lf 16712130805))) (node (node (lf 7969822190145161576584) (lf 963877533110681628) (lf 7969759141945038684196) (lf 7969822190145161576584)) (node (lf 136352328261784) (lf 136349643374616) (lf 136352328261784) (lf 136352328261784)) (node (lf 16980386013) (lf 131956428636256) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 1004413779926663224) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1098993765584724050) (lf 11074084997)) (node (lf 10805813401) (lf 107214598209590) (lf 8707709972986590625834) (lf 10805813401)) (node (lf 12027736546106338197510) (lf 117653515894824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040039) (lf 1004392885984198664) (lf 2040039) (lf 2040039))) (node (node (lf 10537246859) (lf 3408215) (lf 6051198665889813790732) (lf 10537246859)) (node (lf 837765199679471754) (lf 7084234350616960499728) (lf 8117513257211776352326) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1135002771930857516) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 801722103908155412) (lf 16577896691) (lf 16577896691))) (node (node (lf 702645114753925252) (lf 107212047745040) (lf 7748380189865518874644) (lf 702645114753925252)) (node (lf 11289920813158002606098) (lf 1080943082922999824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769429) (lf 9298023799943902789678) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332443) (lf 882810541465698342) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 10939433000) (lf 7453331372673524531236) (lf 8043618171440365453450)) (node (lf 1548349) (lf 1116976278525345816) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 1008911876090396736) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067569) (lf 990896933999181884) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 1099008066416705644) (lf 13355786375)) (node (lf 1368227) (lf 1008911880586788928) (lf 7748515317645549535288) (lf 1368227)) (node (lf 1777801) (lf 12214255656) (lf 1777801) (lf 1777801)) (node (lf 16040943787) (lf 990866691188293640) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3473761) (lf 8707601870102859120652) (lf 11745222795)) (node (lf 3020201997) (lf 79170474672144) (lf 9003074072938827055186) (lf 3020201997)) (node (lf 133605361344659) (lf 1080963973643681836) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 990896931314827284) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 89620398538776) (lf 7969876226739257507860) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 819738698689347608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694859) (lf 102266795671606) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 882810541734133802) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 102265520603180) (lf 7969903257133114802212) (lf 121506572230797)) (node (lf 139101174472861) (lf 10469343260) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1117005965339295822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 1004423676336767044) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 122609103142986) (lf 77978150488493595035746308)) (node (lf 778263) (lf 107214061338670) (lf 828753596270444582) (lf 778263)) (node (lf 106115557171361) (lf 10469670940) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693605) (lf 1080983764853276756) (lf 7315693605) (lf 7315693605))) (node (node (lf 684626317392527492) (lf 3260741) (lf 8117306057544056471560) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 136352529055828) (lf 8707809062073997606972) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 1008911876090232872) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 882782499154460684) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 3309941) (lf 8117414146134136815628) (lf 1204243)) (node (lf 1071961176664260750) (lf 9297942718657935556624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 138546787287084) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 882795693293994020) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007063) (lf 107212853018652) (lf 747687703466000420) (lf 119309428007063)) (node (lf 35737953443865) (lf 95667712540696) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 14630469716) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 972882534818578482) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3375389) (lf 134155384815696) (lf 872488965)) (node (lf 1826959) (lf 14631329882) (lf 9002983976757023670310) (lf 1826959)) (node (lf 1459221260487139394) (lf 8043744272225569259548) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13208400242012120989734) (lf 9150666047623862812768) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 13624369291) (lf 3211601) (lf 882780299124572168) (lf 13624369291)) (node (lf 3825541157) (lf 1080987068958376032) (lf 1062957271447371844) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 1117010363385823272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 1062954524816015372) (lf 7584194641) (lf 7584194641))) (node (node (lf 15944596496403) (lf 3539325) (lf 6272631656766815633428) (lf 15944596496403)) (node (lf 7583834157) (lf 9150449830861283524624) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571270) (lf 119858445107246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1004423674189283364) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 6789203550022498926628) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 864774696976515096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 138554572243056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 1004421476508172344) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 1004423677678944344) (lf 11074183301)) (node (lf 10805780625) (lf 1135014320695902262) (lf 972870983906623530) (lf 10805780625)) (node (lf 14430036103) (lf 138546786959400) (lf 14430036103) (lf 14430036103)) (node (lf 2040049) (lf 1004403881100640264) (lf 2040049) (lf 2040049))) (node (node (lf 10537246853) (lf 3277145) (lf 6125057699778824273932) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 702640709660016656) (lf 7969939306820854759498) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 13825065004) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880275) (lf 882810540257738772) (lf 16577880275) (lf 16577880275))) (node (node (lf 85772108734596) (lf 878301992559493136) (lf 8707628896098669903892) (lf 85772108734596)) (node (lf 133602945163411) (lf 8265105194513416765456) (lf 133602945163411) (lf 133602945163411)) (node (lf 12691792317210438565912) (lf 1080959575597416494) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980599003) (lf 945860936248999974) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 123156241842216) (lf 8117414159328276348964) (lf 51129237020685)) (node (lf 33539064438813) (lf 9150548914451132366872) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 8265105220901695832128) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 1004411581708681284) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 6789032397843495747592) (lf 13355901063)) (node (lf 10773096719422698307588) (lf 113262784577614) (lf 9002920936257845018680) (lf 10773096719422698307588)) (node (lf 12175256455500754599946) (lf 688168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 1098983321566609416) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3162467) (lf 8707610877302113878028) (lf 13892968591)) (node (lf 7315234829) (lf 1116971880478474256) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 1080966172666970156) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 1062972117538930708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 13087473688) (lf 9002902902068126203924) (lf 14429905047)) (node (lf 135802102669491) (lf 963853888912687128) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 136351656640566) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1004418177033715754) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 117658683621420) (lf 972867685371740196) (lf 121506840682637)) (node (lf 1135012671898730652) (lf 85767544471580) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 8855401038958056620110) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1098986074036666436) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1004421477716131914) (lf 1335429)) (node (lf 1319063) (lf 1080971124630487086) (lf 8707709970787567370278) (lf 1319063)) (node (lf 9445602264933595545760) (lf 138548935098396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941733) (lf 1135030259721961556) (lf 1941733) (lf 1941733))) (node (node (lf 2885804043) (lf 3211591) (lf 7231871349203642138632) (lf 2885804043)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 9003002003250161090620) (lf 127005875364007)) (node (lf 15906611341) (lf 113255335444520) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 1004411577950584844) (lf 7449731119) (lf 7449731119))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 9002893890470824935436) (lf 82814444134824463330082835)) (node (lf 3154485265) (lf 117657408552976) (lf 3154485265) (lf 3154485265)) (node (lf 64327672045589) (lf 1080987063388209196) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 909832139095752740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119309428007061) (lf 10940022812) (lf 6567806592340562624548) (lf 119309428007061)) (node (lf 106115288719513) (lf 9150368770466037219352) (lf 106115288719513) (lf 106115288719513)) (node (lf 12839492374438441861204) (lf 16912449620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 1062954527366152242) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 990907379560972370) (lf 1409392645)) (node (lf 2214830097) (lf 16644333688) (lf 7969822195638356869162) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 8855446047466539712540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892519) (lf 129755190755423) (lf 1892519) (lf 1892519))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 8117477194329896861704) (lf 80999653353768227677749252)) (node (lf 10920724715757726105608) (lf 1135030264486920288) (lf 9002956971651933814852) (lf 10920724715757726105608)) (node (lf 1071978770998051014) (lf 1117015860944044072) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1099000914021089292) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 738671708118220820) (lf 83418980732527781374738436)) (node (lf 7583637521) (lf 8043708236831480463376) (lf 7583637521) (lf 7583637521)) (node (lf 9076798001593970114710) (lf 138550143057966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 1098983323445657636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361547) (lf 4496654376) (lf 6936804524210208047140) (lf 10537361547)) (node (lf 138001394393267) (lf 9150449835259330035736) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 7600923351756606799930) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1099000916973879352) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1098997064119607384) (lf 1105927)) (node (lf 15100813457) (lf 107214866645050) (lf 9003001993354556440618) (lf 15100813457)) (node (lf 1630405) (lf 927837185984806952) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 909801897895477256) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3490139) (lf 6936714439023520940044) (lf 5301739535)) (node (lf 7315234859) (lf 8043483056850111528976) (lf 9003002010946742485066) (lf 7315234859)) (node (lf 50033483997203) (lf 15033172012) (lf 50033483997203) (lf 50033483997203)) (node (lf 16309182643) (lf 1004411578487455764) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 7748461254658811691028) (lf 3691192343)) (node (lf 1089971177395601554) (lf 9298167898639304491024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564384921) (lf 8265123225404600696878) (lf 14564384921) (lf 14564384921)) (node (lf 16846250203) (lf 990896932522786854) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 136350381572136) (lf 7748515306650433257508) (lf 85837127537679366701088780)) (node (lf 68723839311917) (lf 85764860084252) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 9150593972437638709312) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 122608700489796) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541129293831) (lf 3522875) (lf 6051198663690790535176) (lf 22541129293831)) (node (lf 10773348923200854310916) (lf 1008919579315667022) (lf 8707836081472738623544) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 16643981352) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 1004384090159480844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44531361882121) (lf 3506535) (lf 8707628891700623392780) (lf 44531361882121)) (node (lf 59927477723149) (lf 837748699420786704) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 1080969471201902636) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498596) (lf 860278799299035172) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 48929945329673) (lf 927848735823216664) (lf 972858889278717972) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 783709901133545496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 12885590080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 1062954526829281322) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 123156241842220) (lf 7969939285930133831716) (lf 121508719730829)) (node (lf 532543) (lf 1116978477548273692) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 8855419053356566134862) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1004413780866187334) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1098989367538040895) (lf 1597575)) (node (lf 1269911) (lf 12483584058) (lf 9002893904764476096550) (lf 1269911)) (node (lf 581699) (lf 8043645193033766928412) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9298140915524447191126) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 8707610875103090622472) (lf 80396297311661228071944203)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 8117459212916736180292) (lf 1035927981061849222)) (node (lf 129757137682572) (lf 119852807913512) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 945860934504169484) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 3539321) (lf 990868890010124300) (lf 14161191059)) (node (lf 7583686697) (lf 136349106503696) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 1135039055815114796) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 945860936114782244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6789122479188201341064) (lf 878304192388087836) (lf 7305676355290286866468) (lf 6789122479188201341064)) (node (lf 136352328261814) (lf 10201235480) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103322218715) (lf 136353804124246) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1004406083345154104) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1062964968028889170) (lf 4630683653)) (node (lf 4362346521) (lf 16913031292) (lf 7453331375972059414570) (lf 4362346521)) (node (lf 56630687948871) (lf 102258474057768) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 666607518017028104) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 3342675) (lf 1098953083654373384) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 5756068777307456864272) (lf 9002920943954426413126) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 864786790262095916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 860278798225293332) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 734172510832263184) (lf 8707601874500905631764) (lf 10182981046451145187332)) (node (lf 1466419) (lf 9298086833846011674640) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 8043645202929371578414) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812229816) (lf 1004400584578973734) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 1597480) (lf 8707691955289546227748) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9150512885654113337368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 8265069192104676802624) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 1004413780195098684) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4765048839) (lf 3326257) (lf 1098999263142862940) (lf 4765048839)) (node (lf 319523) (lf 1080971125435793466) (lf 1062947375842721842) (lf 319523)) (node (lf 1630345) (lf 1008901980485435432) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 1004418174752014344) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3318163) (lf 738667310071709708) (lf 9731956875)) (node (lf 33538124898317) (lf 783705503087001616) (lf 1098999263142838352) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 864791188308672556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 945860935041040404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 1008913528579162128) (lf 9002857866071852417044) (lf 10268893331)) (node (lf 31339772796967) (lf 8855139800492854706200) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 9150593962542034059310) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1099000915765919782) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 1335340) (lf 891802891542118436) (lf 85837127663781805736230924)) (node (lf 11658900734477227884572) (lf 85767544438812) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942181) (lf 963883575726997582) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 972885278027612228) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 9002677715489687502856) (lf 9740061028098481635332)) (node (lf 1368103) (lf 117658683621460) (lf 7969885255928744820796) (lf 1368103)) (node (lf 15772246155) (lf 1080963973643681832) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314358828) (lf 860280996711710732) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724190736521) (lf 3244397) (lf 7969822179145682452492) (lf 79724190736521)) (node (lf 61026049810471) (lf 1080943082922672144) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 963883575726948396) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 860285396368900132) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054144109948558278664) (lf 981891931351760920) (lf 9002956945263654748180) (lf 84628054144109948558278664)) (node (lf 9076653868811560468630) (lf 864774695634173976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 136352327729216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 860288695843356722) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 136350381572140) (lf 8117540260117842952228) (lf 8117414157133615939724)) (node (lf 1581247) (lf 7084333436405832597532) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 972886383981690950) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 1098987168514752575) (lf 286725)) (node (lf 221199) (lf 13087653934) (lf 6936741474914936373286) (lf 221199)) (node (lf 4362575929) (lf 100066027552796) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 1117010363385823316) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 3178821) (lf 7231862342004387381256) (lf 9731907717)) (node (lf 56628003266567) (lf 123158389325908) (lf 9002920938456868274236) (lf 56628003266567)) (node (lf 13624713357) (lf 105558753935400) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 1004403881369075724) (lf 16175177957) (lf 16175177957))) (node (node (lf 87970662170764) (lf 3482023) (lf 846753701128798220) (lf 87970662170764)) (node (lf 131403384938639) (lf 783705505637187600) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 123151745450028) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 860290893927120932) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 6789149506826970382372) (lf 84122774184073)) (node (lf 31339772715033) (lf 1080947480969183256) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605909) (lf 123159127523406) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1004413779524010034) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3473689) (lf 118760074313808) (lf 1597587)) (node (lf 1564823) (lf 1335380) (lf 1098969576328790054) (lf 1564823)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 8855446081551400173658) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3457359) (lf 7969822176946659196936) (lf 11476787339)) (node (lf 3825541159) (lf 1117012567442522202) (lf 9002920942854914785348) (lf 3825541159)) (node (lf 61028331806795) (lf 981902372551442472) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040714415) (lf 1004421473555382284) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 3416479) (lf 8117540246923703418892) (lf 14161436819)) (node (lf 3020234769) (lf 7896071233846752313360) (lf 3020234769) (lf 3020234769)) (node (lf 119311441748167) (lf 113261375242286) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 1004421475165995044) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969822190145161560200) (lf 981891931620196380) (lf 8117333094534983532580) (lf 7969822190145161560200)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 136354475212896) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 122607895183416) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 1099000918718709842) (lf 10000375941)) (node (lf 10805813393) (lf 981891933365026870) (lf 882798990822244394) (lf 10805813393)) (node (lf 12027736550504384708614) (lf 123151745122344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081637) (lf 860278797419986952) (lf 16712081637) (lf 16712081637))) (node (node (lf 86321394720901) (lf 3424599) (lf 6789068428839538032652) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 7600743184681767469072) (lf 9002956972751445442630) (lf 1053944579064422562)) (node (lf 1513271053890756686) (lf 12214255660) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 828743701672427540) (lf 16846332147) (lf 16846332147))) (node (node (lf 85772108734610) (lf 878297594512916496) (lf 7969741118750436147220) (lf 85772108734610)) (node (lf 11289920815357025861650) (lf 1116971880478834704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287332377) (lf 963865983540953134) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 1004410480183771174) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 13086916648) (lf 846766895268331556) (lf 1286173)) (node (lf 35738222026797) (lf 8043744270026546003992) (lf 35738222026797) (lf 35738222026797)) (node (lf 106389051217826615441096736) (lf 1080969471202066496) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067553) (lf 1004423675799896124) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 5460866824533992112136) (lf 11208351879)) (node (lf 1400995) (lf 1080969474624847936) (lf 7969876246530466807864) (lf 1400995)) (node (lf 118760544960648) (lf 12482723880) (lf 118760544960648) (lf 118760544960648)) (node (lf 16846250187) (lf 1004423672310235144) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3490145) (lf 9002749775282748817420) (lf 13892706443)) (node (lf 7315234853) (lf 963849490866176016) (lf 9003002018643323879512) (lf 7315234853)) (node (lf 1089990970954113218) (lf 1116992771199516716) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101522781798484) (lf 990873288258060308) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 89620398571544) (lf 8117450179329202356244) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 864774695634141208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 105565330604086) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 1004410480452206634) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 105564055535660) (lf 8707773020082839044132) (lf 121508719730843)) (node (lf 105565801365660) (lf 837755296490553372) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892581) (lf 1135020364117213262) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 1062957277017636932) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1004418179181199434) (lf 1106053)) (node (lf 778255) (lf 963877534318641198) (lf 7969822193439333613606) (lf 778255)) (node (lf 141300197728441) (lf 119857237147676) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 1135026961187029076) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3293509) (lf 8707601867903835865096) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 138551552344148) (lf 9002956967253887303740) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 1080969471201902632) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 1004410478438940684) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3342709) (lf 8707709956493916209164) (lf 3422724115)) (node (lf 1071961176664227982) (lf 105562780467216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 1008923970718318636) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 1004410480049553444) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954912905) (lf 89620667007004) (lf 7969741127546529169444) (lf 88520954912905)) (node (lf 66524816023593) (lf 7084333434206809341976) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 15033172052) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 1004421476105519154) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 972892981051457618) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 15033983072) (lf 8707854085975643488294) (lf 8191210140627507527822)) (node (lf 1459212463387459588) (lf 8265105201110486532124) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1958119) (lf 105012756471820) (lf 1958119) (lf 1958119))) (node (node (lf 13624500363) (lf 3244369) (lf 7748515291257270468616) (lf 13624500363)) (node (lf 2751766537) (lf 1117015863829921888) (lf 1098986069003206724) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 1008926169741606952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 1062972117002059788) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46731190509587) (lf 3359103) (lf 6789140490831622602772) (lf 46731190509587)) (node (lf 7583670289) (lf 9298023783451228373008) (lf 7583670289) (lf 7583670289)) (node (lf 8191327264458147414166) (lf 123156980039726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 1062954526426628132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127827) (lf 1116999920441557020) (lf 6936777502612443775012) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 7896071238244798824472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 138555109113976) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 1062954527768805432) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1062968272133914712) (lf 13221666949)) (node (lf 12953329817) (lf 864793393975787578) (lf 1062942977796210730) (lf 12953329817)) (node (lf 127008023109831) (lf 11677319208) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549855972) (lf 882810539452432392) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 702640716170477700) (lf 3359067) (lf 6272631652368769122316) (lf 702640716170477700)) (node (lf 3020251173) (lf 85771570872336) (lf 8117513259410799607882) (lf 3020251173)) (node (lf 1728595) (lf 688172) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004410478975811604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 837759150552727568) (lf 9002776801278559600660) (lf 1237015)) (node (lf 133603213598867) (lf 8855401004873196158992) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272279) (lf 1135002771931168814) (lf 15101272279) (lf 15101272279)) (node (lf 16980598971) (lf 1004418176765280294) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 123158389325864) (lf 8707709969688055742500) (lf 51131384569877)) (node (lf 68723570860077) (lf 8855446045267516456984) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942040) (lf 8855401031261475225664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034753) (lf 909834889686761540) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 6936606350433440595976) (lf 13356032135)) (node (lf 10773348923201055662114) (lf 963883583041880142) (lf 972878680488017976) (lf 10773348923201055662114)) (node (lf 12175328513094792527882) (lf 14362001448) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722712109) (lf 1098953083654496264) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 6936741460621285212172) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 1134986279256391696) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 927847081589604396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1098983322371915796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7896026202252887867526) (lf 878301993096364056) (lf 7748542319452104507412) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 1008889885857480728) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 138550679928886) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 972882534281707562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 117660831105068) (lf 990882084149657636) (lf 103914386137229)) (node (lf 138551150198940) (lf 981870486713892892) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876131) (lf 9150548944137946316878) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 1098986069003329604) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1004423676739420234) (lf 1597573)) (node (lf 1319055) (lf 1116999921649516590) (lf 882796791798988838) (lf 1319055)) (node (lf 1153027620231151776) (lf 8043618171436002656284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007269) (lf 1117024657037197396) (lf 2007269) (lf 2007269))) (node (node (lf 5033287691) (lf 3227975) (lf 747672310303211528) (lf 5033287691)) (node (lf 819750800901554310) (lf 1080981569252753494) (lf 9003074060844199149628) (lf 819750800901554310)) (node (lf 129757137682628) (lf 1008919572671741992) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194347) (lf 909804096918732812) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 3424633) (lf 9002902897670079692812) (lf 10134659219)) (node (lf 7583686701) (lf 119856431841296) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 1117015860944044076) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 909817291058266148) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 13087506460) (lf 6789167521225479897124) (lf 101715631349897)) (node (lf 136902151184567) (lf 100065759117336) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839366271999406669852) (lf 119861129461846) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 1062972119552196658) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 990907373118521426) (lf 2483134469)) (node (lf 4362346525) (lf 16644595832) (lf 8707691958588081111082) (lf 4362346525)) (node (lf 1876165) (lf 9298167905236374257692) (lf 1876165) (lf 1876165)) (node (lf 16040911047) (lf 860264503768612872) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 945830694042075144) (lf 9887580933094851559428)) (node (lf 32438747504683) (lf 1117024662070427760) (lf 8117540277710028996676) (lf 32438747504683)) (node (lf 999912930287337614) (lf 1117024657037197352) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 860277698713649172) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187346) (lf 3506559) (lf 7748371182666264117268) (lf 10182981046451145187346)) (node (lf 7583834129) (lf 8265069165716397735952) (lf 7583834129) (lf 7583834129)) (node (lf 1777753) (lf 7600923345159537033262) (lf 1777753) (lf 1777753)) (node (lf 17249018073) (lf 1098968476817285156) (lf 17249018073) (lf 17249018073))) (node (node (lf 12550643867) (lf 95668450738216) (lf 7231952429390097743908) (lf 12550643867)) (node (lf 103916399583387) (lf 7896134288639582126104) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 8265006138411358617658) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 882810542942093372) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 1099000919121363032) (lf 2617319431)) (node (lf 15101075617) (lf 963877535123947578) (lf 9003074050948594499626) (lf 15101075617)) (node (lf 13356277897) (lf 95663149137960) (lf 13356277897) (lf 13356277897)) (node (lf 8255266891) (lf 1004413776705437704) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723147) (lf 3539291) (lf 7231862344203410636812) (lf 5301723147)) (node (lf 33538124898341) (lf 8264843985735028801552) (lf 972892974139195472) (lf 33538124898341)) (node (lf 50033618214931) (lf 16107044908) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 909832138022010900) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 107212048072720) (lf 8707691946493453205524) (lf 5838675991)) (node (lf 1089973376418857106) (lf 9298239956233342550032) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950553) (lf 8855419035764380090414) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 1004423674323501094) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 138549404860456) (lf 7969876235535350530084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 783712100156768284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 9298167925027583557696) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050873) (lf 945863680263340100) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541666230281) (lf 3277117) (lf 7231790284410349322248) (lf 22541666230281)) (node (lf 15302172834) (lf 1080977173353726030) (lf 882808886426894396) (lf 15302172834)) (node (lf 13893197963) (lf 16912449576) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 860277698176778252) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435957261) (lf 3539303) (lf 6936777489418304241676) (lf 5435957261)) (node (lf 1433647) (lf 864770297587662864) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1116998268757737516) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908754148) (lf 1004393987374891044) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 48932092846101) (lf 107212584943640) (lf 1098959680724140052) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 10200907800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 119859653066816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 1062972119015325738) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 123158389325868) (lf 8117513238520078680100) (lf 6936696433977169445004)) (node (lf 516155) (lf 1134992876326191132) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 9150566958536455831630) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 122608834707526) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1098989372571549770) (lf 1204363)) (node (lf 1269903) (lf 13087752250) (lf 909818389563260966) (lf 1269903)) (node (lf 614467) (lf 8265006121918684200988) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 8855446079352376918102) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3162443) (lf 6936741458422261956616) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 1135024766928781398) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 1062970471896088716) (lf 123151745450024) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 945832893937762316) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 3187075) (lf 1062926485121794060) (lf 12013723795)) (node (lf 4362461201) (lf 138548129792016) (lf 4362461201) (lf 4362461201)) (node (lf 48934106587207) (lf 1135043453861691436) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466033208) (lf 945846088077295652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969714099905612644488) (lf 864780749122306076) (lf 7453250307880231714852) (lf 7969714099905612644488)) (node (lf 1116998273120780440) (lf 117657945423896) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709890977949) (lf 123159932829786) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 882810542673657912) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 1062972121699680338) (lf 4630814725)) (node (lf 6509830169) (lf 878304194132918326) (lf 846770193803214890) (lf 6509830169)) (node (lf 47834057990151) (lf 105557411594280) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1004384089891045384) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605188) (lf 3424597) (lf 9002956938666584981512) (lf 9887652997286160605188)) (node (lf 90068884532266470469812234) (lf 684626310882066448) (lf 972886377069412422) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 95663149137964) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 747678908379611156) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657363) (lf 878287698908119056) (lf 9002749779680795328532) (lf 86321931657363)) (node (lf 32439284424723) (lf 963849490866536464) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 8265006131814288850990) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 860288695038050342) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 107214866432040) (lf 9002839860469435924516) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 963853888913047576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 8855365002464456196160) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 122608163618876) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 1099000919389798492) (lf 9597689991)) (node (lf 352291) (lf 1135014320964337722) (lf 9003001997752602951730) (lf 352291)) (node (lf 1777861) (lf 1080959575597105192) (lf 1777861) (lf 1777861)) (node (lf 15906726091) (lf 972882532000006152) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3375457) (lf 7748371178268217606156) (lf 9731956871)) (node (lf 59927477723179) (lf 9664004112) (lf 8117540285406610391122) (lf 59927477723179)) (node (lf 133605361377491) (lf 100061195714604) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306045013) (lf 1004418175557320724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 7305793440084505690132) (lf 10268893319)) (node (lf 30239992635415) (lf 83565836828696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 9298167915131978907694) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727732084845) (lf 860285396771553322) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 1597484) (lf 7969885242734605287460) (lf 86322065875085)) (node (lf 106115557187741) (lf 1080949679992406044) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 981897974504915022) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 1004421477313478724) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061028098951421958) (lf 3440961) (lf 6125057697579801018376) (lf 9740061028098951421958)) (node (lf 30239724216359) (lf 117660831105108) (lf 8707755018878469062716) (lf 30239724216359)) (node (lf 129207314800843) (lf 864793387331960872) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1004396184787566604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 3309933) (lf 8707691942095406694412) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 1116971880478507024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158341) (lf 1008919572671741996) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1004400584444756004) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 1008895936929988632) (lf 8707836061681529323540) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 927825091356885016) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 138551351017536) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 1004403883919212594) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270363) (lf 136352529055788) (lf 8707836070477622345764) (lf 270363)) (node (lf 1564859) (lf 783712102706954268) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 9298167932724164952142) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1004421477447696454) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p34207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6ca0fc8e3122f246448b4ba98b6208e42c785c896cb2ea4a0f8b67070a2d92a0fc391071631e25d4c39307120e3c5d4541d990e32242688c8aa83718d4327541980c61896021808c80a3189402854178216221aa0ad169257213dc95a5413a3064aec28092e2a823106c01e8139277e10ca275c6d509d5503e2de870f089614caa06c5bd26124fbc3878532a43b45249148501243949ee8ae928f0a0249eaa05c2510ab20682275c12709d550260d684d10acd501e213866b0c0950162fa801d0539500e2dc855904a21f6c2e943bf87fe0efaa00c4ed09ce059c2aa8532a7ff086c114819ca7fb047427653fb802e007404653f9a7d64fba9fbc043028a4fd600d808ca7e34fc479653f38b7a16e42af53f19e4213c479353ef80c60a729f6c5bb0b7a139a9f5c63d0c721efa1a2c26106894fa6122819ca3ef10a408e84eaa2771d3c1df5137a3ee44dc27c913aa3ef144c28091f6a7cf1f7420a53e5885213aa403c8dd100d4f8e12681a4a233445c88c84a522414a7e94f92a7094a4aba9f0c2650c6a0a621e0c3ff07814f7e1ff874f07814f760db81fca7b719ac05782ca861f100c18753d987fa0924208427b84c6188c13d42b984be024415c52a58caa196495253d786164f5635286a10c0910be20d842ea7a7097c04882be8baf1f942eb485385c2214a863d3d302f205d486353d3a1fa05cc86444198fd210626b6c0f701f241b25cbcb9727a6359c1c88d6ca7a70e0c1c58d7c972f2e945cb838517314f463e2876ea79f058c29853cd807210d29e5c213043a067a9e4c25f01360afa21ac60b0869214e30586550836097c0488039057e214c21a488f91ba223a9e3c213043a0692998c1110076140c99b93310271208646e8820a78b0e4c37253c38f0e1bca9e0c41b039a4cf49b293bf9122208e43c882280a3014498a53bd8be217cc3ad53098c7e4c229ddc6150c6a1d229dcc5450b914ede3f485d4a76b1fa412b8416a767038408353b187ca4ebe3ee8416a75b1f2420553ab8b621f4426285caa753094c20b53a78836182c218535581224d5298bc609262d4e9698d883ca747186c30a91daa7431ab48e9481d821620729cfc7490fae1efa9cec4250b7e16f4228539b84aa4dfa9cbc7e9272d4e6639487390f7d217e04d82bc8217247c42f41058216085c082427984c6013413c53978b72095c2eb518b81c6040a0d3c2af0552462a0d1c1a3042a069a277c12709dd0d9e1fc8366a72b00cc21880792727200444453918c364c529c7c03308614e36212806901da11429c5c36b26114e26014930f069a0de29c3c61b0093012498a5385805206cc1174859926221629c1c8e1105f249c417474b8a964c923a4c74b0e9218129c0c25326ff0384084429b84ca0a6a984c26526114df61fe87e3072e10629bdc3fd08314de630b87330c9d4dde2128253021201a40718450897316fc07684b8a6eb2204473c8e911cd4dce1298108a6e3011c08b8028a6df0584127839503490eb63a381b107594db61ff87570d2e1efa9b5c5bb07fe1d643df53698daa049c1aa536781c2094c08053658a2e043c09d53638c560174223536180f64d7e41f8801924220029a1c69d0d691fe6303861b0c3246ec933825b007e1fe413a861b237618549a1535985e209d23fcc8450ff2223c30c92670c36106c8dd803f26b14d763a787bea6b723f442053598c0e10c29abc7650cf54d5601680f501714d4e3f68886a6a3096c01b82f304e94d3e12281a0a69b033c0ef81e9045d4d2e030805f001e4cfc9a4c3b7045d4d1e218867b268b222c47ec91111f94cfe0f580ff019d214e99f8852a6870b9c93a47f58fea242c37353418e2605b41bc489f913e4cfe48f8886831f063c0c3822ea67b183c01e851708694cee35986b10f7d4ce6281811102754cde3088274a66b1c4c0b68530906f08e410885c9106e24c446f533382764cc6421881f9206207a392c7250e561efa997c1570dfa060c390932d905223a448d532b8d361ad2994c217042a0c3c3d9837aa64f1a74187532587f2055437f83690e4221a44988912a6471d342bc414d8c3609da0a3c14d0026051a990d32105ce0b948395321a0d20bb484747378146033a393c5b90bad19f639387370f7d19e631a836f00d60a7208cc67d0bb619e208bc119022e08ba25cc6a709714c7e201830c909f16fc25c47fd8ffa213a44dc8dd1135218e43188529127247c44f47ed8fda224a98ec49323e14c6e48f8852a6331fc44504007800e000c32a82bca62f1d9c33d48b982c608ba44ac7f511711fc63f8889490c3228c48888b69097212c490886090c7247c47c430988060c2242ac84b12422152424c91f1091215e431891110ad4c56131827aa62704740a5481791ca241c40b531182ce05ac014530f82d20594014530d82be0574014441787fa105a985c6150d694c26037829ca60f16ec23984b8a60b0f7c12484168df321bc49889228de71be42f586f2a6070b9c17282cf21e94c068ff82ed21c14bfe90282ed21cd2f362a385450a722f3297ecb47168614fc59f52fb842a08740fe52f9842e087c0fe427184b609c297bc2650be60d2c14f52f58f521e840db83bea5e71ea43d3806700d608ba978d2f10a8a14ec70c52f19c5214e470d52ef808e052a976c4f30a0a45ea975c41b0a1a10ba974c2430815) (ReplayFast.packedGroup 6 0x36aca1e8b1ca76f049c36a8356a75b1a74485539581620412183c403060d4d36023934ca71f10a4a00538988024e2241bc5b1106d4d2e00c934aa68f106c9a3430d84ca0c329b2c6fd28694d5e2a29420a6ab100c9eb533f84ca4fe299bc41b27294cbe2a1932ea6630994a2453298a8a508a992c26528194bae8b29414a5d316cca0452198f9a4ee249cc38b264924de30493568e970e2c3a54935849251ba499c325243124c62d9942c925f16e49db492784ca4eea492c3f52759248612d9330886b106c21a491f88364e3a48cc03d2781217e32c885e92230b849aa490b8fce1ad2483c2192651241601d933691d3010499f48dd807a4d921a0c261068109b612d826c8577097c15d42bf84be0afa15ec25f0579172e2d885ca888310742204447883a111a1b4c3f906d10a3e12e828e85170974145428d84ba0a32148c25d052111be20f846e86cb0fe41b2436387f20d8a17fc3fb05fd09ce12d827284df096c137427584b609d21a3c261068d0d0e130834291ab0fd4974440b87ea102a218c41b0861221601e92ea885b106c21644db8842136a221c41d0885111620e844489b3108426c45678b66159a2b5c5b30ad512b62db84ac901722144054883910a220a43ac88510e921b6442886c90572214415421191d2084208ac8e9022920ce4748832915323a4454487991d22352414c8e91051003643c800c90bb21e442e484790f2211a40ac8791029202643c880890cf21e443347f791ba1fda458c8dd1161204e46e88129177237445d4903920e2412453c907114d20ee48c883a8ff724643fd48bf923222fa463c919118d23de493892491a3249c46848ed926223b2467c931119d230e49888c2914b24c4452486f926221ba434c93110d123d6481890a91b7240c46d48cd9206233243bc90310ed236648888d8915f244445748a39222228a408c911102122b649088ac90b7248442d45e5923e17923f5c91f0fd522d648f88b48f3f24e43cf48f392661e7a478c9370f3d23be49a879e91db24bc3cf462d91ee18b241dc8f30c5920e647a862c8bcb23b42f2481b91e2179240cc8ef0bc9084641c8210901720ec1084115903604523fdc81902290276405809c801b1fec00647f78fee00323f9c7f300191fbe3f7800c8fd71fac006535984b618249ac43af87ee0eba2b4c5b30ad114862da85208a4716d429145258b6a1492257c5b7095d11b620f846c88e3107c238446b883e11aa26ec42109b917262d885c88b8b16c42e245c78b62171a976c50d25d950fe121943ea26f0ffc89b53238b764c8a2ebc5b90bad4f9e1fe93e68833095c20c53ef84ca4fba9e7c5bd279d501e1339406a2770ffc89d53fd88524ff29d1c61927454e2e31f938aa75709049d553c98cb24f22a3dc253276513be36a84eea67b106c99e53518c1a4d421d6c3f707590536131814ca6c710749b1532788064c9a185c403061509de1318276897b16fc25e42c584ce0b12164c26705910b1e13382c68aeb16ec2ba4481884e120225bc5bf096d12d62df84b4897716fc25d437788020dda1bdc40106f50df6200837c89cf10a427343c387fe0f0a1dec3ff07790eee1ff83ba853b099414e429984ca0a6214fc265053d0b2e13382ca86a309a41a8435584d20d52274c42909d10a5e13282968a6b16f429a45338b7a14ca298c5bd0a610dd6200837486f310041bc530587fe4c121acc26906b10d4e134835286af09a41ab42cd84ce0b32228c42508a113b621484ec8a5b16f4296452f8b7a14ba209c3fd082510561fe841488230ff420845d38b72174aa3cc69b260d15f62dd857c8af316ec2bc45778b7615da2bdc5bb0af517462dc85d08b9f16e42e745d58b721752a22c4252889501630f8048a7db10a49f653db84ce4f6a301c603280951de3118278a76309249d853358b7a4cd29b4c26926d14d0620093408cf3099433c547588ca5192a39cb1d064e3362a38c6170de151be06593b2a8db0424a35c067053551a60bf946791c6209648c8824a8cb0c441938d3327022c72186c297053a18e4186545d9afa517463a5463861203a4070808ca8c318d414d413b82764efc219545f8c2e193c2f986f090a3246442848c991d22322435c91910d551761928cd8a8b7022ca2cc0e128af093408454558c3609e2a29c6e508665146447890ca43b043ca085145a28a4872a27c249082d51361278416a8972084486544980ce510c14d54478cfe1a1430243078f7e0c1c117544580de18fc228544381d203940144433883610caa20c0170bda4c52a1fc5b10faa172290cc32706522caa8bcc7d50a8e163c0988ba9270650e28b2d16509ea143c2859162a2cb45e428184ff22c945e68bc8517256113ae21484eaa283450490d8517228d4506287850b22814516a1f91450a2e4862a1fc50309fe4502a1ec40301c24c9aa1dc2630c6a4e44007829ca87308dc1e481ab03ad50de28192b2a86b1f342da942d09a2233c4688931124e237c46293b90402148aa19c7cd0a8a163c5d48239286323ac0eb8835910a20d2a17d42f15b60cb4575542f86560cdc624542d83621d1c2688568a3b3022c8eac24d033944de3a783bca26744dc8ea913309fa47622e6c5b10b9950ae2a2853b195150a62a485450a762f22a13c6990d2e1812a12c40102c20dd2a11c2390b1e50862d887cd2772)) (q (ReplayFast.packedGroup 6 0x3af4113821907fa3cfc30d9315008a391c0ce817316c60e045cc55a188020ff451a839d1e7e0e141c48c6884f7011413d559f8e663d6aacec4010806566e0318296aacf150cab3559987ee1d0c476486990d221eaacbc03f2b2b10b4a5d8270ab27099c132830aab23138c29a46cf8da61b3a3b8c7430ee1563e3f29494ab1b09542eb558ba83e1c8aac4c163033d561e054809f0935229e12080d5114e1732ac2c0cb048e07f2ac1c24f0821560601882b10c224d7e03e935f04e555fe0e187590af154863e39520aafb037406f8028aaf71f84aba557984a2523e3ed948eaaef095c49755758496174aab9c2550e4d4bce3d292f3061d55c6380815b06d155be18794c50f4a4c12ab6c3d9056e5352ab5c3d907a233b2ab4c59103b1559e0ab86fd0a4555968e782af2155558e3098432aa1706ac1e8950b29a94dc6051826726e1558611c81ad0b0a526ea4d85c8aa7b08e4a9e55538716554aaafc38b02aa1bfc1b4555d85da0b9c86950ffa1fe0b948de555b8a86152470153018dba4d5a894d30105ce0b94894555982da14d2a63c23f298d060e11f8182aaaf1bf438e4ce182aa055c670555382aa554a090c125024208baaaac7d11639554e3e6823f0a96531a9e8c7410b0e4f42aa8c3ff036e08baaa7c1b7078155360dc84790af537963d087530eae4c2c3024b479bca13045a3554b81960412aa4c6a701da12eaa8cc15b2a31551e05195458cc20b22aa1c2c9014e028c08354e787c6539aaa0c1b7227554fe36586f4aa7b06ac3a38585075e542ea8581d8aa7703a4149830eaa73010406755378c3a1bc2a8dc6a72a3554d6112837caa6719a416555318e821dc2a97c7ab0e1a1c4c8fb8578aa5b0c24160930eaa570d24a2148a7895a229c47255238b1a08fca91552982360d42a93c16d0a6554960b18532aa47151ca90c5c928fe1dbaa40c7c72901547ea21830eaa3b10a42138576aa3703b418755198e020d9aa8bc4b927b65222a8ac01b028554462399510aa2706f411755118f421e942bd950f843e213aa86c92d03b1542e4198872a23b447417291eeaa1324b43b75507808e033aa32d46503b1541610f857aa91303b4a445503902a2242a80c891086153fe07194910975534e12594d2a317032c8c554fd889212eaa71c3ff29c501860218061005153ee22484b4a9f3064402194f780c20232a53d47f0b91519e10f8108a8bb185c37a4dab8e9a529a58ec2390a8e04c4a338ba8946b517458e8a3529da36aaa7ac5e90bf21bd2a79c0450c3e4c52a78d30d261e0e8266cc8d111c131d6a5d8432963b2c7463a8cd8a9df0a4c1a48028a9db1f9c9d454eb836606d401454e9837608ba9d7c253275d539e0db93dea8cf519c0c254e58e161efaa71c753077e1b3e36787bea9c30924a6fc7e7082d53763f5883d04e9536e0d583c903b153662c887c70b95535e3ee944ca9ab06ac3a183aea9a71f942ea54d18cc20b1a878c2e521e122e62de88b8a8a71f94a2954cf91ee21f2a66c8790ad1532e0a0813f005122a645488f08b531f6c2d454c98372529aa63c5cd28ce060aa62c309061e1a8416554c380e60422a49c5a50fb6524aa60c32f19b152fe30994bd807e10b413994bb908e2242a5cc225033952de12885d29b271f6c6c94829881620a40c154b5a61e0deaa59c7590af952be0b08378a92f0b0c18554738ea651caa3ac0df021151ce0dd834f07855196467882ca773120424d492d906a24b26d7c0e3021128d66d58a350fb2525a6d3c1b10ad528d651a945c9b3b085c112819e9afb05841bd4d338116515a63ac32718e9304e3f3947b092a4d0a5d2c063053528d651a8dae946f1a3c35a4a3598ea51cc6d587e707fa35f46d38c75146e28d4129937b19b251d49dc831128ca34cc32186790116020c043845d0d3a0384a3d9343263e0a745d280c30d0212541b880290a6636742a08935059606ec609822f0b224132a48c45d02115206a4085ca9b270954a474d7d9b561f9463a8d7d0b4a52542ea9491163916a612585a90ba935f66c98daf1afa31d41e294af07e1364e6d587e5078a095c2ea85a71b26304aa58c61f04ed52be2d3824b0ba214dc2ac854f174a36741c6823d02ae249443f8825030605fc039807702562c7406581f9043e040aa56c1ad0b1652ae3a0856aa953116c08454a788e615eaa52c60d26b70bcc9a8935b0cf5524e12b85d49b5736aca498c74a86b032c0834da183861d642bd4d939b5e51f412b9397174a1754a1a854f0466166c6c994a51b3a368441688cf291952962cd8da11b2606b4a51c13103ad52863d98532a93f038498f549d808a4c52a4dd38303b15266070948aa8a306ac0ec46e9a8a21ba2a4bcc752926525c3448daaa92f524c6d593431a660c4466c549584aa1752a49c32919b1524612b83311af9523e2d285d4905320a4440548d835a1d042688568a9171a7498f54898d4e4c7aa43c63527dd521644a888c91e723dc47954838b9252063b8947f91ee238220cc3fd083151f62ac82510e4d51be06581f8a8a7092c2d385d49033223c40c544991da237a030c05f00c208baa1ac57f0ba91fde3fb8818a85b18543275423849e4deaa10c21111e1505634d84baa81b033ca04c019011950063079452a7f3112429953d78b2217229e0c04527214eee34e830aa7730c4419483271a66) (ReplayFast.packedGroup 6 0x56acae341c982ea01f204cc10f08ae0fcc1d4865505760afc1a383db07ba0d0433a82fd05f6026435f86c10fa607241af94209cef184c01f84309acb35941ff83fd1ae335c46ba83c7199d359620083fd1aca3b0c28b850d1f323e3473b8f7d1df31cd41ce4e779d86145c7cc850d1f1a144c7c88613007e115c1518273108223f473b82d71d3a1d743c18f951d6f195433d4e9d8e621bca73bcebd1ebd359622b83ff08020ff473b8e9d0a02145c289850d1d6e0d746b28d67078e331a75bcef90c2600fc75b82f12b4d3bf61e58cca9df3579c7bc8f6b1ee2187479d4eb7a0c23ebc81d904f1eea1b2439a95c70bd21bd274ecebd1d8139de22b83ff08062432691c883123924361d4890c812b0ffc04a8f07012e3bf473b8ebd1df20ea422b8403121b0be46914095812e3bf47858f291e02025478e81130d8639dc7aa83ff07fa3af41f483e71df207bc0fa8eb7121a3a74797490d807a3d543d887a90cda182c3c58433111e57d204ace772be639dc7aa810f2b9a2434afa8f350d7a0252afac8ff07fe0ff475e83e91df21d743c28f2f0c16195416a867aab9b00f41ff83fd1042223cae68f3507d21e1421a8f2eab9b0ffc1fe88dd0277071c1f340958c1e00f41ff83fd0dce1d7409d83ec80b7097404a805b00193d567aa95f6a08704749774f558a0213cc27f8eb71e463d5479a4f299cee0ffc1fe90432b9a57e47948f1d0a023adc0f783ea9e5357e4ae683ff07fa57d41f581f51e5157e6afc8efcab9b3bf4ae695f99e0e115c1ae840107fa101c6b355cdab9a57de78e83ff07fa57d479481f507cd57d628995f39d6e4c4e0239312ab9b13fc27c8f350f0e3ca2ae4c5e92b9956ae328867aab2b0ffc20083fd1aca359c1e48c06a62707bc989481d821e00f409c881d0689410e77e845706ba10046b44f158ffa2242717c28b0bc20d12371c3452b56219204bc0970dc638ba09dc1c702753a7624a848d1e523c5404d86590ac6137443084709c5f568c1ff840106a254a41a9801f07fe17e420182cd1df23c747858eb70a02115c17c8db1880634a2108c8490519025e19e80970c261844ae44097abd20844821809708423ac204bc2112bd2410c73995a31d3a14040888e2f007e1aecaf78273012e2114421882111ea04e46d886e4a087410caca55f1abde09ca821d5a32be2140428b8421208557c6a5e95ef8542115aaf6c433268a19daacac3ff08020d4cad18edd08423bbc27f85f92b8e3b0401f845705420b3caca4db188020ff41c583911b6157ae447933c812f025c139456b88020ff40cd873b074510861ff840129390846af58e8a812f1aec28181110842115c12e83f3107a211442188b5104223d426d84dd267204e437286e70a861bf40ab87410b1606b411987c30e424cbc48d805710f208443f580970ad557ae22b82a108063af47b282cf18730be461c55e987fe1004a9455c787fe100cae355e787fe100c33095c6abcb0bcc13849378caa24da465c80b1196559aaf1c17702715786049846eabbf203c400807aa6334c64237445788ae100420193e0abbb044409c55db9e8a09c2aecc38b07223372aebcaf319760c7c66555b587fe100420182c72b6a0b12aeacc39063e30faaabc1572aae574e996817eaba315b4273521d8a2e4872ae7c05900f94d7e01d817305624d7aae6c5f90de147de36491f6ab9701640b9807cab930ffc2008fed293a3e02ae3c0a30599571604880b8ab870ffc20195c18cd602bc16655bf919223c2adec65908dd56ee2a58e18ab7316dc06d8210ab6f18fc037829eab6b17c400c829eab6720f442288411126204c47e846f0172130c33b55b18c2600fcad34c7598ea09d2ad7c09b0cb211c2ad6c093017956ae4478432ab4f3d1413a55a583ee12440fd55a387fe100409386d506b13af61ff84031d79568667b838319cd53461ff840329a1512e1c283832895242635e810f2b420d14432810b104224249e2d3c5027156861c38389289704e4a2586e4ab3f07bc1f3549d8d960d4a9e9c09101794e3e1d4865527a53d6e40888409eab10041fe81950e6a0e7a7a8cf4504e53d36364945c9e8b211444784309e8707c49774f3f8f061bca79dc6c90f061bda77ac78907d53af605182c49c8f1c5c1cf4c678a4e47da3dec6c30226136a3dbc2750dca23d442146e387fe10041a983510bd6004c98a445788ae100420183fd1ace319418c8d2088af10041fe95a1293a3bd479f839b2b463d4437181911d7a115c63386112b3d115e3de87b70a1a142427b850f1e8a3d547a68f5b0c421b2437b84570b424e3a633c40107fa3cfc1cd86e303223af4633949d1dea00ec0b895a10e2e04e4410890d1c8e3cec7a18f5b0d7a1b927a1cf3f0e665682723c3ff08020d4c35b86cb0dca3d6a633c3ff0802043408783511e751b8ea4e8ef51c8e0abc20083ff0432568c1fe8f3f0736089c0cf95291e76568472387331eb61af4a4e8ef50c2200c47a8871718ce31a4139884311ea1b9437185070eba0f2c7aa8f4303e60faaad1cf3f0e76568279fcf3f293a3bd41568f3f07fa568c11387a9043256940d295a70e4e31c2ad4c6c927f9569e7a882270f6e31b429c8c6f08ba14caad2c55d2b41568ead18381070e2e62ad1cb63070631a2a4ed5a128aa568c20083fd0736089c10c873b0c3652740cf55a3a8aa))) (q (q (ReplayFast.packedGroup 6 0x57ee2788e008ca319443299559202957e628f87bcabef326c29f8c9eabeb3b347ec55f38d961bc2999c03b266609caaf7c2db1cfd325664a8c9f097e3282af6c17127e5230e4618912abcf1f34ab055e383e2051a09ac54102694e9612d8905274a217aae5c50909fa40ca7f3c1f70b59384e01795ca9c0f16f42df8fe6978b07bca834b478b7216fc7038e13178a022c5a355cd822213dcaf153ff8b7216f409593ff0abd571e2df8d809e8316f42df8fa3288a3d02addc0a3059156e639a8fecab67377c2c68df8aab756ccaad8ba0ab6714fc2a58b9eab5700fc7a855598b7616fc0528480aa0708b410d8108aa031fb49b14fcba0ca417c3b58fcaa9ab0b740e880bca7db03dcae25345906a1e7a49bc41b0a2224dc9a293cca77f13446f0539d832205227bbc2f305b23dda9aec68907e14d1e0e380bca0c307cc0c88146a0b712947d9503b838e3d7a81ac04327ea05227b1c1f30b7216ec7b1501f8cc20b2a454c35d1e8d12be45484ae9fdb06549f944d789ae10fc3f54fe79e8e51147e64fe19d063f627edc5bd0b7e3d4ca228ffe9eaf3d5ca2290029f9f02f440a95009f9319843464fc585ca3c827ddc58d1b453e562b182ba9ed74f4ca81843491df1c6c48b88ee912b22547b54e079f7616e42de8f951c0d3eee2dc85bd1db93ece02e862b08893ebe2dc8d8e9f3f16f46c54f998a9637ba7cac5411c253e462de85bb09d24fb400d85f32739235ea0f872091a707cc0a346c18d7a208c307841b11ba043c37386e5046606b43608347068a162c2b483d102aa234c46b886b10ea202caaf805b29a922de2dc85bd0b76150cadd48a387264cba401c653116e2254451888d08e2000c21a467b8ffe200c3f688fd088a176433d47f58fea2232707c4bf1c1924de1708936985716e42dd8c2b1c1e161470a4f818c164d1a7bec5bb0b7e3de6057866b09013dd608d8f718d960d5a7b5c88d085d3d8e3c385ac9ebf1d742d64f558032033a563c0f5094a2b1a06cc0d701b21faa370c8f50dc13ca648b87208c47188c0244f1d8b7a16ec2774ef9823605225a7c5bd0b7e3c747948ded1df213045a74f3b8b7a16ec2c1858d1c0138262de85bb1c12160470e4f35a77e04d259fc4c1167d3cbe391941f0b89204603c80b71022200a77cc22d04363be2794c22d0b7a086c2df84bf098a3be45994f1d845a16e42de821b0b7e37ac70f84c3169a3be604581029ddf533c3b74ee589e63a0c7504edd8a96556a741c5bd0b763a0a76bc84704e53b4628b85011d6a3a84766c6c927d93a0e08e84e88c3f3a8474184ef885213ba13cc61f04f13b2e3e387729d871d640e183c09d83194c30595ec8d831b043a183469d63093c1cc937a9d5b16c42c686dd2432507c38e4ea98fb24d72748c05d05193a2e31a8db09d130bcc4824e8585b2428a740c0930ca656ca736c2ef1cd939f62528b30917722ec4324e7385de09d2736c1cb266609d2727c199031a08ba71bc1b90af938be049865308dd36c61b5829c9acb02b405783c097571c4caac45dd82260d1c2ee827490970a84138434187fe0ff40f983408ad715b49fe43db87a21b9a145c45705f23dba04cc095012e115c04c8bab1f023a2c7668ebd0076043c7b283db1fb635942b582f905151776085883c8ad7115c15182a51f3e15ac727428b9b6220f413985dd0bb20d14425828a9b6321240858e2e9acb35947ed8e8b012e3e0422b840107fa0d747cf8db11df23fb26d8c5151fc207d41ff83fd07cd35967458d651b610f6e745840307b634a46b2cebd18eb3d9417c845687b73b3428785091fda0f6c7f04bab8132025404b8457044e0864200803f0c2635947408e73021e31d4742835d054609cc41e884902160d142f0828f00ae017471b8e9108b63a8c0d0850d02ee2eaa63acc750a26143428b8ea91d463ac4718c7352785359663a8d651d86144c28b8f9107b63e626b2cc751aca144c28884f90a0a3bbc76e8e7d1dc1359663a8d651c62140428685171cda416c81a90491cfb185c36487310de939b628b850d021e3594309803f0836115c12e95ef04e620f41ed90531cfa15ac73680570fd6026c245901e9cfb115c20084031f660d7417c8d209c63115c77283db1dde0a842858ee108ae38c431584591da138c6309803f0836115c12e86bd04e620f42f2865909163b5a6b2cebd1d82144c28b8f7107b63de263ac40307fa35d46948313199d20c60ec8721122e20c215dc1130575206e309803f04e91afe16d86758c26137601f8c7487b70ffc1fe81f506831e1c1f542bb8d86137204cc09501323edc744803f0c2657c4422888f06823f2421a82bb1d7a3d8a15dcecb06823f2401f86132be220f498d845704ba0b6c15d8fbb05f2217a1afd5b911e10d0601f86132be220f4af38f632636115c12e82cf05f2217c2468fba8577144c2458fc48133025404c8e8b007e184c15d95a68507115c12e83ff08060a14141881b0fd6194404782cc85f70ffc1fe8cc919960f245f242bb85ae0bc473e94d11d59026604a80971aca3b3404b8f8108ae0ffc2018099121a3d9204cc10f0076570caf395c71f9e3f9c32885e90bf2107c30695f1107a211c08582bb0eba026215dc45704ba100c37b8fed0d7a1d9c40d8345050a34d204cc03b1c62183417895f1107a210c420931b021621dc47e80991eca) (ReplayFast.packedGroup 6 0x1cdc1845655a8d21732a60d4c115fd5936b268bf2aca71eec3dc81ef2ca3045c0a1562b844a0402a17c0e30d514dd6a1f937511a94eae129937a989733dc1998c4a9e53016440c4f098e8e5122782c131199d376e65d832315e536fe2f485e7270236be6d786a89a031b746674af583de050c00f80ce91ff32ec1908cca8ec7032c1f840bf8f4a1d8c05f841311fe0bac30d91b515ea0bac16a91990bd2593c05182c90606462415386a70c2e47443d687a50f1a32e464c8765239a122c8e291c7094a470c32584592cb21c648e54af585d658aa47fc7630c36335c3d287ad2c56185c3c688ff15e9235e46b85cc91ff185c35688fe817f185c05f4c45866a2b32338cc4716be150462240bf8f5a1e943c6861b1a0219c205dc8e30dfe3ca2001c0bf000602ea680c2eb19ae0bac3d286ad15ea23fe3b391f28ce3186c3d687a50f1a0dfc8e888ff0ce2593a40cc033275519c616a91990bd2028c164830323121e946808671082e513c1299539210a0aa457586b981f2471a338c7a51a0219c465c83251bb519c63d28d0105aa46642f480a305920c0c8c4825d0d4e0bb430c91c108363c2478286070d1e19c43b087650ebe473424591c51b7e0c94a178bdf046e102c440887b106623b40ee86b90c52206499e4dbf991e36fc1549085238e129422e91c2a7530cac1938c8e9a030cb4197867306522bbc9d48c9291ff1e9447f8d1d15eb313457a8333275233e247fc61906fe1e943b087652c56312447f8cf5276a105c68a825315fa0c6c66186a7238e130468048ff86620c6457e8cc301c2470447f8105020e01cc126824704aa2e1c5f98d152c9b2c7468448ffa39a181c058848b019647145f98653046e19dc20588ff1102223c419933d03b958ae35691c690bf217c665556baad62bdc1998adaaad70cd419b8c3ea75701ec9c9891e9acb30ec1998cd695eb313419a8b008ec7597430b87630c3646f420387a508261eb43c68d6505a246a4b229193054e2bd46474d65a37a101c3d28413199533a607083088ec71eb43d2878d2cba1d8c30d965115eb593c3d28329285e59323b1c7ad0f4a1e3430d920519ae1d8c42fc33318751d8e30c91db2cba1e94347885f23262bd49da8417049e094c3b1833505522b0457d908f08ca47fc325854b15fd1d8e6268c4715b61d8c3b493ab098a239647289030d5d2bd63d28c3f063a0cd41548cbd15ee423c3538cef08ca47c4ab984bf19e5217e3d687a52c8a46a442f841704260f0457a965490bf59148d485e90c0e1eb461f8cf9063a55ac65e80330d4e192c67b86dd0866221c98d885f23ce33a47618d65090133a6b15965319d1597e1d395eb868e57ac432565d8c36473ab2dc31f1985596665b832d192130f661f8c4d079630f2b2bccdb19920f2c1e88ccb289e2f92b2ad62b187a594e1d491b2aca336b41ea83d91822513c6bd485f85ee0c0c42f91a8ac9f593c17582e921c9593e86a82ed239d59162f485e72c895936196832f2c96105c1298aef07b22b2ab25cc9307b22f6ab21c6531f0155ae2f485e70f4a423c0318ba51b620c0cb2191b3235255ac57a83a9066633a2b24c10f2bfd591e1988cf49227244c38e556b9a3a33b4ab583cb289e33d2b22c3030536006416456438f5a0ef41df83032c8302ac1644af5882e513cab5833504a62b3457a83d1160155ae5f9956b1a3958ae2f585e706d636c400d8358a85f032ca17944f191e2b841978c3e8bbb1b0c2ee55578a86555a6f2c7ad1bc953be13494eea71317fc9c4559d8e1658aa2e3c5810b8d535604894d4ab2f00e42184e6d806e39b2756c7c31d5955a63099596914f13044535523847255a2a14c7c72a454d9629f9364a67f567499f497b847225ea5e8d42917a133662c28cd8abcb00dcaf24ea987fe3aa2744c25b1d113cee01c84329c133cec704538f85be4e3a979c0e925e552362c4948ca5d3162497452198b6248623a5c7cd0e9558ce1709632ac7f1f9c9bd55918e165642aa6c5a32a99536611c94d89b5716846d554c98b4653229e6c41b279924be129892e90bf097c42f490584b6241246ac7d511a958f60719414ac77084c10f8106a47f0b8c167923eac7303dc07c906893670c6c18a89b2ac6f58dc1898319136558de4e0831113cd58d61f483f1036e0f0a26ec6130a261372b19c0910caa0af2b18c60f08654d2e051805f00c64d2cb17d4c5058958b602681f3029558ae30085ff262200a42268532ac5311dc07384b6aa4f1c4ca9356278c5e18c43df4ead8a8a3ab21b3c6ff06cd58962cf94d2ac47028c04f931eac431f5c3a6873d0f7e185c9ea561f837215e2b0ec24b0ba1586e331848080d301a41175619ac3203e407b9070ac3342e4079911aac2f145c63656158d9e0d5ab09c5bf01c608bab08c23d02fd388613284250c7e1d224bdc5850b9125e64bc897b0c092a6e54d8541155d302e6058d7502622e625e8cbcd17a22f3429e8e208d3f1a7c302560f8b3611cca8885d50426085c2bd87ad109d583612b87e90ba5582e05182caac131e943d6878aaa2716eca894eb18fc63ac2b03c255020d462e123918aac0b092420a55f589ee143c28695f51fe133660d696008b8f14e44988cd90b8d580e11c81d6ac0308e40ec54db846e536a06cc0d501b2203405c4f7ba0463df47bd55ff8d7a0d12afec51f1bd9)) (q (ReplayFast.packedGroup 6 0x4f0487293a32c8a5af4153861708ca192c97f91290e3232da483c7a52d121a9c30d90e52c8a4e8cb5e82a727525a2407096af020e46c4126890723292bae6478c7d16e232cc3e781550a9620a205fc81d05221b8c05f85ed0bd21eec3dc87a500822bac9d4968901fa03fc30b86190c3646b48df8ce92cda582c051822f2a564c343258b96a37f186cb4486a7275217a43d296992362022c8dbd463111f192c44751b1a7520cb41948c85097e32342329572a35b01042f685e90f761ee48de91bf236e0b548cb960b01464d2c1d383b100524dc48d6810d225e1af4af54aeb80824dec9d5824f281223a240ec2910dc620748d887a527561064b5d86a70c364c849d182b32c724e84575563985660cbc5748ae3097e5aba65bcaed065e32da9d1d55d237946c608293a8903b0a4437180bf2d26186430b87a526f64eacb5d9387042e17a4b1c83092cba582c02383b1103a5a2c19783290d5a4e8a40ed1b9211247cc8e9918d226a46c40b9851706ba1af440e56398f4a4eacb5d86a7083217a4b2296992c725a7cb2c82b315d62b8c25f8ae8ad270a4437193a91b5e186430d864b111e4ea4b4480e10d4e03c42f48109049a59645cb9463120e0cb419496992cdf321425f8c8cacb3181c8de91b721060b548cb9645230e0aa4b505463a8c60c941c98bb2a8c72dc41c88c8ea82f01ac14e519596e2323c1c18c7c9bb30acc153907e911f596419283291bb10a4637180bf2d4e505c20691952d924f0487296452d7a103430c87bb0f725aec17b846508ba192c89496bf060a59b4315805d045e53e40c583a106b60a44426888f2d8d4396b4d90e4a32b02fca0b840d2d4e186430b93c10dc617b42f485e70f761ee43d287b30082119422e864b0e4e518c07e808b0106465435495bb096e5a8c0528029024214b45e89693062e0ca462b5195881a17b42f483a12ca60d6cb3791952c8a582cb36952aa32b179c6748db12329518eb5380bf0dc6505c23280410c32185c9e085ed0bd2181cb5d96c328c65adc18496b52d4605c40c880e5288654e408681f52d960b5489691ab0a1e5042b65d203227a48142839410a82f1b8cb5393a90116192c1d2519585aa5914b5a912d232a46ac99e810f282e57fab64c5e90bce51eca17d42f020d20a611e8828ad8f5b1c17690d7110a4312b63d1db110a44f2b5ad6b523b55b165e89692acff0284b3f56c3ac160f7c39b56c1836a06fc1f75693ad26385ab5fd0d905da4782b5ed19305da4332a31c0412d6e518ab5dd52d2d730cbc18b832915b94ea69d48933065a0cbc57056b78f5a1ee43d2933f00c60e5404656afa3e20bb486e56a78dc65abcb5356b585aa466ab59c5a10f155abe32585e90bce5abc35480e30212094cb44d6892d630cb418b832918a55abe0709381021209341d24dc9976a37542a38dc88fef043c3fb56ad83860f0ab55c06f05355aa69c98080aceb01acb3a56a7ad2a1b8ab52d08b0552463ab1cc0f92c720c0cb4f56a3a3fe0b548d253a38c0e4e8c84791932d43015c40c50e5a3520b4c8725695ad2a5a2ab30c0e52cc158e6b1c80f92b765a7e847969d85aa4202b4dc2ed05aa433ab4cd1f12d2e0bb418195bb21b921a63e7823d10d15a5e8f882d52341348e2058d230e415a56197832915bd5a46b4896939b4a152c5d156919c5a2f4c2a38e16ad1f0c9c58d568d8dfe3ab2b45cb1b064e31cab36c21f2cda0c22b43c1c303720fbaa96d687163554aea9582252a5954ae3dd87b90f6608bca95837cad1335ec1898d30ad0f0c5469853a9a75224cc57556838a96579ab38c5451a11518e3dd87b9008202349a59462accf1f0caafc6ff02aa5082a60c679045d4e86b1c90dd01e642227aac7cd047e152c2e64afb801e3d52371ccd70c361e94371968315f64dec9d5824f0c2e119432594c1274259c4aaf4afbaad62bec3259666ad071b8cb4387a527565a0ab43c61b0dc655ac47f80e10c96599ca2b9668ace70ccc665566b970a14fc5c153a1acd653041c98c3a95f7022cb3446e38c3602fcb3986170c32192cb43845d08ca4e5c57d808b010e020c1d0835b2a4e5a3435691ed0ce2344418e968b081a17a430385e701c251ecb2991352d124e8401e86e2ad1b0e841ad939723fe19c418e8d112cde5a2eb3e854b198159be20685e90c0e179c070947b2ca659bcb44cdb119d20ec4b054afba72e186430b86070f5a1ee43d294c12d161ab49d091f323ba47b42859689072a064499f9135231a00f421988870fda4d8c29f8afb066a311ab45d4c1272e185c30387ad0f721e949d1920523fe47848f8850b2d120e540c8933f227a464c01e8433110e1fb49b18fb30a7e130c57d5689a98259ac1d0854b0a86549c6875687881a36fcb4156858a96150c687568398765a0619a8af29a232e2468b85411a2159fe0f180ce95eb011c57a567d96ea0c745af567b987659e618e8cba90ab21541465677909a226c9b1567586de0a72b39d56b0c9623fca2d83a4aae321acab8555fa37a481438c91fe90d3557c434840aaccf312cb3391bd2ce31ab48dc4daf84aa17a42f3939b1b5d1b8e9d091f30dc646c2b37d1db240a44f48d9803d0dc7145c35e810f0dc559b61db80ab298959ae560833516bd59a65af833316f9599e1c88393187d59960719456acc70894986966181460c22b2ec21703d6) (q (ReplayFast.packedGroup 6 0x31043e88243097e041444783c5086e022c083849b09422d7c12384690afe2f542e588df11c2229441784ad040e035cb009603006e04b406c488fa37e06cc42f80e1017e1f241738c49020a01ccb038c470fa230fc4478407020e09341238b5f17aa2c74621488fa37e06cc42f80e1017e1f241738c490d4e31040829607188e12fc3d984370116041c93b821508ba11943259569251214cc5e6485fad1223fc62447c9836646fc05f80e10f92217c647810500e6581c65987d50116041c5b8824717be32848db8b1c90bf0b9407086a7020e447c12a8cec8f9346fc07086a7036602fc3038c49188210dc0838255188e12fc88f92ad006e576a30cc4bf188d0d7601b95c51eb609c20d9d1bf017e06cc17382cf06ba186415082af0652223c3e485e90bce56ec5d2920a8f9317a46778c4b08ca192cb05808b2d22494230cc35d237e17a42f38d1b06ba46fc05f81b3059e0b9c3e4861883ff1e9412984170182078c0ff461981e217a42f386190d5256ec251924f086e132c92588ad111239da3e4c1b3062e46fc1ae8253017e0b3c17385e90c3256ec62e8dbf011611943258b6124a2152c630461981921e9412984170bd2038442f8c4b0c2e1864b05808b24ae492cb29961722990d760d9835d0f8b0c941948d7a86bb46fc1ae81b3017e0b9c17187a50f8a323c12a80b101965254a478bdf0afe166c65c823719621f24414c1ad2a1a54c23e2d1bf036602fc17182e706ba1e9419682550162032ca4a948f17b61c9c2bf859b1926322c64387c50e8206b4a98892b106621e40ed8569026250742a88b6686bb06ccb4480bf237e339464c835d10520c946bd488fa146591484e4829817e46fc0d9968919ca32641ae82cf05c62f7c4478c8f19661f5407085ed0f761ee406180c915d659b4a62952b045e053c988930d19562dc48ca8541298620a2575c0c9018602c42f687bb0f5a1ee43d28109267e018c9878029045e544c0dd8cb12a7a320a447c24d01fe0854b448c9901c20b3c17382e301e2181c3d980c318f233a4a6283b106fa46546d784371e5e2bac4474f2f80ae20641cd92689b5f46541cd921098f3181cb2290a3006210dc7a8924a86bb1a9c16782e705c60cb41948ced191a2f6c3e8835d0472038405885ed0f761eb43dc80c3019236bc13e966d298a54ac1178c79029e4c349888b671912150438095610b9a322c47188c70a46133c2be848b2afd36be927964524490d762f487b3042a093492796452c160ec4912837d24ba31e41ae839b24e13266b4480e10d4e0b3c17382e3248a591490a82a11b5e3cbc6598bdf19321eb43d287912526164465c4c999932122c94281092516129422e927e9e5f33b49454daf81e203fc85580570c0e10dc40c927899db0cb4b3741b3a37e17a42f381b319da346e68d8cef0d51346e3d2825301c636bc2ea93970916116c25b4cef9b2633bc3d28253082e0fbc6258dae99df1e94129841703ea55da676ccd7237e06cc05f8c3b055e0ab4676885f011633ba689c4bf16fe2c7467d4cef99aa2ddcaaa8cce99db1e948df81b304a6105c67683e517c933b62f380bf237e06cc61d831d01961e941298417078a0a842f48ced0d5256ec5f18cc51982038c2c88dbf174a33bc356922f08ba122c25b4cef8472164405893a1244648242458617243e4e949134ceda37e06cc06587a504a6105c1f7885f1897038406480c30f4a094c9d585ed0f761ee4041864b005253c4a74485f84a636fa1b1d6870af507fe12987a5275603849d1956e836702fc61d82ad237e06cc42f8cf501962fcc0ff82939b2634720ffc23701621e943e483d70816220441994950afe166c0ec81ad1a2506ce14980bf18760ab405891bf0bda17ac3dd87b90f66217c67a8d150632090c3ea8cc303fe312c1e281b311aa2fcc4408ced11ce20cca1f8cd90a6e344cb1096711a3507fe67a82af05420ab43b18362836703842f685e70f761ee412380c1018e078c1f1822f036607fa672c0cb237d0a4e8df829304aa1e946d784650e4d0a4e05f8c3b055e0ab48df8ce50526335a676c58f1a11312e3d687a50f1a1e4436c86ed0afe342468d85452b164862149c33311fe33cc62583c505262fa411c88ff0d4e33bc25f87d101c202c42f687bb0f72030c0648cf10b1e2c742e5966911c20934986882f045e06a4b004c4b91fe1a9c67784bf0fa21eb43d2878d0f221b64376857f19e2312c2a28f2e99cb02fc61d82af05420ab48df885f19ea345418c8cc306c60a4c1f843638632330c3ea82431a3a02c42f687ad01962fcc1eb8591081621fc440886b1066536ca918ced040a06a41df83c101920cf4b2283632126339407f952a83ff505ca6241db83b607fc0ee50ed8b624d14a91429381c217b42f387bb0f72091c06081e3018e4e8c11781b32cc60e6a0d9c7bb0f724c3caa8822f298a06cc1498028830b0b9c98182e52c8a43b20c0c18504020602a17c20503ad4e8e3d687b90f4a1eccb3a8306a7431644a6c938303b946fe8d891bf26975a3c66b51bf86525a028d8cc7318760cbc56f51ad8a2e19d2622d1ad065231128d6cacb065e2f52712d6bb1bb6312457e831b198532de9d4956b1892591c57e4c7da88a4e3418449078a82389240ecd89163613046d246e3a76650ba148c2d5232d02fe40e82910dc61e9405f89072756) (ReplayFast.packedGroup 6 0x412351c7b30f4a1eb405f86970d322f942a587cd06fe071c78286a317ee50c43c9857f0b0a3414344878b2a7e1b24991837c9a3b1e949d58253082e0f141bf854b0f9a34243cb86a31a3956667978cd6989733c4acc8cdc93d30f8466d49db8426105a4d9c9b313b524b62c9892c8f9327a45c487c91a2d27a662589e91a0d56660aa8700ab17056c9174af995f232fa991c21d264555c62ab9572aad708741e15569847e3ab2aaac5372ae534066808cda9a1b196c3464bf78f92555468686a317ed55563cb8cceaa3309941348376a98f1994add541fa83e1c7aa18c2330b92238c4708825105e50bea17817e8c5f18bc3274f2f82b63cba351c23f1e0a1c042c78ba9040a50c234fc6a30d3d51a63e186dd0e394e161bf8391083233d29b3c5a7292946c69869384a32b4cb4b084d1393be27743024ce1808e05125f5c429084a14b25add5d92b4127fe24a810493ef09a421486d50c0927a662587c9170124d64b389690c09240e4fe89ff0c09209e4fa89f70c091e4e4f489eb0c091cd61a583be82b71a740ad8cd68e03151c11f813128d22ea2357c45100da0df20adcc3b2ce646540ad808b270105ee133826519d1056e0ad91950f4a1a7435280bf2ae6155c327415ba32a30ec34e8cd719aa056c0bd854716ed07fe988853282b7056c61f8cd50f4a4eac1cb87d10d5e07fc5bb46af8fa21e949d5837f01c2094c35286a70e0107fe3d28253082e03843dd87b90f661cd4670814f045e14cc984966c82f71e949d58c3f072e0dfc34e86a51702341c66f823f02aa4de43c986af02f646dc0ff947a8d5f1a9c67d84bf0fa208fc3478827104a240c47186af0b9619b42bf96091a1a536449a8bec8e6b08fc3d293ab06fe1a949b3415b8f4a4eac61f839706fe02fc35385370aa61cd48d88cd50f4a4eac1bf80e104a61a9435387d102b61c0625f947b021207fc0398d1317d5056e3e887a527560dfc35086a50f5a1ecc5ad88e3118e21ac670896712d22de45c186050e02056c2919519099e0cf436b4ce18f4a4eac1bf86a5047e33849b3d4c72caa01cc8db81ff26cd46c65c08d0719be33ec681823f19c21f4425f91b10b99312e2a48545170930fe05f86a50d3a193a5adcc4b187e2ea411f858d16b64ec45c5479380e64e02391c557272d1c7e39187930e3d46c6a6388e3055255c268ecd1d27622fca4a2c945128618128cac69d232a1a748d84d439a8635125eac25117a9523ea4783110626321aaa9c319197d493e927969698c303bc1174b0b98c20c9c1888b0a98c3318418a8aecaa7b022c0824bd58ab2175a566cacd17a92be657c831b1885489e9138c4c996314cc658852c99f3029c1644cc5998a33e41898311192533e66a2832518c533166628c4d063233e2a95d3832b7644a2a86c57d043a14d2927c2e7249d4e0e9c196a2a9e304c45fc541da83a2452a61c131294f1d040d6892d8ede075e49681d6a83b0b9ca0e4d439a861b7469c548f9a720c9462b546da8c628d2927d24f059e47c248ac7c3122a1c8aa31c6dd1a514e96a3183112749518e69f832518b951461ea8391124950d6a538770a83b4bfc16a95bb23552e3ea0e832506222e3aa0ecb6106262d9a9d2c31319194e8e9d183250622350a9d1cc61062632429d0c39118d14e0e16782e724a14d2e3e394c6a68b332c1c88b76a6070f5c5f852ad84664cba93bcba528d949a662387971885428e16790a2a1cb4c0c8724cbdac9e56ec8d44797847e3ab436e87972851245648a8772922756644894b05aba61c7257bca352aa6331a578c54f0bad2b7665e8add15e20c941888b0495e32bdc18c8af095bb32f456d8add06262b8265ed269064e0cc418d8cbca4d35754195831518a52f3609886dd179949760b6837c817f192405f5257a4ae0c9c1888b02a4af2b7c18a8c4e9d9708cc3e185910a96529c765524b95820c6c5ba522f95e630ec18d8cba959b2b3418d8be2a44f2c0418d8cc4a44b022cb325223acfa0ca418b8b60a43f056c2915211acc253128d8d6812361427684e8bdea41732e41938b56982330440988d90a36f3c145f25195a69631226edd6b91bb542765f9832715b1424e11f823b15d13d469c185c89e5f59ec1948e91862e313a702c541195936feb3b812c9b5f0c945d94d1b848e50d2677c59b0b9d33b6109857899cb0b8c17490e0998716441eb9374902f12fc11f88169963059c2764c99ac0e1254a4a4c8f843a0df21b3c15506cd1fbe40087ee991708e41e6945098f31bf4292491591ee2452625c7d10b9930fe3e885c4979b453c167913e95d716742bd40bf8c2a02fa4dad65b19e923feb4488ff19ad2406b36822e914b1504702488f807e10ca42fc0c9261d216e37f838b0e41205e3e888e50b9902fe2f780be8f93151c2a58d0a8cef048c11744ad82da0dea108c03f04e5081e48b871a8367084441e4185807e576a003c6550cee23e4480931b108e001c13840fb902e03ea096c62b1d2102fe8df81b3017e094cb6440d9ad0a344206bc85b107e09c205fc1b3017e035c1508185017e035c15782ad036646fc06c8cf50632330c07096071a2a1f54082808b020e2e1c123964c81b30abc156833311fe0384b038cf30fa20414045810716fa091c5f48b1d19e1035e0d991bf017e096c347885f0d4e03843e4960705ce311c4da8c49187e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d047774833987e331461f815b1a4a0c941c883d518790a4e3a183cf2851076e6788c3f02b6076c439958f2b1a14dc2bf859b106635146a78d590f9e0e44149483384661f0c1ec89b51a723524a2881ad110221f441988f7188a07624dac7c3046604c436e8771294e34f2439cd3f1abe352c3b8c3911ea1076e61f815b03b635141c889b51a9d076e0ad82330f9a152c2c885c911d6220ca2888e1105e0f646a18d391d9604c417681da8df31644ab686f910e60bb44198c8a8df30f64ab686f90ee13d462a4882a9e5f524c784c15b0d320c446388c4b19e21e949d5837f2762056c34c83111e5e2f626d6c5b11e1225ea625c6991896056c1888c70989730fc0eb86991b5a312c0ad831118ee1e94a7683c527560dfc3cb8c6c9b5b1e947a882532756105c1bf83c51b5a1e5c6c84f51aa5a056a797c9b518d93ab62c281ad106d31161769530932310a4abf8aa88d3330fc6978991276230fc5fc81d7187e1a646228d2187163482622cc3f1e5d1a660ad87a50d324eac1bf8eac914f44b416a913c8d33152c3e6815b017e1eb43d2868f0f6634c434b869b0d323cbc1bf937b08262c0c6938213042a0f1405988a706f2579c23489f70afa34b24c8cc3f1a5e30fc67887a504a6105c1e293ab06fe31123c9c6990d2e264c4c883ef0c0a550c93b87929e5f056c756c9b51a51376e2c88f512a45344e1938c5c9a030904b464c3d987a317267fcb07064e315a678cc3f1897495c0ad4c399ab635344dac7cd1871075e61f81d72d62056a0ebca3503ae30fc6ed8d9303ae30fc6ed93af078a1e949d8815b062e4eac1bf8bf90f9634a44da8d2e83af28d4678815b062e30fc19687a51bb6312c6a2949526ce15fc2cd8d391a862ff469e823307b204c49e881ad03ad33c66258c3f1bb61e94aaa8c4b276a0f143d28c3f1bb64eac1bf815b062e52542bf8d35062e19cca31891498971aac61f815b2d12056c18b8d2f1bb61e940ad8253082e0f149d5837f062e311669487971a6930f662b879718c530e62a5823f0b1e26d40988ba90e020ba44708205105e0752149c3d3026216241494be9aba61c825d6c6dd1ae92bf63e18afc96b70b9c17290ca95fb08cc2a481310dba146a479c74111e52be616a9198959b557487f49ef8f5a1e943c684950f1d27a617382cf2299274e2a28bac936b1c0410289b3826250ca4a2c55f08cd2506519832f129524961d0937a9227250419789d29183311484e4859a4160ca41978aee88b732ec18c8cca873f47b4150922082b75664326815a86cb0c6465d41d3a12e05fe157918c82b7056c0bf87a528f9056e0e9815b199632ec18c8c3a83a7074c51a42ff855e42620e9cccf03a6151466a41d382fe093c3d2937b03a64ec468093052b32333c20b83c5072a0dfc34d815b0d1e0bfc66d858d073d0bfe67f8ce31a3233ac2db86ff0f86244a0e9c17f2b32333c12787a526f6056c20b869b0d1e1eccac582ff0a6e151429d81d31a1d0bfe5f2839506fe335465d8ccd1876331c2d887cd175208e41fd80db04fe1bfc47188df1d5a21ac42c88ed13d20d9417f83ab1991074ea9e808b2b12410c9e7417f96ee28d40bf81d328a656621cfc7c3197633346648cc707f616dc3a186ff11e61dba149c23308b6102a0e9c29302fe364c0e9815b2bad0a4e0bf81d305261a6434b815b017e1eb43d2839e906b166c2bc439fa68a0fc40a391b70de634048ae91592cae2d6c1cf42939e5e056c67a89b517e64e146848afd0a920a4c415c131047a0f5c2c9892508b721fc4408825106650ba0e9c17f292605fc12b959910561a6434b815b017e051c8db86f31a02074caa1914f24ee09dc22d8c39229120ae29b85d68a37055437f8b0483a705fc9da83ef1a021bcc8db9599078a10641bf815b0f5a1ecc1d08acd15f2489c11987c30b26555c0e9894506961b5c267851b118220d4415942e928b1a6434b815b017e25144d9942682ff2ddc0bf8a34889b0854298417f99aa562c226817f2b321a8e06585ab0d121284231810483a710a42128bab13dd06060249315008a04120bfc44d0d46562c9a281d317d21f342a5823f0f5a1e948db8181078a331c0aa86ff02fe2c1441286d911c61e3c2bf85c897d31f346258be883a7056c79786a3268a02fc6658cd70d321a5cac587ad03020f140e98b5b96b6344a0e9cccf17ca45e46644181a36e152c11f88d510fe2204412883302fe06041028073020a02c40e98be4889b113466a416986f20ddc0b4829a96b70d2c1de9641077d1136351844d16b63cbc66b86972b16056c3d6839f0de6340467882472a86331461e9269078a553a678c147236e456261ec54b047e33149348c3d24a633c2934d2690f2e33c6aa98cf0a4a71b742c6941f243144fe0df82c8889b3cbc3518cd71a0244fcac58247089944fe68086f3268a051c8db83a522b11a8e5bb86a314693c1611281088d471a8c66a445ba27e0a848a4444d82b6562c34c92770d2e550c05f82770f921bcc226855f08b51a8eac586a30f4a34761d093aa97ef089408347938f5a1ecc1a5956b06f91a8eac5825302b61e9405f8f2f1a3a1a6493b86972a864eac13b854b082e0f1435193b10de611342af8d0108b7494c900922d054230e2226c6990d2e1ecc0b6837d04d227dc5d58531084a52a4a13844d08b603741a68029018e) (ReplayFast.packedGroup 6 0x34b66968c8c96c32dc45b3832116c136de2a58e0499572dc42a08caa91cb14f465445cb8fa223942e54d6397a22dac651854b193d35865d5855e9abf0bbc87a4bc185c20bd48cc46198c3231024e9cbc113a5356604d95bc9aaf18446924ca189ee14249714be787522f9a62bc03918ad321ea5d881a98af142ca0046e98dd210c2555cd091a0e12fc67d4a9798ae321c1908ca084db0abc136498393062a5c2a08aaa9aa745448ac84ff22a935461c7838919b9353e08885012821352627f94009a8f00cca00452b8a5615f26a2cd450a2e14049394d45a4d6140c9324803900641dc83c84ff20f9200e40185170a0242fa401d0b10a0642ba15dc803057534961528d249a87011c38f4d418d761b9a69fc89f08dd34f6268813122e531561898c549a77374c18e8d3e9a5b32cc1908c5c94fb2f4453e4d2ba0e63a148474d2580ae2a2a43fc30310fd348e89c817323752a2e018936104e529f65458a850a7e29f267fc4f30a1642fa60fc91f00665aa24c6c2691319301e01e851728011b5636a8c0693a7274c60f4cf1ad5e0b9c88f82e52d5d274e6db83cd19e5146e1c5851a83bb37240ee89d299d7443c92282d9239d326609084e89833090c11e897e97e345ec27f916693a7274c5d84bc1978230641e38bf098b711cc25b4bc187a60f2467541db83b62f0242fc0c310bd0d7616c835c989744dc89f913a988b10942118466987f1b742a2858d2a4130f687d80f321490a3e02e828e9873164ca514c158f86152c9eb4c0ba81e18125c8c7cf172126364c6802881f703ec2e548d78f9a1bf429f88d684b307ac12c4c07824e13b2602c6130309300e10985d49803124c2334bcd8ed60f725cac7ad0f6654325c8c7c31bad2bf62c89434931b1eec3dc811f0ced1f4e3e9840a920f1f3c205490195fa241c4808bcd0a7e2f2a483cafd131a241c5ca4afd95fa24045e6853f175e0c845c849018a96150c4804afd931a2e542a08afc97ff038c25b4bfb8f9e348a5fbc0df00e109b6018936104d92f4e8d282f9231d2f3e91582f924a12ed610a962a972b2f4c5da832117292f365e78bb106422e4a0ffcbeb03fd2efe10a8f04975b00fc7604afd9aa60c846e84901920235424d9c11b136655f24e2c60b103126ce2ff8354853f1eec3d687b90f4a0a7a4c6ce2d1baa0c846ae49019c3e0c846e640a18f761ee404fc0a1013e08ba0bec17d19e120963dd87b906060c14480479399fe0c5457243b382460ecc1a8417d82fa022c0be945902b620941898325080a05f43dd87ad0f721ecc4d988ff27464e944e281050162523c99d8545131a155462c80cb0dfa2f5c99483d30f26579c36c8cc518b61684b0449c5817e09da412c17d0f4a51f441249b38f4a51f40be4825936620924dad0a3211d26ce05f86ab0c5d20960be808b104a51640ad8c73062234c24c6c15b2a5619949c1487f8cca0b22412c825146921f6154919305aa4612412c17d2a7a056c126869d01161ecc084887d29da263443f83111a5e056c188882502b61e949d5837f01961f341888d2b0dfa1c8448d88e713662ea45fc49b3862234a243fc87f18e126362aa93cf2626562243fc87f0a7e151464d487fa9da0f143d293ab06fe02fc06580b101922f643e6821f0f5a08e4af38c6f0dfa1c8448d88e7175217244e289c7193a15fca13957d09ca15e243ec15b0d3a31a41888d2490e702ac117486b862234ea14fd3eb053d20962a2853f1a8d1e4e36e932882fb05f461f815b0ee72d8c1888b8c83b714fc5df41d78426519a0bec17d02b6076c18881d718e51c7e08e814282fb05f451a46a382da27dc1be417d82fa1a8a1b3d23f238e0b448d0417d9e5e05f40ad81db062233c461f86a31e12514c60a87c32b1a14dc3d293ab29da563c718857f04a61a5caa183c506fe056c05f87ad07de060438f941d0cda1dcc494886b06ce326410f83c286cf09a419e8367180e0d2c4c694268e3f1b7460646a382b6076c189831118d107762a585491b8905f6678817d2b1e095461f86972a86056c0ed831103ba53b44698c772b1a563c3d293ab29da38c40ad8311017e06045e68c6c83bb056c0ed83131afe056c0ed8313038e07741f886f31816051c5d6915c8d330e2c57e417d82b6076c1898c4b02fa07761ec8d7e82fb33c4625815b03b60c4c6bc815b062635d42a587cd046604c45d4858f1366238c4708205104a20bc0be871f03b9076e67881db187e075c3518c031ac21e949b3869911fd1c7e03993948d47076c0eb8c3f0d46358c6788d9303ae30fc0ed8d6102b61a6461c83911a811a8e0ed81d7187e35340ad83d903ae30fc0ed8d610f8608cc67887a50b261dc409886dd1a82529c7848d570b3652520edca3503b63c24a498cf103b63c24ac685372b1e15fca7683c50f4a4eac1bf8253187e02fca29859b0d4630145ff8c010f861b743a0876f1252245ca3486ff0f262fea351ccf103b63c24ac794ed0b3615fc61f83c5046634d4a368d291a5a1f0ca6141db987e056c9d181db19e230fc0ad871f10e60c943518bd690e71a8c5fe471f83b633c46c98c3f02b64e94119868902b61eb43d287cd0a9634941c883d308164dd443f857f122e1e2c36c871e83b7076c51a4833842a2fda0edc1db19e230fc0ad88332b1e514c2bf859b180a2ff45ff8c010f8608f41ea94510dba)) (q (ReplayFast.packedGroup 6 0x39dc88b88871122224c42387ed0c2a40f474980a91cde3baa054ce350bde17b42db85b30b5e010c08e8029011e11b480c80ad0152063c0464e938b6e16d402a806508864012737c32f120933b627f8cec9817186c788400181e217ac2db85b50b6239bc285851709fe302c91384c9115622b43f68889274e0004221861b1e223ae478f8c671e49302e07886070b6e16c4605920b086139be07886070fe133b6219948509b316cc2da86bb09b1302e01f8ba78c2a186c79847f18b6e16c4264888b085910d62d985b509fe1aec3f88434914300fc2f5860711423a4c179881b0cea3a0428885171fe640042b58ed2914316cc2d888a1086a221c446889311b611ac7f9848b200216563b285949143144428b90011da6064c6a147f1a90a1362235c5b70b66194c235447b80f62024459418588f639bc2db85b1030a225c45780f90991061623d8e6f030a3fbc2db85b5181511ee0c284631fdd06160c28ef10b6e16d42d8847b20aa14344428887111a22243f688cd115a1534264817102ea39bc91580f1011a0104450447b830a3bc401e85b70b6a16c423d8e77274e10c479b90630bb2116423290091cde50142208eb3112e03d48f4447b8b6e16d444387ed08b2119492941858fe2418c0c28fef08f640845d388ab0b6e16c42648493114303dc75947f1830a3fbc23d90210b6e16cc2da865308d622843f8846324c9302e22a9250974f16dc2d9889308d611b4329809320c6124c759447b830a3fbc241847a94e70474014447ba0ba06147f7804f084616dc2da85b124d611ec23c8473174e29cc6f08deb262249cc82a84f1208a137c211843718152e9e0c28fef009e117c2e78ba72c3a17443d0871f19d949ae82e81851fde013c2d985b524d649cc82a85cf174e58742e887a30e3e085482285312bf54ab62a78de8a4e7061422f8feea4d741740c28fef0b6e16cc2da85b11c3237cc705847708be013c82a84f1208a0474ace93fca4d31f942e7526588aa494e7379251a01248fe02c8442a44f16dc2d89226a45716dc2da805500ca110c80452279cee482e44584c8830b515479b86130b6e16c473b9117111222b4264832f066a061288bc5b70b62445a8f4c8af0991478e3618344a2f31f7420942b985d20ea417c82b8a2bb13e433a484b8c26212a8acc02d00f538c622a8e30a19713142618d86a17b100438487be9f5b08ec03b88a2974f09442e84b1f8c8e19043024b01817e4c2a578c70f0a6524561dc95328f6f1a7499389150615035e06b939684af18443db40d7aaee1a743f386b5091e1a0420c93b50d3a1f9cabb86b52616125486584650f121cec58080d706fe564c12b85b907fa2bc45ea864311a6448430286d1163e42f451a8b131f5a362c63687c3047601dc9974b1f9b2a200c63b8b1f00ee2e9a890ca3d217a28a288cd4c1264d445600c80e5053a4c9a85ec6dd14691b4636886cd0f7d2cf638587bf0da214d2580c4190d3a16e43f383fd22a21ccca2e491581ca0b2a06bd3b5078a10641bf869d05ee17043f386ab080a524cabb93970d6a15fc24a8c130a6e1cec336848f091212e40a684591602119406b891523d2439c25280f71679035e89092af23e642f4172861301ad245648a9119222a445e73b888b098d2c0696091e3222e245607b82e51602245457f4b3d967a245459d4339854204b206bc031055e035c19c51558c6a0a72445c8af1115454636386c50f7d453e39993c29f5b15645ce48bb8d7a044caff88bb09b51db63a085870ed93eae3ef93429b0716f42dd85bf1b0636142688d808e0b3eb47d5822e8e071c143818604a29b1bf42a18720a2931c1c89fc44927f2447e11284ba98f3055c2a18c78a1ff1f8c9d550f58c8a43d22e6c7d10b9943d632587488faf1f5c3c545cd848213142e648d98f1207e2040c7070a6501fe040800100fd166646c8598a1970384b03463b8cbe12022adc63b0f7d06d63f0855b0ba505060a0813f0806510c11781b5299542c6ac980292886018c18750af9eb64f4a851c58709a24b8a84ec1610339426621384230bf617b43468496a12f1b24273507d8b4e587283bc5a7049615642e845e78bce17c434650738b0e1b74a094efd99923bf466d4db5ac1636d41654f518cba1a32797c7ad0f421ad2784c3a506f104f6128855b026f1f843934005827a001409b4dc19b2235d419b8b129b6b02ac0fe4d3b8c2a17c432e93990c9d306e60d8db507a2370260ec58f0b023072696cd3b1a593c1630595969ddf16049b24d4383e2350a5c8c7cd17212bae3a68aea9dbb1834af24ecb8fc255c2256c71309593b0631f96aa9d0b059cac84d118eaa553254dc3e32a81135e20e84d681b3344406c966a83b7076c54649858f964ab24bfc97f153626124bfce8512fe150c5494e858a9614fc4bc41db9dba076a675cbc119d538c62418bfe9c5b2e0468385411a052e0e29c85471705381654c8aa509a22a225e0cbc105ea0b7c17890ce97832f0486a82db21dd2f061798bc08d471a8c99a4dfd831608ba6ebc5431bf9375697591650a1a13cc8be48a5914a384246cc8d911153746a8088869b9f184cad546198c323122374c60f007a145c3744d4d85b219d247dc3190666353208cc8ad11f604626e4c6390531356e2a08dce914b22945e18539179522962a388a49a7734ec18c83331ab5) (ReplayFast.packedGroup 6 0x274032862d08e616d42d8879d092211ac41c84f50962396a41cc62d013a16d42d88e610963115471880f5053e2d32235ce9f09ea3a920dec1bd0051113623c860486d30da4285850709ea3f8c2b68fd686d33f7427f8511206215b4825416b8d3e12d425d847f044a2bc430240a9843e12c42be4065813a16dc2d985b50b6205ac0548e191be6019414fc52f0a5a08943d984ba815302742d985b5107202a441d8e1c815320e40b5809d030a0a7c2358369089202a21b4c1370e0e113214fc369013a05ac2988215026e14b441c818508920a7a1b4c09d0b6e16cc3d187b30e4e085c1b4884f1bbd0da604e816b0f461c9c10a852f084a1c3c383870b107200040c285b3053e2a041b44839813a20c20b5c09d0b6616d40b5883910da20c470e486d813a05ac2da85b3107220ee0c2883b0fc2386c36e8e0090774e5c2da85b31b9655cc5a58331194d20e604e816b030a16dc2d9846b08923612418c7db0b4a173a235d3970b6e16cc4188215042e0944125853301021ecc25d8ddf1b7637dc5dc8c25026215242354831826e1c9c3d187a50fb614cc88f829f8b6e16cc0548dde82d716c42d98e0b013a00040c285b10b6616dc6f980652a9235542da8e192a4e36cc55084292c5220c4112931102d612ec21c829f08ce010c657827f228120c657893f90f661c2c25a836988ea181204ec5b30b620da404e8d9e8cdf12d425b87b3089f089429a409d813a19bc2278459096a12dc3d687fb843e15f2227c66f013a116425a809d0cde11643f885a10cde113c1b48001030a16d42d88d990852137c2a9869f155e1b7455947f1896a12dc3d695048f3b15d42bb87ad2a1d1d5674093508dd3070ca59466f86d218b62d885b71b0d16562d08574889f0da404e80010b2a16dc2d985b11bc22a147058a870892113c5ca84df0d3d16561b485b50b62380a2b5d60f1be10da62ab854f0b6616d46cb854f013a06142b5960f0b6e16d41b4456b8fb615aa054c5b70b6602a22b5c59d18062baa227c4b5109e149c227821f0afa131e3a887550c0911b634d884e831f184427d87691a81027604e84730b6a131c2db818f0b6237acabb8db90a6e06142b58def0ab2117c6ee8bb708da11aa2b5c5b50b6216dc2ab8dea88d70e4423544c7813a11cc2db85b10a9e361a236c5170a2a3f8a04ec18f041e0272235c79b040608343ca8be8888716cc2d88d9e886b038c25d409d8b6a16cc2d88e192aee372c29b8185086a386c04e85b30b6216d470c879b041a1e5436e8e1d2af216a45e38c2d02620e448ca8720886b16cc2d885b50aae38620c7c1850b6616d42d8818f086a38642d28e011c3a1b742ab8e1a886b16dc2da85b10b3611cc6f543699bba37bc36e8df0831f063c107c5b30b62153c6cf418f8b6e16c42cd84731b0d0466318870b0c0904563ec86b4815337dc36e8df8813b16cc2da8e0080eb1f842e740658b6e16cc2da85b11c3211246f94001886e185403280010b6e16c47f48075013a22ac2ca40a585e24c5a04ec89308d6122c7e8407580023fa4746861b1e1a03dc2db85b1099222cc423935080cb00040c286151fd2186c7868fe30eca16dc2d886ad05ce04642634005915a1322000c1850bd6000430a861b031e221c44880651126211c0028e691c8611ac01f84351caa396c2b6848b27fa38e47448e3c800b22244568887112616dc2d880a908d6132426380f5000a39e42458f16800b001403a8dce800b00cc448884726b215fc44688cd1046181c3cd820904061e542da85b1013a145c482935f1b9e19cc03b86e9000a1534418409d8b6a221c3f685b7088603c4449846b0c0e00cc6768891101217ac3fd883b2b0201f4152809d0d7a11b43f8856b09b202940518f68813b21c42da87ed0b6e110c423935904b6042c20d86070f3a1e6c3cc8209041a027440d82db0cde0ebc2f283430c5a21b41b4409d8b6a1fb42db8443108e224c235860719da106c40d825b0f3a1e6c104820d041e0b6c337809d0bca1fac08a88388ff703c43fd883b80ee373a3fdc5b50fda16dc221825b112611ac303803319da211c404841b0bd61e743cd8209041a560403e82a51076206c33785e50d7a1fec006808f0fe213642b5ce9f0ad63a5a3f8ced31d8e3b149c58ebe89b307c4a83446d9122211c05640058a2e00121a1c6bd0685063e303891f1cd2390c01f93a680cb223446d80651cd23994288846c80cb221c3f685eb0c0e16dc2da803319da019428585110a2e412c81b8ee718ce48fc80040658c0e0192054cba701f2489a032c0f90fe100060c280a90bd6181c2db85b50002015403288a1085a221c44687ed112622d446d844308d613642368ff91fe640042b5818e9143000403280550c3602a42f585b70b6a142c288851709fe350c44387ed1126063c221846b1c6a302c4508ff89a8739dc9d38f251e563ae478f80390326350c73c40018c3602a400086071cde221c73b93a7085a4cf4015850b1d7202340c98f249cdf22d473784ff09b139be054889308d600042f58607031e010c0468171032638d42168e6f111938d628585111c6939be46d88cd0b6a16c42a6846d1c6b412c818856b2025063e054861b0b6e16c40c78eb9267a16be44488ad0b2b1ab4263446d8b6616c42ca418f81521ab488b40ad85b6206a054c0010c0e2e9c01f8ced244e))) (q (q (ReplayFast.packedGroup 6 0x1e94b1393788aaf18342ab462d9a8a354a2e8c4d12acd173e08991e28b3b126431d84a08ad72fac298822f023a55f205ac03704ea3d6c05a4557806e0bcc3aa452b8be217a4327420f841e4a6a26fd27d2512129494144b38bea17b432744b18bee17bc327447fa66a4c22239d5271d8212b2235c4030fca1a743df444f8802059433b870906f11136490850302e2391c12b44498396302221cc4390f761ea420183fd0d6a23fa21cc403087253447b28c7505a232ea21ccfb729a23d9421c82cf08923c2a21cd4d118ea10e2224c3ff043208841fe827907d20f9ca0288d88873100c65d435d8fbe1ad2138d559092d092e125814d1e59092e1ae8fe508aa400c1ae8fe504e240ac2439017049616f42df84a519fa09c41ae8fe5090e405c81584a5087216e42df84491bf6117c82685391bc5112681584490d5a4162224c35d1fca124c138443986ba3f9413884930f721e9c35a435d8c2600fc12595a684e33aac01b824b04e2399c81584391fca184c1ae84331122205407b80b92b8a024c7b98f7d202d10e613884631ccd0d761ae905f1d9a40e4279846520990d7628b84ff1dd23a0c81c42719d5600dc12582af01e60d7480b8093017209c4aef435d9efa3dcc1ae86130c1a3f94242905884e316f42df805700b23d5a125c271089210e41258e67089a3f9430987b9045a16f42df9547061e0abca22900300b2206407c902a8497092c22e9002849711347f2824b0c2e0b94755902b05ce41642469017094a39dc44388931ab23dcc33082e31f8e1e14346864d0de51136224849304e1092e1258439859e3dca1a1cd3f1ced092e125827185ca3aaa125c24b05ce124c82c424b814610e47f2824b1f260ec480f844884970d0c82f824b04e21124b2f901e868710e482f87b9045a086c77484490cc20b9475580a303de551cb059507061e0e9c1d884931f263f9408494871cee0d6c443810b06851126173905888730b8c7e3424b8222043c12542718d7a1aec125cf931e3a40e2107d2c909fe4b0a106c091041a176c2ec88550579083613881b3107a177c98d82bc836706cc13842098b0e24c2101ca9b036e4f740fd80471df1070646888c4813b100c35287be80cb08e4a4d40018b6e000403285b3013a07042da92ac8003027429b81c100ca000436c879b0b6e080c10687950b6a166cabb854f0aae15646ee8db91bde2edc1c8820f160a1c74611812b123a092cb1281b903f6220c6f683c50fa502760e0939700ca000436c87990b6e16cc10482030f2a16d42248de91b7611342bf846b1bf2113c09b8df71bbe169c61283d7013a24b421c8bb902560dfc0b1940a88d716940e0444f84a22ee41258c25013a377a226c5b700ca16cc0e093971b7617442e782550fca2cd419b8df48893000430b81c108e611349cb806500021e642db820904061e542da8449089e36e42358c2288e7167cb0e446b9be2377436c809d176e04f4379444f80021b1436486c7038214c410e883488930704224844d8fb616742e744498002070437787e119dd0da6027814a838316c42db80651b0d06f60e081bc841f04c42a48b048153058c122819e80cb1134032856b089a11241b4820f00ca1e943d080010db21e6410482030f2a16d42d8844f2a2211cca64877b109e02a461786ef1c46380c10b822523ee1f8c39781a11b9a02745e4444f8c2e0002226c36900ca000439695110ef61bca224d60f06d1110e129841086d316cc2d88d9f0002185c03287db06d21c5c10786ef00010da603283690b6616d42d88e190fc2386a1b4c36900ca1e9400085b30b6238a4396914886d301942a7856a853f09542e8420f853e083c1b444398ede533c48343698b6a16cc6cb420f80ca000436487a50f461124107429f80021b2403287a50f4211cc054c4b50152213a107c44f097506161cb960482d7131c302847f0af50196032816b0b6616d4b078d9682d7019421c409d87ae0272032c16b0886019410b854f0e4d05ae0b5847329f505ae03282250f6612cc29985530f66019411284b30a6a0004364821f1b5651c2032c0650892316a04ec5932a1230e2032c20f00020194a7e809d0d92112414f409d8f6611246584065a60e1eb4032821d08e614ac25b40658f664fe2000c09d00ca05ac677846b02d6019404e8001030a16dc3d187a117d612c431685d1042608542bd8579281e14cc26f844d08aa0da2226ca6b089918b6032859b02d515ae3d287a3227d11ae0b580650b6e16d4235856b0fc2583c6f7456b813a05ac677806488d705ac032809d030a16dc2da846b0c5a1b742b585cf0e4e167410b93071be115ae0c2862d0dba05ac03285b70b6a1f6c2b5462d8b6e16d46ee84b182d6583c032446b82d6019404e87a519dd10e62da85b11b3105ae2da85b10c5a05ac2248d9882d718b40c2809d00ca10e40b583690b6a16c425a84b70f6608949fc8d9882d718b42da85b108d605ac316809d0b6a16c4258416b8c5a019404e80010b6a16c4214816b0c5a16d42d8846a887318b4032809d000216d42d884390f3a11ac21185b50b6205ae70184df150a05aa3cec5b50b620274316843908aa12c614f8e0288d7112470144398872118c2354439813a0194316847308aa12d425b87b3044a039c07593f90c5a108c03280010b6a16c4549869f09ca10e4014446b830a) (ReplayFast.packedGroup 6 0xffc20083c5001a10e422b87b10f52100c1fe80ad2092123c827878d0ece0bc466d40ad8c220f142bf8769031e1e3c6bf8d6f1a6a243c6b9827f108e0f1c137409785e20b5c82794d11edd016e2489048801b016c770809701620034827842b043208841138fc303ee02b40e58f8d0842568c8299165181902b6006904f012e02c402d82271f8653447b783a90159089e1ff821904420ff41f388d907d102b602d8ee1012e02c41ff821904423f0c0fb844880b70034827827900b5025e006904f00b65014751405b8856016c04b8ea3044e026204bc00d209e016ca688f6f012e1e14791803f08ae0ffc1fe82d907d6071c857884a80b7025c791805b1f1a00fc309800d209e0ffc2018fc3050a0bbc0568275108a204c1448f6f0cc20b3404780b901ee409a144c2ef04ea20f4085931b01220ea415f85dd2792178c8179011068e1b242b6810d09d90a161428f2300b63e347e1800d209e025c30e803f0c26100c75195471ede0ea416b85dd205e1b2437b42859e46016c7c68fc3012e00fc309800d209e10ac201875d0f0602b475180992a8e57c47b7884307520b5c43b85dd07ba40bc0e39042815b41247918097007e184c3d8822105de09d48ae84dd108a40bc77088132b5253542bd95c31edd025e8298f2300b63e34006904f08ae0ffc2018097015a3a8caa38f6f044e24347e1422787fe0ff4acf40ad801a413c1ff83fd044e14448248285015a3f0a142c22709fe40bc08e805b1f1a00fc006904f07fe100c17787d3107a211498d8813050a3dbc33082cd0022023c9a3814a850b0ae422b4227801a413ca688d4d1edd02b60f98ef4812f3c8c02d8f8d0c260034827842b08ae0ffc1fe8ee10132145c08789191cda41247e1878907d6071c150933280b7568c817842120a61aec27f842b012e00fc309822707fe08ac10c82210802100c1fe952906a60d4477085f9021a007c6b48d75059a512c7b7870505b21132024c2ef0ce900361ff8401001a414c024949d1f1901260069053050a0a2402d931b107a01240568f6e80b70a14006905300b60a263118f2280b70a1405880491ede182c215826b007e0b6c04c8275108621dc02d81c703de07c47e1904907522f3202dc0491ede0b6c305803f04ea210447e8285016210ac1358099001a414c75b82db0eba016c7e183a90ed617749e49049205e40442b695a8850b3a8c1428f230072182c7a29350850f4e3c98d883d26a10a16751803900923dbc00690530c160a1c0e382851f86072ca3b8ee0850b0b8422b83ff07fa0fac3ae8eb7050a23e2143c2e108ae4f4c4068285a63606be17c96328093012401c8ebd1d4501260248fc308060ffcae09011001a414c30581af1d7a3a8c12e94771e45097604982f50ca64d449ad883d108a224c4098471017a15841e895a90bba40ba0d7c0491f86100c1ff95c120223b8475e860b1d460bd404981cb1f9d012620183ff2b820034829866d08563af4024805b0f0e127a024c00d20a6100c1ff95c11d7a012410c822107fa07e43c383e880b70ffc1fe83ea8093404400690530f6208841a0857b209256a4817856309f20aea006c60b0836115c12e8e3307fe0fcc201800d09fe40bcad18f8d0d7a0124791803f00b63dbcae08ebd20223a8c32980930aae4d44179935b107a21143af8761112617944098e2f0c5618a431380b901aa12ba02dc0491e4600fc00685171dc2144482484ff205e0474ad18f8d0d7a182c20d845704ba195416d8275107a4c6c08585e500b657fc00582f90579016e22b82852c66016a024c00d09fe40bc28b8ee1023a1444824804900b73d0c7514049801a145c7708511209213fc817811d2c5a3f0c3b395a31f1a182c17a80492022570c7b78eb710c64e3a024c00d0a2e3b84288904909fe40bc08e962d1f860bd401c87672c850036305841b07fe100c0248f6f2b8240443298ebd1d4600e49e68093110e22444468893104623d42388e2f001a3b8445a865308ae097471983f300b63e34ad1902f0d76044426d8d410aca135c2f286e502721bf463c87610c4e56fa02dc10b04ba1af408785e50fd60a24aff400d88ae097471983f32bd23e3435e85e50c5618a43138ffd08ba397c02b800d022606bc37286e70f861d7c3b294cd11e1012602d8287009240ba02dc6550c1638cc22b83f31dc20eac9e6805b10da3e321d5cee10caa182c2158e3308ae0fcc04b8f8d267a016e08786bd007a106c12e88871122223408585e51046016c47a95ff068e189c46e81390dca1b9c0d583ab0466599a143c6bf1e46186c1438ea28c370474ad18f8d126e214c82483a92c5a3f0a143c6bf270e3c8a024c6bf1e4621b47c686bd099e044c30d8287279a012475142878caa182c20d845704ba221c98d85e500923a8c0489633050e00e43f5486d8caa182c215841b08ae0974af495a3012e3b84817803901224f3408886bb110e1fac98d85e5050e58ca30dd02f09fe17a430d8f230cea0ffc20182db058e3dba42ac5bd29c920ee0708d1a90730384b0388358fca563c24a86b48fa71844739479da5f64be412295511b691e6e53089c3071e29e23ccc6131e751e5630e93148ef7010c53947558e1a0e941bd472f8fce104a396c5e728591c763f393aa8d8f0384674931f045e1a94a0b41858fc60612362c2c5014e21ca33bc7ad0f72)) (q (ReplayFast.packedGroup 6 0x6149d88996830b17b400b931502e2252c01185fb084a10a44cb8a3d13be286c1248bab14564fec4de8077047628d41cb81852c7e07d41ef868d14660b2c3398d2a847701dc11d87c31145025e51186f70f12025a406c24f072a05844068378928324dc5154551884a10a42a8852e812f277c4a584bd1282035c517857f144a02cc11a84c1064e109c21489d907b25364470882f012e33644df86e913951fee4be86e912e11e2651186f7038e008c00b80cf14c2277c0e387fb0f120e5c2594789a8821f742ff8027003a008c2fd85f506aa0a744ed94c50596085c8728789082d29860e38023002e033c3ee85ed004617ec00b841307c21e24165931521ca277a3fdc0230bf61fecb1f872f042e0f84165948a8ff71f7401185fb084e10a4530841707c21de41658a6b0ff6522a530c69d0806085c10d8a73264e1efc1b88602947729245d58a94929b25345d5895892271f347aa85c5127614fc49b89588def252c51186f714751f464898ab10fa22ada489c7cb0f9a2ab22dbcab914be29ec5548abb1312293434887cb07ee06c42db80d50e8e08ecaaf46f7921a09242ff801d004617ec2fa93b10dee1a743f3930526f60b2c3ad87b72cea4c7c14e821f045a298237bc5ed0bf64ec43468913121a17fc21184270dee2a4c54281ef093d2a4ea2787e30965244e54993b1004617ec89087e3072e4c1430182cb0f6e0c2c489815a95274ec4124937b0fc64482542c42308522a14a098a931406161c4f94a93865e28ca542c9eb065e2a2251dc023002e033c51d4a7994f22ad2540c9991756269253cc5851551244e193891294e7008c2fd87ad0e9e0b2c98f4a6b804e007401185fb0bea1edc16581c5053a522c10b822d044a4dec530c371060d276e3ee83e113b644ea51dc423084e12624e8c9d10b16164455149d19352160c4d349c39386164c2c88a869387268c2c689a89383058c29749b78e0e2faa2cfc59f121924de212842902c615542974931988a15742594595884e10a43a68594925b168c48644bd8d4e109421380ed0979087610e821503f524862118429123b4b7c95b84ff25cd246634d84b4921b06e4a8e4907a8a6426247dc54b0a8223ec546870714fd2416212842902aa055c47c48fb8a6e15045f58a7e91f329145d58a7e91b30e5c20948d1872e1c241bc821526f9231667291ca91674c24a8d485390a62ba2455c2452aa1228612787e710ef0e549bd4873879630fa438c25326f921b695592db0a2e45d21b2c5910472520212ac32506c904de12a8136864327444db83211381218e32d865d0f7d210e42188fe8307152c0aa838b0305214e1958c8c9097027c63042f585ea105a421ccb702fa0a0a351c7130d450cc66658af3066230ea41ec5ad0b3920a618094e9203d20363d1937a8fa74f543028661263d1e36193832b19211d9e5968aed064a2bfa3b2cbd11ac60c9c97e45dd8a8a17723afcc1117451bb68ba80f721911afe1a686d68c5353ac123822f020e03049874627ad8a0ca46b146218ada16b230dc65b0cc2527a2eecb6b0a96328a2edc325065a32ca276d1cb05ca442a271c50d0ce9137648a840f0f7d135e5d98d5b1ba512be093933488ff35ac5d183831af5112e2258bcb0a8e387a238c6eb0dda1812226d6232a71112e6d28541174511261228141034110e63d2949e8843151429c8cac87e71c1c38983a087d707bc67043dd80864e721d5c7070a6102e617c80b8871323ec69c831d1b8d0d06169834086a30c3c99380bf1a190d0601c93ec8573198415c433f8c1e487217dcb290a7e2c9a17ac217061d0aee212844b02ce0aea15fc6bd068d0aee29884e30c090ae680f82c7014e0c3a145c49503f50a266e78e770652321a142d623216102e601c80910172203440a931b11220af42ed843085070384187427981c611b213ac6890d6909be31a81d884bb1984b0542278712359a0ecc161282d072e1e282e32c9d06be389925c831f11fca22413b85ee58ca05ac29d27c2019c98f40ad8a761c8204bc1ab07a2076202dc58b10510036006904f012e3c8c02d8ea31d7a3dbc22b9027000f0b6c30682a105f21ab4003405b801a413c04b8f2305e600dc09d845707fe100c1508edd107a211498d8813035e3dbcae095ad202100360068439015a016c7e183ff07fa02d43c283e8816b53447b7813b001a10e43dd822b0f52086420190530c22063c2e981cb1a5e124c2428ea3109e409c16c8091016a130469341cba9a20a2a09dc05b1f860ffc1fe813a812f0034028843880b7003421c821904420f1404b8ee12b4a089c0e581cf00b63a8a113d59508ae100c5fc827f17b1063e006848f0871025e0068439012e02b60288f22812f0ffc20095291f1a003421c80ad012e412424784910906413c75190110c1a00dc12e4097801a10e40568621078a1ec43d48219044215fc2e980970dee063c364876b205e15e48278493090a3a8c0fe901103a2158c6074097801a10e41e287b10f52086411087910926025c0fe82fa831f15fc37b8d951b521b242c085791b4502b61ff83c50f621ea41fe9053015a41243c787691ae635fc1e38cda815b003421c80ad205e0474829861107fe1004a948f8d0d7a0f143d887a90806123c7a1904f0f1a3a8c3b38d73006e1f4c1438a3b1ade34d419f883d108e0a0c7b740ada0a6) (q (ReplayFast.packedGroup 6 0x173446f86ff11da1a443498aa7066e0072553c425084e10a43378a0a95431a4434a8a14950312945404a9d8f8e0f54a1f947f2a612a4621184292552145c96c4a8da2ee13fc8b04a81884610948b684ff22bd29ce2128427085245bc8b984a522d516a601180170b52364c0674a6b8bfe009c2fd83e118964f9c1ca835494871f344bd4a3b86fe45e2507c7dd27550d7e21284290dfa0d7a4ecc42508521bf437f89d8941317fc2f685fb0bea109421486fd0dfe25e45d5896e936f0e4c51a49af8f4635f24c3c38f198525ae21284290dfa1bfc51d45b58b6a16cc548495da8a62ae24a6d58f21311fee21384290ff523ee3f286b48fc310942148a43175629ba3e0c425085225322e9c6e914bd1546212842902ae05542a8435f8dfe1542128c425085228245d58a0e836b109421486fd0dfe2a0209ec69506bd01d629b807514e604f447d813d0a6e01d453989b7169504f629b8425085201d42978215027a2fac3d185d314e626dc4c08b95156101d629b813d00ea06d43f08aea836b06d4128853b145109460da895d00ea009c00b8a8d0296261a0daca7f12ba269403a813d0a6e17fc2f68427085225ac54a960d04a2174c51181b50f821e843ed8237153a15d454f86ef15220f5c2c986dd1942529a4b5c95d134a009c00b858f029604f4211842925da459c27b92b292bb25745158537027a55ec55b495d80ea25ac4ae4987965a04f42ff85ed084610a429d81db1562500c377496b965a04f448685ff0bda10a437a896b0a762ac4553940315764484851496ba0ee2a1a4aec07515fe41dc54a4075827a14dc2ff85ed0bf617d44b5807512f22a544ae957b153a152453f495d80ea26942fd85f50bda17fc4bc813d004e108c00b842914fe051409892ed22ce13c48b14075827a14dc4ae8075166925764ae89770a76261a4aec53d14d504f65a68a2b156e14dc09e8bd5155d04f64ae8537027a2aca4aecb4d14562574058857f0a6e2a844d7859b272e16945538a2315762a340d68237291a0f5ca324aa1969a28ac29b853b0a864e5c5118a89066e2a825d3c9a929b6296a5a6c537136e2fac3d987a312ba125435a84b29697151c5a648fb91f625da596c5390a7e2a3257fca7f0a8a2a724b5c5c10bfe17b42fd85f5166a29fc2a3897892bb2e9c4ae896b0a7214fc3268a8c92d7257457f8ba70c9a2cb4558495d92ba25aa509c3f507f60074509496b95fe2e9c55685391511257657f896b1772284c5d38b4b064625725dccaff12d62e9c00e8b3517720cdc4ae4bb9849a4eca50bc6910d2629d425e8a1292d72e9c29f854117722f1c19b8323003a288c4b58eb1142d2f1e29c895697732e9c57f8b4b8a6e108c212846701162cd257fcba716962ee457f853715652ee629d854312ed2abe21184252b1a2aba5d3cba714552e562a48b94974f109429b84290a5e29cc211842508ce20cc9fd45cb897e1a442e54b9591f62a1a5a6c545130d2ace7658ab296972f5421185f5084e126c09e942c964f0cdc1918b26966b2cd4543854112ed2cd629c853d130126be2d389ae9543108c21289771542255a596c53b150d2c9e00e8a0e960b12f45064aff930e14f45464aeb94562ade5148539145d2ace2118425155f4fec2334aa18116119a549ca9929da2562542c69314ed29e61e9882694e7109421489c094d7150c5464a6182ee504250dc2cf05ca43ca4ecca1b175628aa4e8c2ad054e463a108c61304210dde38483769397007450649bf82260ea41a388572791227e2529597113e38ba3fac7f5085926f60db83ba937300744dc48a3878a228a4bec25b006e024ca6e494b804e005c0a548a3880e560c511420d806e083241cc7c71bb51f863f094b685ff5a9415082fe904b108c2138429254213fc966480d8ac656ba147c62b051d1e260968f151ced1bde211842922ca4ae4301d1810a024b822a8ca4d17562a7a21cc5ab092d0d5e3ee8274861b165401184230b56032c2ce4309a16e4cdc954423b884a109c5ff41db8a6e37520e2c1630aa1025e21284271231007604b823b038a0074511416f8d3a20e200ec16f293e0384187835704a6009c00e85f5002e0a74184814303b50c261ca880d076210420edc5ff0bda0074070816f061e17d414e88710de210942148bab293e109c1ab86e908460c2421c8553061a14dc6ea81da8aa7274453c89b0861b0d5c0b7949f061210e400e80e1061e17d414e887128f602c41298403061a1f9cb1f94df18264d0c1b883b904964cea21cc25301c2100c2dc934927690c3621484270dd21f444cb8a3d13be28b451783d92ac10c2612985f501c205bc1879675003a0a74438963f096505be12987a5082e0c2441282530f66009c00e817d1d624df40b7855317d50c260708403003a0c24186887102f90d5e12980230bf60fbc1658439082d071611d8097144616549d783e1004617ec165949f0f720384a6287dd2756094c20180270bea0714b3a822e847720ec04b41858846109c06585ab093d025e511894b012e061411d8a33066a26f211dc35b132e1f9c2fd93050c061eda0c2c09714461bdc0c2823b132e1e241ab487786e20a723c4ca1b072a25b21abc2490bda17ecb1f868d0bda005c98a85ff004e008c2fd93d903ea0f7c165835721ca278c4068968847706143ee93b112c626641278876830b) (ReplayFast.packedGroup 6 0x291c11f876d28fe48621d4ca350f86000403286ff038225d43fd8359895223cc3b641c18dfe07021abc075156a262452687cd047e146a166c5ff0bda1bbc03a8027002e109c21482cd06b2144441284ff0a2e09441ab916e86b30b342ff85ed0dde01d40138017084e10a496892d309f21404128917106af08242d642cd8bfe17b43778065146a009c00b842708521ba452f899d0dba164c96a92d10b36140452d91710472051449b8a570dfa4d5a149c46502090946211842708524a8c96784ff25a908f63e685c4841315640a241b18bfe009c1aa8a9a830b10942148a57175628fa032c06503620cdc0c28996836306144cb8a2f036228a44868a35047a17fc2f680650dde0e9c01380230bf6108c21384290dba16341219413075e00741ac82cd24be49541d4929503de12620e0c38b2ad106c62bf8a35047a1f0c3a183f700ea168c1d781c1036203545438a450b6208241e4801d14da283434a88f111ce172411f8937173906c62bf85a303820ebc51a823d084a10a436e8a2f03621bec37f853502c6282414989e28363090c00e85a304a206c450886950d2629c404b8aa484a316c436e87c30e860fdc03a88ee8363090c00e8425084e10a40d8866f15422a1450541b18362090c51182490afe1d0c04b8251078a537a128c7e70dba1f0c03a8c3f0ede0904494892b122e239c43c94690b8a52ac1bf84a727562552121c743048621ca104c3cb070a4dd20e0c3af047a28d403a840b06ae2a544b58aa3149209440e0820886af0ebc1ab840b8b6a28d411e87c30e860fdc03a80d5150e2a0c53f8a45079206c4536840b110223c434a8a0d003a0f2c21c43af946a08f43e1874307ee01d42128429175616d41d780d5150e2a0c53f81b1079229b4205888111e21a54506801d079623541c789c68817239c46488790b921714a558201094a14921e4c075097a08ec04b8a0d12ae2a242e6869328910ebe2128429175616d451a823d0f861d0c2ff85ed00ca1bbc1fb84270dba0ebc54a896b15460824268887925a24b1c47884ab142e29d404b8aac875f10942148bab06af28ac51a8eef145908f60c28065146a10942148a8f136208f45d58a9f066e2ad4777892d15510cde2d38906847b28d41fb8065151e06144d88357149a08f455a859f15520cdc1d390770b4e514c4a685b712c10cde2d9835f00ea10942138429097a025c50c8ab9066e1f2c47888c904a219bc54f423d847a01940c289b106ae28d41af8a8f07ee16c43e683af155216047778a9f075a237c476840b14f612f41e4440b8d2a286400e83c7140508f60328185136224b411e43af80ca061449689b0847b01945268185136228d42698ab5155208f43e5895c847b08f450c8337036216cc1ab835f07ee1e7c43a83af056e277a11ec35f097a007453d838509aa21ec205823d20ee262226ac5b306ae0fdc476869112b9134e0328aa90b6629340c289b106ae28d41af8a8f07ee1f342c08eef153e0eb446f88eb11da0f24441801d08730e1446a43c9866e28621d6d219047e24dc4c44357884e10a439f87471c6e2aa20c2c065030a28f219bc6950d2629ec04b8ab8830b061451442bd80ea10942138429106e2a1cb07866f096a16d43479420835729b411d8956830b17fc2f680650dde28d41e886dd038e0e9c2118429030a0fbc93d4185838e252a032c59500c9035651a84250852171a032c0650177108c21385a50b521262032ca3501aa02ec55189df0f9a01d421184270d120af44ad849b030a125c05889a70afe06ac1e68064857b0cac00e8315142102ee06a8a35017625ac34487470b661f641d383f70846109c24b849b0afe16ac05882bd0f9e2e9c4168a3711d90af6511817d06ad02ee3448a3500ea108c21380bb057a268c521858511c220bc24d80b11916277a15ec6890846109c21c40bb8d12108c21384390b0228d477787cd012e1d1c2d983f700ea109421482bd036a26844d28bab133202ec00e89930d2a23b446f9219047e24dc4b140bb8f9a02ea15ec5810d1206c43a38a3500ea108c2138a4311be238443788cf105e369c2b484d509a60cdc17b801d079250e4a6d83ad26ea0ebc2808093070a4a9416982bd10ae0d1219bca351dde025c5038a350f9a0fdc03a83370fc21a544ec8dac866f01d43e683f70dfe36b434a8a2481ab28d4212842708521f4406a8a89155a2a94777858115322eac52583371016007450a86950cde29da405c075070a4dd41e389fa866f10942148eef15322eac52586ff0e8e16c42c083f700ea109c6d688ed135a237c90c82410cde0c344af40d5945a0354517425189a2487a06ac7d1146a01d406a825104760cdc348869314da282c7778581003a1f8405dc385017650fa19bc3371451171e37e86ff11f10cde3e880d504a20cdc25f87470b660fdc51a80750b02171446f89d911d90cde11d83f7146a01d45368eef0fc21bfc6d6830d134109463a385b307ee28d421284270852255c777858112b21f0437f825111da237c48984bf0cde2552128c6910d26255425e894681ab06c43a385b307ee28d403a8241098a173446f80d50dfa171c12840d581aa28d2128c8ed0d221a4c5828a6c81ab16cc59380750b9a23ac46f8241084a10a419b8aa711da1bec29a814f1016034c06a8250954f1a4434982518fc212f4128433780ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19451a80750846109c2148001016e035452a8a8f0dd21f0c541874101a22a1c0d68a6d027a268c2d68499016255841ec89ea835b12f41e483fb141904f621484270dd22a0c2c180750846130425f89571512032c24d866d13d62a7451183df29d9034605b8a8f00020cdc4d18429084e019452a86e9150606b42c58741146a1f0c06a8075041e25dc482823301a229b409e8a0d003a0f5c1c88bfa827b0fec09e40d1846624142128427097a12dc50680d107f60af205bc5ff0bda1bbc51a8251059a02dc0e08235036a07cc2cd8209094a0d6451684d11455083e5ea84b28413140403a80270846005c2128429041e08248b641f3859a06d42808235038202dc12885ff0bda1bbc0328a35004e005c2128427085216b4374899d14b60f2c52884a522da051449b8a570dfa4ca20dac235038202dc12885ff0bda1bbc0328425084e10a496384a5036a16b43748a5b14a2025c5ff83ae836b28d40f982cd084a08d42ff85ed0dde10a49638251094a01d497080b703820d642ac8429004e005c0a2917d007a170451a87c3084a4b1c25290410afe01942cd83570e8206d42b488cf12461db42d793a686af269c09887fa836b1f0c0008425084e06b43a089a112c606d44d284b52ace1a3cadf41f3884a08d42ff85ed0dde10a49638251094a070405b8065146a109c52f89b10dd216b455481ad03e508d605b8a350dba26c4214842700ca297c3748aa9035a07042d682cd0a2e13fc12885ff0bda1bbc03a80270846005c21281f3094a29cc104820e83e726c40008425084e0d6453d8a9f097a2ffc25b84b51432258406887a507f608d4a3e89890aa2232a0e0d121016e0b342ff85ed0dde0d5c0f9842903824b8a0f9c065084e10a42a989c30ba5070616680b704a217fc2f686ef038212941ab8065146a009c2118017084e10a427c9413028a0d7c52886e903e50d7e2118429282601d44908193012e24c21abc5ff0bda1bbc03a80270846005c214835706be13e4490820928250d7e03a8027002e10a497192e10a2608248be43578bfe17b43778075004e005c214851109fe145c490820922f5070621284290382144427f92c4838310942148356816f02dc48381c086af4b1c27c92ca838302dc0e09121121a09442ff85ed0dde28d42118425084e10a41ab8a131546126424b858720e6428c0f7866d25c62a541af866f03e50d5e05b81c12242243412885ff0bda1bbc51a84250852163496592e3094a0ea40f9c4a909a229c20e0c423084e1264065890712c2426455a84c1012e29ea05bd1210b4e0b3412885ff0bda1bbc51a8075084a109c21481f325c24b1c2528357016e157c28e866f0fc229ec53a81c112e902de01e812b084a10a496384a500ea4b840e385ed0bf6108c213817107ee42fc0cd862d0816449424d809301ee02dc40788ad0d1a1aac265440b885207d4451928e87ef109421492c700b20fdc892849525ca182c07c933687ef024c1d6c0f510210d5e16684250bfe17b4377842903e64b1c820807525c2071c2d185a70afe0944211842722fa07c4892849b012600e4336835702e2064c85f80f500b220420f9c5a30b4e0b3412885ff0bda1bbc51a850103e610e4268840a83e7169c2bf8423084a109c252900722da07c40f9849b250219b41af8aa91546130425f895b154a53b451183d513e50d7e25380010aca13441fb835f156a2a7c3e6944907590fde0008075084a10a43e1876d1256248c47388ed0dfe25ac26084bf287e1f0451194ed15262eac52542cd859a0fdc2d191210bfe17b4377842308524ad416683f7084e109494f843909a228d42d3840b8816025c254440b946a102c254ca7b0fc229bc53a81c1126e25d2205c425084e10a411d866f12b2102c54a4439884a109c2148a710b4e08ec04b866f1546256c205c4c51c090fde16682510bfe17b43778423084a109c214890d22424aec94f92b50ac629c41d4c09721310b3612885ff0bda1bbc51a8423084a109c21482cd07520fdc20586dd136226442c492b3253a13442528a9f0cde29ea205c42308524aec95a8563134e164c4c843f78bfe17b43778065146a108c52f8a590dba161c95d43a98bfe17b43778065146a108c212842708521ba43f88a5f14a21b7494f42cd8bfe17b43778065146a01d40138423002e109c21482cd256a4ac436e8a5f13621ba42d68559028a26240989162859b17fc2f686ef00ca108c212842708520b3494f83a90b5a1ba45288a5b079708ec04b83af92a2131452e43a980ea108c2ff85ed0dde0b3495c8427084a4a7c0328a35004e005c2cd8359075e13444d38559028a0ea43fd43af80ea108c95c85ff004e17b42fd85f5002e26942ac814512f20ea6098916886b3109421384290a3a19bc0e287e114f6268434c8974859b09442ff85ed0dde019451a8027002e109421384290dba140c52f86e9155216b42688a9f0cde071453d8145150109462ff85ed0dde108c213825122424a9a128c5ff0bda1bbc2138429059a448496884f904a2168c2ff85ed0dde10a4213912125a213e412882cd0b4e17fc2f686ef084e4484166842925a213e4128850122e207cc94381f1084a4af480e807525a6108c24d866d06ae0654451926c86af000451a8425084e10a42af8bab0cde0d5c3e183a912d62a8c1ac8a74875328d43e183a912de) (ReplayFast.packedGroup 6 0x2f040ab893d064626ac0da868904c6099c6af91a8836b06ac13182670d1233aa0abc3cd02ad06ae010801513ba06ac11d81b5047608142bf8201147227740d681c12b1e08f415b8209133508f62f785fd13ba1a340d5826304ce08f20e0c23b040a28e40e082bd133e164453242bd93ba094618981ac847706ac4ee81d513ba070411bc1ad06260c544a94205840227740e081ad040a0c4c5274205835627740d68267056e490c11b8205248908de133826313ba06ac0d682b705ce4662102c49502ad08064ee81ad0626099c0d589dd04c6099411b8205040206ac4ee826304ce08ec11ed19905ce491211dc2f9035908161348267077606dc05881c1133e28e40118a630b160814520821303520ef43d0873f035606b41fd8265092a175492c9243242629941b082fd0f8e43b211bc1ab02ae27720d5ca3913ba0704134826707aa0f640d589bd133d08d60d6826304ca099c8cc82f92311083e60c8a65047e25ca104c59314a5081eb1b81ac840b09a41328267077a0eec3d58c8e8403481c8c482db242907060e081f3a9da076e4ee81c5838a28c20eac0cb02ad071618b81ac838328e40e08949064606b20e0ca3129c226544ee83d900420054a7081b5819e055a0d8c26904ca06bc30085ef0bfa17dca12837712fd06b64dd8a0504ca099c9dd8a0502f628c419a89488357279c53483cf149d061622a849682b32be48e7415784c6099c0a78155a1aa0b4c8cc414f859e0b9487740238386008a0a2c349078504f65768ae70a7e2ba206dc6131a49035601e860f1211034e1df83bb0cd256ea068d14d118631e205dd42b2bed02de01e8f35086502b68b292eb03b6180a04bc0010ea61d5c58f40758a1613d495940658a0e141427892b4804f16242c9858f1c55008e13482670eb20f0a000c9df00020c5c194832d13710006519864d000100763268e24802f1c241bd4001803a265c514806500022a6c0118171017601d42ff80270bda005c21284290dea05241aa8d610ded01960328a1e803b28d406887cd004600040328075003a29545d4859511c6296446380970e020e2c2e88184812f008c032815502ae061200ec429084e1ba451a8023003a0e440568a3500460e440688075150616149ba83d313d5007621484270dd228d406887cd004601d400e8097015a02dc5418905141a3ab406980db035502b651a80d10f9a008c0b880bb00ea10942148ba911c6245c3808b1d029e01cc622855f0a6a1bec39040978002288c1f08a3a8047008c05d80ad1302000404b80d504760c344d48237146a25ac03a85ff0bda17ec2fa89cf071e29e45fd40ad92da28a449b80ad14550356126801d14d6288a056ca3500021654011823b061a1f3406a80ad1459035603a8ba9132d02b62688a350dfa0004011823b061a01d4013801711c6231c48b85230e42053c1bf814b23b1025e011800104760c3407885950176019451a8075084610a452a8a5b133a29644b880d514a21f345d489370116238c46f8a57118e233c37e852125d24ca421f84a50dbe0c22011c065143e02ec5178001012e16ac01185fb29ce0b2400e80ad027a24ec1958968827b092c01185fb0002539c16481b707c61d3c1ff8a2900ea17fc2f6824503621e740fd81610dea4d34490878f060206544d740ad800228a42ca85811459025e00085950176025c0568a831346161454340ad815a16042c789a6815b26a42c48aa2812f00042ca8a35012e02b406880750f9a48645d48241127d02b605d8a3500ea2a0c4d18a43150d025e514813d012e1344056413d928225b206ac0010b2a019452a8a5912e2134449b8a56812f25b44a0809701a302ec5174097812e02b600085951459025e068809711c601d44638a350dfa148c10288df119e159c2b4865701aa145c36f87cd02b208040a785210a3a23844178917028a04f4056414580ea008c00b842928824b5c8fa84a5019e0d0c0499122827b02ec2af846506fe009c00b814b084a109c214917314e641e40ce9337042e03d425b81d51341035636c8a350f9a01d446386fd0a46053c290851d122e22fc05d8423084a109c21492b10a32157c0958a91094a1c841bf8465033a085c12784b70f35025e46f88cf00ea238c4638a350dfa148c10285690e8a108c214895701aa4aa426284c11512025c53640d580021d7430787f481a301d44718a350dfa1f3410340bb817600060d68001027a034455a4001835a06d44d8813d156a035451480010bfe17b437780270846005c0e28989028a04c45468a72836b04f40d68337156906b65148a350dba00042ff85ed0dde01d40d680d10a9e4b6a0d6ca2f027b01d451a8001145228f42c6823d11c6245c89087cd0e36276451a40d581aa28a400085ff0bda1bbc0328a3500ea108c2138429027a4abc96c92db09f2140496e8a8d035a1f0c0da8a5114ea1ba411e8a710b5a23840f888f7093619b43b641b5884a109c21480970cde157c0c98930835b1094213842914be29ec374866f1552134454f413d945228d436e8a7b097a08ec04b8a1912c20c8c55c40d5945228d4068833706b103461078a290002019451a8027002e109c21480d10dba297c54f89890dd20cdc55481451a7a26c2068ca29000217fc2f686ef004e108c00b8429255e4b6428084f9151a4b742d38144816f0fd41fd89ca8003)) (q (ReplayFast.packedGroup 6 0x13e42e2845f0b663fc22e2cea720ae1e14a3b905105e64fc22e0ce8300e207bc0fe8ea10b6a40cc28390470f0a51dc81f82f31e4116d6741857f08be3f6428890470b671e1425044c38b72130c6d444d18a223f62261c5b90b760b7e2c38d9e83fb07f42dc8cd483fb333c2dd858119a506160ca80c58e760e92038c071018a06142c685810b76368a0c2c071018a06142c18d94830b16ec6c640c580e2031426885b905be161c6c740c5818a15fc10d822303f63a0c81240c580e215fc10d822303f63a0c0fe95850b7216640628fc105be06146c742df8b7216ec6cf41858b7216fc2c38dff1a320b7c80784a51ff606142498fd90a0a11642d941858afe061216fcf7d091a3db416f903e818b088c2bf958500e216642dc85bd0b7616fc0628df3277e37aa062c071044615fcac28599043607f40628faf0b3213442dc85bb0b0e13c427d84f916a2130c71385c10b6a12942e284931fbe11647e645c58afe125c22a845f1ffd17062bf87b90b7616fc246848106ba57247e545b59f7a3f4c3b58493203513462dc85bd0b76388c71584d11c2916662df85990b02160c6f384c1169116662dd85bf027e1304ad9413f968216345a940718afe086c11181fb1d0607f4ac281c70f5e1e9c3ae87910f1e1234344849328ee166409f85b700e23f4c7ef84591f9a16ae2528d8280e315fc10d822303f61ebc3d3878f03fa1e442499477038e5614741875d091a1a242cc85bf0b7201c409f85b709f216ac2d985630b6a56e422c84651f4a3fd472b861300b20ac440c90cb1b2116ae2dd85bf1c1e377a09fc5bb1f7e40347ea90251e36158c27c82e31a0901c6111857f043607f43d787a70f22124c24681fb1d0616e42dd8071201a3f54812856309f2382a038c1c7044615fcac2821b03f63a0c3ae81fd0f5e1e9c3c8848d0d12124c3c794770b3216dc0388fdf09f216aa038c57f0436088c0fd87af0f4e1e3c0fe87910d1216e406680c5045a08a42de873108ca157c09f807128590b5e16b89be8b6f3a0c2dc85bd1fb240cc7908613007e10c4adc84590e6211944488fa91ff6157c72e880900b205c4158807c8b3315fc29b85990b8616ac27885051fb116ae3d385b90b7e38442d584c31bc116668068fd5204a3c6c309803f0a0a158c2cc84328b6b3c642b18f208b6740542b190328b631aec35e85af9fb23c747c145ab968655d456945a98d021a1c1af45a780220064055808d032e37f22d2c4c1098638422cfc04129ed16762ce85dd1946151c5b9459d96de32d42a48c9e8b2b0ff43f386d08b270dfc38e8b968b171a8c76095268af315e4326858b177a14fc5db458b8a823e622bccdeb177619346eb41eb83d61cda2b4c03d085d0fae08d83ea89b7044428084da8acf26ec0d6831b129115963ec82748ab71d34b59455384d209944f0942512cd008e4f2802313e1146e3a884e52c3d06e62d181b90a35154630a868c8a9f38b45c18b850a7a343a034c06d00d11496325864506bd070e0e187592afe13ac1df406180c207e2291c4a903f11486057866b0591146e123946e81d703ac0144519878608bc180946a80e317dc31a863300e200a20ded57f09161ba20b5c6c90a4e18fc0379445212e06f40b5428facee0a3a281c66906bd072601781c8889318dc2ad40018002112226ac0010fa5134e000862888e3000423844c78002547a25ec0010ef505ae000816a896700042634119800204620dec001037912ae00090b089530004a7544a7800243d2235c0010e050506000814088730004a5a442980022632213c00110bd1096000869e88470004abe440b8002532a1fdc00126e10fde00093d487eb00046f243e3800253ba030c00100c10f5e000933087970004a2343c980024d521dec001124d0eee000939e875f00043a443a980024c3a1bbc00126190d86000931080530004014435f800218121acc359059e43c21acd1a105a64372191c32325fd0d5e00084032c4646c4a9c4355a0a240a47ef901505ce1ab45d64343aab628d2142c001010e0a14083433791ea207c9e2432385ca0b9c89543218b3624ba186c30d10c90c7e3059336861b22c4265415782ae126a184c5790b3908de11c823685fb08e441c40758a0e01d2166c60b113d06d60da8320857b1eec33b41f38c0207ca0a2c1bb0289098e3f188d884a316e423542418146245211ec00105ee06b4a21423b8b661b0207dc24101f508de3e38afc846b09a44d942098f8e1be2102c691102d07ce386938883ab08cc60a41c1870621a20d5d48918f9055e25085a3090100561338263038206b40f989dd056e466400a81ab05ce055a00ac9dd038208140ea8014840b00540d593b1046e06b44a1832313f1070600a81c10196070400a81ab0b5658ecac2420181c6213a0e0c1c104020f1c4ee4201840228820e0c26904ce06ac89b894f0382293c18f81ac83830704a708014840306ac9d8801483e709a413381ab226e28720e0c1ad12920c8c51841b5835a0c6418e8a6680431f349974015802a277416882cf046900564ee826904ce06ac89b801500420944527402184d2099c0d59137035a07cc18a894e802b06ac00a93af04ce098c01083cd233206ac0d68313062e0b9c53381578d124912010c015035a008418b89aa804306b4a768313133d005613381ab035a098c0108015019e) (ReplayFast.packedGroup 6 0x13de27b85848b3316e42de8d8f1b1615042f74585855e31b227bc01f049613d42878483092213dc741848f204a40fc80785571d4113de11485b90b7a086c2df819f1daa3b6c76c85ef094a151c29e8dea8423053400f824b1e7207e41088ebb1d063c8427a8d471e1e12442c24211829a08a42dc821b0b7e04ac0ba819f17362e845d184bf1e3501f629f8a3480930abca5f4027843608a4024812b033a39340a68f03045a16f411185bb00fa009c382845f1f4217147da93f30e2e17da03ec031045a08a410d822304223e8403e8805103e117c38285991f52044427b81388b331e9c2dc85bd0f6a3b34261407d8062007c125807d1e82016403c8fa701ea1662108c6131a9e3ea47668f1d1f6a0cfc7bf4049829a3c0c7268031045a08a42dc85bd0436088c76480490e0a18042af817108be3e8422c8fa304220abcae74211900220fc15782108c033b247418fa900621c5c398845f1f6a3e8435d8d488093007c1258e831f52053478182290f4e16e42de821b0f6a14dc0d283430e7a3d8c7ce86011f4213cc00f824b0cea01241788e87092a3ec2300c01f0496120c24784911f4a3ec474385571f4d17fe2608c848bf72c4c6c8833518d917de60386b70d76139c7d445f582f217be2dc85bd173a2e8429c8b9e875b007c12584891fa6024c1d68fd48bdb007c247824a8bbb1a0435a45d39ca2500473845d18c9a32da2e3cf1d1ec116de20d841d1f9916d62de85bb1c9213bc72e45b380c63a2a03ec03100ae0a9403e45a59e3a3e6a2ccc4911d0d163e00795148b0b391473d801f049608b410d85bf0906115478d81031e323c4c07a8e7c8aff007c24a824a8843108465a45079f4208a43da83791f06521c45485ce89e30b6c75b44d19e42577475d449d8c661142230c4ef1ff5050e021814287cb588c01443c7855e373a1b4c5f117490bbe28f936285bb3bdc7998f131e1e39ec7908f27279a147c6e842d78b7216f41a14271864e0c4458641fd99a633542c18cda83f31aec35e804f809e3c82059c5bd0b763e1c277900e80e316f42dd8f9709de40fa027cf1d1dfd009e0ba81771c99007e0fc80b300e2127401384fd09e2013c22f845508c608a410d85bb0b7e3b8c7ff8369028e007c0d287332052517425285f9090240520e8cf871f1212947c2404f804e13e427881d11fbe02cc2bf86170e621bd42fc82710941009e3d780270f4e15fc0e8879101663b340278fd90a26141476f90330b6a188c2db404f88c602cc7668071093a07f476f804f0296117c00f81470452086c0d282d71d9a40942dd85bf094a403c39994f5090107f60598071093a3b34ae584611cba40940fe8ea1090e403c25284531ff507f611685b9043616ec05881cd01ea040c56b858115a90746038849d01663b340e881fd1fb212148079025094a0b5e22a8ffa83fb009c05987851d9a07447e0861d00e21ebc3d3821b0446144c2828edf206656e420a81fd077e1cc4a9f41fd8b7216ec4e985810b1e30745f783c7182d0746013868301661e14038849d0f5e088c27e84f109f207f40e8801f0b6651dc08d83bf05960b747dc8fd31e1e3e0c7b386c305ad0b7622a845f202a40a42528ffe83a313f427c81fd00e212740e8845506d23b6c76c84a51da9074627e84f903fa009c059878500e216ec7dc8fd31d9e158ca3b8f0f03a24bbc74741d185de07445f741fd804e02cc3c280710f5e088c7be848d090a0f047b38fb91d9e3a3c7ba82dd03a22f9c7c140b3804e15fc3d787a70b7a16ec2df878b03fa18ec242801f09d202cc1f2904709f23fc21f2c4fb09a102ce3d387af0afe009c3c581fd091a1a24116821b0b7602cc6828e0d065e041c5a040b380e21e9c3d7857f004e1e2c34481fd0b7e12341f2822d0b72086c2c28de11a0e02cc2d28506816708b42dc821b1d3602cc283c10716850f96116821b18522fb4197810715a5009e03880270b8e30aa013c5b90b76009c1f285810b0e30da1f2c5bb0b72009c619858d186107f603881f903fa0f94283849c8b1316042c38589186e1a2461a449d893a16242cc43e5a04613ec1f245998b7216ec2df8c250b1e37ca283c4a50a0e13ec27884f92016415c2298ff087cb403c74183e48a0f1664283851107ca3a0c8198ffb08a63f622ccd0471f22402a24ec5b90b7616fc6138581184907f60fe90251d0640b41f2c5150b3107f627d902c83f301c42dc85bb1b1e36342c28c0c80e316e42dd85d100e2163416f40718afe088c10d849d03f2032c0fe80710b72174c2ee8da90b720f946bc45dd8b720cac58c45d38ba215fc111821b093a07e406585bb0b022c5c0fe832b0b0201c42dd8da307ca35da2e8c5c70afe088c10d849d03f2032c0fe80710b9a35d41f28d948b9b0cac58945c78b72363c2dd85c18b0636322ccc5c10b3116ce27884f90b663b8a2e2c22904361cc49f984650339170677985110b67117c76745998a0e3b8a261c73d0685127624e85b303fa01c40f794550b32130a24ec1fd00e207bca2a84c3093a17142ccc5c11efa08b410d81070b320d622e0c07103fa51542618e0903de3a0c2bf822d0b82346c24c859908be1154814851f1fed12762bf90e51efa12722e2c07107ca07bc344822d0436041c6e044c38b72130c6c745c19f8a3a82261c4c30b673a0c03881ef03fa15fc2e084f109f6))) (q (q (ReplayFast.packedGroup 6 0x571c2528fd309123fac304826d1d1e3df47b380910caa097c01385b90b7a0644767808b006a029459f8e02814b3f342db803b1fe216c428f843d087e1fdc2d7403b804e3b340248fd900763a3c1368fd308ba3f342d58fd4807702c476680491fb2009c11485b90b7a1ed40478fdf00763b3c22e86171f9a02941a1953f0322141c1bc8865290e226c1778f46814b01247ef8ecd1fb2009c22e8fcd0a3e1ccc7d080a50c9a2d3c7ea40a58f4e086c00f824b1ec61ccc20a8f9f0bde16e42de85471b9a0e34654403b8092023c7ef95f50b7a3b347ec802708ba00ec7e6408f88ca009a024c463004d00ee28f8d8a804f007c1258049004e394401d84911c75009e024808f1cc6009c1bf8229043606943d385b90b7a1ed42618049004e023c731837f0452086c0d28ecd1cba13cc2cc403b809200ec00f857f0495023e01d8027055a012422f8e511b9e00ea024c02700760ac46e7808f00923f5203cd03b0179012601d80270562373c04780791fe21844052801f049603d402484951d1d02965458d2500b2381a024c02700760ac46e7808f006201e47f8861104e6210447e88451026201c024801f04963fac081826d1fa6194c22c80a51f9a3ee4ae78e1303ea05c40a38ece82073fac74785d30935023e22f8049804e00ec158801f049601246e78fdf0922123c241812e80f3009c01d82b100f2040c0478dcf1fbd023e047801f04961e0c74e408f8076009c1588079011e040c00f824b1ec616e42dd813304da07c42d6875d006216e42de84590e62157c0b88dcf1f723fac7e98fcd1faa194c17884a500b219ecae741338076009c1588079011e040c00f824b1ec6185c398953f09363df46e78f671f723fac74782871f05040e00f824b091e120c248845f025d023e03c803b003e092c0478491091e120c081812fa0a2405475385572051040e013837f0b89023e013803b0562373c03c802706fe17147ef40798a6e0126013817906fe08a410d81a50bdd00ee013837f029a08a410d8e45007606942fa8f2680770534722802706fe007c125822d0452086c2df803b009204ac0b9819d00f2114c24884831e2639ec0818f19158e3c6a03cc7171e1e1cc479c81f9180d012601d8717029a39142fb873108be3ce478781f909fe351a01dc14d1c8a007c12584591e26107402c803b1d7617dc9f9845f02e23c3c78d80491e72185ca9f8eff04c2044c03c860b1e7e3cca03cc033003e092c0998e7b092a3ccc18f843101e2221c3f5808f09b10126019801f049616e42dd84ff0c1e58c4099888d1cf623d40f88f5f1a8100ee013837f27fd009e0a680490076009c22f8f0e804f00ec013873b042205340248e7b1c8a00ec013801f049616e410d82230b763fb422c8f1300b2096c305860f1e663ce48a787831fcd012601d80270a1e01e4097873b1fda184c22c804900b2096e9f9817102660f1c76d413381ea4cda024c0491daa145c280900b1d9a3fea097c211004e00ec2878079025e39d47688048825f3a0cadc819527e63a8475a871709fe1aec6a340798076009c03c873b08be3fb47674079842200ec013850f026617b474785bf003e092c2448fd30126107c018825b045a086c7ea810301ea116439d8fcd27e60164252817116620eb403c812f0fdd04ce099845f1d1d04ce099845f1fd504ce01885b90b7a4d4417988451042204c27881c7017a002c09981710e76157a278c45f003e092c2dc85bb1ebe13c22e9cf7d1ece24447ea44f1a6a2210447e860d09e252947b386531efa3f4a2e4cccb26ea3352287c211003e092c71d850f1ca215fe2418e570bda39ac2ab8e588a1f15fc1088e3b0a1e1e642dac891108e0b9440d457f8076009c71f81950e764fca287c5170a0239c47668e5c842300ec1088027029a143a2a2c33f1dfd143e78d801f049612447ea86130e763fb476d95ed078f353c8128ecd1e3a40b419f8f88842308441368e57029a3c6400f824b092209b41e38fd284db007c245824a842300ec00f824b0922053422c82111ca23c3c7e6805901f209b4173857f1fd5084601d8459029a08447228e530c2600fc25284311b9e13de4488889108e22b440d825785120c9c2654211829a009c01d950301f21cec22c8537003e092c2dc85bd0b7e0f1c7898059094a2ccc59b8b3b092a1bf43e687211e66246c18f88e7047e172201dc03b04223f7c814814d1e4e007c12582571d4e13dc241901489ef007c1258557091e414212bc21109ee3f7a108ce63029a3c9c215846708763f6c1528dce8077009c108803b1ce21ccc2a2403b829a391411485b90b7a086c2e98e3f033e143c01d83432ab6193445282570d7a1aec2da4257829a391430882570dca243c423832904e5174e0a68e450c221b647418e5d0d7613d430086e5121e211c2e9814d1c8a007c1258491091e38ec9a88e6a8ba705347228e51007e174a300ce831cba13d43004211804e08442a2ca350c0214ee2dc85bd0a8a14ec6cc46018b7216f46c7853f1b1517ae2f5864e8bef3c847418eba89ef007c248824a84231c5c399864d042200c427b85850bee184402485b10dca243c42382af04e517de0248ff08b0b57d42c28ff11de613cc74190468b0b57d428584f51fc23b3a27bc211003e092c116821b0b7e115427b900b205a120c24890231d6a040c25280f51621) (ReplayFast.packedGroup 6 0x3ea2038c035007e01c203cc01f2bc6092a038d0510ca23e041739050809f002401a85f709e63c9a022c045004e11741368071009e3a0c01a803f00821ee4a5f9563110e042c03c8ffb05423d241328063290e01241ad85cf01223e1203cc071006a00fcab1888702161fb4136804f1d06009c03c900f014a3d2c177846520290296741826d201e009c02087b904ca018ca43804906b6173c7c3809182360f9203cc071006a00fcab188870fda19d400f824b0076416c03c849505ce3d6203cc03b006a01c401f9563094a2224456826d009e009c3dc822d00924c7c013801f049607c4020803b006a1cdc07882890995013e01a8613001200ec0138ed908ba013c76a4071801200d4038860b0c1e01e475d94051dd901e603c940528ee419203cc01f049612547994071804e11741368041001200ec01a87b900e2521c024835b270e3c4c78c8ebb0bee10b425288870216224c2e78d591dfe3bec08d80a3095501c6013845d00f201c40978f1280f304bc77b407184da04bc01d80351e3210b49a9905a808b009c02293c11cf5011601d8035004e007c1258613008a3abc2448e9908ba3a54027d4bd0cea223c2528889115a095a022c035085619b433a82db03f239fa004c035003e092c022850100123df4244826d009e19d47bb95ef1d5d013e097808f006a0114280803d001210bc443931b04da007c12584891efa133c013845d08563bec16e8f331cf658cc17b80488013013c013845d00e2408c8058009012101c60478035008a1404013845d007a10bc44388910fda22d44118071202a3fd4ae682ef2bf23e947a585b31f0d01c601a803d008a0444280842f1122208c09c8171004e117403895cd00123e8c39982d6801300d40228501007a10bc44388b511261fb401d851f094a002426d4071806a0114280803d085e221c08587ed011e185c013845d007610ac1168fff20b63d4c13294870c6a01241ad85cf1f1e1b2c13d84d506aa3c9a022c04f004e117401a803d007610ac022860b274e221c3f6889300e201e47668ffb201e129482d8653001211bc7a780a50016521c2328f8b06d603d47d495f514c101e60388035007a01149d38887009e408c82380790b4901c601a803d007601149d38891102a013c234826d00e23dec1a08eb480e309b47be8035007a00ec02293a7112220547668f6d06823a82022c04f003e092c022812b00e23b34244903e808b013c01a8027008a411c78e8f9b00f2221c442809188ca415a03cc10f0076013c013845d201612943f6810b1126416c0048f5d01220d12022c02708ba00ec7668ffb207e129402288870fda224c0048079014a3e2a004c5e30bc20022022cecd006a009c73b8f21008a1e52052c10f004e11747fd803b0fda042c82d83451e9e02461ad948680e304ac766900e809f013c01a860f007a145c0818432809f013c01a860f007a145c2198889115a2244423888711261fb4013845d014a00ec00f824b00f203540388f8509121854059821b03a2416c0488f3d04ce198431a835f0d6e301c38b941b025e1aac77f84cb064e206a06ac0350c1e00f428b8433111a23d44488823110e042c052802700e616e42de85bb0d7a0cfc08780d52bfe23741a38c070dce0fe41ed82330f8608ec99788b7046e386203cc7ed004e1174052803b003e092c2de85bb067a13bc0388ffb091202cc82d8f4f00c63a2c7d482ad27823c82027c0350c1e00f428b8433110e224c013845d0b7a16ec03c8211009e097c32a8133043609b430f421b807616f42dd80b31ab207442528460826700d4307803d0a2e10cc44688f5110e042c44880a508361af419f810f2bfe301c37385e507f21f0c140823b116e24e2027c079006a183c01e85170866223447a88911046221c085801f009e1af419f810f11ba0d1c37382332a15002623780090889013e10880350c1e00f428b84330cda22444238035009e0b9c40d404f806a10ac0998f7d09364e1c0274211806a183c01e85170866223447a88911046221c45a80a5004e01cc08886bb267235046a7833709b6301c1198761265d01e601a860f007a145c2198891108e3a2403c80b10cda00d4215813303f33df424d4133804e4f0477d40918b8e3db203cc0350c1e00f428b84331122205400f824b0b7216ec32a809105c201e47c0412b803e092c8328489204502960528035007a10bc442933d0a02023c07ad0571d9a40ca052c0a5004e04cc9e08891104603d401a803d0256009c79c8ecd1e421404268817103f2119479341f98b7216f46b14133814a224441180f5006a00f40978f391d9a1cc43998f211e4e573478140a5804e4f04052412fa782009a052c02708ca00d407a81f9180e1c5c307888d11ea224441185b90b7a02947938f211ac63c740b88544807700ec047902882072244446882311ea029207acdcf0069029601a8517007a007c12585b90b764ce481d8d408077029401d851f204a00ec01a8ecd1d063c748168f891db61af419f8543180d0296013845d1fed01260319460807700ec2de8a350a76362a01dc0270b7a00ec0458b1518de0cd43268d9a807716e42de85ef0b32151c6cc40358092009c01a84651fbd00d67ea802708ba00ec2c280a5006a1662052c03b0b0a14dc7f880270f4e1ed47d0873d0e322d1a01ac03b1fe2007c1258fcd0b0a)) (q (ReplayFast.packedGroup 6 0x48e42428455247a416c91d40db89a20e2c17382e315ba5a24078864d02fa4e8c06d85212a8e4a1413c90ab2516559435a83c10fca12949d2927f08aa116493c92910c26152c60f40db8d5603c417382cf05c649141b3909f00620abc269920700ae01ec3ff87ed01b648e422a923b091a416c91e44d381e23b0491d848d003e48f21c5c2e7059e0b8c0248add0716551c26982a124291346268810515b9134617182e5029e0b9c887828f21d20a842698adc899f0dacadb428f8c6a0054aa286610c2a006405582c706be4bdc3a983be822b13c41478521022a13648e284dd08861344267968904f2471c0828bbf0782551ca6384a50d6a470c32687a308b23b049d193e306f62d92278c28f0a42045426c91c509ba110c268968908ba09e48e191c7094a0f0226cc11509a20a3c26e844309a60b9c29084cf2d1209e40828bbf0782551c942928b094a193493f845927c61362269c2e505ce1484b44845d04f20f041e59547250a49fc252928a8797441488184a5220d0f0662a8c84856f04bc1af428f851e04548cc84dd08865a2416990d509a20054321840703ae0f2c62982b718fe0fd41e04407ad1219349d180ff011611942eb8b8f06ba472a1e5c313189d0e2eb44864d274603fc04584650bae2e3c920835d8a964e92147c2cf022a0b9c922814f09a2124c6e79238822b137422196890c9a137422182d105c6045426793a3051e0b8c168811509ba110c26784072102075c15984d309b6592c1e693df18fd0a3eb448643174a022c8c28b8f054e0e2c22e804908ca46748c291a50a860a3a08ac4cf080e005408a954529a2198405382c709ba110c1ae83cb09e21d3c342846b011d0f2e26e835d0886045433082c72a8a02ac05384cf02fa101c00a84f10fb204cc0878631079513c666283d91a362ff418884da86bb137422196888397043c1af411585d6133c17181cb09e2531c26e8443022a0d74b4444f1854e0acc8c98049211d137656e872f2d75045626784070886134cb4481152c95133e26782e305a20bac1749197237a551c86944d388860b7426e84d289db339427644d3802a110c9d18401048e13c406380c107520dd426981090106096a269c0fd0846046c84e84d289e3091c00a8833020a58ec08383750106021c0fb80dd09df046c01444dd848e18d493b4293852613b226dcbdb06262f5a26cd3a309a74e845c744d1899e0ab415382b32312012484244cfa36a0b3c17382e524624984aa390f882632c4c5618131159d130e25984208907159c0678377269d11ee51a8d21171911be3bb813888d31c342d44461843208ac0834453896615d2227c7a30f661ad2224c7b10af50d861b0852e8883030c014443f8d5204ba21ec325062234da219c6970bb910c68dd82a1241d10b68dc82a1241910ae15382ad231910863338480883712cc2bd4415a4ae48ba04bc3ff012e013a1fdccdb17ca332c66a898718750fe61fe87e7027107368f781cd21b90f96083963b0252108a0dfc1bf07b706ec01443c782e60acc60f43bda4c605dc8b0416582ca04a21ddcc7118da340463243ad842e52e21c2c40102c201121b7c24d01c201121abc11903fd0d56a03866109350d1e282854c82cf01ac0338044807b00f421988870216521c1ad836b0b9e496a0a4c531279e059c0a4428780860a1a1a2c345068e45f42889162868f13e427d9168868b2fc48c143418e9e0f843c7433f8d36213c25c8cf8867b18d4a4386b307ea0d7c386804e81db03b4a0a41838a961f3442d932d03050cde1fe837106de097c183c0ab00890bce30a83bd1ea10bc61fe88d1027604bc28142e185c20bc40bc8175225d0bc6841817720e90b86691908a85bb319451a838518d10026004851885b700242ca4069801201a216bc0090b3d0b360048448856300242d3406180120182144c00906ad0a1e004965085030024414427b8012212a139c00910c509b600488aa84bf002426e40018012000212dc00909a5095e004867c84970024727423b80121b12117c0090ad508b600486c6813b002404e42298012113a111c0091931086e0048b3c84230024b0a4141801205020fcc0092231027e004809e83e3002436841d1801245420c9c0091a7504ee00490bc82730024b13413380123aa2097c0090d9d04ae0049550824300241fd411780120482088c00929f1043e00494e28207002418340f580124d3206ac009267d02ce0049398814b00241dd409180121c92047c009267501e6004936c80e3002408b404f80121efa022c009045d00ee2108ca2806b2ec429c8bae804f009c01a8c9f0a82326a01ac54711c9009e5b58b6d0a722dba00fc4a500b211ec2654009804e00d4215803b00120114058803908ba01c400f866d025e3aec7898e83011e0b3402793a71e320b744438f7d00924c6c09d8efa803f01c40138079011e01c40138009008a117401a803b0072007c1258489025e013c7898f270bee3c64217851f0126129444387ed112611042ef846e80f34f047994071808a00d401c86130b6a10c2022c009006a01140388e751dca023c7534071801200ec01a802704da11740388ed91daa129403c8dcf09ee39da03cc009004e4f0475d4071804e01e40c98071025e013a038c02700f2064c0c8801f049616ec2dc81f1092a16b43ae8e83006a01c42798dcf055a) (q (ReplayFast.packedGroup 6 0x485415082f70c26101c855805701f22062203c45d0f1249fa1e5c01501460c0418180f52aca42ac94580f91b9e49e40258737090e124425c928506a34a4c945845508be49fc948830dac3a129413c40f58082018ca9c80f5011909c628094be81eb0914144406b814603d40f4806b0241015604a801500aa1984138869d061a097430a86b306a24c9c1e0c21f021e190c1af43518d661854051825d0d3a198420180150c6a0cf41fa835f011e043c38681d7036e033c007829c8673091445c411f8602028c12e8403002a0104031802903760efc08f828101fe033c136808c861b0254138869d00aa198417282e3002a0c34a1e87b7264e546c87482c1043e085c15094df0c2a1acc087835f0c6218cc9b5863b07962b8c1958c84861b0254138805505c60b94359869d0806185433080150c6a0d7c0e891110c2207c4884812f21ee0c346e79101091e1214886910509f6118c7ca906f117a00c476b430d85ca0b8c35986150cc2005431a835f03e2442409790f70226074488891070d560c9c157906f290e0cf422e835b27b60f2c18695fe8527005419c4271812a09c407082e505c600541e08351061e02fc0be83f71d961bac4f78d33020a0a4c41990e908ca117404082a1004d0f0602a8661012a100c00a83030c2a18d434682bd0c9d0e2e634832d18e50d06051825d060603842018015008203fc14281bb05020ea408f94172276179a19dc17d0e6627ba19cc351061e1a2c0be83f70dd627ba15ec46b014909c602a827104ba198430a868d092a025419c828ba7520a2c3ee82f5057a0d0219cc05504e20c7e12e86610c2a1a343a7809508060c0c31a82c5a75250b40599178851710448bc821706a109c602a86610c2a1a3417282e3012a441c138910108aa118c22f8485091e552483784ed10620f2c88680f904f3170c59b427180aa198430a868d05ca0b8c04a840305ee184c73b888711222124404827120de0abc07c881900fe016402b910321d211643198e21060613b40bc90f9016650b2138c2e505c6117488181c9067243a20e4c635290e4ea4a16839722f1053e2e18dfa80ab0b3c171814f012a100c17b80550d561a74326949929164eecb11821f042e019c1b3849329be48e43098e771122217408a909f055e03e419d8767183e0e440b883a52461045600a953905ae102c14540558c2a0b8c0a78095002a015430d949f022a33a202ac2e3029e0b3c249923906ce0b3c171814f091a48f43098e77110e1fb40e4909f055e03e41c58819183e18d402a8059247611649208179246236c49d4942d11a24c220e4c2cf05c6117491d905b240e521c31a93a904c650b208ac17d01b7343431c80d388e227ba04ac0db022a0254138840729da193408281d7087a0c7c16882eb211e46a48f885212b76028c16291e704f217e406983c1094a478426791930552072218fc271080e53b4326817d087a1ad43f293a5012a075c08293a301e2036c08a9085239e471c16a91990a42028c162827901a60f0427b845508b2133c8e091cb2312152c02b831e887b09c404a8407020a53b406d9547087a134c1689081230a0aa428344d384e2101ca768095020a10f406d908523120aa426d443d84e2101c04a81052a8e0d9ca7694611d82019c281440784e2036c08a968904a6105c39c84072c9e134c16882eb087a46a2269c0db080e593c08a968904e2094c20b8739239e0b548cc843d8a5656ea203c1152d1209c412984f08393423c8c98057002a47c45df81d701a6101c8ed804b08aa117c8f08bf723fe416c014889d023620240e4913c851f015c019828d80f61ffc404884911220a342ec891e84e32b74b5d864d0fce05f435a96bb0c9a05f456e87e70c860ff404a80db002a0a3c0aa8689092616a424a848d09b204bc0f881d1087a0d9c1689081234e46ac07c876904e22bba21ed199239a47148d791c923a2144440688611f290a3ea6f82130cc20a3c0e582b8880f03e440c860f28ba481204ac0db022a118c20382d105d60ba404a84d3087a094c9d794ed082e1ce4295872d197910f606d8463080e0ba404a84d301160bac22e8465087a5a245c780fd0c9a56349d193a50a9647fc28191ec880f045406d8f0709a6101c12993af29da105c39c872d0a56593c8e795bb15f1101e06d8f0709a6101c21e44d3822a036c56e8e2509a6537cb278155042e0ac4aa2450f85a20bac8d445078d12032c66283d52c95136e06d86890196125466284db2b1e47342c893a48a07551c06d9689282a12341e084f705a24674252919e89ef471425291c282ab055416882e9219d10f622e80db2d1258f41e0843d05a20ba486790dd21b2148426ec4a521b510f606d91c721aa470c16984a5233214848e243c1887a0f0226cd1c105a2466a1c5c2cf05c60d9c84f80f90715036e08a80db09b20ff426e9547298e56ec2f885e90cd202cc485864e89bb045406d84d905ce0b3c171924506ce137412994ed09e34ebc20b85e70e7250b226ec2cf05ce0b8c92293b51c4a134ca70909f0d12125415780f915de490c57485911595136617282e705c6053c88795450cc2185405582c703963f249d796ba8397185400a86430fce1ac40e544d380825aeca6f94e1049e5032268c253020d0e2e17382cf05c649141b3909f240e00c402b807b0ffe20243f688911cee) (ReplayFast.packedGroup 6 0x5f432d86a501a5043605b82eb005a0104002809508060054031811101c203fc045845d2a9204340518341005247c48f0811702aa479c2528d89065a0ca45b48c8508ca521c9da91ff2a4e098c6db8c9681a7034c6864111805a025400a810d01460c0418180f4821b02dc17582d1000a047c8d440b7805a01040028095002a471c09691cf05aa466405181110d3a1ad4255846308ba11943d187e5021a006c8e09549239607fc30581bd287a54e404681c702e2102c05b41bd88ca472c22e80a300821a742558403002a0c04a4380f5075203fc04595130af23de427b4111805a001409691cf05aa46640518041012a00540de81110063038407f808324220c3c01481bb0f5a00c2088c005037a00b409691cf05aa4664051846308ca47048e5860b005a54e40e38041000a025420193a927b255bc124821f047a0b5c088810d02e202de898850d016d06f60168005025a473c16a91990146471c3568041012a100c00a806306020c0c014845d08ca521c07a95492386472ca9383a901fe544c08b8f79239213dcafe4155814619ac9ed81bd090104b600291c7005a025420182f7002a185422e91c3091a471427b81212312047c34e81150c36526419e825c822b588c0318403002a03d410f82170229048682d889d112e1ff4457812d064e0ca4265411f8c2a00b40208095002a18d41798063290e047c09080e10c36527c26a868d01860cec0f9412180c632dc046958329ae0e542f3829c805b0014b278615005a02540708107049a20cc08284d12c0e05543308403002a118c22e84652a9223140e182e921ba435c86c81210d3a50f4a43833d2a4e4f6c26e8578824318540708661002a1a34090830f10861ecc3d286a507ee11c439e839b21ce0df4285834b1ae1070eaa4861501c219842018015238e47040e1869d287a521c19e952727b613dc2bc41c3a386185433080150d1a1d740909189061e210c02e862b0d4a0fdc38b847103861adc8e888990c1e142c370412188060c0c31a8113857a506a02ad64b07a60f545f0402d800a00b417490dd2c9e18540aa8661012a100c00a805521ae118c22a845f20d24364aa490e101f2048434e86b30c860d7c0e881f1025e439c86f90d10a3e13d408995f9117622f41ad8867222a0afc1d3901e8243438486e8615090a1a3486d848f1062129413c90e280ab001401682e921ba593c30a81550cc20254201801500aa41a407c803302421a74359864306be1adc0e881f1025e439c86f90d10c1e13fc0899631110e223408588f5057e0f3c37341218066001401682e9012a0bdc09090cd00ae0aa41464121800a593c30a81550cc21a3404a8403060618d417982c480ab0014b278615005a0ba40aa8661012a100c00a845d08ca4364aa480550d3a1acc32180f3067a0d7c9f7830100c60b2c097870d00220ac4a57808c80ab001401682e921c24374b27861502aa198404a868d039201544438885218a098486682f7025a36fc426851d1136416c09090da84c30014b27861502aa1984346893329ae4ec49fb4055800a00b417490cd2c9e18540aa86610d1a02543f6905b00aa436a049caef07aa2b82016c00521aa471c07b802d2312593c04a82f70126421402b82a9051e45648e087ff08aa12143f691c309ee3eca049c0052c9e05543308095005a03cc8e391892a360bdc22e91c300ba18ac049812d109a226c0e140f38c2a005434e93270d660f043db40938652001486a80f72c9e185404a802d2a360554330868d167213dc02ad3db09120a2a016c00500aa42141718005238e435401680f32c9e055404a91c32a920164049807b0ffe20243f688931122070c2ef85d92b2e470424291c509ee57820e1d1c3088e111428e812109ed024e00291c300b2107486a802d01e6593c0aa86610c2a005431a835f012a0c0c2018329056646d433c81c3025e07c410d91af239204841308113238a13dc04984cb115e1fca171c005238e435402a9085005a03ccb278155012a0c0c180845508b247048e582e30946213c1a8848923990d462e185050992222c21742e3800a593c0aa86610c2a005431a835f012a0c0c201827105e60b14346427188b21acc0f8818e8387185439c86b32835015622e9487000a593c0aa86610c2a005431a835f012a0c0c232800521aa471c07b80952a92470c0aa964f2396549c09084f715c60c941948054824302bc31d93db0912070a02acb3916662c8c28f82db2391007e3f3944c800b025400a82e3059e0b9c1728055221e49141a880e1000a485418782a1017e007c1fb403188520efa00fc0e1061e1eb4051962f242a03c400f927908c6075c85583bf0d96355c94b401fa42a03c417b8613080e5a848554005812a0d4407882e705c60b3c02a924505ca443c00292792516118c855956527364e04018848709724a14248929308aa117c93f9291094a007c2e1803d865a36f2002c03d2aca42ac94586130606038407881210946213c25d84592522122c73b92931112170c002412181e20484794927e8243028c22c929100de03c400a80c9183e00a40ba915b023a063a01ec6130606038405184030082018c07f84ab0242045c8ad928d04e21404156803d24c10d4617382e3059e015492282e5221e02541e5951b2516104493c804b08c6121c39b90ab250a124407c83508823))))) (q (q (q (ReplayFast.packedGroup 6 0x100c797805500f642148e791c1238e03e401993a7111222b426584cd094602dc27b8459288a4c248e5816d0b8647340f681e5008901ee02a8095007a01641808635000a0bac8f88031211e03e48ed8033005e025434e86b50fb24eb4797864900b200b4b118403019604ac04980b70566125c8de81ed03ca07e202ac02f012a1a7401e86b50fb24eb479780590c6a192401696230d5600c4002807b2a0e033c06d802b00aa42148e791c1238e03e49d38889115a132c25180b709ee11648e5807f0a1a0c9459240b78cd612040aa8573016d015602a8325064e045203dc02f012a1a7401e86b50fca1f643d18f2f00b218d4324802d2c461aac0188005002a03c40648bbf03ae01ec84291cf2382471c01993a7111222b426584a3016e13dc24b806f08b25114014853109c216b205bc66b27b605544fb83be80f7025401e8059060234cc01881d7005a03c4017869d0d6a1f943ec93ad1e5e193400282eb00aa476c84791f1064a0acc01991bd02560e8c1b583bf27b6306c8f384a523c211640ee91fe80b300142878158807b00b424a802f012a1a74b1180310806005431a864d0d6616a40f8803d00b2011ca8381e903be53840b3829d08160e940f94059800a44cc589832718d900f634e949903ae043c12e402f812a00b4017803d090e001417b8059231247148e3811f08aa470a02cc49305ee0bac8c991e7263a047c22a91e0807b00bc01e80578062001404a82f700b20bac84291c12312015c15486b9138901668ed908f23260aa414780f923e100f60178031000a025417b803d210a47048c491c701f20aa4147403d805a125404a802f007a19b400282d101a60a4c10f8217060a01640fd93a911820bd41ec87dd10b1016614980e9042e097401e9661002a541c2058203022100f60708292805f02540178031005a00149cd938100b2124c24384910972115422f803d05d6471c8e691cb09ee1ab40a7403da3e2479c90191e123fe12942e1803d1bf5016604a802f01c234cc018938101e2001405b807b01b6016484291c7239e4704356860b078e46d406291cb00fe05d46d74059812a03846998031270203c400282eb211e476c02c91ff00fe05d419283291765016604a8005005a0bac0788031211e00cc09591f101c234cc9c0939b019611648f08059064a0ca46c48c21094a073c096407b816e025401780e11a6600c49c0939b005a030c06580c901e2001400a807b210a471c8e791c100664e9c16a86ad110e22248cc88b5115a132c251810b08ce472c03794450052147408e811b239246bc27987bc8217128c22c84f70e3e055203dc2eb211e476c019812b00f6119c8ff806f288a00a428e811d023647e48d984f3112a1ef203dc2eb08b2478402c82b3030a46f202cc0590066206403d85d90c1e1ffc90287ed0e62111c28e855e816f00bc04a80e1005a186c05b931f0806005430a863502263f2206dc005227a0bac898406b814601aca83402f81b600c40168005012a042c08682d105d647c48d4908f0e6e03e40178487092212e48f3920308aa117c8f0830d23fd00be01880db000a0434175908f012a100c01682d123520c04085873700d644f401791f101f2476c0958121065201fc8ff845923c2016440c807b0bb21ffc40487ed1122111421784a50a2604b68f3848b240504ae8f884a309725524245845924060d448ff41218e6e01ac89e80f9002a2ce409091e1094a479c9ed848b036e08740228249196d04860378459288a12a48ff833902ea2b22086c10b01b600c40168005012a100c00a9085238e473c07c82d50d5a4664180873700d644c40868437090e12445a284b9239a14542848b3909fa47448e584f702d64722086c0050062421404a8403005a036c8e782d523320c0403591310146471c07c91c10c160f1c8da867927520924a27812b0fc614ac165410b81b600c40168005012a003c023804b019a042c16882eb23e246a4847913d23b603e431a810d065201fc8ff845923c2016440c860f02425524303920502aa1b24a034121a3e212e48f384a515c501fe0ba8885272601fa08acad107b22cba086cad907a60f641e68b2b16ae2c848bc8e8b13b5042e84291c7238244c48e780f90c16247c1e38887236a042c31a8e8b053a4de48d7835b2c92474206dc02d063e00b404a80b72c46124c018800506ce4c7c26c848d043e085c06d80cf047a12540fd811d0aee0454168919f2102469c08691a2822b42148e291cd2392043607c84f90ac62d0206dc095005a5224002849309b200c402380db05a2420407c8047225a033424a91a7039e144c56940db891a42148cc913101b612548e640dba38a144c2b48887111a224c4668d59101a13dc8e494450a3a149c8e581750b860d1a05bc015017e05f432d80da806300b4002809505ee005402080b705a20bac018869d2c4612ac00d810d277650f49938737043e085c07991f1232611748f0808d023e102c8f3848b03f503ce34080f2821b1a74b1180410956100c00a810d01c2526407f808b02de045c22e954902aa04548f886b523c2479c23287a3094a47fc0ff8578822b1a74b1180410956100c00a82810752521a086c69d2c46005408691a9060203d2086c69d022900c60168041012a0054086966100625a5208fc4a50241044630a8fc881a700548d4830b017e) (ReplayFast.packedGroup 6 0x2d9c2a08c88814704ac0bd840301260014a4c943d0d3a090405180b303d2185430d808f203e0cf40ac93810745096e3ab87530a4904ae049812b0e52001412d9689081e094c1fe83c1062e12343bb8273009e04e435480e3292212da18bc00504b65a241e0809302561ca4061834101961ccc0e29387062e129c3eb4317800a234c18b43c18196024c0958729000a096cb44840f07fa0fbc1e08615078d0f06002809304b65a24095872901860d0406580c904a607149c386450c960edc01481bb03ca0fac18bc317029d0d061fe94c704bd04ae12d852b2b765a24129817d29fe024c1d08005081e0ff40e280c90196030c21383b706820fbc6c9812b039311bca16412b8a564e1c927812b0392120424b845508be549c31393828393156c3a6813926f104ae0be80b1000a1e1c0e484910b421c34389812b11a6139c2af80ac876f020ca3a4341a8c200a4186814484b7193406581e901260014111825a866f082419b83d284470e8412983fd0d621accaa38615092a1234249868908660fbc2148da10c8649dc1118465177e075c186808f066f0db41e1422381920e8412983fd0b16051c19b80fd0106088c1a080ad144d0cde9bb846685230aa48a2425b874a024a0f4c1e9046b242c326817c83d3024c32683a481a7242c1d24093800a0b9c1fe82530e3a4eac87f87a50a56024c11a80e103d20c3cb1182cb0c6a0764069423585ce024c045871d21fe14ac50793ab0f421e8c00295bb28ae075c06f83ad28c2011c0f78d7d07de08d41e1409385ce1c7487f852b27561e9412983fd000a024c07081e9061e588c1658635076e0114a0b825b2701024e06582e721fe1c74507872d0a5656ec9c393ab0f46071420c80930082117423293830782189a049c2e721fe1c74507872d270e14acadd829127561e8420c800503ae0bec1598337088a05e41f583c301250b9e06582c5000a4d7416282e7088e0012017c63502ce00ba223c43726850c4e189832510d50c4e62c8313191111169c3814f052205cc0bb846527050b9eb44864d2d12032c002935d02fa0b9cb44443d8d6a10de3ec83f0862f1d7c18b8d2929e22e32214c61703a21bc220ec0ad173910460be890a880f352c5c985491ab90b9e00286b50fb21d8a03fc3d307d1015e17082e700ae01fa1edc463093505ce17d829102e6053a1ecc7b30f4a1cf21eac4af26810f4e1ff804f040701e4101423b81a608ea1e6d54501b6534406e804487972f1404c42818502449a1e3c2730d190b1e33482c68783030c0ff438b8eb25ab2148c291246e0b3c8de429185ce0a421b3d67f04f50d46020967f05ad0ceea9386268127024c19d83170ce6318a19dc005078a024c18b833a8683094c1fe80fd084e030c0658341008904ae00283c5192a0ca409542c787720b1a1a3c477109d06e60dc875a86830f6c1f7433b98a2318c5eb823718b902ee007967f02cd00ee05d803a866f488c5b8432f82ce0a5a18fce9118e50c363d583b506f90bee4da82e72d3907263bc81c881ab1f64179877701a90bce34e82f7035a100c33f87d90d0a1ddc176c159009d0bae3d583b506f10ba64298325064e2ca2033c067053908b6201825303ae08b215fc2bf064e0ca4564425b82fa00b417b81ad080600140708253010e0c3c16a93ab0f421f74174825b07dd0ba614a82f7035a100c1d882c1076e0ea4004402d803200b2171c403009e1c4c0ee42d5881a0cda169c7dd12490a2e1458325064e2cba0f3c3b727b60fb40f3849e85a30fc400242cd85ee06b4201804f061e056431e829c858b1f141c542bf957e0cbc5b842bd864a0c9c58742b98d3a0bdc0d684030fbe11ac027429398d20cac56f428f8bfe2b82146c5db19190a2e649832b15dd0a0617291fc84f3144c1a24263868a145ca094261825200a210ec0f701f241a4167906a84131974101c75306bd00b6007802c83ef2154387835e83e72e746e185411b8900d601a85470a7a37320f6d517288904fe09f85810b062d220f4d49f0f4a4eaa0f2d47307861d5c1af41dfa8e60f0c3ac84e683bb100c166938c80af015c83d81772185073e863906702ee41c20e4c781009d070e863906c837b0edc0f183ec836f188424d418583ea11320b5c1f102510566388870d06bd055617b81ad08060b041db83770089053e4f488a6827b199c027412d96b64314176913c8257385c6148bc31c225a0c706412185720c2a08ac429022e1b5a089ca1b21c20b4c8d2410d85ee06b4201866106060162085c04f078604bc38a40f388064c7c12580db876e02ac80f40d3876e0112062c2190456042205bc5210935025612281f6800b053400240939906317c5ef8cb3041232e203fd157215205d493a407b8c7a21da02cc2bd0d19015e0bc817322fd01568508173229500f613e8457025e0dcc018c27306bd00be14e84a907520112016c01b095500160168095002a00bc34e9623006250f4993821729be00f40258493019e1ad47d5945308aa117c3d181ff0066001201ec03100ae00c404a80f3005d00c604a802d005e00c424980590602012c34e9623002a1ad47d593ad08aa117c3d187e503fe00140198d330685001600291ff05d6472a019c03306560c9c6468c910a7e3222019c767027a0c9417d4031805e00f404a8059060218d4324802d0d3a588c3558031000a)) (q (ReplayFast.packedGroup 6 0xa4a004cf2f0d6a1f641f883e903c60022019c0f500422b74201814d003a159c00280f921ca44a45ea8033029e0c040fa8179086e02a40f0833882f300849a18adc829f058c324869d264e085c07280e9029e067c205839d017e0f9a0a7c45d0112053c0ff40f981ea008456e869d080600740029623178a190c32480f90cf205e405d819f1d16010479786b52cfe1f6400483e882f31a74122843c81f31a74b118bc50ace4c9c9dd951b042e08940cf84632a7206140e440f583d2008456e869d029a007400280f5159a05e42328bd508b2155499082e90d6a33c4aa482b30fb203e4147828b15ce2b9420486fd0b1a4c020bcc14d000a008400e8add01ea2b340f4912902f21c641918bd5006607d499082b31e9a4cd416e41f588ba549ca4341e980421e343b34179800a008400e814d15ba03d48948567264e085c11280e501d206940d0845d097a27045ea803281eb1a742b39623178a05cc0ba93270c6a03d40ec93e9087905d623283ac82e7120c02081a2829f1e8c35a401d80425a5400e93ad029d04b60108764803b008465b864d074a00740a68021025a1194990814f196e1a740db8acd05661ad467887e50fb203e40b9412d829a0074894812d074a2b32096c14d029e008465b869d036e00745cb817902ee54ec9908625025905ce010828b05d200141e2876715c20e443cb8ae4829f0084712864d0042389402bc41115b900760108005270e015c00e840303d21cec57a81f52706053c0b9840d072e0d4417d8175057e0a36a4593bb01d245520fac0050042100c12080b30d3a5a520f4c01d00ae008400281730fc64decb4a81bd842e1f8c2b386470c821a74a45932705e207ac007915482e7015c01085d0803b015c010801c80af015c0b98021275a5a520b9c02102fa38944858057874a015a066d535264d015e002802102fa2b74b118bc5080606dc65b805708ca4e1c2b381730d6a1f943ec8259037a4bcc0f4830122aa01141d480cd07e107a60108cb702fa015c56e845901da1924321845f000a11949c39623178a06dc0b98567087a07d40e4d623019a125c263866b0902146ca03405780ae0606010969480af00140be818100ae103c35a4181874a015e0be9387004200140c084032c462f140e28057036e4eb415f41c591d20d420dbc1b706560c9c5b341b780422b141928abe83030084712890b15b904ae20180b304820c2a086c1b70941041e2cd93b881ab166c7bc40bf85860ec40ac837c81270924b1f402f896615f4294804e804300140178021038a02fc30a80d501264f0422e81012d12100c070861b08d61a346c9877f0f0a1ddc09c84d508ca022c41981070e7a14cc123839b03d20f9c1a58113021a0df2080c61507fa094c87f87e30e5209cc346877702721b8c05940d58c2a1cb4a0d877f10860ff40e440bf804200bc05f80932782117406a80e11d961194045883309a244a404081e881ab00bc04993c121ca02fc01080052d120b1c1fe825321fe1f8c09c80b30cca1b8a05fc021005e14ac06a824d0116040407080be81ab0084295817d005e024c9e0845d08ca439489480d501c20c3cb03863506764fba06ac021005e5a2467c84d0812700bc0824021805e0014010840301c205eca1e869d0126185430d947b020a041c19e80d5048e0fb2049c0210d3a0384017800528f61ad408387d9048e0fc2010c64d005e54f401780930c2a06040028021048e20cc1e6810508ba1194ac6811302561c74133c3a10463549c1a140218c9a00bca9e802f0126041430a818108c20014232958d0042044c095825304ce08c42ce8311080d099e30a877705a619fc047871314fa0562118c093005e0414232958d0c2a060401081130256134406e80870c861174002868104620c440d6823907dd08c66b1835712ca152c4ea412b971e0d749d14021805e0414039883308c218540028267058e0f34330808f0462094c0ac8119171e4e8c9d2859300420c4a049c64d005e54f404940bf849a00bc0808cf9029a4392049c17d005e0414419890b0d6a4f0402487a3074a0dec2c98acc805f00bc173808b2702001417383fd0126103c0178eb1025602fc0e4c1c90e5908b601d9382817f00bc1738eb1025614acadd938701260e549f0808b05f602fc18f412b805e516c065812b0d1204ac017848d1a66190c5ea95470c2a0b9c7588005078a0fbc0648681047206b418889cd0cda02c406484950d023684116823986be51cc211422d93aa262c4eb89c900b71f3411c805a825700bc17381159d62104205fc2af10f9028e15782a9232100be002812b08060384051802f0c2a186c346877f0eee04e4a1680bf07c24e0443893ef242102fe05182c4805f0014049812b005e038408a80bf07c20b449088871062e0c0ca43822c817f0014049812b005e04540bd83a50e721ccc394873b062e02fc35083f707ce0aec1cd41e983d20c9419484d683d307a414642bb8f5a0d2c36b80c90186156c21382bb06fa13a443f8144862f100ca4f8241016500be0bd80e10806091c06081e3018e00bc022956f07520e6a168c17d2c460c5a08ac12b02f603842018093000a032406182d104a60c5c3998729065a1eb405f83f7076e0454014432d8806097ca4f431781c2100c0be83a1061e527c1b8825e8577567415d8e8483d307a41968caa83d3) (q (ReplayFast.packedGroup 6 0x5a620083a900520114091837c825b1f1ca41412b84362bc41af4129946a0e4c1c78b98823f0f0c1f7409788d6025a08ac211025e046c0dc406d80da058c2284113837e0fb207ac4810ae21282079c24d01b70dbc93b40bfa31e477c8f2809b8cb2026c252931920b502a61bb802900e2068204ec40106be0564097816880df0dc41e9405585ba28d41c78226807718c438a403381560b2c16481bb0d3a12aa017c67f0d0a0ebc176402186f201bc3d187b32615001601080052d29002604f8bc4800b008402a8033000a002445094872776495a004c005278200cc02a802f004211949cb81130c9a04b40fa93bb0ee62c2c01d854b062a344a002c03300aa0014450828d02290016019805507fa00bc00486b10d6618540108567013a05341ac821d0c9a190c0028459022a035ca4593bb003a03a403d8172800b190c326800500aa10340a6803307fa00bc00486b10d66185401085670bae044c096803b2912522c9dd801d01d201ec139853304e20d7a01dc0210ee62c2c2a5803a813b00cc02a80090d6600849bd82172916105201dcb0906222ba2019c05507fa002435886150042159c00280db0cc20454019840d003a07e4053901f122a0ec41fc835f05b602fc01d81910252027201dc0050042159c0048055022a0ff401980db081a07e4053891507f202fc35886150cc20d7c16d901f076200740a6802f0076065422f8129015100ee00280210ace002402a811507fa00cc06d840d03f2029c48a83f90d621854330835f05b6407c12f8119271a0ae41ef8301029a035c17b802f0d56119c24784852afe03cc01d832725fa4bc42c4911d014603d2079c0090c2a001402a83fd0066045406d840d03f2029c80f83e10042159c48a83f90cc21ac412f8119271a119c2478301029a035c017961905fe0a045778ae90b1a2b9205fc0090d62015401085670c2a198400283fd0066045406d840d03f2029c48a901f0572007418080bf074100ce08a80090cc201541fe86b10d66185401085672c7e085410b93270c6a0d7c097806f290e00ca037c15906f100ce02a81152c7e093c00280210ace002410b93270c6a085430a866106be193406b86b30d620ff4037821b025a0924a1d91550b1e157c01780212c3200cc56140cf82b252ba037c6150c8619841af84030d621acc067806f060209c416683b92a2d033e2018121264e082442a81dc8177089410b83ad08ca0682054c053047902762018089032e08f40fc4055804202a2019c2e105ca073c0e1402f80121ac435986150042159c0028495005e045417b809d019e55dc2469387017611642328033049e2284b1f837f01e6087c074841b22aa04841f0811f00aa28d208fc021064e2c6409f80a3217603d685a90b3023e426a02acadf077631da019c459092a55dc359809d08061ac430a856702560154a4593bb2c7e087c11280e90836455403d82f3066e023c13980330eb5027631886350139033e00280210012185435986b1022a033c0b59623178a00bc2b380f529164eec10f817501d24554179833707d103d600280210012185435986b1022a033c0b5802f0c9a1194b118bc50ace198480f835f07a61c341ce824102ea03d4166800f03d5033eb11849529a6175406782170d02003ca458241059905ae01780050042045420184590c86193400486b10d6618542b3812b291608940b5817384e600cc1af416b8042159c08a80050012185435986b1005e100c326864302564eeca4580e908d24552095c66104820d7c42a855e813b04ac04e41158042495a02ac3fd0ace08542d480338436157a018c14d013100be00486b10042159c002802f07fa123402a96230972124c0188467038a1a0401940318c860ff435886b30c2a05ac10b963f022a4eec984827106e200c20b5c6430d62185426a8271264d04ae12093ba81770ff40de963f26fa04ac05d915480ab00140108009005e12341fe86b10d66190c02a824f26f605cc0b58bc50312027a0b9c45d008202140c584b506cd05ae127819f2b1208940af884f08a2300202ac021000a2bd402a414f808250240e240558012124c01783fd00121ac4359802100aa0b6c0e880ad0f260c9c1888b0680ab190c00480210ace16a2017c0090d621acc0108567000a2b742019623178a00bc0b9801d0c86015402080852cfe00a42d4812f02d5015632186b12c462f140b9801d0926100c30a8567033e119c10b84d529164c9c2fc8271091a0cfa017c00900421ac456e96230926100c002849524d21acc30a856704b2071402a864d0c86119c1d181150d125224a4593bb0356123410f82e304e200bc19b865d0eb50156002802100121ac456e9623080607140db849524d209645e2849305d24e1c35986150ace0b84167864d0c86119c0f4854b022a015491a41158806036c330824100d20d7c166885527190026004818081eb05d40ce826f061d00ceb118bc5049e05cc1ca801d033e0104a4396c3061500761128679061d002600e81150c9a008456e869d0806053400e800501ea00cc0c6800921ca117c32486b50fb2053c18081e70495053e010814d21ca2b742b380f90009002607a801d006606640c6802115ba1a7420180050c86053c05d8e8b0011053e0108add0d3a00cc35a87d9003a192407a818d0ace00149dd80f9873a02fc1f440a9857a) (ReplayFast.packedGroup 6 0x12d43f3852108ea0d7ca3983e880ab083c0554001808a1174232844f00565494042808917aa118c32486430c9a3cbc01185670d3a4eb40769623089a0ddc0148245081612a4000828900aa07ec2458005012a0e741808145146a336c6658cd51992090c667409580461a74b118567005201f41ce86f3019a0d2409380ad1ae2137c67d40558d3a008c2b3844d048a0a249d68f2f030a02fc18081c8808b00ac011804500aa017c0cb94df15b9017e011872f15b90156022844f005602245ea84630c860154a4593bb043e0f5ca43805f03220dac04a810d02c9017e05d811b295d015620180850112118c32486431e5e008c2b38055041200a424d93db280e06ec1a783be80ab11749d693c1000a11942279525010a02245ea84630c92190c3268f2f0046017c6be807d00aa067202fc4030ace521c180805f0426018e08a849a80bf02a41c2404580560214231802300be018c1fe87e7049e4cac35a937b0d2e062c07780452d8203d2077d58701dd018e055805f8056021404486490c9a3cbc011856708064eb4089805f032e062c0fc8063017f4eeca43836b2c69018e2b3830101f1017e04284650c86008c2b38063264e089402f406383b2017e00083f080574f04231802300560104046801900be018ca9c9327016e538456e40b78082023400c80b10796053a015c64d00561044055c02315b900ae01593c1000a118c22e84650c9a113c7978251275a4eeca43952701b206ac1d28057a37656c4933402b88c602dc015800508c6117423286490c8619342278f2f0046094434e93ad268603b4016808d0022015c2fc82cb015605e407a83be81574f040d580ab290e4c9c0ce8225042102ae0d595270696036497a80aa80af159c05f402b8c9a008c015805682fb05f435a42118a660362015d3c104224394231845d08ca1924326844f1e5e008c128869d275a4eec01683a507d20fc4b1a81ab2832521c0468145038e57cc1a5952700560d0c9f2923524ce49d487e80ad1ed5084623180b708c611749d680ed07d20fc416182c102ad026e92492a124364a6c04d92aa817f0d541af40a1a34a02fc8f6409f8142027c3d486b4841f1f9ca114209814e0ac2003c1b9033a11ec5e78007180a2f4a003d1d724364aac0039248840f06e460241ff8542451c8d6922c83ef475c150921a833b10c40ce40f581ea126a0f5cc9f194a0bf45ee41e989fa09e495a41e7a14a0abc8dc418f88b2063a0f1d519087107760f88530839f115c1548e4a838b0a9c22b41c183e2114a0dbd41304c650dc1a241aba68a28d20ced267180a46ea0b8c1f7009d03ce20087d9005e1ad206dc3d1046d008e01180c7800a30ea055c1ab19a9008e06380ab004618d40ec80da809b076407940238156008c063804d03021c743268171000a056c0ce835b0aa60934a9e8d3301762efc1db809f008e13bc1ba415b82ea420c1549186804702ac06380230c6a19e406dc27d08ae09340eb80da8047031c01188a1287a001422d405b88021acc34085a902b204bc1be4023804600140db815b1215008ea1e80ab020a551c05880c728ae1854336864d000a2f5432181b729da0f1434480c90d02032c1f783a70472008c50089fd13ea016c4c741b78c9a0e72026d38727222ed4026417585420abc1569090809b01348ea40ab8116031a054c0ab015105be1da835282d310ac21640d382ce0a6a063c1a10aca068432680d3020a20d406381050fce53b49d59381038a242a091d0c1055e47f2063c64d01a604140e18005019606da060c0c1018e00a208ad3db0e6a501a051c0a321360a8484640d381a619340b78115009220ec4858f2f089e0384a4c826508c61004043816901fe109c142804502463c220b4d63b09364f6c1f88174822b034c02480e1293218d4132864d02de1854359861b007a05641e9825d106613440e040d3a78219340b7800508ca1174ac6952701b2274421880d3000a1934232958d02de1174a9380d927822744218943d02d253b408a81c58196088a08ac16f08021934359800508ca563422e952701b24f044e8816929da190c3248073106610cc0e2804f06fa0c3408a83ee838b1c340ac8903126a209c50089ed047e1f1c99741698d6605bc04380830c92071407f80fd0866030c103815902d10716359846527820014326958d02de1174a9380d913a2190c324807310661d5421985a9120624d410789ed17224cba0e0c3a5004106e64e8843082df19340be816f2b1e563447d846513fd05be002816f0c9a06e43f38d1c830727742d482db083a02b4685818319bd06e65be8cdd19ee33cc3a582a903050686002815a82df19340b787d902fa09d20b7c1a1000a07140e7864d2b1a14dc0b78405000a06e418c8cc517c62dd43b88cbe837b429c15791ba834300140e281cf037a068432681c2837b19340e78005037a07020e7c1cf287a09520e7c247076e20ec14b41c5871a0e045bc41c3800a1f220e0c005170a345c67181c104fa09fca1e8cc0837f1d3402741b98372342a0ded3031a3106e667b8b8917ea20ac68f41b787f628d20d5cccb0343336c6618be48303115c0c082ab054639020cecd5119ee0e04673418188ae392c1528f00822712a4089407d99aa01f466840798be217e438a807882f30d2c1cd4175877e0b041f14173844211220b5d4530abd)))) (q (q (ReplayFast.packedGroup 6 0x21c65b813708ba0e6ca9395b1006a4aaa043c615074a506c93191b902d23012030c0052b61001e2318465000d01669d8868c80af0ff40a1824900c24f62016c9b716ed001e22e80570002001c0d58192800f4f0422e800500ae4e5c016800d00020164419947b21fe4eac50784d10106021c024852109621e8ca2f80dd03c614cc08384890686001a083c83308ba00b49d587a30a66134406e87a121fe58ec9cb8001061212f41a1811280b3015c9cb817c80af015c000845d2a9223fa02bc1b900ae016422e81011066020476593c1000200d40028619028a0ab435691fe80b30404322864b00020254016800d0cbe04340008095001a197c23083d900b1015e00081b908ba015c0838ecb106602040168073006a49d4356814e820f4f0400281b9005a00042958141020e06e44198001068611740da884280af4f0400081b9005a003408d883308ba020476593c10002001401a8056823718540028833285a506c317940f050606744808489053d0436238868c816f1f740df402d821a1cec000800d015e0ff408687e30e4606bc12984d101ba1174a3d88332c76584c1cb959b01024f0439987290c961914231811b005a120405984b3004a02dc1ee81128237198c09e40cd804e0334452410d815e0ff400683a108ba06bcb1d8833010e094c268961301ba049c0869577276a1fa4830832108421204b0d804f0bf217f41b695d107c90436006845d010e0ff4419963b04a6584c09384d101ba51ec00093c10962119423180f90a56012408684810686517408981470236168ca97837c822704a400281f703fe480489c8517022506be22e8001032602bc0008465272e05ea030c1e100c106ae07184d0824f134406e947b10661c4c29a8127021a09940d5412789c2049c2408369035d02be1d2839b0e120034000845d0c96025465b88330106021c0f98087010620cc32287330e721c240e7847d015e14940e880490342527a0f9c4352a9258a4212804900520d341be41d1880233a421f837c839f19143258709005206b426184790a4a139435f41c98342527c47f41b9800232da0d6c4212c3604ea0bec00102f720748658b11097e2c62006c465001904a66388c6b097e31ca089cd811b1e12fc6c8410182522d8c6348391146900361ed817d001a55cc3d1883308ba14cc3ed960701c24e5c14f813720fa000423180f92a6e166c2738113028e02b2006c463001903b600286710c32005a05bc1ad01da009a00bd22123da446c95f924d00ba0be405b400d893600040be8017001a1f8c1298101082d03b618e8982802f073c0bd8001278205f422e8bff001a19140d080950cda00144198461050607246968017033a06e423f80ed040a2d820e4c72903920e6a0bdc1a102fa1854000863502f60254006846100b1073e0be80011066003422e80810069072630a801706fa1ce401082b6838b04740a1400d88c600320dad527264906ae13481ae82fb118c0be418385ee38920bec00102fa4e5c65b417d800200343258645093605f40c14193aa9238920c2c18506360cd4698418596360c7458141838ace32dc71281a102420ff4a4b805882fb126c00685670002521c65b87090fc60e5c468817d0e7a1b2c292400d88ba000424d800d093104e6418872c801b03e4396942d0eea16843be8631027232c400280d9001905f6200870904e504aea50812a82f717c430d8ba482f31004176416f8e0e15b42964165916655220a7c005034223fc65b8d0919ea2e1c68a8435293e128424d87d5163a3de42d18bf2828b33d45c3838d189104560d084ab1c4900d601a811482831fe4a0d819c820f1284b0380dd020d00d601a80270666112a08ac8a503e60ccc013411387122a5a086c42309a103e62f985ea81eb14dc11840ef89f24b82076cb6918f60e0c6424095812a06d205cd2ab249a446c05c9220819b0c7419a8b068027004c9fa406bab6a01aa05fc09509a902de16c820c815709140a040a9812a0f22050c1c5039d027e369816e813716a404cc0230acd02560bd8566811f18f4027405f883e25f2018c3fd04bd00b601186e28043196c0c940018042008c231845d0c86193423280010d621acca7980110ace16a421983a5272e0b6c018802d059201241338005013656c4050402d87fa07442318465005a02340218055815a01160028cce8063011401185670c8600042d486b10d661854232864d08c600841d283fd03a20b6c9cb801100e6122431d84c32c3e023c9fb870d015a001401840458046159c32180010d621854326845d0042505407682250092016c1d040318306341a010c02308c6000435894f30042010405b808d0e5e00b456e40218046118c22e86430c9a119400086b10c2a1acca7980110ace00c41fe939726f6084c10a8217282a16a421982db043604bc0109487264e0b240228343000a026c10380a0808b122426183088063008c231864308ca000435886b30ace16a456e8403005a07c40e8808d008602b466785cd1ae900ae9a0829513ed000632680010fb205f2008c011281100069e0846308ba008c2b3802b0112021402280b1000200c402a8191032e062c04c809f2a7212a40fd827b0916246202ac0310002017a018c001008a02c422e802b010a022423186490c86008c2b380550322065c0c58031013e0d9c014869b2656) (ReplayFast.packedGroup 6 0x18cc233406580ca01d2043c5c11b29019603280a70a22021a053c06501de4ae2050c5811f7502560b1853101231e8c0484075923a01d495d84f325c502463d587b302e1021e27d92b0810712cc2be408187fa100c56e40718032407a031c14d00c501ae0ac8d7c80c700c40634061814e0c1a02eccf90475015e1c585210dd1013677e81fd0b910126a07835f02320772020c1f109cd005615682b32111001e0248041009a001c00a8138809b010400381390bae086400385d7042e010423387e50c8649a435880230832122404d884f03e2063c0134049800e10643268ecb196d01060038419008232dc9cd88fe80831f9401fc1a10d6900562479268800f031c00381a328aa005400380410c6a07640d28245007e006c007814b034500fe00380410c6a4f1c050804d007e17440208635009200fc00393c70142013465b4049808251848aa80070c6a07640d282170c92015c02484552a4e0166002807c80af1a7431a82650d6602fc01e870d295d012600393c70142010431a804d03b2069410b81a328c21a7498f806b0c9245541228265007e3cbc03180f307e1010600381a328aa00c201fc007049e06940af936f034651548aa8030802b06f400a82b3037900c60ad81751bb100b66b68c3c805718d405a401183da3b02003c007000a004c015801104d606f4063402b800e070a008c7f904ee46ea003c00518760014008802b000e335487f864d16ee335c5798077098a42e2015c14d03790046002802d005600445bb402d829a1914002802d005700ac0a68181000a00c2015c02b0fc6001439e87070a9d00ae0158005000e19140a6802d805a153a015c005029a060401580318062153a015c1b1029a060432586450e120f6405280050a9e11cc2569341266a00ac9db86d505863b0c68883f08073059ca30402d805a056a018c64b036212b4239934107aa4cd40158f710d42096c048402da612505c0404015855a422a009c02d187500461c38cc680070f3c0964001800200e40ed8003000201040088049000600fc00a872b0e664dec00980310452521c01b4015800600fc23284630082004c0418015018600a408b80548093000c00080410092004607f80108093000407c945d0006000401c803f096211742328463008201cc00980830186032c0148071022e02b41b080051702342c6848bed1886340c1c989848027000c0008041002300440098114807f087c07e82d680730ff420188fe806f008c47f81a10505005607e80ff002900d60dd81e4802b01c414381ef002a0302018c083000601042204027996e4c9c56e4017836e0d1428a81e8801b335457b8b7680170684027400799962ddc1c68c3a8007118c005803528f61174003800d2782119402493970a42000c87f81690386005a001c003000200d4005947b001a134406e93c1094214840d08465272e01240d5883308ba0ff40038057090215bc2b680b30a5e070c1cf80ec801700040068035000600449e08e2508ca4e5c22e8007032600c401b800b0072009c2f485f90cd602a2013c4a10902009c0b7859c80734e5c0fa8026801749bc955800b23d900de000800d006a000c00893c11c4a00c422e90350326001c0b49487007200dc8a982ad226900e623c852b0fc606b2018c001000e00d400180112782003422e8193206a119401c83fd00ae00fc0ab800515b62d7c01891b70dd900fe01b803e80af198c33380b30a5500fe89a82a1228500c60008007006a11940088039272e06840e1830b0fc61ca401882f4807340d49cb845d290e18d41cb80f526f221b42fd403782ae04c419a875e8007001401a8007001a53cc001837f083200dc078947b21fe1484232804902d2167405c403780060dfc006865f29e600d400380010ace0044009848900ae18542328059006e0ab400592ab077a2d8a01bd1ed226a05dc0e68abd16ba0cd45ac400b800a0252001c00d29e6117401a8007001603c4a3d8489006e498c2328049000500de01a800d09a203740d5863b06421224a79803528f6012423280f108ba0014003800d00064a648e991132556485c01b82a100ba0be429092468007001401f90dd23ba47bc8f6918d00721414217888711221fb440a82ef000647ac0e381cd038a44d201fc005007e39dc60288910542205487595c50a424822005c00d0cbe53cc0028035000e0004009800b24c646e430a846500b249bc0a184e322a5002e0058001006a18540438465272e53cc22e8005000e4aac94c91d32226485c01b82a10306017602e862b036636fc308851d255e1ccc6b1400b800200d430a808708ca4e5ca79845d000e002c81a806123ba44d48c691ed0a1a221444387ed26c61474066400b800200d430a808708ca004c00894f308ba0014003800d2a9218ec244856107ba018486e91dd226a46348f691ef007214340e68885110e224444687ed1046205446d9363017a165c0058134810f521c1cb941a806b4f042328087020200040038cb7106611740408137000a00d48f692ab012b0ab4602408788ca021c22e8005000e003400080af21f6498c93891b924de3c14602888702d2128498d804903ea0bdcaa496332466035401a408788ca0014003808724c656c48dc4087801a197c0008095000e001404387170e66149408386b723a643748f98c5723d9041e0008007000a)) (q (ReplayFast.packedGroup 6 0x2b6a022d39717aa0e8a021c007000210cc0354037812214b2018d15500e200aa010c0230101003e01b8adc8013003c0118415001e228400094b1004219843368615001200be011845f0005002600286ab013205640d0801d01ae0e5c45087e707fa012406c82ff06020a5416a83d329c20022010c1a12a76003c06b88a100020e5c3f380050d560264011931f0616087c10b822500f60a5408186150966000c3e4848f0926117c09196190171003e8df8111001600040829405018a075c2f3802f0086003c010803080870684017949f04a6034a012c00b01960092007c00500162d7c0d08c490cda032c246849517ca0804abb800f046631042e58c4680831d0c1e8836480773d542a5941e8073245406a804e80272ddc11f803919ae004c46b84c5097e2bcc66680e30dfa152c11f87cd265e034439080730876246c8c58c5b11ce2f944bd8cd280271c5c009403996ee1f340118af31f5a30ea01ac043011a061c05540338a9601dc1c9934a8053002c0008108804b0004082402180421542008c00519ad002e045954b011600cc045945901160934014803500161154014814d049a008c082810903ae012c24984911b3a052c14f811d138200e401283990021009629595bb00b200ea005c029029a119c1268023020a04245df81d7244a0edc6ce849d008e4bbc012811d0186031c99a83ab0f465174197872700ea14acadd8041000a1864555800b01520bfa020d24f187603040e9403b845a30ea01acbbf034900ce11594568053022c014402f80460722014c55d005e041412680230052283c9d584430f4204249bf81d701ba037c1d6804701de14ac67c811e805f04149c3824d0212038c0eb937f018a06540828537004600140148395065e117c07c852b096215642aa945d007633e461d81a1005e02f427380b70046038c01780bd0192108c07580a719ae1ab4004402f955602ba014c24d0021007e51a8cd519a6579c5f240179aca332a008c02326fe23fa007cc4d0b22311a005c1a7210e0a8484a40038006193465b80030ace1ca439c800f094e0ff4005400f8c9a185404083c6800746fc35880030ace1bcc3c2800e80071a24001400f8c8600bc1ce94d70741000e00180110002062c0cb801f0ace0e7434386430d62003c02d4011803e004400183fd081a00040c5808501120e54a4380172cfe123434080290f6e09ec22e8918802f0044001801f00020224042818b081a1f9c1fe80170ace1a04343802907de148c2d1845d02561ac4020805480531a1c3408001072a1f9c1fe856700524da41d983b1013e025432186b101d900a600b86870d020004044808503161f9c1fe85670c861ac404d83f503e200a4104803304c100a61e180352d8200a200fc0030002007c00dc0050661005e0c880008023000c0cd80008013336c66a8be501b63322001c5670006185432186b30d62005c2338011008a00240b0805a8013159c00186430d661ac400b84670022011430a94b117aa0e741fe824f009a062400d8009000a01f417f961915b5013612783fd0d62159c6ce93cb033e01a40ae806d08da123402980ac808b59d405080648023005c23386b10c8618540018567003e0e740b0805b0d621acc3218615014201bc00840178d62190c30a80030ace06640c6804d001e005c02d839c802f159c0018643033201340078195031a155422c85370d621acc5ea83fd072a005c98281210829005e35886b30c8618542b383ef07ea01e41e9835f0d9a04bc02b966d0106005c022405787de01e41e294b100ba015c07685ad0352087cb608017282a20f405881eb010e028a007c6b10d661854007839506e201fa007c6b1053a4f840158019001e407a026c003031a14dc35886430c2a2f542b3801f073a016c20086b10d6618541bf8371009e0f4c25980050099019631f93091d8200441ca83f1271a09b200dc4330091000e2b386150c861acc35883a1000602840b6805a80070e941fe83a129621ac435986430c2a19b42b3801b016a1a0404d815902f20b6c09783d309660fbca2980e908ce033c05f848900ca0d0c00140e98036159c35886150d66190c1d0868102b20f4c0b583ee816b0e8435886b30c8618541b883d307de0044a29894480370e841d286b10c861854a6f821500b60e94a6f8213276a1acc358801b039600444a2400385fe000a050c61504fa59d400d845706be012422c821a803709f422b866104e60dc40154003993e329464e8583173a320464f8c43194a424c3a18002801f0e8414e800f003603a40aa80b480d702840354015802a079a067d3350d5d023e14c8dc9277a023a050c03d019d020e24480830b59021e04380a105be36a204bc647012d00be200802e806b009401a40eb89d603aa05bc3fd016d035633280d481df09a427740998ace008c4fc405b8132016a076c3ff0215025e3ef8096805f1f64017403d84d200f2075c12503bd021e0438d8e81cf336c5f2859119a903561828cf8819b17cc0b981c0817304fc05c40c78e160522056c029015a0d1a061c24d045e067a057c0af018205fa053c0c102fe029a060c2a90542422202cc05905fd02fe200812f2a6a213a05ec291100502e65a18b550b0e2d4205ac23d263d02be8448675215902b607380ea815333fc279850b24520a948fd40a7a12a56c483f4075a85a) (q (ReplayFast.packedGroup 5 0x46fa001c00f04a6009c0028c3b00020014b3c4001800a30ec00280990006335c011800f0002035c20a4001801e00dc0028b77001e001c51a8023000a2bcc011841500ee0e4c00780070012003c3f39305006e000400280f7007e2c0401086430a6e0114017872f20da0f141f0848d092a0d8c00f4009801e1f9c01b8007034200241f089db02661cbc17a80490c7a0dcc1f987148013001466d800f006e001c00280130f8601dc1c980050fce4c145f28037000e06840068cd501ce1c4c0ea803b006600e49b588e311be1b6c105815102a609f46698851119e03eca56805f0569000e0078007000a06840018be5009a004401b87e701260e8400486b48007002c0028099002a46fc0e38afb001e00dc00087e70342192401f8433006a097400180630c8600c401e9461263e056401440158016003c0028015006e1f9c00b801b15822dec5c280192a2e2dfc2608005007e19b434480411715006e002800b002a2bcc00d8393003a003c3f381a1005e1ad200ec00f006e0004016401b801e001c51a4019800a492a00bc1c7001e4ed4a4983ee802b46fc005c023009e002c0009381001f005c00d4007800e3ac400087e3001e159c00a801d26f6085c01280190c8e19049958689086651e404e80970096018a00cc019004b007400a80070fc64dec10a841302ca04ec1759516803b001c3f18397003a059400c401d80864caa00cc00f1c49005600780070d361a9c0c2400f800e3ac400080e326e5001e75880010fc60054326800f04a6105c32586450e5206840ed8007004a011c12d83ee801f19342b38015072e3ac400087e30342001c712801d04b6003c8aa802b003254ca007c2f50616103400740159d6200040a687e327561064326817b002900e601c93ba809f0014b3c8cd6807b18d430a803c809b001401293b10661005e01180168043008401f4017800a005a007c915001e0182025c00f011d0126007812e808f003c0524007801e001a022c7ab040500e600787e70d3a4c9c17a80e50071003e22b827d08060ff400740438e76008201bc235005e083a01ac45f004100be0178020800f095c0598006805308941bc8066804f03840144013946a33540098cd080431acc35886150046159c3268643000a1a2401080270006014423184552a4e123c2428493013649a40668046804f008432180230d661ac430a856700850086344864300461acc35885670042001c00094870d02026c042820f004e2b7410f80bb006a1edc1f8810e80431a2400286430046193401086b30d6218542b3800300a2011423184550d02123c2428493013603340f88037008f01f4b0c80b90246) (ReplayFast.packedGroup 0 0x80030d56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34207 : (runProg 6 (evenMask 217) (s34207,get4 s34207 0) p34207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h84 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6587,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4310 u86 86),Z7286,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5097,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z5838 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3618,Z6749,(R Z167 u36 36)⟩,⟨Z926,(R Z4654 u106 106),Z7704,Z926⟩,⟨Z1923,(R (R Z5251 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u102 Z2782 102),Z6050,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3817,Z6982,(R Z400 u88 88)⟩,⟨Z1167,(R Z4798 u86 86),Z1167,Z1167⟩,⟨Z2145,(R Z5394 u86 86),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6186,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z589,Z4108,Z7166,Z589⟩,⟨Z1399,(R (R Z4945 u86 86) u106 106),Z1399,Z1399⟩,⟨Z2349,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2349,Z2349⟩,⟨Z3219,Z6410,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6627,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R (R Z4378 u26 26) u90 90),(R Z7378 u104 104),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5145,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z5858,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,Z6788,(R u65 Z225 65)⟩,⟨(R u24 Z971 24),Z4694,Z7743,(R u24 Z971 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5295 u84 84) u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6080,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7021 u104 104),(R u65 Z447 65)⟩,⟨(R u24 Z1191 24),Z4846,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2210,(R (R Z5418 u26 26) u90 90),Z2210,Z2210⟩,⟨(R Z3096 u52 52),Z6212,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z614,Z4160,(R Z7195 u104 104),Z614⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z4975 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u102 Z2382 102),(R (R Z5579 u26 26) u90 90),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),Z6456,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6669,(R u65 Z62 65)⟩,⟨(R u15 Z767 15),Z4426,Z7439,(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),(R (R Z5200 u84 84) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2678 116),Z5962,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z275,Z3715,Z6874,Z275⟩,⟨Z1063,(R Z4735 u86 86),(R Z7781 u104 104),Z1063⟩,⟨Z2039,(R Z5323 u86 86),Z2039,Z2039⟩,⟨(R u49 Z2930 49),Z6110,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z496,(R Z3984 u84 84),Z7058,Z496⟩,⟨(R Z1256 u26 26),(R Z4884 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2249,Z5461,Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6248,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4210 u84 84),Z7238,(R u79 Z659 79)⟩,⟨Z1497,(R Z5038 u106 106),Z1497,Z1497⟩,⟨Z2454,Z5731,Z2454,Z2454⟩,⟨Z3264,Z6512,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,Z6710,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4524,Z7641,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1859 100),(R Z5220 u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2733 113),Z6011,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3759,Z6912,(R u79 Z334 79)⟩,⟨Z1086,(R Z4773 u84 84),Z7836,Z1086⟩,⟨Z2122,(R Z5346 u86 86),Z2122,Z2122⟩,⟨Z2986,Z6150,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z544 79),Z4048,(R Z7130 u104 104),(R u79 Z544 79)⟩,⟨Z1356,(R Z4922 u84 84),Z1356,Z1356⟩,⟨Z2295,Z5506,Z2295,Z2295⟩,⟨Z3188,Z6300,Z3188,Z3188⟩⟩,⟨⟨Z703,(R Z4262 u86 86),Z7263,Z703⟩,⟨Z1530,(R Z5072 u84 84),Z1530,Z1530⟩,⟨(R u49 Z2515 49),(R Z5819 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z6554,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6599,(R u1 Z8 1)⟩,⟨(R u15 Z734 15),Z4320,(R Z7300 u104 104),(R u15 Z734 15)⟩,⟨(R u24 Z1623 24),(R (R Z5103 u26 26) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2546 49),(R Z5842 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3633,(R Z6757 u104 104),(R u100 Z182 100)⟩,⟨Z937,(R Z4664 u106 106),(R Z7713 u104 104),Z937⟩,⟨(R u102 Z1958 102),(R Z5262 u84 84),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6058,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3842,Z6986,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z4809,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,(R (R Z5400 u86 86) u106 106),Z2149,Z2149⟩,⟨(R u127 Z3051 127),Z6191,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z594,Z4120,Z7177,Z594⟩,⟨Z1403,(R Z4950 u86 86),Z1403,Z1403⟩,⟨Z2355,(R (R Z5563 u26 26) u90 90),Z2355,Z2355⟩,⟨Z3223,(R Z6424 u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z6636 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7387,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z5864,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z6827,(R u65 Z233 65)⟩,⟨(R u24 Z976 24),Z4708,(R Z7748 u104 104),(R u24 Z976 24)⟩,⟨Z1983,(R Z5299 u84 84),Z1983,Z1983⟩,⟨Z2855,Z6086,Z2855,Z2855⟩⟩,⟨⟨Z455,Z3876,Z7029,Z455⟩,⟨(R u24 Z1195 24),Z4855,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2229,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2229,Z2229⟩,⟨(R u116 Z3106 116),Z6218,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z618,Z4176,Z7200,Z618⟩,⟨Z1452,Z4980,Z1452,Z1452⟩,⟨Z2390,(R (R Z5583 u26 26) u90 90),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6472,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6674,(R u65 Z67 65)⟩,⟨(R u79 Z787 79),Z4456,Z7448,(R u79 Z787 79)⟩,⟨(R u100 Z1796 100),(R (R Z5205 u84 84) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z5980,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3722,Z6896,(R u102 Z286 102)⟩,⟨(R Z1072 u86 86),Z4748,Z7790,(R Z1072 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5328 u26 26) u86 86) u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6124,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3994 u26 26) u90 90),Z7067,(R (R Z509 u90 90) u106 106)⟩,⟨Z1273,(R Z4888 u106 106),Z1273,Z1273⟩,⟨Z2258,(R Z5489 u106 106),Z2258,Z2258⟩,⟨(R u127 Z3151 127),Z6260,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,(R Z4234 u84 84),Z7242,Z683⟩,⟨Z1503,Z5043,Z1503,Z1503⟩,⟨Z2477,(R Z5736 u106 106),Z2477,Z2477⟩,⟨(R u63 Z3268 63),Z6526,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z6714,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4550,Z7650,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R (R Z5224 u26 26) u84 84) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6023,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,Z6921,(R u79 Z343 79)⟩,⟨(R u24 Z1090 24),(R Z4780 u84 84),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2131 u106 106),(R Z5352 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2991 u26 26),Z6156,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4060 u86 86),Z7136,(R u79 Z555 79)⟩,⟨Z1366,(R Z4929 u84 84),Z1366,Z1366⟩,⟨Z2318,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2318,Z2318⟩,⟨Z3196,Z6319,Z3196,Z3196⟩⟩,⟨⟨Z708,(R (R Z4286 u86 86) u106 106),Z7271,Z708⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5077 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z5823,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z6563,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6610,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4352,Z7341,(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),(R (R Z5112 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2550 49),(R Z5847 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z6767,(R u1 Z200 1)⟩,⟨Z943,Z4676,Z7725,Z943⟩,⟨(R u102 Z1968 102),(R Z5266 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),Z6066,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z6991,(R u1 Z415 1)⟩,⟨(R u24 Z1183 24),(R (R Z4818 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2153,(R Z5406 u86 86),Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6199,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z605,Z4130,Z7184,Z605⟩,⟨Z1413,Z4960,Z1413,Z1413⟩,⟨Z2364,(R (R (R Z5569 u26 26) u90 90) u106 106),Z2364,Z2364⟩,⟨Z3227,Z6434,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z6655,(R u1 Z38 1)⟩,⟨Z758,(R (R Z4410 u26 26) u90 90),Z7423,Z758⟩,⟨(R (R Z1735 u36 36) u38 38),Z5183,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5915,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z247,Z3694,Z6847,Z247⟩,⟨Z984,Z4716,Z7754,Z984⟩,⟨Z2016,(R Z5304 u84 84),Z2016,Z2016⟩,⟨(R u116 Z2886 116),Z6098,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z472,Z3881,Z7042,Z472⟩,⟨(R u24 Z1199 24),(R Z4876 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2238,(R (R Z5428 u26 26) u90 90),Z2238,Z2238⟩,⟨(R u116 Z3111 116),Z6227,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4188,(R Z7220 u104 104),(R u15 Z634 15)⟩,⟨Z1478,Z5008,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6488,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z6684,(R u65 Z71 65)⟩,⟨(R u79 Z791 79),Z4484,Z7481,(R u79 Z791 79)⟩,⟨Z1817,(R Z5210 u84 84),Z1817,Z1817⟩,⟨Z2700,Z5992,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3735,Z6904,Z300⟩,⟨(R u24 Z1078 24),Z4757,Z7807,(R u24 Z1078 24)⟩,⟨Z2084,(R (R (R Z5334 u26 26) u86 86) u90 90),Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6134,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4004,Z7108,(R u15 Z513 15)⟩,⟨(R Z1282 u90 90),Z4894,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2275,Z5495,Z2275,Z2275⟩,⟨(R u127 Z3162 127),Z6274,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4242 u84 84),Z7247,Z691⟩,⟨Z1510,Z5052,Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z5741,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3272 63),Z6539,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3593,Z6726,Z139⟩,⟨Z887,Z4632,(R Z7671 u104 104),Z887⟩,⟨(R Z1896 u38 38),(R (R (R Z5231 u26 26) u84 84) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2762,Z6028,Z2762,Z2762⟩⟩,⟨⟨Z353,Z3774,(R Z6939 u104 104),Z353⟩,⟨Z1094,(R Z4784 u86 86),Z1094,Z1094⟩,⟨Z2137,(R (R Z5366 u86 86) u106 106),Z2137,Z2137⟩,⟨(R Z3013 u90 90),Z6167,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z565,Z4076,Z7151,Z565⟩,⟨Z1376,(R Z4934 u84 84),Z1376,Z1376⟩,⟨Z2330,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2330,Z2330⟩,⟨Z3201,Z6334,Z3201,Z3201⟩⟩,⟨⟨Z715,(R Z4294 u86 86),(R Z7276 u104 104),Z715⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5084 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z5827,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6568,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3405,Z6623,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),Z4368,Z7356,(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5134,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5853,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3647,Z6774,(R u1 Z211 1)⟩,⟨(R Z965 u84 84),Z4684,(R Z7734 u104 104),(R Z965 u84 84)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5289 u84 84),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6072,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,Z7015,(R u65 Z437 65)⟩,⟨(R u24 Z1187 24),(R (R Z4822 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2158,(R Z5414 u86 86),Z2158,Z2158⟩,⟨Z3087,Z6204,Z3087,Z3087⟩⟩,⟨⟨Z610,Z4140,Z7191,Z610⟩,⟨Z1439,(R (R Z4968 u26 26) u90 90),Z1439,Z1439⟩,⟨(R Z2373 u38 38),(R (R Z5573 u26 26) u90 90),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3239 63),Z6446,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z6660,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R (R Z4418 u26 26) u90 90),Z7434,(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5193 u84 84) u86 86),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2633 113),Z5955,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3703,(R Z6864 u104 104),(R Z270 u38 38)⟩,⟨Z1044,Z4728,Z7762,Z1044⟩,⟨(R Z2027 u104 104),(R Z5311 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),Z6103,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3886,Z7048,(R Z483 u26 26)⟩,⟨(R u24 Z1204 24),Z4880,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2243,(R Z5457 u106 106),Z2243,Z2243⟩,⟨(R u116 Z3115 116),Z6232,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4196 u84 84),(R Z7231 u104 104),(R u79 Z648 79)⟩,⟨Z1482,Z5031,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5726,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6496,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6696,(R u1 Z92 1)⟩,⟨Z810,Z4496,Z7584,Z810⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5216 u84 84),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u49 Z2719 49),(R Z6004 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,Z6908,(R u15 Z318 15)⟩,⟨Z1082,Z4765,(R Z7822 u104 104),Z1082⟩,⟨Z2104,(R (R (R Z5338 u26 26) u86 86) u90 90),Z2104,Z2104⟩,⟨Z2965,Z6140,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),Z4028,Z7117,(R u15 Z530 15)⟩,⟨Z1287,(R Z4904 u84 84),Z1287,Z1287⟩,⟨(R u100 Z2286 100),Z5502,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3166 127),Z6288,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R Z4252 u84 84),Z7253,Z695⟩,⟨Z1520,(R (R (R Z5059 u26 26) u84 84) u90 90),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z5750,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z6548,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3613,Z6742,(R Z163 u36 36)⟩,⟨(R (R Z914 u84 84) u90 90),Z4644,Z7695,(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R Z5236 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),Z6035,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3810,Z6971,(R u24 Z372 24)⟩,⟨(R u24 Z1130 24),(R (R Z4792 u86 86) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2141,(R Z5372 u86 86),Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u106 106),Z6174,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z585,Z4098,Z7158,Z585⟩,⟨Z1390,(R Z4939 u86 86),Z1390,Z1390⟩,⟨Z2344,(R (R Z5538 u26 26) u90 90),Z2344,Z2344⟩,⟨Z3213,Z6346,Z3213,Z3213⟩⟩,⟨⟨Z719,(R Z4302 u86 86),Z7281,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5088 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z5831,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z6579,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6588,(R u1 Z4 1)⟩,⟨(R u15 Z730 15),(R Z4312 u86 86),Z7288,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5099,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R Z5839 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3619,Z6752,(R u100 Z174 100)⟩,⟨Z934,(R Z4656 u106 106),Z7707,Z934⟩,⟨(R u102 Z1955 102),(R Z5255 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),Z6052,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3823,Z6983,(R Z401 u104 104)⟩,⟨Z1168,(R (R Z4799 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2146,(R (R Z5397 u86 86) u106 106),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6188,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z590,Z4110,Z7169,Z590⟩,⟨Z1400,(R Z4946 u86 86),Z1400,Z1400⟩,⟨Z2351,(R (R Z5560 u26 26) u90 90),Z2351,Z2351⟩,⟨Z3220,Z6412,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6628,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R (R Z4380 u26 26) u90 90),(R Z7379 u104 104),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5166,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),Z5859,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z6791,(R u65 Z226 65)⟩,⟨Z972,Z4696,Z7744,Z972⟩,⟨Z1977,(R (R Z5296 u84 84) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6082,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7022,(R u65 Z449 65)⟩,⟨(R u24 Z1192 24),Z4851,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2212,(R (R Z5419 u26 26) u90 90),Z2212,Z2212⟩,⟨(R Z3097 u52 52),Z6214,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z615,(R Z4164 u106 106),Z7196,Z615⟩,⟨(R Z1445 u84 84),(R (R Z4976 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u102 Z2383 102),(R (R Z5580 u26 26) u90 90),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z6460,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z6670,(R u65 Z63 65)⟩,⟨(R u15 Z768 15),Z4440,Z7440,(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z5963,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3716,Z6876,(R u102 Z277 102)⟩,⟨Z1064,(R (R Z4737 u26 26) u90 90),Z7782,Z1064⟩,⟨Z2040,(R Z5324 u86 86),Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6118,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z506 u90 90),(R Z3986 u86 86),(R Z7061 u104 104),(R Z506 u90 90)⟩,⟨(R Z1257 u26 26),(R Z4885 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2252,Z5462,Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z6250,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4224 u84 84),Z7239,(R u79 Z660 79)⟩,⟨Z1499,(R Z5039 u106 106),Z1499,Z1499⟩,⟨Z2465,(R Z5732 u106 106),Z2465,Z2465⟩,⟨(R u63 Z3265 63),Z6514,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,Z6711,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4534,(R Z7645 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5221 u84 84),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2738 113),Z6012,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3760,Z6913,(R u79 Z335 79)⟩,⟨(R u24 Z1087 24),(R Z4776 u84 84),Z7839,(R u24 Z1087 24)⟩,⟨Z2125,(R Z5348 u86 86),Z2125,Z2125⟩,⟨(R Z2987 u26 26),Z6152,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),Z4052,Z7131,(R u79 Z545 79)⟩,⟨Z1362,(R (R (R Z4923 u26 26) u84 84) u90 90),Z1362,Z1362⟩,⟨Z2300,Z5507,Z2300,Z2300⟩,⟨Z3190,Z6306,Z3190,Z3190⟩⟩,⟨⟨Z705,(R Z4264 u86 86),Z7264,Z705⟩,⟨Z1536,(R Z5073 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z5820 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z6555,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3365,Z6600,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4340,Z7305,(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5104 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z5843 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3635,Z6759,(R u100 Z185 100)⟩,⟨Z939,(R Z4666 u106 106),(R Z7716 u104 104),Z939⟩,⟨(R u102 Z1959 102),(R Z5263 u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2796 102),Z6062,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3847,Z6987,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1177 u88 88),Z4811,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,(R (R Z5401 u86 86) u106 106),Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6194,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z599,(R Z4122 u84 84),Z7178,Z599⟩,⟨Z1404,(R Z4951 u86 86),Z1404,Z1404⟩,⟨Z2358,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2358,Z2358⟩,⟨Z3224,Z6428,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z6640 u104 104),Z35⟩,⟨(R u79 Z754 79),(R (R Z4400 u26 26) u90 90),Z7390,(R u79 Z754 79)⟩,⟨Z1712,(R Z5177 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z5865,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3689,Z6837,(R u65 Z237 65)⟩,⟨Z978,Z4710,(R Z7749 u104 104),Z978⟩,⟨Z1989,(R Z5300 u84 84),Z1989,Z1989⟩,⟨Z2859,Z6088,Z2859,Z2859⟩⟩,⟨⟨Z459,Z3878,Z7036,Z459⟩,⟨(R u24 Z1196 24),Z4856,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2230,(R (R Z5425 u26 26) u90 90),Z2230,Z2230⟩,⟨(R u116 Z3108 116),Z6219,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4178,Z7201,(R u15 Z621 15)⟩,⟨Z1465,(R Z4984 u106 106),Z1465,Z1465⟩,⟨(R u102 Z2394 102),(R (R Z5584 u26 26) u90 90),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3253 127),Z6474,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6675,(R u65 Z68 65)⟩,⟨(R u79 Z788 79),Z4460,Z7451,(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),(R (R Z5206 u84 84) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z5982,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3724,Z6899,(R u102 Z288 102)⟩,⟨(R Z1074 u86 86),(R Z4751 u84 84),Z7793,(R Z1074 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5329 u26 26) u86 86) u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6126,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3996 u26 26) u90 90),Z7077,(R (R Z510 u90 90) u106 106)⟩,⟨Z1274,Z4889,Z1274,Z1274⟩,⟨Z2261,(R Z5490 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6264,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4236 u84 84),Z7243,Z688⟩,⟨Z1504,Z5044,Z1504,Z1504⟩,⟨Z2478,Z5738,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6532,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z6716,(R u65 Z128 65)⟩,⟨Z864,(R Z4622 u106 106),Z7651,Z864⟩,⟨(R Z1892 u38 38),(R (R (R Z5227 u26 26) u84 84) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6024,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R Z6925 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1091 24),(R Z4781 u84 84),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2133 u106 106),(R Z5359 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6163,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),Z4064,Z7139,(R u79 Z556 79)⟩,⟨Z1369,(R (R Z4930 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2319,(R (R Z5518 u26 26) u90 90),Z2319,Z2319⟩,⟨Z3197,Z6326,Z3197,Z3197⟩⟩,⟨⟨Z711,(R (R Z4288 u86 86) u106 106),(R Z7272 u104 104),Z711⟩,⟨(R Z1549 u90 90),(R Z5080 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),Z5824,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z6564,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6611,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4356,Z7349,(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R (R Z5113 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2551 49),(R Z5848 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z6768,(R u1 Z201 1)⟩,⟨Z960,Z4678,Z7728,Z960⟩,⟨(R u102 Z1969 102),(R Z5267 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),Z6067,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R Z6994 u104 104),(R u1 Z426 1)⟩,⟨(R u24 Z1184 24),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2154,(R Z5409 u86 86),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6200,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z606,Z4132,Z7186,Z606⟩,⟨Z1414,Z4962,Z1414,Z1414⟩,⟨Z2367,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z6436,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z6656,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R Z4412 u26 26) u90 90),(R Z7427 u104 104),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),Z5186,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5935,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z261,Z3696,Z6852,Z261⟩,⟨(R u24 Z987 24),Z4718,Z7755,(R u24 Z987 24)⟩,⟨Z2022,(R Z5307 u84 84),Z2022,Z2022⟩,⟨(R u116 Z2896 116),Z6099,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z480 u26 26),Z3882,Z7043,(R Z480 u26 26)⟩,⟨(R u24 Z1200 24),Z4877,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2240,(R (R Z5429 u26 26) u90 90),Z2240,Z2240⟩,⟨(R u116 Z3112 116),Z6228,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4190 u84 84) u86 86),Z7225,(R u79 Z645 79)⟩,⟨Z1479,Z5009,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5643,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6490,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z87,Z3517,Z6686,Z87⟩,⟨(R u79 Z792 79),(R Z4486 u106 106),Z7482,(R u79 Z792 79)⟩,⟨(R u100 Z1846 100),(R Z5211 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2706 49),Z5996,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3737,Z6905,(R u15 Z308 15)⟩,⟨(R u24 Z1079 24),(R Z4761 u106 106),Z7811,(R u24 Z1079 24)⟩,⟨Z2089,(R (R (R Z5335 u26 26) u86 86) u90 90),Z2089,Z2089⟩,⟨(R u113 Z2956 113),Z6135,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4006,(R Z7111 u104 104),(R u15 Z517 15)⟩,⟨(R Z1283 u90 90),Z4897,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u100 Z2276 100),Z5497,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3163 127),Z6276,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4244 u84 84),(R Z7250 u104 104),Z692⟩,⟨Z1514,Z5054,Z1514,Z1514⟩,⟨Z2503,Z5747,Z2503,Z2503⟩,⟨(R u63 Z3273 63),Z6540,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z6729,Z141⟩,⟨(R Z888 u26 26),Z4634,Z7677,(R Z888 u26 26)⟩,⟨(R u102 Z1899 102),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,Z6030,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z365 24),Z3787,Z6941,(R u24 Z365 24)⟩,⟨Z1095,(R (R (R Z4785 u26 26) u86 86) u90 90),Z1095,Z1095⟩,⟨Z2138,(R Z5369 u86 86),Z2138,Z2138⟩,⟨(R (R Z3014 u90 90) u106 106),Z6168,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z579,Z4078,(R Z7152 u104 104),Z579⟩,⟨Z1382,(R Z4935 u84 84),Z1382,Z1382⟩,⟨Z2339,(R (R Z5531 u26 26) u90 90),Z2339,Z2339⟩,⟨Z3203,Z6336,Z3203,Z3203⟩⟩,⟨⟨Z716,(R Z4296 u86 86),(R Z7277 u104 104),Z716⟩,⟨Z1553,(R Z5085 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z6571,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,Z6624,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R (R Z4372 u26 26) u90 90),Z7357,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5140,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5855,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,Z6775,(R u1 Z213 1)⟩,⟨(R Z966 u84 84),Z4686,Z7736,(R Z966 u84 84)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5292 u84 84) u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6076 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R Z7017 u104 104),(R u65 Z440 65)⟩,⟨(R u24 Z1188 24),(R (R Z4823 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2159,(R Z5415 u86 86),Z2159,Z2159⟩,⟨(R Z3092 u52 52),(R Z6208 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z611,Z4142,Z7192,Z611⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z4971 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u102 Z2376 102),(R (R Z5574 u26 26) u90 90),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),Z6448,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z6666,(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R (R Z4419 u26 26) u90 90),Z7435,(R u15 Z763 15)⟩,⟨Z1765,(R (R (R (R Z5194 u26 26) u84 84) u86 86) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z5956,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3704,(R Z6865 u104 104),(R Z271 u38 38)⟩,⟨Z1045,Z4732,Z7765,Z1045⟩,⟨(R Z2028 u104 104),(R (R (R Z5313 u26 26) u86 86) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6104,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3976,Z7049,(R Z484 u26 26)⟩,⟨(R u24 Z1207 24),Z4881,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2245,Z5458,Z2245,Z2245⟩,⟨(R u116 Z3117 116),Z6242,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4198 u26 26) u84 84) u90 90),Z7233,(R u79 Z656 79)⟩,⟨Z1494,Z5032,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5727,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6502,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,Z6698,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4500,Z7586,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1853 100),(R Z5217 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2727 113),Z6007,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,Z6909,(R u15 Z320 15)⟩,⟨Z1083,(R (R Z4768 u84 84) u86 86),(R Z7826 u104 104),Z1083⟩,⟨Z2107,(R (R (R Z5339 u26 26) u86 86) u90 90),Z2107,Z2107⟩,⟨Z2976,(R Z6144 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4032,Z7126,(R u15 Z531 15)⟩,⟨Z1341,(R Z4905 u86 86),Z1341,Z1341⟩,⟨Z2287,Z5503,Z2287,Z2287⟩,⟨Z3175,Z6290,Z3175,Z3175⟩⟩,⟨⟨Z696,(R Z4254 u86 86),Z7255,Z696⟩,⟨(R Z1522 u26 26),(R Z5062 u84 84),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2510 49),Z5751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z6550,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3614,Z6746,(R Z164 u36 36)⟩,⟨(R (R Z915 u86 86) u90 90),Z4648,Z7696,(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1906 102),(R Z5239 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),Z6036,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z375,Z3811,(R Z6975 u104 104),Z375⟩,⟨Z1141,(R Z4795 u86 86),Z1141,Z1141⟩,⟨Z2142,(R (R Z5390 u86 86) u106 106),Z2142,Z2142⟩,⟨Z3018,Z6176,Z3018,Z3018⟩⟩,⟨⟨Z586,Z4100,Z7159,Z586⟩,⟨Z1392,(R Z4940 u86 86),Z1392,Z1392⟩,⟨Z2345,(R (R Z5539 u26 26) u90 90),Z2345,Z2345⟩,⟨Z3215,Z6348,Z3215,Z3215⟩⟩,⟨⟨Z720,(R Z4304 u86 86),Z7282,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5089,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z5832,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z6580,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z6595,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R (R Z4314 u26 26) u90 90),Z7292,(R u15 Z731 15)⟩,⟨Z1606,Z5101,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z5840 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3620,Z6753,(R u100 Z176 100)⟩,⟨Z935,(R Z4658 u106 106),Z7710,Z935⟩,⟨(R u102 Z1956 102),(R Z5260 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,Z6054,Z2790,Z2790⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3829,Z6984,(R (R Z402 u88 88) u104 104)⟩,⟨Z1171,Z4802,Z1171,Z1171⟩,⟨Z2147,(R (R Z5398 u86 86) u106 106),Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6189,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z591,Z4114,Z7173,Z591⟩,⟨Z1401,(R Z4948 u86 86),Z1401,Z1401⟩,⟨Z2352,(R (R Z5561 u26 26) u90 90),Z2352,Z2352⟩,⟨Z3221,Z6416,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R Z6632 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R (R Z4392 u26 26) u90 90),(R Z7381 u104 104),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),Z5860,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R Z6822 u104 104),(R u65 Z227 65)⟩,⟨Z973,Z4700,Z7746,Z973⟩,⟨Z1978,(R (R Z5297 u84 84) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6083,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7026,(R u65 Z450 65)⟩,⟨(R u24 Z1193 24),(R Z4852 u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2214,(R (R Z5420 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u116 Z3099 116),Z6215,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z616,Z4168,Z7197,Z616⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4977 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u102 Z2388 102),(R (R Z5581 u26 26) u90 90),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3250 127),Z6464,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z6671,(R u65 Z64 65)⟩,⟨(R u79 Z785 79),(R Z4444 u106 106),Z7442,(R u79 Z785 79)⟩,⟨(R Z1788 u36 36),(R (R Z5202 u84 84) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z5964,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3718,Z6884,(R u102 Z282 102)⟩,⟨(R Z1070 u86 86),Z4740,Z7783,(R Z1070 u86 86)⟩,⟨Z2050,(R Z5326 u86 86),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z6119,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3988 u86 86),Z7062,(R Z507 u106 106)⟩,⟨(R Z1259 u26 26),(R Z4886 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2254,Z5463,Z2254,Z2254⟩,⟨(R u63 Z3136 63),Z6254,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,(R (R Z4226 u84 84) u106 106),Z7240,Z669⟩,⟨Z1500,(R Z5040 u106 106),Z1500,Z1500⟩,⟨Z2475,(R Z5734 u106 106),Z2475,Z2475⟩,⟨(R u63 Z3266 63),Z6518,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z6712,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4538,Z7646,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2739 113),Z6015,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,Z6915,(R u79 Z340 79)⟩,⟨(R u24 Z1088 24),(R (R Z4777 u84 84) u106 106),Z7842,(R u24 Z1088 24)⟩,⟨Z2128,(R Z5349 u86 86),Z2128,Z2128⟩,⟨(R Z2989 u26 26),Z6154,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4054 u84 84),Z7132,(R u79 Z550 79)⟩,⟨Z1363,(R Z4924 u84 84),Z1363,Z1363⟩,⟨Z2312,(R (R Z5509 u26 26) u90 90),Z2312,Z2312⟩,⟨Z3194,Z6310,Z3194,Z3194⟩⟩,⟨⟨Z706,(R Z4266 u86 86),Z7267,Z706⟩,⟨Z1542,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2524 49),(R Z5821 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z6556,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z6604 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z737 15),(R Z4344 u106 106),(R Z7336 u104 104),(R u15 Z737 15)⟩,⟨Z1644,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1644,Z1644⟩,⟨(R u49 Z2548 49),(R Z5844 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,Z6760,(R Z188 u84 84)⟩,⟨Z940,(R Z4668 u106 106),Z7721,Z940⟩,⟨(R u102 Z1960 102),(R Z5264 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2801 u86 86),Z6063,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z406,Z3848,Z6988,Z406⟩,⟨(R Z1179 u88 88),Z4812,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R (R Z5402 u86 86) u106 106),Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6195,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z601,(R Z4124 u84 84),(R Z7181 u104 104),Z601⟩,⟨Z1411,(R (R Z4952 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2360,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2360,Z2360⟩,⟨Z3225,Z6430,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z6652 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R (R Z4404 u26 26) u90 90),Z7391,(R u79 Z755 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5178,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2619 u52 52),Z5869,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z3690,(R Z6841 u104 104),(R u65 Z238 65)⟩,⟨(R u24 Z981 24),Z4712,(R Z7752 u104 104),(R u24 Z981 24)⟩,⟨Z2001,(R Z5301 u84 84),Z2001,Z2001⟩,⟨(R u24 Z2875 24),Z6094,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z460,Z3879,Z7038,Z460⟩,⟨(R u24 Z1197 24),Z4857,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2236,(R (R Z5426 u26 26) u90 90),Z2236,Z2236⟩,⟨Z3109,Z6220,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),Z4180,Z7215,(R u15 Z622 15)⟩,⟨Z1470,(R Z5005 u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R (R Z5585 u26 26) u90 90),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),Z6476,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z6676,(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4468,(R Z7469 u104 104),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),(R (R Z5207 u84 84) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z5984,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3729,Z6901,(R u102 Z291 102)⟩,⟨Z1075,(R Z4752 u86 86),Z7803,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5332 u26 26) u86 86) u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6130,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4000,Z7080,(R (R Z511 u90 90) u106 106)⟩,⟨Z1277,Z4890,Z1277,Z1277⟩,⟨(R Z2264 u36 36),(R Z5491 u106 106),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3153 127),Z6270,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4238 u84 84),Z7244,Z689⟩,⟨Z1508,Z5045,Z1508,Z1508⟩,⟨Z2479,Z5739,Z2479,Z2479⟩,⟨(R u63 Z3270 63),Z6536,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z6719,(R u65 Z129 65)⟩,⟨(R Z885 u26 26),(R Z4624 u106 106),Z7666,(R Z885 u26 26)⟩,⟨(R Z1893 u38 38),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,Z6026,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3765,Z6930,(R u79 Z346 79)⟩,⟨(R u24 Z1092 24),(R Z4782 u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2134 u106 106),(R Z5360 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,Z6164,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4068 u26 26) u90 90),Z7144,(R u79 Z557 79)⟩,⟨Z1371,(R Z4931 u84 84),Z1371,Z1371⟩,⟨Z2326,(R (R Z5519 u26 26) u90 90),Z2326,Z2326⟩,⟨Z3198,Z6328,Z3198,Z3198⟩⟩,⟨⟨Z712,(R Z4290 u86 86),(R Z7273 u104 104),Z712⟩,⟨(R Z1550 u86 86),(R (R Z5081 u86 86) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z5825,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z6566,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6612,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4360,Z7351,(R u79 Z743 79)⟩,⟨Z1655,(R (R Z5114 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5849 u106 106),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,Z6769,(R u1 Z206 1)⟩,⟨Z961,Z4680,Z7729,Z961⟩,⟨(R u102 Z1970 102),(R (R Z5285 u84 84) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),Z6068,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z429,Z3859,Z7000,Z429⟩,⟨(R u24 Z1185 24),(R (R Z4820 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2155,(R Z5412 u86 86),Z2155,Z2155⟩,⟨Z3068,Z6202,Z3068,Z3068⟩⟩,⟨⟨Z607,(R (R Z4134 u26 26) u90 90),Z7189,Z607⟩,⟨Z1426,Z4964,Z1426,Z1426⟩,⟨(R Z2369 u38 38),(R (R (R Z5571 u26 26) u90 90) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),Z6442,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z6658,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z4414 u26 26) u90 90),Z7429,(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),Z5187,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5947,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z268,Z3697,Z6859,Z268⟩,⟨(R Z994 u52 52),Z4720,Z7758,(R Z994 u52 52)⟩,⟨(R Z2024 u104 104),(R Z5308 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6100,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z481,Z3883,(R Z7046 u104 104),Z481⟩,⟨(R u24 Z1201 24),Z4878,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2241,(R (R Z5430 u26 26) u90 90),Z2241,Z2241⟩,⟨Z3113,Z6230,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4191 u84 84) u86 86),Z7227,(R u79 Z646 79)⟩,⟨Z1480,Z5010,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5655,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6492,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z6687,Z88⟩,⟨(R u79 Z793 79),(R Z4488 u106 106),Z7485,(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5214 u84 84),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2707 49),Z5999,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,Z6906,(R u15 Z309 15)⟩,⟨(R u24 Z1080 24),Z4763,Z7814,(R u24 Z1080 24)⟩,⟨Z2090,(R (R (R Z5336 u26 26) u86 86) u90 90),Z2090,Z2090⟩,⟨(R u113 Z2958 113),Z6136,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,Z7112,(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),Z4900,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u100 Z2277 100),Z5499,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3164 127),Z6278,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4246 u84 84),Z7251,Z693⟩,⟨Z1515,(R (R Z5057 u84 84) u86 86),Z1515,Z1515⟩,⟨(R Z2504 u104 104),Z5748,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6544 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z147,Z3596,Z6731,Z147⟩,⟨(R Z889 u26 26),Z4636,Z7680,(R Z889 u26 26)⟩,⟨(R u102 Z1900 102),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2775,Z6032,Z2775,Z2775⟩⟩,⟨⟨Z366,Z3791,Z6944,Z366⟩,⟨Z1096,(R Z4787 u86 86),Z1096,Z1096⟩,⟨Z2139,(R Z5370 u86 86),Z2139,Z2139⟩,⟨(R (R Z3015 u90 90) u106 106),Z6170,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z580,Z4092,(R Z7153 u104 104),Z580⟩,⟨Z1388,(R Z4937 u86 86),Z1388,Z1388⟩,⟨Z2342,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2342,Z2342⟩,⟨Z3211,Z6342,Z3211,Z3211⟩⟩,⟨⟨Z717,(R Z4298 u86 86),Z7278,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z5829,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z6572,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,Z6625,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R (R Z4374 u26 26) u90 90),Z7361,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5143,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z5856,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z218,Z3651,Z6777,Z218⟩,⟨(R Z967 u84 84),Z4688,Z7737,(R Z967 u84 84)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5293 u84 84) u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6078,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R Z7018 u104 104),(R u65 Z441 65)⟩,⟨(R u24 Z1189 24),(R (R Z4824 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2189,(R Z5416 u86 86),Z2189,Z2189⟩,⟨Z3094,Z6210,Z3094,Z3094⟩⟩,⟨⟨Z612,Z4144,Z7193,Z612⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4972 u26 26) u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2377,(R (R Z5575 u26 26) u90 90),Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z6452,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z6667,(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R (R Z4420 u26 26) u90 90),Z7436,(R u15 Z764 15)⟩,⟨Z1782,(R (R Z5196 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z5959,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3706,(R Z6868 u104 104),(R Z272 u38 38)⟩,⟨Z1046,Z4733,Z7775,Z1046⟩,⟨Z2029,(R Z5316 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6106,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3978,Z7051,(R Z485 u26 26)⟩,⟨Z1235,Z4882,Z1235,Z1235⟩,⟨Z2246,Z5459,Z2246,Z2246⟩,⟨Z3120,Z6244,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4200 u26 26) u84 84) u90 90),Z7236,(R u79 Z657 79)⟩,⟨Z1495,Z5034,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5728,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6504,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3551,Z6699,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4504,(R Z7616 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5218 u84 84),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2731 113),Z6008,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3756,(R Z6910 u104 104),(R u79 Z328 79)⟩,⟨Z1084,(R Z4769 u84 84),(R Z7829 u104 104),Z1084⟩,⟨Z2108,(R Z5341 u86 86),Z2108,Z2108⟩,⟨Z2977,Z6146,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z539 79),Z4036,Z7127,(R u79 Z539 79)⟩,⟨Z1343,Z4918,Z1343,Z1343⟩,⟨(R u100 Z2288 100),Z5504,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3177,Z6292,Z3177,Z3177⟩⟩,⟨⟨Z697,(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7258 u104 104),Z697⟩,⟨(R Z1525 u26 26),(R (R Z5066 u84 84) u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2511 49),(R Z5817 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z6551,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3615,Z6747,(R Z165 u36 36)⟩,⟨Z917,(R Z4650 u106 106),Z7700,Z917⟩,⟨(R u102 Z1907 102),(R Z5244 u84 84),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2779 u38 38),Z6042,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z380,Z3813,Z6977,Z380⟩,⟨Z1142,(R Z4796 u86 86),Z1142,Z1142⟩,⟨Z2143,(R Z5391 u86 86),Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z6182,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z587,Z4104,Z7162,Z587⟩,⟨Z1393,(R Z4941 u86 86),Z1393,Z1393⟩,⟨Z2347,(R (R Z5540 u26 26) u90 90),Z2347,Z2347⟩,⟨Z3217,Z6402,Z3217,Z3217⟩⟩,⟨⟨Z721,(R Z4306 u86 86),Z7283,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5091,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z5833,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z6582,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z6597,(R u1 Z6 1)⟩,⟨(R u15 Z732 15),(R (R Z4316 u26 26) u90 90),Z7296,(R u15 Z732 15)⟩,⟨(R u24 Z1617 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2541,(R Z5841 u106 106),Z2541,Z2541⟩⟩,⟨⟨(R u100 Z180 100),Z3632,Z6754,(R u100 Z180 100)⟩,⟨Z936,(R Z4660 u106 106),Z7711,Z936⟩,⟨(R u102 Z1957 102),(R (R Z5261 u84 84) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),Z6056,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3830,(R Z6985 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1174,(R Z4806 u106 106),Z1174,Z1174⟩,⟨Z2148,(R (R Z5399 u86 86) u106 106),Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6190,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z593,Z4116,Z7176,Z593⟩,⟨Z1402,(R Z4949 u86 86),Z1402,Z1402⟩,⟨Z2354,(R (R Z5562 u26 26) u90 90),Z2354,Z2354⟩,⟨Z3222,Z6420,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R Z6634 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4394 u26 26) u90 90) u106 106),(R Z7382 u104 104),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z5863,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z6824,(R u65 Z232 65)⟩,⟨(R u24 Z975 24),Z4704,Z7747,(R u24 Z975 24)⟩,⟨Z1980,(R Z5298 u84 84),Z1980,Z1980⟩,⟨(R u127 Z2852 127),Z6084,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7027,(R u65 Z452 65)⟩,⟨(R u24 Z1194 24),Z4853,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2217,(R (R Z5423 u26 26) u90 90),Z2217,Z2217⟩,⟨(R u116 Z3105 116),Z6216,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z617,Z4172,Z7198,Z617⟩,⟨Z1447,(R (R Z4978 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u102 Z2389 102),(R (R Z5582 u26 26) u90 90),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),(R Z6468 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z6672,(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4452,(R Z7446 u104 104),(R u79 Z786 79)⟩,⟨(R Z1789 u36 36),(R (R Z5204 u84 84) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2684 116),Z5966,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z284,Z3719,Z6889,Z284⟩,⟨(R Z1071 u86 86),Z4743,Z7786,(R Z1071 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5327 u26 26) u86 86) u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z6123,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3992,Z7063,(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1260 u26 26),(R Z4887 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2255,(R Z5488 u106 106),Z2255,Z2255⟩,⟨(R u63 Z3140 63),Z6256,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R (R Z4228 u84 84) u106 106),(R Z7241 u104 104),Z671⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨Z2476,(R Z5735 u106 106),Z2476,Z2476⟩,⟨(R u63 Z3267 63),Z6520,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,Z6713,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4542,Z7647,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5223 u26 26) u84 84) u90 90),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2743 113),Z6016,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,Z6916,(R u79 Z341 79)⟩,⟨(R u24 Z1089 24),(R Z4778 u84 84),Z7845,(R u24 Z1089 24)⟩,⟨(R Z2130 u106 106),(R Z5350 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2990 u26 26),Z6155,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4058 u86 86),Z7133,(R u79 Z551 79)⟩,⟨Z1364,(R Z4926 u84 84),Z1364,Z1364⟩,⟨Z2317,(R (R Z5510 u26 26) u90 90),Z2317,Z2317⟩,⟨Z3195,Z6312,Z3195,Z3195⟩⟩,⟨⟨Z707,(R Z4270 u86 86),Z7270,Z707⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5076 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R Z5822 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z6562,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z6608,(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4348,Z7338,(R u15 Z739 15)⟩,⟨Z1645,(R (R Z5110 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2549 49),(R Z5846 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3639,Z6762,Z194⟩,⟨Z941,(R Z4672 u106 106),Z7722,Z941⟩,⟨(R u102 Z1967 102),(R Z5265 u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,Z6064,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3849,Z6990,(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R (R Z4815 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,(R Z5404 u86 86),Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6196,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z602,(R Z4126 u86 86),Z7183,Z602⟩,⟨Z1412,Z4955,Z1412,Z1412⟩,⟨Z2361,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2361,Z2361⟩,⟨Z3226,Z6432,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6654,(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R (R Z4408 u26 26) u90 90),Z7393,(R u79 Z757 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5179,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5879,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,Z6842,(R u65 Z239 65)⟩,⟨(R u24 Z982 24),Z4714,(R Z7753 u104 104),(R u24 Z982 24)⟩,⟨Z2002,(R Z5303 u84 84),Z2002,Z2002⟩,⟨(R Z2880 u52 52),Z6096,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z466,Z3880,Z7041,Z466⟩,⟨(R u24 Z1198 24),Z4858,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2237,(R (R Z5427 u26 26) u90 90),Z2237,Z2237⟩,⟨Z3110,Z6226,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z631 15),Z4184,Z7216,(R u15 Z631 15)⟩,⟨Z1471,Z5006,Z1471,Z1471⟩,⟨Z2401,(R (R Z5586 u26 26) u90 90),Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6486,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z6682,(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4470,(R Z7472 u104 104),(R u79 Z790 79)⟩,⟨Z1808,(R (R (R Z5208 u26 26) u84 84) u90 90),Z1808,Z1808⟩,⟨(R u116 (R Z2695 u84 84) 116),Z5990,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3733,Z6902,(R Z294 u86 86)⟩,⟨(R u24 Z1077 24),(R (R Z4754 u26 26) u90 90),Z7804,(R u24 Z1077 24)⟩,⟨Z2083,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6132,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4002,Z7081,Z512⟩,⟨Z1280,Z4891,Z1280,Z1280⟩,⟨(R u100 Z2273 100),(R Z5493 u106 106),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3154 127),Z6272,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4240 u84 84),Z7246,Z690⟩,⟨Z1509,Z5051,Z1509,Z1509⟩,⟨(R Z2501 u104 104),Z5740,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3271 63),Z6538,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z6720,(R u65 Z130 65)⟩,⟨(R Z886 u26 26),Z4628,(R Z7668 u104 104),(R Z886 u26 26)⟩,⟨(R Z1894 u38 38),(R (R (R Z5229 u26 26) u84 84) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2757,Z6027,Z2757,Z2757⟩⟩,⟨⟨Z349,Z3773,Z6935,Z349⟩,⟨Z1093,(R Z4783 u84 84),Z1093,Z1093⟩,⟨Z2135,(R Z5365 u86 86),Z2135,Z2135⟩,⟨(R Z3012 u106 106),Z6166,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z562,Z4072,Z7146,Z562⟩,⟨Z1375,(R Z4933 u84 84),Z1375,Z1375⟩,⟨Z2329,(R (R Z5520 u26 26) u90 90),Z2329,Z2329⟩,⟨Z3200,Z6330,Z3200,Z3200⟩⟩,⟨⟨Z714,(R Z4292 u86 86),(R Z7274 u104 104),Z714⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5083 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z5826,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z6567,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6616,(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4364,(R Z7355 u104 104),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z5133,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5850 u106 106),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R Z6772 u104 104),(R u1 Z207 1)⟩,⟨(R Z964 u84 84),Z4682,Z7732,(R Z964 u84 84)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5288 u84 84),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6071,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7008,(R u65 Z434 65)⟩,⟨(R u24 Z1186 24),(R (R Z4821 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2156,(R Z5413 u86 86),Z2156,Z2156⟩,⟨Z3071,Z6203,Z3071,Z3071⟩⟩,⟨⟨Z608,(R (R Z4136 u26 26) u90 90),Z7190,Z608⟩,⟨Z1427,(R (R Z4966 u26 26) u90 90),Z1427,Z1427⟩,⟨(R Z2370 u38 38),(R (R Z5572 u26 26) u90 90),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),Z6444,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z6659,(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R (R Z4416 u26 26) u90 90),Z7432,(R u15 Z761 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5189,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2632 113),Z5954,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3701,(R Z6863 u104 104),(R Z269 u38 38)⟩,⟨Z1025,Z4724,Z7759,Z1025⟩,⟨(R Z2025 u104 104),(R Z5310 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6102,Z2912,Z2912⟩⟩,⟨⟨(R Z482 u26 26),Z3885,Z7047,(R Z482 u26 26)⟩,⟨(R u24 Z1202 24),Z4879,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2242,Z5456,Z2242,Z2242⟩,⟨(R u116 Z3114 116),Z6231,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4194 u84 84),Z7228,(R u79 Z647 79)⟩,⟨Z1481,Z5030,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5659,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6494,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z6688,(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z4492,Z7488,(R u79 Z794 79)⟩,⟨(R u100 Z1848 100),(R (R Z5215 u84 84) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2717 49),Z6000,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3741,Z6907,(R u15 Z315 15)⟩,⟨Z1081,Z4764,(R Z7818 u104 104),Z1081⟩,⟨Z2096,(R (R (R Z5337 u26 26) u86 86) u90 90),Z2096,Z2096⟩,⟨Z2961,Z6138,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),(R Z4024 u106 106),Z7116,(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),Z4902,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u100 Z2285 100),Z5500,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3165 127),Z6280,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R Z4250 u84 84),Z7252,Z694⟩,⟨Z1516,(R Z5058 u84 84),Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z5749,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3291 127),Z6547,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z158,Z3602,Z6738,Z158⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4640,(R Z7690 u104 104),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u102 Z1901 102),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),Z6034,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3792,Z6960,(R u24 Z369 24)⟩,⟨Z1129,(R Z4788 u86 86),Z1129,Z1129⟩,⟨Z2140,(R Z5371 u86 86),Z2140,Z2140⟩,⟨(R (R Z3016 u90 90) u106 106),Z6172,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z581,(R Z4096 u106 106),(R Z7157 u104 104),Z581⟩,⟨Z1389,(R (R (R Z4938 u26 26) u86 86) u90 90),Z1389,Z1389⟩,⟨Z2343,(R (R Z5537 u26 26) u90 90),Z2343,Z2343⟩,⟨Z3212,Z6344,Z3212,Z3212⟩⟩,⟨⟨Z718,(R Z4300 u86 86),Z7279,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z5830,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6576 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z6626,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R (R Z4376 u26 26) u90 90),(R Z7370 u104 104),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),Z5857,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z6782,(R u65 Z221 65)⟩,⟨Z969,Z4692,Z7740,Z969⟩,⟨(R u102 Z1975 102),(R (R Z5294 u84 84) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),Z6079,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R Z7020 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1190 24),(R (R Z4825 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2191,(R Z5417 u86 86),Z2191,Z2191⟩,⟨(R Z3095 u52 52),Z6211,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z613,Z4146,Z7194,Z613⟩,⟨(R Z1443 u90 90),(R (R Z4973 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2378,(R (R Z5577 u26 26) u90 90),Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6454,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z6668,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4424,(R Z7437 u104 104),(R u15 Z765 15)⟩,⟨Z1783,(R (R Z5197 u84 84) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z5960,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3710,Z6873,(R Z273 u38 38)⟩,⟨Z1048,(R Z4734 u84 84),(R Z7777 u104 104),Z1048⟩,⟨Z2038,(R (R Z5320 u86 86) u106 106),Z2038,Z2038⟩,⟨(R u49 Z2927 49),Z6107,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z486,Z3980,Z7052,Z486⟩,⟨Z1247,(R Z4883 u106 106),Z1247,Z1247⟩,⟨Z2248,Z5460,Z2248,Z2248⟩,⟨Z3124,Z6246,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R Z4208 u84 84),Z7237,(R u79 Z658 79)⟩,⟨Z1496,(R Z5036 u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5729,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6508 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z6700,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,Z7629,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5219 u84 84),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u113 Z2732 113),Z6010,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3758,Z6911,(R u79 Z331 79)⟩,⟨Z1085,(R (R (R Z4770 u26 26) u84 84) u90 90),Z7833,Z1085⟩,⟨Z2121,(R (R Z5345 u86 86) u106 106),Z2121,Z2121⟩,⟨Z2979,Z6148,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z543 79),Z4040,Z7128,(R u79 Z543 79)⟩,⟨Z1355,(R (R Z4921 u84 84) u86 86),Z1355,Z1355⟩,⟨(R Z2291 u106 106),Z5505,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3182,Z6298,Z3182,Z3182⟩⟩,⟨⟨Z702,(R (R (R Z4260 u26 26) u86 86) u90 90),Z7260,Z702⟩,⟨Z1529,(R Z5070 u84 84),Z1529,Z1529⟩,⟨(R u49 Z2514 49),(R Z5818 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),Z6552,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3616,Z6748,(R Z166 u36 36)⟩,⟨Z922,(R Z4652 u106 106),Z7703,Z922⟩,⟨Z1911,(R Z5247 u84 84),Z1911,Z1911⟩,⟨Z2781,Z6044,Z2781,Z2781⟩⟩,⟨⟨Z390,Z3816,Z6980,Z390⟩,⟨Z1155,(R Z4797 u86 86),Z1155,Z1155⟩,⟨Z2144,(R Z5393 u86 86),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6184,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z588,Z4106,Z7165,Z588⟩,⟨Z1394,(R Z4944 u86 86),Z1394,Z1394⟩,⟨Z2348,(R (R Z5541 u26 26) u90 90),Z2348,Z2348⟩,⟨Z3218,Z6404,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z726 15),(R Z4308 u86 86),Z7285,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5095 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z5834,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z6584,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34207 ok34207)
