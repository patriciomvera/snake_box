import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 7969939303522319876164) (lf 57349)) (node (lf 221207) (lf 113261241024556) (lf 221207) (lf 221207)) (node (lf 6241738821) (lf 972870984376451114) (lf 6241738821) (lf 6241738821)) (node (lf 9224444023324234301610) (lf 8707691942095406694412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 10994736874783114616842) (lf 118760074371160) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7852498965) (lf 1098986069003329604) (lf 7852498965) (lf 7852498965)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 9150359758868735950864) (lf 9731940489) (lf 9731940489)) (node (lf 16443187379) (lf 1004413776973873164) (lf 16443187379) (lf 16443187379)) (node (lf 6510321755) (lf 1062970465587028060) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812360920) (lf 945863679390810148) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107210772) (lf 8265069172313467502620) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532061) (lf 122606955348004) (lf 1532061) (lf 1532061)) (node (lf 7047258181) (lf 7969903241739952013320) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 9002839868166017318962) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 8560199086184591867974) (lf 4630585349)) (node (lf 1564823) (lf 9150449847353957941294) (lf 1564823) (lf 1564823)) (node (lf 13893197967) (lf 990896933328093234) (lf 13893197967) (lf 13893197967)) (node (lf 1080994218402152620) (lf 7748542315054057996300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624369291) (lf 3178857) (lf 13624369291) (lf 13624369291)) (node (lf 1351139264859242508) (lf 860288693024784392) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9076798002144061571270) (lf 1098987168514752575) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 7453376399873705295892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 1098955282677489676) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 6789032397843495747592) (lf 8389369885) (lf 8389369885)) (node (lf 16980598971) (lf 1098993765584617508) (lf 16980598971) (lf 16980598971))) (node (node (lf 119309428007049) (lf 1425454) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 118760074313764) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 666609713080860684) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 8560235103986494619698) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 8117513259410799607882) (lf 1543577607)) (node (lf 10805813393) (lf 117660629778496) (lf 10805813393) (lf 10805813393)) (node (lf 6107619411) (lf 972878680487878712) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 8707854071681992327180) (lf 16040911055) (lf 16040911055))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1004421473286946824) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987498008) (lf 1062972121162809418) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781943) (lf 8117540251321749930004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 123155503644696) (lf 10537312403) (lf 10537312403)) (node (lf 1405158271937331224) (lf 1004403881905946644) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843423) (lf 8707529810309797806088) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 8707691956389057855526) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 1687630) (lf 14698111123) (lf 14698111123)) (node (lf 1867973) (lf 860288695038050342) (lf 1867973) (lf 1867973)) (node (lf 66528037642343) (lf 828739301008506892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 9002893914660080746552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 8560280157574954451026) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 123159932829786) (lf 56628540137479) (lf 56628540137479)) (node (lf 7852466259) (lf 945863686705791044) (lf 7852466259) (lf 7852466259)) (node (lf 16175177961) (lf 1098959680723779604) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 83572547584016) (lf 11745222791) (lf 11745222791)) (node (lf 131954281660588) (lf 105012755988492) (lf 131954281660588) (lf 131954281660588)) (node (lf 138003542139091) (lf 1098993765584724050) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 972870983906312228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 6715389547731715719196) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1004421474092253204) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 7231952413996934955016) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 8117396148228301717546) (lf 1007711) (lf 1007711))) (node (node (lf 10537361549) (lf 6862972516317008347180) (lf 10537361549) (lf 10537361549)) (node (lf 126457663250566) (lf 1044940128051331110) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449976939) (lf 6789167508031340363788) (lf 7449976939) (lf 7449976939)) (node (lf 3293461) (lf 8707836081472738623544) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1161938600137375748) (lf 3162407) (lf 9002956971651933814852) (lf 1161938600137375748)) (node (lf 778255) (lf 131952938975276) (lf 778255) (lf 778255)) (node (lf 6241738765) (lf 1062972119015325738) (lf 6241738765) (lf 6241738765)) (node (lf 68727060930605) (lf 7748515293456293724172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 1004379691844468744) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 945864779774967878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 7748461254658811691028) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187981) (lf 113259361976336) (lf 1187981) (lf 1187981)) (node (lf 1515669) (lf 972882532268441612) (lf 1515669) (lf 1515669)) (node (lf 8389369947) (lf 1099000919389798492) (lf 8389369947) (lf 8389369947)) (node (lf 9445854497302006923448) (lf 1062957271447273508) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 95669054717996) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581213) (lf 122607894986788) (lf 1581213) (lf 1581213)) (node (lf 7315693605) (lf 7969939270536971042824) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 7969876243231931924530) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 8560235114981610897478) (lf 2483200005)) (node (lf 8191210140627507527822) (lf 136351119769646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1062972119552196658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8707773006888699510796) (lf 1957999) (lf 1957999))) (node (node (lf 1140957195) (lf 3244397) (lf 1140957195) (lf 1140957195)) (node (lf 11611234445) (lf 1004410478170505224) (lf 11611234445) (lf 11611234445)) (node (lf 9076798001593970114710) (lf 945866978798223434) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 8560181044298291658772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 131951596797976) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 81370236092436) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 7969624018563054534664) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 1098997064119549988) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822186296669536392) (lf 117659958689846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564855) (lf 120952655151140) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 9002983983354093436978) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 8707836091368343273546) (lf 2617434119)) (node (lf 15100813465) (lf 136352327729216) (lf 15100813465) (lf 15100813465)) (node (lf 63228026216531) (lf 990896933730746424) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 9003074034455920082956) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 1044940126038065160) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930329) (lf 972892981051457618) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440393833) (lf 8560280123490093989908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 8265069170114444247064) (lf 10537312389) (lf 10537312389)) (node (lf 12416639129) (lf 891817739512496148) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 882780298319003656) (lf 1843297) (lf 1843297)) (node (lf 17249050869) (lf 8707755006783841157158) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (node (lf 15302434948) (lf 1004410480183771174) (lf 15302434948) (lf 15302434948)) (node (lf 1621361843598311524) (lf 945832893064970252) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326217) (lf 9002902921859335503928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9003056058540317540434) (lf 9739988966106397196292)) (node (lf 1324114369164140550) (lf 138553498501216) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6241804309) (lf 972885278027612228) (lf 6241804309) (lf 6241804309)) (node (lf 17248952553) (lf 6567806583544469602324) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 85771570872336) (lf 1187857) (lf 1187857)) (node (lf 131954281644176) (lf 1004393985764278284) (lf 131954281644176) (lf 131954281644176)) (node (lf 138003542139035) (lf 1004423677678944344) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 882803388063301668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7896026202252887867526) (lf 8264925057125391384604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824091) (lf 1044916484390248468) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 8117396129536604045320) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 8707746001783609655338) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 6863008545114027376684) (lf 121506840682645) (lf 121506840682645)) (node (lf 6107553867) (lf 1098983323579875366) (lf 6107553867) (lf 6107553867)) (node (lf 7449960491) (lf 8117333081340843999244) (lf 7449960491) (lf 7449960491)) (node (lf 3391773) (lf 9003002001051137835064) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9002983993249698086980) (lf 1138823)) (node (lf 1319055) (lf 8043708252224643252268) (lf 1319055) (lf 1319055)) (node (lf 7315431437) (lf 882803388063408178) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091627) (lf 8707745985290935238668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981860438154) (lf 105012487553032) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311441748119) (lf 1004421477447696454) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 8707691946493453205524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 134152768077972) (lf 990868890211549196) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389402717) (lf 1099005865245966440) (lf 8389402717) (lf 8389402717)) (node (lf 8389615723) (lf 972888576092618788) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520954912905) (lf 1409068) (lf 88520954912905) (lf 88520954912905)) (node (lf 1417373) (lf 108864469516324) (lf 1417373) (lf 1417373)) (node (lf 15906709733) (lf 8117540244724680163336) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 7453376416366379712562) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8707836089169320017990) (lf 10000343173)) (node (lf 6509830173) (lf 105565330604086) (lf 6509830173) (lf 6509830173)) (node (lf 16175079569) (lf 1099000916571226162) (lf 16175079569) (lf 16175079569)) (node (lf 7449927727) (lf 8560235083095773691916) (lf 7449927727) (lf 7449927727))) (node (node (lf 3020038157) (lf 3482023) (lf 3020038157) (lf 3020038157)) (node (lf 1941677) (lf 909832137216704520) (lf 1941677) (lf 1941677)) (node (lf 5973401625) (lf 1004421477716131914) (lf 5973401625) (lf 5973401625)) (node (lf 7986667575) (lf 8117477200926966628372) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 7084333434206809341976) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1004393986301149204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 9002641686692668473352) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558125) (lf 1099005860212703268) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 105565599039546) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320504) (lf 129749620613156) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15638257831) (lf 7969660049559096819724) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 9003074055346641010738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 9003002010946742485066) (lf 10134560903)) (node (lf 160535408902181) (lf 123159127523406) (lf 160535408902181) (lf 160535408902181)) (node (lf 120410953375891) (lf 1098983324787834936) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 882786895388770324) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (node (lf 12953444497) (lf 1062972116733624328) (lf 12953444497) (lf 12953444497)) (node (lf 136354006220952) (lf 990907373118521426) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926621122665) (lf 9003056024455457079316) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 94568469331996) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 909832138022010900) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 1098953083654012936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 8707836071577133973542) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 136353804124246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1468229558850871302) (lf 945860936248999974) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136905372803301) (lf 1062926485121433612) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 8707773031077955321912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188963496839159812) (lf 3293523) (lf 9003002018643323879512) (lf 1188963496839159812)) (node (lf 126456052433063) (lf 8265105228598277226574) (lf 126456052433063) (lf 126456052433063)) (node (lf 6241853509) (lf 1004423676336767044) (lf 6241853509) (lf 6241853509)) (node (lf 7852679251) (lf 7231925398996240449556) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224988445433233416) (lf 123154966773776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1378164162030911539) (lf 882810539720867852) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 138003407790235) (lf 1062968266563772504) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 1098976173398310948) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18143619751945) (lf 105563585773596) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 1062954525352886292) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 7748515291257270468616) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8707836073776157229098) (lf 2056439) (lf 2056439))) (node (node (lf 10537312397) (lf 9150404810258172526636) (lf 10537312397) (lf 10537312397)) (node (lf 129207314800843) (lf 882810541734133802) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 9002812825677532119052) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 7453376426261984362564) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1089541) (lf 3506477) (lf 8707908145663846449220) (lf 1089541)) (node (lf 1269903) (lf 9150593961442522431532) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 891817741525762098) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091565) (lf 8117459182130410602508) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3195235) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 747672311309844488) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164807) (lf 1044943972181205062) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389599349) (lf 7969876226739257507860) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258023) (lf 1044957718492545036) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 1099008066416705644) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 1098989367538040868) (lf 8255135803) (lf 8255135803))) (node (node (lf 119309428007061) (lf 131952938975276) (lf 119309428007061) (lf 119309428007061)) (node (lf 1135012671697289372) (lf 122609103093796) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15906676933) (lf 9003001974662858768392) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 7748542335944778924082) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9003002008747719229510) (lf 13221666949)) (node (lf 4362346513) (lf 117660227125306) (lf 4362346513) (lf 4362346513)) (node (lf 131956429406352) (lf 1004411580903374904) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194319) (lf 8560262104693537964044) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049483) (lf 3342709) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 945830694914506760) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967257) (lf 1044946171204460618) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 7969939277134040809492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946361877) (lf 8265006119719660945432) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558553) (lf 860285395295158292) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 7453151213295266594824) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 9002812839971183280166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 123158187999296) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 134155384815652) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 9002677717688710758412) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 7969876246530466807864) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8117540285406610391122) (lf 13355835527)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 133055538421906) (lf 1004411581708681284) (lf 133055538421906) (lf 133055538421906)) (node (lf 16175194349) (lf 972858889278357524) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 16174817453) (lf 1099000913752653832) (lf 16174817453) (lf 16174817453)) (node (lf 67626072694811) (lf 1062964973599031378) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528305946681) (lf 828755793682972708) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268893319) (lf 1277980) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 945837291984273428) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304993) (lf 7453286321284087955464) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 7231925411090868355114) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164982626875768844) (lf 138553498501216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118211393151111) (lf 1004421475300212774) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093924) (lf 7305658327697637818380) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490065) (lf 8560235107285029503032) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79174032212100) (lf 3490135) (lf 9003056064037875679324) (lf 79174032212100)) (node (lf 1400875) (lf 122605479125012) (lf 1400875) (lf 1400875)) (node (lf 5973254165) (lf 1062957277017636932) (lf 5973254165) (lf 5973254165)) (node (lf 8255332435) (lf 7969795161945964691476) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956877) (lf 6715389541134645952528) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 891789698409218060) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 1099000919121363032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 990893079265738788) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 48932092846101) (lf 119857237147676) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581243) (lf 1099000914557960212) (lf 1581243) (lf 1581243)) (node (lf 133056612319460) (lf 9002893888271801679880) (lf 133056612319460) (lf 133056612319460)) (node (lf 2023647) (lf 9003056036550084984874) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 7600923344060025405484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119860593516682) (lf 1004411579963850794) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040943787) (lf 7748461250260765179916) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 8117477227315245695044) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 8117513256112264724548) (lf 90119)) (node (lf 221199) (lf 117659287601196) (lf 221199) (lf 221199)) (node (lf 7315480645) (lf 990896932791222314) (lf 7315480645) (lf 7315480645)) (node (lf 1941613) (lf 9002839847275296391180) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 10994736881380184383498) (lf 134153237332063) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7852302357) (lf 1099000917779185732) (lf 7852302357) (lf 7852302357)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 95667175669776) (lf 9731940489) (lf 9731940489)) (node (lf 1466517) (lf 945860934504169484) (lf 1466517) (lf 1466517)) (node (lf 68725987057755) (lf 1062972122370768988) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 972885277557686308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84628054252200188107210760) (lf 8043744272225569259548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2072763) (lf 105015306240036) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 8560199052099731406856) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 7305793456577180106802) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 8707773038774536716358) (lf 1409392645)) (node (lf 1826967) (lf 113261375242286) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 990889780932476978) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399415980) (lf 7969903243938975268876) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 1417387) (lf 1004403881100640264) (lf 1417387) (lf 1417387)) (node (lf 8191327264458147414166) (lf 1098987173548294214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 7748524305053594992660) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1098983321835044876) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 7231754255613330292744) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 990910671452045348) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 102266795671606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516143) (lf 118753631862820) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 6124985642184786214924) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 9002956961756329164850) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 8560235117180634153034) (lf 2617319431)) (node (lf 15100813469) (lf 119859653066816) (lf 15100813469) (lf 15100813469)) (node (lf 7718232147) (lf 972882535221231672) (lf 7718232147) (lf 7718232147)) (node (lf 16040911023) (lf 9003001976861882023948) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3539321) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452175) (lf 990896930509520904) (lf 11745452175) (lf 11745452175)) (node (lf 136904298930391) (lf 1098989372571549770) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 8560262109091584475156) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405189058732695606) (lf 882810540257738772) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827035) (lf 9002677715489687502856) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 7305793449980110340134) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 1753174) (lf 14698111115) (lf 14698111115)) (node (lf 1613956) (lf 1004403883113906214) (lf 1613956) (lf 1613956)) (node (lf 13282196226605860044900) (lf 882782497342259212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 7969885253729721565240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3440975) (lf 8707854110164899299410) (lf 1122313)) (node (lf 1324087980348203014) (lf 136354072559706) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5973368853) (lf 945863680263340100) (lf 5973368853) (lf 5973368853)) (node (lf 16175177961) (lf 8560036929110215540756) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706439) (lf 7084234350616960499728) (lf 13892706439) (lf 13892706439)) (node (lf 131953073684624) (lf 76972189581324) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733439131) (lf 1099000918718709842) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554777) (lf 990885382684229668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159239) (lf 7084324429206577840156) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909018) (lf 990896931314827284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 7453313342881852227592) (lf 876645) (lf 876645)) (node (lf 909407) (lf 8707691958588081111082) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 7084333445201925619756) (lf 121506572230797) (lf 121506572230797)) (node (lf 126458200121478) (lf 1044926379995160614) (lf 126458200121478) (lf 126458200121478)) (node (lf 8255283307) (lf 7231889365801174908940) (lf 8255283307) (lf 8255283307)) (node (lf 3424537) (lf 9002983986652628320312) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8117540277710028996676) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 136350985551916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 1098983323848310826) (lf 7315480589) (lf 7315480589)) (node (lf 7584194605) (lf 7969876222341210996748) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 129204361715851) (lf 860268901815189512) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215052822) (lf 1004418178912763974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 7969822183543728963604) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 117657408552976) (lf 10805715081) (lf 10805715081)) (node (lf 2007225) (lf 972854491702034444) (lf 2007225) (lf 2007225)) (node (lf 8389369947) (lf 1062977068226936936) (lf 8389369947) (lf 8389369947)) (node (lf 9445854496202495295672) (lf 1098986069003108388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101715094462601) (lf 100067101294636) (lf 101715094462601) (lf 101715094462601)) (node (lf 2072769) (lf 107764957872164) (lf 2072769) (lf 2072769)) (node (lf 7852564549) (lf 8117513223126915891208) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 8117450195821876772914) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 9002956972751445442630) (lf 4630683653)) (node (lf 2214830105) (lf 138550143057966) (lf 2214830105) (lf 2214830105)) (node (lf 16175079631) (lf 1098976173398417458) (lf 16175079631) (lf 16175079631)) (node (lf 7584211023) (lf 9002920912068589207564) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957189) (lf 3285391) (lf 1140957189) (lf 1140957189)) (node (lf 15906218155) (lf 891817738707189768) (lf 15906218155) (lf 15906218155)) (node (lf 1777753) (lf 1004418179181199434) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8707754996888236507156) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 122605478903828) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295962) (lf 8117197971152999383048) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846119099) (lf 1062970465587003428) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161576584) (lf 123157516910646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564847) (lf 127556167467044) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 7305577262904345001996) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 8560280139982768406578) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 9002983996548232970314) (lf 4764917767)) (node (lf 15100813457) (lf 138551351017536) (lf 15100813457) (lf 15100813457)) (node (lf 63227757748243) (lf 990893079467360312) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 765693303332306964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907479523460) (lf 3416479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 1044909887320743944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354476007638) (lf 972892974609006674) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393785) (lf 8707854076080038838292) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 702645114753925252) (lf 8265105198911463276568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622839) (lf 891794096455729172) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695256) (lf 909801896485879816) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224653533) (lf 8560199068592405823526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 2031736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 891817740720455718) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098150) (lf 972854491231846412) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178765) (lf 7969903268128231079992) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188959098322862084) (lf 3162451) (lf 9003074072938827055186) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 136355548954736) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852417093) (lf 1004421477313478724) (lf 7852417093) (lf 7852417093)) (node (lf 1974505) (lf 6789167512429386874900) (lf 1974505) (lf 1974505))) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 860280996711710732) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1044953873624399960) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775325369) (lf 909824986230177828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1253401) (lf 7084369465202851627036) (lf 1253401) (lf 1253401)) (node (lf 12550758555) (lf 1044940126843371540) (lf 12550758555) (lf 12550758555)) (node (lf 1594336947366314084) (lf 8707691939896383438856) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2105583) (lf 8707755008982864412714) (lf 2105583) (lf 2105583))) (node (node (lf 10805813389) (lf 7084369473998944649260) (lf 10805813389) (lf 10805813389)) (node (lf 7181295691) (lf 1098969576328912934) (lf 7181295691) (lf 7181295691)) (node (lf 8255266859) (lf 8560054939110678544396) (lf 8255266859) (lf 8255266859)) (node (lf 3473693) (lf 8707908139066776682552) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8560280149878373056580) (lf 1204359)) (node (lf 1564833) (lf 8265069181109560524844) (lf 1564833) (lf 1564833)) (node (lf 7315628045) (lf 882810542271004722) (lf 7315628045) (lf 7315628045)) (node (lf 132507057873069) (lf 9002893890470824935436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 74773166325768) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 135804250415303) (lf 990900782491205702) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 9002839851673342902292) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1004423672578670604) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1099005860212703327) (lf 6510321693) (lf 6510321693)) (node (lf 8389615707) (lf 990902974870536228) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394325) (lf 117659287601196) (lf 119307817394325) (lf 119307817394325)) (node (lf 2072749) (lf 122608834625572) (lf 2072749) (lf 2072749)) (node (lf 16443580645) (lf 8707836055084459556872) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 7748524321546269409330) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 9002983994349209714758) (lf 13221568645)) (node (lf 2214797329) (lf 9298023804341949300790) (lf 2214797329) (lf 2214797329)) (node (lf 16107962574) (lf 882810542673657912) (lf 16107962574) (lf 16107962574)) (node (lf 7449731119) (lf 8707809035685718540300) (lf 7449731119) (lf 7449731119))) (node (node (lf 3020136461) (lf 3506545) (lf 3020136461) (lf 3020136461)) (node (lf 15906218125) (lf 909801897895477256) (lf 15906218125) (lf 15906218125)) (node (lf 66526963769431) (lf 990902975072010314) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130803) (lf 8560199058696801173524) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 95667712540696) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 860280997248581652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 666607514057605128) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619420) (lf 1099008059235991588) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 1523770) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 129757338239012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 8117234002149041668108) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 8707908148962381332554) (lf 11208302727)) (node (lf 1315106069726666756) (lf 136353267253326) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 133055538446547) (lf 1099000916973879352) (lf 133055538446547) (lf 133055538446547)) (node (lf 1657395039200723052) (lf 891794094777729044) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 16174817455) (lf 1098953083654234120) (lf 16174817455) (lf 16174817455)) (node (lf 1117015867454570648) (lf 1004423677276291154) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 70926621122617) (lf 9003074038853966594068) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838659603) (lf 95667980976156) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 909808494965243924) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450662432) (lf 8707610875103090622472) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980549869) (lf 8707908129171172032550) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164982626875818004) (lf 138552827412566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1468229559387742214) (lf 945847187588923430) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1117024664621465828) (lf 1098955282677268492) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 9002920936257845018680) (lf 3375377) (lf 3375377)))) (node (node (node (lf 84122371432583) (lf 3342675) (lf 8707908156658962727000) (lf 84122371432583)) (node (lf 126455515504774) (lf 8265123247394833252438) (lf 126455515504774) (lf 126455515504774)) (node (lf 7852499033) (lf 1044942878508122180) (lf 7852499033) (lf 7852499033)) (node (lf 7852679219) (lf 7305712375291212873748) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 131951059927056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1378164161762451474) (lf 882782499154460684) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675210) (lf 1062972122102333528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 882806686598234148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31338296188949) (lf 8265006121918684200988) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109995) (lf 1062930883168428052) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 7969876220142187741192) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 9002983978956046925866) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 7084387488397454164012) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 882798991828877354) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 8707755023276515573828) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 872488965) (lf 3359023) (lf 9003056050843736145988) (lf 872488965)) (node (lf 1564827) (lf 9298167914032467279916) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1004411580500721714) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 8560181039900245147660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 1004393985495842824) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211661586583) (lf 1062958376529264710) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681444) (lf 8117450179329202356244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570224147) (lf 7895909108658213191704) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1062954524816015372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1024093) (lf 5460866824533992112136) (lf 1024093) (lf 1024093)) (node (lf 16980599027) (lf 972892974139195428) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 136350985551916) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 115461539381284) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 7969903264829696196658) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 882786900221427845) (lf 3375425) (lf 9003056051943247773766) (lf 882786900221427845)) (node (lf 6509830161) (lf 123157785346106) (lf 6509830161) (lf 6509830161)) (node (lf 131956429406352) (lf 945860937456959544) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194287) (lf 8707836057283482812428) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 1004418174752014344) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288921) (lf 1044957722653294666) (lf 6510288921) (lf 6510288921)) (node (lf 16577880279) (lf 8117513229723985657876) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 113259898847256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 801722103908155412) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 7969660047360073564168) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 7231952430489609371686) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 131954281152576) (lf 10537361547) (lf 10537361547)) (node (lf 1581217) (lf 860280998456541222) (lf 1581217) (lf 1581217)) (node (lf 15503777959) (lf 747674506507878412) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 8117450199120411656248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 8560262143176444936274) (lf 11208417415)) (node (lf 30239724199943) (lf 131955757547606) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089990970954113170) (lf 909834889686761540) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16175194345) (lf 990873288056274964) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 16174653585) (lf 860268902083624972) (lf 16174653585) (lf 16174653585)) (node (lf 104576584825608357357961242) (lf 1062964968028889170) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 882798990016725028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282175639) (lf 123155772080156) (lf 12282175639) (lf 12282175639)) (node (lf 1116998273120780440) (lf 1004418175557320724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821465) (lf 7748434226463977652232) (lf 17248821465) (lf 17248821465)) (node (lf 1056879) (lf 9002812842170206535722) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 136355548954736) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044231) (lf 990896932522786854) (lf 127008023044231) (lf 127008023044231)) (node (lf 136355549880550) (lf 7969741114352389636108) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522833) (lf 9002956965054864048184) (lf 3522833) (lf 3522833)))) (node (node (node (lf 83572078723204) (lf 3539287) (lf 9003074078436385194076) (lf 83572078723204)) (node (lf 32438747504683) (lf 12818571300) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852466197) (lf 1062957271447494724) (lf 7852466197) (lf 7852466197)) (node (lf 8255332403) (lf 8117369114535909539860) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956873) (lf 7084324422609508073488) (lf 9731956873) (lf 9731956873)) (node (lf 16308953267) (lf 1004411577950584844) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 1044956072647655516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 1062950674377408548) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188937) (lf 123155772080156) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953542813) (lf 105014500835364) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 7453376393276635529224) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 9003074050948594499626) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 8265006130714777223212) (lf 270363) (lf 270363)) (node (lf 128656686538890) (lf 909832139498405930) (lf 128656686538890) (lf 128656686538890)) (node (lf 16846250187) (lf 7969822179145682452492) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 8560199085085080240196) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8560235113882099269700) (lf 155655)) (node (lf 778267) (lf 119858310889516) (lf 778267) (lf 778267)) (node (lf 5033730061) (lf 1044940128319766570) (lf 5033730061) (lf 5033730061)) (node (lf 7584194667) (lf 7305793435686459179020) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 860264503768612872) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 909835989198389318) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 100065222246416) (lf 10805715085) (lf 10805715085)) (node (lf 2007219) (lf 945832893937762316) (lf 2007219) (lf 2007219)) (node (lf 53332555816989) (lf 1098999268176199772) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812229816) (lf 990899676335603748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84122774184073) (lf 8265105201110486532124) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980074669) (lf 122607492284452) (lf 16980074669) (lf 16980074669)) (node (lf 7852630117) (lf 8707773004689676255240) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 7453367409167124955186) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 9002920943954426413126) (lf 2483134469)) (node (lf 1564815) (lf 123156980039726) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 1044940128856637490) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 8117477196528920117260) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 882810539452432392) (lf 11611234445) (lf 11611234445)) (node (lf 9076798002144061571222) (lf 1098987168514957382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 7969885233938512265236) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094675) (lf 1245208) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1098955282677751820) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 7305541231908302716936) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 1044953867785797668) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969714099905612644488) (lf 105565330604086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581247) (lf 122610042732580) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 6272559594774731063308) (lf 7449927719) (lf 7449927719)) (node (lf 17248952545) (lf 8117540267814424346674) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 8117540281008563880010) (lf 4764803079)) (node (lf 10805780625) (lf 123158187999296) (lf 10805780625) (lf 10805780625)) (node (lf 5839151123) (lf 972878680957845560) (lf 5839151123) (lf 5839151123)) (node (lf 16040714415) (lf 8707908114877520871436) (lf 16040714415) (lf 16040714415))) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 990866691188293640) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509721) (lf 1098989367538212938) (lf 123709622509721) (lf 123709622509721)) (node (lf 9150697582724241866934) (lf 8707836061681529323540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 136349643374616) (lf 10537345173) (lf 10537345173)) (node (lf 1405189058262908952) (lf 882786897200971796) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827031) (lf 765686706262540296) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 7969876236634862157862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 1785946) (lf 14698373275) (lf 14698373275)) (node (lf 15302434948) (lf 882810541465698342) (lf 15302434948) (lf 15302434948)) (node (lf 13282196226605860044900) (lf 891789696731217932) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260681) (lf 8117459206319666413624) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 9003002015344788996178) (lf 13745036271623)) (node (lf 1324114369164197927) (lf 131956428636256) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6241804357) (lf 1004418178778546244) (lf 6241804357) (lf 6241804357)) (node (lf 17248952557) (lf 8707610881700160389140) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 83572547584016) (lf 13892968591) (lf 13892968591)) (node (lf 1080969475363537040) (lf 122604942032908) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 138003542139083) (lf 990910678095855704) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 1044928579017981988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 94568469331996) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957843482) (lf 990873288258060308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 7748461248061741924360) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 9002839863767970807850) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345243) (lf 95669054717996) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865442438) (lf 1062954526560845862) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315742795) (lf 7305676342096147333132) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 8560280143281303289912) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 8560262135479863541828) (lf 1138821)) (node (lf 1319067) (lf 138550008840236) (lf 1319067) (lf 1319067)) (node (lf 7315628101) (lf 1098971775352168490) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 8117450174931155845132) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (node (lf 837765199746654346) (lf 666607518017028104) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311441748167) (lf 972886383981690950) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 8117396136133673811988) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 119856431841296) (lf 1187977) (lf 1187977)) (node (lf 16443187349) (lf 1004421473555382284) (lf 16443187349) (lf 16443187349)) (node (lf 6241869853) (lf 1062977062656868447) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 1062958370958917668) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 102266124582956) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953428125) (lf 107758515421220) (lf 12953428125) (lf 12953428125)) (node (lf 7852564517) (lf 8707809033486695284744) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 8560172053591711318066) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8117540278809540624454) (lf 4630814725)) (node (lf 2214830097) (lf 9298167915131978907694) (lf 2214830097) (lf 2214830097)) (node (lf 15101190289) (lf 1098983324385181746) (lf 15101190289) (lf 15101190289)) (node (lf 7584210991) (lf 7969939272735994298380) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 891787499385962504) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510288983) (lf 972888583004946506) (lf 6510288983) (lf 6510288983)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 860278798225293332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155868) (lf 8559919828922833928200) (lf 123160135155868) (lf 123160135155868)) (node (lf 9298289549712696230074) (lf 1098999263142838308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822190145161560200) (lf 136351656640566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 127550328922148) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 7453151215494289850380) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 9003001997752602951730) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 8560280153176907939914) (lf 4765048839)) (node (lf 15101075617) (lf 117661569302606) (lf 15101075617) (lf 15101075617)) (node (lf 63228026183699) (lf 1044940129259290680) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926084186217) (lf 801722100888141844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 11745468561) (lf 1062954524547579912) (lf 11745468561) (lf 11745468561)) (node (lf 123159866687640) (lf 1004421478253002834) (lf 123159866687640) (lf 123159866687640)) (node (lf 66528440295513) (lf 9003001981259928535060) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 9150548914451132366872) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1004411578487455764) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517664) (lf 972852292208590856) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050861) (lf 8707809049979369701414) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143888187405) (lf 2064508) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387799623) (lf 1004411579695415334) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1621361844068098148) (lf 990868890009763852) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3244301) (lf 8117477220718175928376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496369373188) (lf 3195219) (lf 8560280160873489334360) (lf 1188963496369373188)) (node (lf 127005875298439) (lf 138554572243056) (lf 127005875298439) (lf 127005875298439)) (node (lf 5570600981) (lf 990899682979577924) (lf 5570600981) (lf 5570600981)) (node (lf 2105585) (lf 8707628896098669903892) (lf 2105585) (lf 2105585))) (node (node (lf 18143082815497) (lf 105562780467216) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439284424723) (lf 860285394758287372) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410684874907) (lf 1044953867785855064) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 945853783786012708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13745439023113) (lf 8264961085922410414108) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856939) (lf 1044916484390510612) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 8707809052178392956970) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 100067101294636) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829174300683) (lf 1099000915765919782) (lf 58829174300683) (lf 58829174300683)) (node (lf 7181262891) (lf 9002776796880513089548) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 9003056044246666379320) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 8707854102468317904964) (lf 1204363)) (node (lf 1826977) (lf 8265105209906579554348) (lf 1826977) (lf 1826977)) (node (lf 1495245658788495372) (lf 882803389875388466) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 139104396091621) (lf 7453376395475658784780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 122604673597448) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441649815) (lf 990900776048754758) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867123) (lf 7453367392674450538516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 85772107743256) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 1044940126306500620) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 1099008064269221996) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 1044946171204288548) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 119858310889516) (lf 101715094446217) (lf 101715094446217)) (node (lf 2072733) (lf 111063492804644) (lf 2072733) (lf 2072733)) (node (lf 15638241477) (lf 9002983960264349253640) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 8117459203021131530290) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 8560280150977884684358) (lf 10000375941)) (node (lf 4362346521) (lf 105565599039546) (lf 4362346521) (lf 4362346521)) (node (lf 15034073232) (lf 882806688410271800) (lf 15034073232) (lf 15034073232)) (node (lf 16175194347) (lf 9002956940865608237068) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 1004413776705437704) (lf 15906218125) (lf 15906218125)) (node (lf 53332287348761) (lf 1004423676739420234) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 8707773011286746021908) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1004396185324437524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295900) (lf 6789068426640514777096) (lf 138553499295900) (lf 138553499295900)) (node (lf 14020102025499227553884) (lf 8707628905994274553894) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644179) (lf 136351925076026) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320480) (lf 134153237332004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 7453367412465659838520) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 9003056054142271029322) (lf 13355786375)) (node (lf 160535408844804) (lf 138552290541646) (lf 160535408844804) (lf 160535408844804)) (node (lf 119861130453138) (lf 891820491177246788) (lf 119861130453138) (lf 119861130453138)) (node (lf 1657395039200723048) (lf 909808493555646484) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 16174669969) (lf 1098983321566609416) (lf 16174669969) (lf 16174669969)) (node (lf 136354476007576) (lf 1044950575089516626) (lf 136354476007576) (lf 136354476007576)) (node (lf 66528306077785) (lf 765703198936973348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 100066027552796) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 1004413777510744084) (lf 16711688377) (lf 16711688377)) (node (lf 15101305049) (lf 8707628889501600137224) (lf 15101305049) (lf 15101305049)) (node (lf 16980549853) (lf 9003056034351061729318) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875817996) (lf 131956428636256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736550504854511622) (lf 1004418176765280294) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621465828) (lf 6272640659568023879692) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 7969939296925250109496) (lf 3408145) (lf 3408145)))) (node (node (node (lf 684626317392527492) (lf 3408215) (lf 9003074076237361938520) (lf 684626317392527492)) (node (lf 126456052375686) (lf 9150593984532266614870) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241853461) (lf 1044942872669577284) (lf 6241853461) (lf 6241853461)) (node (lf 7986896979) (lf 7453286327881157722132) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784712) (lf 136349106503696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1378164162030886930) (lf 1004410478438940684) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8191345281055680184474) (lf 1098997069152944216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 945857082320945188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31337759285257) (lf 113260167282716) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 1062972117538930708) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 8117450172732132589576) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8707854088174666743850) (lf 2056383) (lf 2056383))) (node (node (lf 14832345237) (lf 102266124582956) (lf 14832345237) (lf 14832345237)) (node (lf 129206509461643) (lf 1004410480452206634) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 7305739392490930634764) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 7748542345840383574084) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1409359877) (lf 3457327) (lf 9003074065242245660740) (lf 1409359877)) (node (lf 1826971) (lf 7084369475098456277038) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 972882534818578482) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416036) (lf 8707754992490189996044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 860280996443275272) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164759) (lf 1062958370959122502) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 8707745989688981749780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 8264843990133075312664) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 1062926485121916940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761885) (lf 630578717038575624) (lf 761885) (lf 761885)) (node (lf 16980599019) (lf 990907372917112868) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307817394313) (lf 138550008840236) (lf 119307817394313) (lf 119307817394313)) (node (lf 532543) (lf 115455096930340) (lf 532543) (lf 532543)) (node (lf 1099008067021611204) (lf 9003056017858387312648) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050849) (lf 8560199075189475590194) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3408193) (lf 9003074066341757288518) (lf 1105927)) (node (lf 6510092321) (lf 131953878499386) (lf 6510092321) (lf 6510092321)) (node (lf 16107962512) (lf 945857083193573432) (lf 16107962512) (lf 16107962512)) (node (lf 16040943823) (lf 9002983962463372509196) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852366) (lf 972882532000006152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120901657) (lf 1062960575552520266) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 8707809040083765051412) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136281) (lf 860288693830090772) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 8117233999950018412552) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 7969822193439333613606) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550643867) (lf 136352327729216) (lf 12550643867) (lf 12550643867)) (node (lf 2105537) (lf 860285396503117862) (lf 2105537) (lf 2105537)) (node (lf 9076870068535266164902) (lf 765688905285795852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8707836095766389784658) (lf 13355901063)) (node (lf 56628540203047) (lf 136353804124246) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241853523) (lf 909834883244310596) (lf 6241853523) (lf 6241853523)) (node (lf 16175194345) (lf 1044916484390027284) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 16174817425) (lf 666609717040283660) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357895706) (lf 1062972121699680338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 891806189405683748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 136349911810076) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 972882532805312532) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 8117369107938839773192) (lf 15101272225) (lf 15101272225)) (node (lf 1056863) (lf 7231952432688632627242) (lf 1056863) (lf 1056863))) (node (node (lf 10537361557) (lf 138554572243056) (lf 10537361557) (lf 10537361557)) (node (lf 126458200178887) (lf 990883183862710310) (lf 126458200178887) (lf 126458200178887)) (node (lf 136355549880548) (lf 8560036924712169029644) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391763) (lf 8117540271112959230008) (lf 3391763) (lf 3391763)))) (node (node (node (lf 83572548509830) (lf 3293529) (lf 9003074085033454960744) (lf 83572548509830)) (node (lf 32438613270539) (lf 105014501302310) (lf 32438613270539) (lf 32438613270539)) (node (lf 7852499013) (lf 1062972120760156228) (lf 7852499013) (lf 7852499013)) (node (lf 7718199347) (lf 8560090972305744085012) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187983) (lf 94567664025616) (lf 1187983) (lf 1187983)) (node (lf 1089973376620322962) (lf 909832137485139980) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 1044956066809110620) (lf 1810525) (lf 1810525)) (node (lf 141303956054201) (lf 1098979471933243428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233353) (lf 136349911810076) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980123835) (lf 122606686879780) (lf 16980123835) (lf 16980123835)) (node (lf 7315726437) (lf 8707754990291166740488) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 7231952437086679138354) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 8855301941074556616748) (lf 270351) (lf 270351)) (node (lf 128657491845258) (lf 1004418177033715754) (lf 128657491845258) (lf 128657491845258)) (node (lf 16846250155) (lf 8117396131735627300876) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 8707773037675025088580) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 8707809066472044118084) (lf 155659)) (node (lf 188431) (lf 123156845821996) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 1062954526829281322) (lf 7315628107) (lf 7315628107)) (node (lf 8389533805) (lf 7453367388276404027404) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 129204361732267) (lf 630578720997998600) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587207) (lf 909835982755938374) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 7453313349478921994260) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 105562780467216) (lf 10805715085) (lf 10805715085)) (node (lf 16443138197) (lf 1004418175020449804) (lf 16443138197) (lf 16443138197)) (node (lf 761947) (lf 1098999263142862940) (lf 761947) (lf 761947)) (node (lf 9187586568371679461560) (lf 1044942872669356068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094462613) (lf 8265123215508996046876) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581229) (lf 105015708942372) (lf 1581229) (lf 1581229)) (node (lf 7315693637) (lf 9002920909869565952008) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 7748515314347014651954) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 7969939304621831503942) (lf 4630618117)) (node (lf 1826959) (lf 131953073193006) (lf 1826959) (lf 1826959)) (node (lf 16040714383) (lf 1062954527366152242) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399366828) (lf 8560199054298754662412) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 882780300131205128) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061472918) (lf 1099000917913403462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 8117459186528457113620) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 105013292859412) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 7453115184498247565320) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 1062968266563715108) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822190145161576596) (lf 1490998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564859) (lf 120959097602084) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 6789068428839538032652) (lf 7986798631) (lf 7986798631)) (node (lf 17248952513) (lf 8707836078174203740210) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 8560262138778398425162) (lf 4764852231)) (node (lf 12953329817) (lf 131954281152576) (lf 12953329817) (lf 12953329817)) (node (lf 7718264915) (lf 1004421476508172344) (lf 7718264915) (lf 7718264915)) (node (lf 8855513644349823500462) (lf 9003056020057410568204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774704907479523466) (lf 3219847) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745419407) (lf 1004423672310235144) (lf 11745419407) (lf 11745419407)) (node (lf 136903762043033) (lf 1099000918181838922) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 9002983966861419020308) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 138548666662936) (lf 10268876933) (lf 10268876933)) (node (lf 1405189058732695576) (lf 891794094777950228) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827023) (lf 828737101985251336) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 7969885243834116915238) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 1835104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15302434948) (lf 882796792805621798) (lf 15302434948) (lf 15302434948)) (node (lf 1621357445551800420) (lf 909804095509135372) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293449) (lf 8707755016679445807160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 8707908153360427843666) (lf 9739988966106397196292)) (node (lf 1324114368627269638) (lf 136354475212896) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7852499027) (lf 972885284470063172) (lf 7852499027) (lf 7852499027)) (node (lf 1974509) (lf 9002758786880050085908) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 7084252365015470014480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131954281660560) (lf 860278797688422412) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733373595) (lf 990910671653404760) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 1098971775351734308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429905047) (lf 95667980976156) (lf 14429905047) (lf 14429905047)) (node (lf 12550824107) (lf 1004423673115541524) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 7969822176946659196936) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 7969876238833885413418) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 8264925065921484406828) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1062972118746890278) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7969759128750899150860) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 8707854095871248138296) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 8707836088069808390212) (lf 1204357)) (node (lf 1319063) (lf 7896134299634698403884) (lf 1319063) (lf 1319063)) (node (lf 6241689613) (lf 1099000916034355242) (lf 6241689613) (lf 6241689613)) (node (lf 110016824881924623630630956) (lf 8560172032700990390284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064430763) (lf 1004384089891045384) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 135804250415315) (lf 972886377539240006) (lf 135804250415315) (lf 135804250415315)) (node (lf 16309182643) (lf 8560117993903508357140) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 123154966773776) (lf 1319057) (lf 1319057)) (node (lf 2007189) (lf 990896930777956364) (lf 2007189) (lf 2007189)) (node (lf 794717) (lf 1062977070374420584) (lf 794717) (lf 794717)) (node (lf 8389615731) (lf 1098987168514752548) (lf 8389615731) (lf 8389615731))) (node (node (lf 119309428007063) (lf 105564659515436) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123805) (lf 122608700391460) (lf 16980123805) (lf 16980123805)) (node (lf 6778560549) (lf 9002956938666584981512) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 9002893911361545863218) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 8560262136579375169606) (lf 9463472261)) (node (lf 4362346525) (lf 7084387493895012302902) (lf 4362346525) (lf 4362346525)) (node (lf 16174932113) (lf 1098976173398679602) (lf 16174932113) (lf 16174932113)) (node (lf 7449960527) (lf 8117513225325939146764) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946296333) (lf 3457393) (lf 1946296333) (lf 1946296333)) (node (lf 1417357) (lf 1004411577682149384) (lf 1417357) (lf 1417357)) (node (lf 8120901719) (lf 972888576562495562) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 7969903248337021779988) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 747678908379611156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 8707493781512778776584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 1062977062656868388) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669792) (lf 129755190755364) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257863) (lf 7748299120674179547148) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 9003056040948131495986) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 8707854105766852788298) (lf 9597689991)) (node (lf 160531650748420) (lf 119860592590926) (lf 160531650748420) (lf 160531650748420)) (node (lf 12470512453668972421138) (lf 1062954527768805432) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13577380161132323242088) (lf 828743699055018004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (node (lf 16174669997) (lf 1062924286098661384) (lf 16174669997) (lf 16174669997)) (node (lf 1117015867454570648) (lf 990907379560972370) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440295481) (lf 8707908119275567382548) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 9150593950447406153752) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 909808493555867668) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 1062924286098178056) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050845) (lf 8560262118987189125158) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 123159664394326) (lf 51129237020685) (lf 51129237020685)) (node (lf 1468220762757849094) (lf 909832139229970470) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803303) (lf 1044912086343516172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 8560199078488010473528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188963496839159814) (lf 3227987) (lf 8707854113463434182744) (lf 1188963496839159814)) (node (lf 100067236438150) (lf 138555109113976) (lf 100067236438150) (lf 100067236438150)) (node (lf 7852417045) (lf 990899676537126980) (lf 7852417045) (lf 7852417045)) (node (lf 1990771) (lf 9002776801278559600660) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 1179664) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1378133375436873746) (lf 860288693293219852) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 138003407855771) (lf 1062968272133914712) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283609) (lf 990889780730806308) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31337759301641) (lf 9150404801462079504412) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845856923) (lf 1044957719029415956) (lf 16845856923) (lf 16845856923)) (node (lf 1925349) (lf 7453367386077380771848) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 8560262121186212380714) (lf 2105535) (lf 2105535))) (node (node (lf 14832378013) (lf 8264961094718503436332) (lf 14832378013) (lf 14832378013)) (node (lf 12175328519692063694858) (lf 860285396771553322) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040960235) (lf 7969795157547918180364) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 9003074058645175894072) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 80273610948740) (lf 3326251) (lf 9003002007648207601732) (lf 80273610948740)) (node (lf 1269911) (lf 8855446056262632734764) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1004410480989077554) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 7969885229540465754124) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 860278797419986952) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 1004423676470984774) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131123) (lf 7748515297854340235284) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570207763) (lf 7084252369413516525592) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 1044912086343999500) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 1099008059235991647) (lf 6510321693) (lf 6510321693)) (node (lf 8255332411) (lf 1062960569982205988) (lf 8255332411) (lf 8255332411))) (node (node (lf 119307280490633) (lf 123156845821996) (lf 119307280490633) (lf 119307280490633)) (node (lf 16979959965) (lf 111057050353700) (lf 16979959965) (lf 16979959965)) (node (lf 16443613413) (lf 8707854069482969071624) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 9002902918560800620594) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 8707854103567829532742) (lf 13221601413)) (node (lf 6509830169) (lf 9150449853951027707962) (lf 6509830169) (lf 6509830169)) (node (lf 16107815056) (lf 1004410481391730744) (lf 16107815056) (lf 16107815056)) (node (lf 16175194343) (lf 8117540246923703418892) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3277173) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 945860934235734024) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 1044946177043005514) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 9002920916466635718676) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893651) (lf 105563317338136) (lf 1677893651) (lf 1677893651)) (node (lf 1515577) (lf 801722101760671764) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900700) (lf 7231925408891845099558) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107389979) (lf 1572928) (lf 6107389979) (lf 6107389979)) (node (lf 1581241) (lf 134148203995172) (lf 1581241) (lf 1581241)) (node (lf 16577781959) (lf 8707529812508821061644) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 9003074068540780544074) (lf 11208351879)) (node (lf 1315106069726666756) (lf 119861129461846) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 133055269986450) (lf 891820484734795844) (lf 133055269986450) (lf 133055269986450)) (node (lf 132507192107241) (lf 945837291111481364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 12953428113) (lf 1098953083654496264) (lf 12953428113) (lf 12953428113)) (node (lf 1794139) (lf 1044950569250971730) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 1062940778772611108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 105563585773596) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 945860935041040404) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 7231925392399170682888) (lf 17248821469) (lf 17248821469)) (node (lf 16980484317) (lf 9003074048749571244070) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164980977407000588) (lf 136354475212896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023109831) (lf 972882534013272102) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582820) (lf 6789149493632830849036) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457297) (lf 8117513249515194957880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 684626317392527492) (lf 3424599) (lf 8707908158857985982556) (lf 684626317392527492)) (node (lf 1035927981531652230) (lf 9298240000213807661152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852466245) (lf 1044957722250641476) (lf 7852466245) (lf 7852466245)) (node (lf 7986896947) (lf 7748434233061047418900) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 138548129792016) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550856883) (lf 891817738975625228) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 1098997064119607384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 972878680487821348) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 48929945329673) (lf 117658213859356) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1098983322371915796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8707908131370195288106) (lf 2023663) (lf 2023663))) (node (node (lf 14832345229) (lf 105564659515436) (lf 14832345229) (lf 14832345229)) (node (lf 128657491869899) (lf 891817740988891178) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943819) (lf 7453313345080875483148) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 7969903274725300846660) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483101701) (lf 3506479) (lf 7748542346939895201862) (lf 2483101701)) (node (lf 1237135) (lf 102266258800686) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 972875382422962226) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007368016167084) (lf 9002902897670079692812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476885643) (lf 3342691) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 860285394489851912) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 1062972120894373958) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114419) (lf 9002893894868871446548) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 94568200896536) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 1062972117002059788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 6272523563778688778248) (lf 8389369885) (lf 8389369885)) (node (lf 16980599003) (lf 1062964968028782628) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428072601) (lf 105564793733166) (lf 119309428072601) (lf 119309428072601)) (node (lf 516155) (lf 122609640030244) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 9003074032256896827400) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 9002920932959310135346) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 7969939306820854759498) (lf 1006706695)) (node (lf 10805813401) (lf 136351925076026) (lf 10805813401) (lf 10805813401)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 8560280119092047478796) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 972852292678778888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769369) (lf 1062960569982378058) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876947) (lf 119856968712216) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 828743701672427540) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 8559955857719852957704) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 8117396146029278461990) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 138551351017536) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1004400584578973734) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 801717702841630732) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 8707746009480191049784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 9002984000946279481426) (lf 13356032135)) (node (lf 56628003266567) (lf 138552827412566) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973368901) (lf 1004413780731969604) (lf 5973368901) (lf 5973368901)) (node (lf 1974511) (lf 1062930883167944724) (lf 1974511) (lf 1974511))) (node (node (lf 13892706443) (lf 5756068777307456864272) (lf 13892706443) (lf 13892706443)) (node (lf 105564794618000) (lf 1004384090159480844) (lf 105564794618000) (lf 105564794618000)) (node (lf 121510733439179) (lf 1098993770618060882) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445145505848) (lf 945849385739436068) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 138548935098396) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 972858889748545556) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 9002812823478508863496) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007727) (lf 7969822195638356869162) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 138555109113976) (lf 121506572230805) (lf 121506572230805)) (node (lf 117661570228358) (lf 1004423674323501094) (lf 117661570228358) (lf 117661570228358)) (node (lf 1925227) (lf 8707610877302113878028) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 8560262128882793775160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 83572548509828) (lf 3342681) (lf 83572548509828) (lf 83572548509828)) (node (lf 32438747488267) (lf 107764958093380) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241689621) (lf 1098986074036666436) (lf 6241689621) (lf 6241689621)) (node (lf 16577896691) (lf 8707664924895688933396) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 8264916043329066860560) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515699) (lf 909804096918732812) (lf 1515699) (lf 1515699)) (node (lf 6510321755) (lf 1062970471157170268) (lf 6510321755) (lf 6510321755)) (node (lf 136904835801273) (lf 909834881834975268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48932092846089) (lf 138548935098396) (lf 48932092846089) (lf 48932092846089)) (node (lf 1532077) (lf 105014769303588) (lf 1532077) (lf 1532077)) (node (lf 7852597349) (lf 9002902895471056437256) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 7969822200036403380274) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 9150449846254446313516) (lf 778273) (lf 778273)) (node (lf 1053962173398212746) (lf 972882534281707562) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 9002920942854914785348) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208250dc60b0c0e286a0d6c1ad0b1a162480e41ad9e12161478541a98352083c0d651258266116a18dc3a1063541fe1ce907ea2470b24139512181320fe288fc1bf03760fe240dc8d51035447644587e991961fa288dc247223305740d551178e3a1c6c2bc40cb8bee191a063c0c7001a032a884c09907f5441e2fd83f70e4615e287ac20301e543c604c83fca1d31e643c0871b0bf615e2873c5910be6188286ec539047a41fc2a890d9908622464498890a1ab056c123834d03551ca61d3872921a718d43c043c580720f127bfc58304a9228e2d4804d07a5204e129880980d61f063ff88c70f811ebe08180788c37186c7ef85951f7216447f084031f9643c43d747b38206030a3d7c61b1fbe16547dc859321b23f8a30dc57b0b7e43a44098d6721ba434c7e58ef70c363cf47bf8fb90b3a43ec3d7880904aa1ffc3d987c11146439c20282b31bf53dfe2cc8fe11efe16647f088131ace186c79e80430b463bdc86e856f052e0a6c86a8f5f21ea0a443fe82b722031ebc40482669eff204c6b3861b1e7a010c2d185bf1dee43a438390dd21a63f2c7f1857b0ae2094c3fe87af1012225c1349109062619cc8838f7f05fa0e0c1bf899b0d2a2672877c045109305ac036461b9092204c6b390dd0c3616647f090d31f96102c1578dfa9093204c6b390dd0c3616647f090d310923f2a876c03707852126203840b1fba37ec084803721dd186e87688131ace3ee42df90e90b3a43748698fcb1fc61014200848308d621246fd8fdd1d163f5401a81f32202126c0a581ab0492091429a861b019543b62b690ed1093204c6b38ef721ba15ec7e1804521f61ebc42480e9222b01ac887c7c10f661ffc12a50fb8ffa0952424c8131ace3f0c02285bf21d2167442490a9082e199c21b50ed80be0f8a873c5a30086099c03590fb0b8d1c2e39087808e0f1c2c3b48706a1bb007c77b50d3a1a6204c6b3857b0ade3bdc1fd82550ffa1ebc42490eca1b315bc23e846b21ce0ff2869d0e91fc6005486c8fb921a643747ee50d99026359c04c8dfb0036028c7af90e1002a00448748fe30af615b42cc8ef71fc2179c12987fd0f5e225c2098fdd221e3f54338856b0b424362887c57121b543be0fb80caa1a7103c20090ee9027434c7f085991f72443c40950dd8ae211ac86e510f8562443c6fd840f1fba444e33391118eae188a887c00d013204047e580cb080207dc7ee510d8eae0e62885c56d07c1434e40985bf0c0643a4869859ca21317942b551078ce219cc7ea81331efd204e4098fb9220b00cc1e15103804a4392409d0e91fc6204c01891029027204c8748fe3002e4404881c4831d1544068748fe3025211ac7ea50fd805e43f287bc23f034d204e4098ef7004a37ec15788131dee009487b8dfaa1ff03040ed81e70451204e40990f4a1fb040c06248a9917622a287dc2b701d2192417150f780a2013c0058c43188e43da07fc1eb01fe030287bc101018207ac0f08228a1eb15ec12a8ef690273bdc009803d00aa3f0c87b8fb90b323f843fe87af112e204c40480531e7a168400590e91fc615ec2b88269062643d47af85e7053615ac3398f7f05fa0d7414180851bf6040487cc0c30722031287bc7fd0f5e21242d090e91fc615c41e9848508d6115c7ea50f58ade01547e185a100a63cf43fe87af101200f413382b721e70a8c14850e98b2e3f8487990e91dee166c7dc802d0af60952879c59b1f72165c7f090f188061044877cfcb013237ea874c7fd0f5e21242cd8fb90b263f7c2b790e91d16100c20684111f963f746fd81f3006a030c0818d6707f643b620b841d1f8643ae2d0804507a143a62cd8fb921d2100c7e550e98b363ee42b783fd08da11fc873cfdd09be3f52872c29f04ad438e36181670661438614c8ef6a1bf043403c50cb812a432a86ecfd521b7137c22c50d99f86435e20e83e0a1ab0a6c14f8f5f012e37ea869c00d07854346008800d00f1214e42988c50ff9433e00683c6a19b009c14c858f04a5432e008800d0126040c03b90c98322061411443c98ae20f22863c58d04ad4316361816709491f7e40188ab0fbd230637086ed0f011f963f288931181430e38f84f680ff025c060407d80fe002c03e50c18dce1be43c050bf8bfe028c1fd50bd812e0b0414850bb824a048c11450b1a162202285cc5470c8a10a2843c1db03ce02e411481230186005c0ed81e7210d20460ad834903451ef63de8810a16f203c427c887109d42d64628852a1671ebc42450b1918a2282857c8c5102542b62cc83c890ab212c42a50ab82ba08a2417c7bd105d42a62d083d090471ecc45147b78f6e208a425c7b3109521be42b88bb10dd202e463880aa14f16541e350a58b360f22851c66b0bad205640588c7102942864628808a13f223c3ebc8b10fad189e0b08165002d188e313856f0c4542760b1815f002d426e0ac8157002d426602f8274876b0e741da5097897612e44a6c4ad1299425684a845d08e23eda84acfb908ca3f52849d0931f7610147e650938812103c7da5091847e056c0d5508f837606fc1fe508da11a3f442088fb4a11b102c2028fbea11711f42328fdaa113015c843c05b0451421622f84711d75420e84190850036007c6d05085a10634cc0128d1aa107007401180291a3942068408e3b081e41ba840c411081a38da83fc23d0765) (ReplayFast.packedGroup 6 0x472c8f4c8b50ca5471e30387870a4206cc38983e90e6a471c26e48d18e6a1fbe3f788d0a3cf06dc38c83649bcf379c14f8f70a25f075489780f2a3cb084410f81a4a3c7056c19951e18b62477e0298272a3bb43fc1d051db8b6209ca8ecc5990781475e8e283b4830705440c151d58f160ed28e9d12f01dd47460df84f8a39f16ec1f151cd8562188a8e3c839119d4476118911ca36f1e1c8e39086918b1c54462862d04f622b440d8831236e0af28e5c22f2391471e445888f116e22bc8e351c98f2a0ed28e3c7350ebe194a8e2c7d91085470e3cb83b4a23b421c88e81d4a1eb1e5c87a51c18b2617628dfc8af0ca946f604c80c8916b211445a51bba362154a8dcc18d045146de1018364a36b434c03c51b3874246c644888b2a35f217c3e951ad821a01f28bbc633057d44fe2d89160a25f1f5c3f5512d90ee1222895c21f0355449e2a790ff8e6a43ee45b888aa1eb0ed486ec84311220e82869c04f00a208a2863c7b90fed35462c885d4935b43d40ea47db81e6194c3ed88b491bb004403a48db81a203d246cc78911af14642a748d59a6611bc6a848d3915e194a05ec0350179232e2c590fa919300d487f4813803e204a463ceb922ed23163c3912e917f0e7486e44db8a76136a45dc40b227d1c7638e90d2916345f44d64893873a44b2443c29f225522162f69126908f00a486340ff805e03fa2a8c02f0f5d0af61d182bc874314e42a8431d87420c7215fc3a3057d0c7e1d0831e87670e741d943b1873a0ec21d7c39d075d137629d84dc883314fc20c47f1908e1fc2422c84710891f6e42387da8417224c10547ed91261fb242ec89310b9219e44988669073224c44247d991261f62004c8390011201e41c88068fa320e43e847c990721f22412c83910491ee644387b890fb221c43e47cf910e1f3a438c88710e122be45888ae90cb22c4432481d9162207243bc8bf10ed04864658120916f232c46448839196220a419c8cb1065226646a88988f7723543dd488191aa220242fc8d510bd20c646a8830915722ac45b482d915620b242bc8bb10ad1f3645d87cc9057231c41547fb918a1fea3d6c8c50f5921ae462886a8ecb23643b2489f91ba1d9244ec8db0ec9226e46b87649133234c3b2456b913615aa44bc8990ad51fee44b856a8ff3227c2b547f7913a15aa105c7f904151fd63fb820a8fe31fec10547dd8fea082a3ddc7f1041504863ee812080131eec00447b98f7200223dac7b500111ec63d880088f5b1eb40044363873e0d8a1b2c39f06c9122629e8488891714f4245441b8a7e106a2a7c5390a9d152e29c854a8a9b14e42a6508588f242128cec5432339465e11e9196a187150c86151418a8a4502843c23b210d41fe3cb907ea24b1a3c89251ab8b12440a1e4c037079146a601b83c6a34f00e41e142cb87560b2a214c547085113ce2a184f2865f0ea4197433387520cca19ac3a906690dde1d383768953151425444a78a8a129a252c54509490cb61d4832c86630ea419844a18a8a1282251c5450945157e2a0855e89f7150c27d44f78a8613da27ac54309e913e62a184f8a3330d448cc50c58a8a4312871c3a921c5469601b90a6a34700e485247e3917e1f8a3f9c7f3041521e64498878904f22fc41351a18586026c148519f8b7216c4381519d8386430a8cdc05f0b760f92070c0e101ba005a8ccc3a90d72056c19851978a721e5c2a74eb99d72118423d84771d2d3ae675c846f08d63a6275cceb9090640028cac9b7124a0ce44d351938a2645ba8c8c22f0362074a8c7c46f200546362c885d8a31708c444a81d30fdf211c3f7516f847a45ba26dc1b70e32110426d5189848a068a8abd1571e0239442348f048aa714e42a949cf897212bc4e7518780660f1a8c2c5450a82132a8c1c5b10bb1252e25e84b9095e252a8c0c6370c6a15e28bfc3a902b60cb245ec8bf117945f68be8923067624828bec33f067a26928bdc03100e945e620184111c5545de74f901108c640228bace351b72118c71e51739d9a405c2369064a2e31a3c8b849ad935a24aa5bccb7919c611b464151718266115a8b7c5390f2e153c86c83b480ff00d4152807ea2db083410b81a2902f20e440b49ad937a0ce44d6516b842a088c0d15169825211628b3d15d22c145960098074a2c715142a084cea2c3014c13a515f8a861514229515d8b7216d43c0515b847e068a8acc12908ad455e8ab8e5708ca396a8abc47f08da3c72869c79b21a545562d0804522a717248a8c06d229f22943e3c8870f8d453612281aaa29716bc1f051498b6209c218cc5a70cee0c642b582690f7a227a8a3c5ff01460a4a8a2c5810b9138a604282829c4b38940bf81771b4d38966fd81751b61381e7038e251c1a100c7204e259c0e38942008e109c4b101c703ce291c4a103470351438ee21d9c384514182ba129289fc409080a405289ec20d042e06926ccc20d042e06aa3f0c8870fc1362e6c58d9908d635d289dc40d081e34ba89cd139090211a46c751399b1611bc6cc51378ae615d439651358ade15c439650998b764262899c5910b62445a898c62d0746033c15e512f8c5a1824329512d8f160eca843c5390f26154205ec0bd0172421c02b8016a25716242f3808522060a0485787fca253445c3cc87808df7151c2a283e48dd31ba437d8780a24f02441404821918a)) (q (ReplayFast.packedGroup 6 0x211c4cf8be894432dec1d383a5052e4a545dd829b05322f94573875703ee0e624cfcb7b0052267c9408b7b0b122f942c18be1052e1d4c50ec6630c45267e12a8b7a862f267c50e8be906164aac18b8bdb08fe4a445e24a1d862e2f6c240899e862f0c5c50e90ed1789287650e8be90906267a50ec31712c707dc1d383a50c631d544f94317862e28748ec8bc4862f28745e2899f062e2f6c2408a2117d10c5e1d28631062e258c4cf8be5143a2f145738a3717d211bc23d8bd117ae102c5e7855509be14aa956c5550a690c5e50e8bc515ce267c5bd831717c2160c318802904ae20143e38139015e01c48828a96946f267c510c30b0b36461c9554a1d95ce2874158899f08222f94207840517b62f3c3ab85f30c4a165c2418be8943b10445f2499f965a0c24187899e92630ea41d583a5143a0cf4498499f862e2f845e0876f0ef60e945f487030dae26f2318c31717c20e9c3b7877b07560e9494a8bbb0c622cb4184830f17822fa438186d7146e09ec510463196f64a545dd829915ce0a5c1d583a5255a4ad45bd8029252a2eec18b8be10b060eac1d282550ffa2084955830b05fe2fa45de863105ea09ec4cf52ab952e04d41108213074a2f040d192aa862f2dec1d583a5062e0a5c94a8bbb05364adc5f25295852e2dec95092a925290c5e1d292b917d20c5c961896387260e544b152c589be155429652c38eaa14745ed4317862e4ae45f492c1178a164c1e052c18b2611e42368bd717a21bcc95fc6830d514a4e2c9929317ae1bcc354868317a211b495ec3c117894a4e0bb847925262a5a95dc5930de61aa42ba85d8a5734a9c18b46318ce618c45de52b5822e04545e8925d17794a9e2418bc5254b16541e0525d874e0ea4853c1330d1e0bf253ec5f30c3927ce15783988c630e9c1d4866f0ce20bf40998bd0862f0c5c31882af15cd18c659692b5254e2f9218bcb2d256a2f9418b92a715cd0c5e5968035165a4ad45f292a506062ef41878be90ce62dec2c68309178229f43ba83a70ede0e6c1d483ab074a029c0f892a107322eec3978759053613f44f189f313d6258c1b0835f062e075c3f386310d3622e440390a704ae00b45e246318b1a1b4c44c82510c62497295ac3ab074a4ad414b92b78cc60b8295ac3a50562263a093c3a70752049c17e868f17a20c1c5f4846b178a4ace01c90a6a54b179c9528bbaa5630a9c95452a788222f142ca92a6a55f0eac1d2928aa55b040416f52a1874e0eac95052ab82ea248a954c3a707564812953c411078a2f12952c3a70756177c2f2829501462f3a951c5ff05294a8604b828ca53f12142468bcb253b168402283d2a53716848a25299891a456294bc48d0b5e0f8a94acbe5053e2b9a949d28f17894a462cd9186a44303a4910528f8b2a461a946c3ab074a0434945c66b05cd4a263419168a50f0ea41d5926180a609ba8f6c4b724c10e7e1cf871511311a3611c91ec8d131a3434452858e2a1cd2941c55508694a06014824ea4ff166c8d4527d849205742af8769094d49ee0699214a4f305740d25277803e163493ad10f00d949ce0e2872b09ed153e3c4854ea4e31e84382526f81aa035c00b526d8f42499a8e2d1c5076549ae0d8871506c549a63608334a4cf090c2af52658476488a931c27b06c949860a886ad0911497e29088d0a4bb201c3fc4a778c56194a50dcd6b02ee3a4250bca771436285a53bca1b0c1a29da92dd25b1fd61b6483e525b8daa1b6c7f752598972251292bc1670951413e35686dc9ff3381c45d8ff90822413a92ac131025a08a2824d0491c761014807407b806601ea840d081201548f61a981a2a40f0e9c0de8228907b055491e4833906620f28e1c5f50521234e11e91c2915b148430387870462481c46991dc8bbb226445645db8bb615b42ee49ad845a1f643f689aca4a7481c84f80f2a4a30f8c214524f82aa1ac4105882906351fd63fa80f2a49b00bc060524b808609a2924c2ab0c45491e0728436a48b17f414952438462481a389c7130e6920de41b81d2a483057c196523f82ce129a87dc15d094d153e2a790fb0e6547763c491dca47b1ac418d523b8fe221a241bc7ed106d23460d8871511a207528dbc609236d234e447875f11a548e601a80c0a46f1d7c39a5235806e42b2919c03121a6005a918d0fb0a9d48be0df8228a45b056c0d3522b8c560344914d20d0831482e84f920aa44f0ed40ea92258fda210a911c0d101e5488632482e68f6b1edc3da521f837206ec00b521d8d064562194c22906520b2a3fac7d70fe921864418860915b22b432952018f16480290dc85f0831486635d8780a42f0fa490ac63308311a263448780857b18cc15e52138b92484641187fea41f210c4488552a41b46bc079520b819e03ca904c7770595481e28c878907410d960d8871506c948162fa828ea157151485552038f160ed439a88b7916e20f2900c239016247b28ffc143027a005a8fec4c5223143d611e90f4a37746ec3295131815a44c28f5c79523d547ee10191eca3f3427c2a95131819e09ec079913110361f4a8fbc21f03451c6638c83e909b94476124855ea13b4274199441b81a6106a843c519046202b4843911d111e080c3eb80f28c2f185c2bc51f58a6a13e28f9c1b10a3208c444587e9015e07528f8c15b066147be01a80c2a3db0ed48e280f2a3d7) (ReplayFast.packedGroup 6 0x232c3ff88232536171c34b86058c0a1fea33dc3a707520eac33d92d3153e306496bc01305fa15d41384c1987520eac1374bef808a05d40364a9f965a0ea41d58c1318322e0c613826f25ae15cc01683a7075600440298295153e2fbc95c829b04a54b5e1d483ab04e14b5663f830518254b4e6888305184919ee33d8c7325a3342c96592cf88222c52966c80723554b2e1d583a502124b2615782dea58f105c1e84a838aaa10f233dc67b15064a1c5524a8395064b069438acc9507100c96192b52582179c54152c188064b0c555867d25814b0e9438ab0a5830ea41d5826f04e24a1c0088573156e0ff426f840d15852aae20192c1112e212c59683a9075609bc1389287007a00442b98aab15620fec20b90a8a5832cb41d483ab0b3e168413b805315552a0e9438a9c8cf72cb4541867b18aa2e4464d8c8d991a100c6424c8d805a2cb41d583a5256a2fdc14d8253100a20043ff87c71152208c206841119262bdc646864902120b9a646cb2d256a2fdc2f3822107521dec1d585c70b9a183c2cf86c70e5e09dc01e806d02d612f46468555099e14ac26f84a88cf719ec5c58baf08062e542d092b516fe179c96087f70cde19f45cd83a9075610342088ba715c2137c04c845907fa004c2b98276a5834ad45bf85e700421684022884f0f8e42a41e9806d082e12140b584b1081a2a5c5d08ba709be15545cd84cf0cfa1b1c3fd88a125354ae60108411080648a233dc5a1008a2cb43ba877f044a0e6c10d801f257229fc63c8f7f0cf61ff440287ff17e242cc3e38823256a0f4c036806b0b8e17242148c5b090a12dc07486490bca319c3fd84390cde19f42aa8c6109f2114a95cc01f25724af620884031efe48a62d080450ffa20143ff90b30f8e208c854806d00d6171c11980d10c9648a295cc01f0b42011495b90b307a612147bf88050ffe1f1c411806d0b9205ac25e86c719de133c2aa8cff08fe11945b8921d19b14ade00f87fd1efd4ad61d383ab254717fc051829495070e9c1cd83ab18fe328c5418bb51a2a00b433d8c0b0822100c5918cc301324a8a33dc5a1008a179c14d82530ffa20143ff90b30ff61f1c41190a907a619f433d867700da171c2e4862b23da1e3443c889c978b049c1d483ab178a15b413852ab803e3dfa94cd2110b8d4a562f387faa293002c1e34be987520e944584be58ae60fea5e2cbc5024d2f862c192131efd2f6e3e0825297af14fc069820a97a3212c3d84bcfa16642a2438c87110092f161d483ab17830f1c005826e96f71ee44024b2d87520eac2dd805f04ed2b9e1d483ab22912a5e1d483ab07ee0fe42b9801104ed0c5e2cc83c4824f0c5c5968127234e2f1251bc077144300440614127824e2f6c206840f17ca2b9c4cfc3ab074a199c159810905c91a9e91281d2824f1a9c5f08317165a4acc5e2899f152e15540938a21062e2cb43538be125662f144cf8a970aaa28dc110877b17a212a423584cb0de62fa251bc317165a45a451b84df179d288618b8b2d25662f145108b7b005a163c12b8a97100622ac3ba877b0cde2f045f48691146e2f3c26f852b0a5a1cbc0a2869b0d8e13525e0c2210ef61a0c37984a909952a5e18b8b2d04421dec5eb84a708be11dc5e8921d17d1267e5108b7b062e2cb43538be125662f14016858f04ae20143e39295007a015454b899f17822f5a4cfc317165a267c3538be114422dec9598bc5005a163c12b88031156155494c848d0cde1a0c26584cd17d21b1c0a2869b0e5e14d25e0cb7b005a0c5c596847717d20c345e092a782fe01b294ac99f0d4e2f842d78317165a4acc5e283e3091a2f5c23b8be92527164c851499f8d4e2f8418b8b2d25662f143ba821b25264a548a5841d179e13ec4cf5295862e2cb43538be125662f1494985550eea086c008929509f6107494fc66b08654a564cf8bcf083a0fe2949cbd108be2f5a4cfc317165a15548d3852d178a07cc4cf46a7862e2cb43538bd1234e2f14235830f17d14a0620e90be9797043403b46a78b7e0c5c596876f0ef61a9c1e28bc517962f5c23b8be9061a1a0c38491690d52137c3a88bcf08062f925e5ca2116f6160c18b8b2d0d4e0f145e2802d04ae1ff485981290aaa28dc5e784df22d211542bb8485091a0fdc5e58417177716841e64a37862e2cb4201840517ca2b9c0f987570a691a9e18b8b2d16f6160c510877f044a15c48ac916909be2f3c8d38bc5005a095c3fe90b30d4e2f5c94c929f08522a5c9418103133f101457346a788ee100c5f4859717c90c5e18b8be9090211ec241846f17b62f5c5e28bd1146e1ff485992a717c21a9c2b883c3220a003c54b929f08ad25be26f90f08d4f0c5c5f4848325790c5e95a8b7b00520c5c3538bdb08fe2f142cd899f100a1f8409d81cf23522b9a353cbbb12de4ad418b8b7b005228dc40287e10276072435392ac977b01541f14bbb92de28dc3ff882316f60f045e2858f08da2f44341875525821aa45f086c725362f2c246845700260f8c2cf85c892df2f5c23c8bc50673166c1e0431786162f040ba8a9725222f1423f8bdb060a2ef40bc8bd702ea2a5c18b833f067204e40b592b50752288451b87550ffa1ffc949882110462f845dd867d17a225bc3529187178a4a6c5e5848d0aaa13324b7c9f1072225ba5ddc31706160c145e08bbd06720bca51bca2116f6))) (q (q (ReplayFast.packedGroup 6 0x49c016858f11722bb456d811504ca2bac1778aef062a09543fe90a110420bcc2b3866f0cfa09a4581803d009a2bdc4b08479161125861d383ab091a0f8c22b8573002a0a52177c48306162c8a132c1150b1e00b4236847f08f2120c5818b0f16122c8c341826506162bba132c127062a09543fe90a1104242d417982ef0ad2159c132826904fe00f40268af7091a0f7c229841709ae137c1f78afc91730e9c1d288b9167211fc2418c210c6230b245cc8b914f6258423f847d08ca11c45b58b7716ae2d742c986830de61aa43a9840d16e1258645c8a7b024e0e9c1d483a5170611b423c848312c6341467d8ccf19ca164c34186f30d520e4c18583950ea6312467f8315053627a44f5896113e20d7c1178791244d258e241847908da045445c858f005a049c0fb82550ffa258c6888cdf19ea0c4497b8ad500861eb404892c519852e0e5b1896316ee11dc5ae846b16ae163c016812704aa2e6c3fe85650b3e16a485a8b49091a0f741f184170026115426b84df16a202441f74a7b94f62e0c5b18c1983ee27ca5cdc58f005a19cc235825516ae1ff43fd85df0bda25bc5a84b83824e168c2c7802d075211f45bb830b167a0c5412a87fd214220841328269000a0bbc157827b13d929ee2c7802d022a11fc24182550ffa20143ff90a10fc2208c4f981c903ee04ec682816b0616049c2d18c4925e60c545618269005e00f4517c10100ed27ce15788c2926308bc91348c38212031a45cd2dd074e0e94599847f0906300c605863183ee18c2417c1d5244a224a3fcc58f005a095a3e2c17700d91b4e42288c28d970bd441287f88b4b1e4436e88c3108a0eca1a2c7910765098e1808b8b04c62e1c184830b164e120c5da426395c2098c1d383a5068a2c9c23f92ae868b0e9c1d281f113e5098e39785a517360e54131830f1875098e1318b83024e0c5419b8bb50622162c339869b006a04a445c814b105e05ac1a245a588d611945da8755174d098e5c18127062a0ea41d28c3b04c605ac19f89310b4a0e4c5198699061e2ed22d2c3a9074a0e9c51792a113d609ec5bf4263987600d460c8baf0b0e2e0c0938a7b061e2ed4339846b08ee11f436986cb17362e845d3812903e6052c0cb8a9125be010c96a839325422dfc2f3826300ce03a40634263824e0c543df87c5214220843fd882d04c60bcc2d2834102320bc409382b907360ea41af836104f622744b0822f04154b561d383a513e54b262b7910d8aee1aa261dcb27090611fc5da8963174d30663638c3b18322c9a61dc3a7074a30ec5da847d174e07cc15a910c9877165c61d8b9b08ca2e9c3a892d50d5130ee2cb86830ea61aa2180c30118760c0492e8b9b08d62e2a957cba703ee27ca61dc30517690c06180858f0b1a0c1463f430198760c0c964830125e24abc92e846d19a94bee00880c4a5f315d42b885d8946f00bc51b52f5801e005406152f1a55e2daa180c3030602042456d4301824e0c0407492c9005a497412a88050f8e4bd4978846d02022ada978d25d25e10c06181925d02122c0c56d8aef08de0c0459152f787520e940d086ff06b54b26181925d15e231845a192c908de03a4014812718fe0c046198255100a1f1c97a810115494bd6021817500cd4b261d583a525914b562b885770566189261dc30325aa00b492e83a7075230ec5ab8adb08d62ddc34282fd001e004c1808f7f167a1ffc41192f30f5e2a2a979c1270b46088410983a9074a018c0d1917d228930ee96a848324ba30ec978c46d16054bbe007801317954b7615292a09877049c92e846d25ba337c0078013060230ec3d78ab70086232a96ad2d51efe00a4976c30316854b5657883ab074a1ffc41192ef154a4b54324810105cd4b5609385a305d6171497692d4933f267c63c52ef824e168c03187ff10462bc497785c50c92042497552ef8442084c1d483a525da31fc1838301034645f461952ed8dae0bfc61952eb87560e9417352e9801615b41e352e780d6453c2e352e5a1660f42971caf105322fc295ac5e70bca301495a8cb6a5c316842e34bc180a63362573c2710ada2f0233dc68308ad049e0938ae70cf54b7e016802115214b761d383a924ba0bf43428cdea5b7045408b8b8324ba2e6a62dc085010e2fc495a8c5a8fef213c3fb4bc58f8e2a5a33dcbc50cf631ce63985830b022e2a639cc730b1e2eaa33dcbc5024e4b6433d47dd904e1f7296cc3ab074a4b5e158866705c14b4e15881f507314b462b9861ca58f165c35485770c394b0e2b68573258318741c98620a56f4974667522182063366018819700ed32360a8904f0fcb1f940c04c258c92171a60cc46d090611fc5cd8bb5174e1a0c596c5970ea21aa2555c4df08a52a7e0168a9f04a92a5e022806c919700a40ba92748cf72cb41d583a50cf631546398b8b0b424a1c5528045003e095440287ff0f8e208c03592210b8d1a5e90885c48cf719ec59688cb0ce64b4434b8b91193632345968c9b08062aac96185e7256a2fda34bd2d10d2e2ebc54b92c0953f1ffc411929a952f16843398045256e42cc3fd83d108fa11ac20b83eb19fe336465e84df152d1a5e96885a10ce60e9c1d483ab0d2e4a1c548804504de09c40088573052a2dfc2f384030fee2e5442792c707f5232e54f88cb18492a7e54f88cb874e0ea41d592d704dd1a5e01685a104aa) (ReplayFast.packedGroup 6 0x14d4249874f0e3e1e0201fc0190af60a7c1298801115220143e387e10ffa21ac859811708de118c234856f001a0ff41fd841721d600fc08d80af027500fe2b7800d07f60ff408b846f08c611a400c811b0276019c0e481cd0396010c020803f024e150c26b857b154a107c6529033194240e43f8820b0aaa139443d85350e5e1d3c3c086ab0916113c2b48679063f183c08ec64d0c96227208dc54302d605d4552841f2066328c81c8fc90aaa139426a8e7f023502a62b7856d20fa3cc472380a91b39046e37e87808153002c8d587fd10d6428408b8019001a02a47aa80430f5a02140438f7920aa0ff426b811b056e099c2b385a9089e40ec24283e28237003487940a9801609cc15b82c1110e3de2003c56f0b822e0c7678ed11cba34fc6da8467053e46ac76487fd100a1f1c3e7840b1d660ff41fd84e709ca135c20b8db51d86119c764840b1d6621ac859867116d62dbc2aa8aa50842107c0038ea9008a17840b5806701d603b433687810106046c05487ac82371aac7648ec30aaa36d45b68b6916d62dbc08f811b088a39f410587f107aa20a444a85a90a9a398c18f8a15015e0cac4b64083823a020c3d645e189aa39fc3cf8780800f2dac5b78555087a2a9420f80e91d520114033816b099a39fc2428781089e001c73245c18b8235046998d431a3619c423084671a7634f48d587fd0ffe208c2f0840b0c0a34e22f0c56f081634e41fe83fb09ce1782302c57b154a34dc2d086048bc32a3c545857b154a10842aa8d370b42171436386d709aa34d40cfc19f031e08a22e0c5710ade15ec2b685c118da368c2f08e611d6e0a7c1fd8253082e1ff485990eb083a3ab22f0c56f0af615b42f08e5507f6105c2338e5b08c239643688417114242cc875841d1ca51b462bd8aa50aaa394c02290eb18aa214436387c9109213522f0c29f04a61ff440288010ffe1f1c3e788a910461eec2338eb108c23abc5a88b5510d642cc33885551d4a3a841f083e308461094242849509263b2c2f08649087a043c11486c90da214b40e480b5000601aa368c4d70e3e113c3c08007000a3992364c52b037e14d22f0ceb116a22d5421f86d10f021e0c2f0860f0e5e178e2958535037e13ea2f0cb5116aa2d4c5a786710aca17842f185c50d8e1b5c36446d19d622d445aa8b53169e19c43868eab0c1e15942f085c50d8e1b5c36886c98d921354743889d02d6067c41c8067045200140d784dd089d3b2e2338eb108c23abc2aa8b5116aa03a421e86490cda1e04755860f0aca171a755cb5116aa1cbc295853509d23a9e0f782289d4b0114875806b082e03a494147bb853e094c3ff8823100622ac40287cf0ffa21ac859846708c219c41fe83fb09ae105c87587bb00060014227848507c63a94753855509961b1c7558535039202d4074843d0c921732755c6c7168f1cbc34d47bb853e094c3fe90b3082e43ac26b886b08ce118433887bb0f5a113c24283e31d4a3a9c14f8253100a1f1c2aa84cd02d602a403347bb853e094c3fe90b3082e43ac2a187ff1046200445488050f9e1f1c2338461000e046c08e8445083a3a947538b4909ce1394210841f0aaa1eec0338e6502d639fc3c047bb9d4e3a942aa8b4716922d2c07480eb01da10f43dd820b0c9219b444487810a9a1aac73f8a150a6a1cbc30785650bc2178c2e286d11139285611f8229092e0e4450a4e7f89aa1adc2664e65816a019c0e4816b0a6a1e6426a4da39cbe3ad495583fb0ffa105c85990eb083a3aaa636c08708163b4c72f867125561ff44108da30aca17b47368c6d1cfe047c17a87ad06ba010c14a82c11cc931b67698e5f25561ffc411880311561ff485084671d961184762867118da319c189836705f931b67698b7516e23994636922918aa1714755864907c20f8c24a84250aaa14ac21e8535048248ba914c6d705fe3a42636ced30e5e1a6c36b8c6d1d21368e95587fd216a119c76584611d8a19c404387fb0b423aac1f084171b460fba6d5c44f1b47135c92545c18ade15ec2b68db71b4236e433884611efe119c6d887fd100620046d988ab115217046d585a10ff6179491445c1a142368c1f083e3090a170420e8dac8b83105c43590b50ce217943fd85c109ae0fbc003844e8b831554295872f0c1e170434d4da3852e0a6c6d28291056e0b046d192578b46010c133524b8aaa14ac1ca852ca44b212c1e84e298bce0a747144c6d864209d2633c5a3249531562d085c89893043c1144c3b885a0f82610c16b09992e6e0b584850d8e13425c1c46308c23b4257ec6c324ad2a962b7856d083a0f8453dc01107f527c6012801f1a4518c6318825493d7202c3ff496389be45a2177c58f04ff00b412a426584c60c041328c1315e22d0c014811505de319c13f82af117231fc4b187fd04aa16246398c7913d31bcc3a98663258d258e09390a110420bcc2b3866f0cfa09a46308043009a2a9462a802f0202123422b8961802a031245cc58d0ce60954179863190421ff213fc26315e20c046098127062a30cc13f863125ba2fc42408c6d03ee0abc2408c6d074e0eac1d283990eae31e414d898884ff0c046098127062a30cc57892dd17e20454131802904b60c2c63f858d0ce609543fe882105ea09fc3d642ef85de2bc2318c30b18fd0bbe5a183a7074a11ec63f84750c6231b2132c2630602)) (q (ReplayFast.packedGroup 6 0x171c325864d0eca207443282bf24f6011c1e844498bce021401285830a8a14dc2a1854704a61ff43ff90af0ff6208c14086790cea171c15c82bb0c9a1d944329215142211245074e2b8a82151c69c82db0869303e0218812981338ac18b4bfd966a0c5c58c85430a8e38ac1fb856f08220f140128583192231945fe87fd21c92ff62f387fb0cfa19c460b830719052cd618b8da3244e2cd46d18c091632160c2a185471c560fe41fb8bfd0022177c2b986fb17f2168491787fd0ff619c41878c0ea45f00942c190e4a4530a7c14c8c08a44f2b4c18b51fb839214b28fcc487187132ee2c1825297cf00c486f4b55993e466c5f3431796aa32ec18b51cf8bea0a4a8cbc5a30b422df65be919b1725452611e8797076643648cb4b55862e2d54205896d16e92d9e8a483de862f0c5c5b351c38a8a151c2d185a11662466c5a651bf92fa141453351b18a8a151c8bac3dd25d20f7a7aac00f078d32ae3d8884b21d50c5e7aa8317081232aa89cc19922c532ae6638b6908ce32aa828c197235940ee91d8418a073034411d91f901e932462a285470b4616845e4919b18b12f662a2854717b2466c6484ca78a8a151c5f6919b194d0c5e7aa8316a067043421d4f798c9210e218bcd0916d2334c65a8f79062e11ac6384f798816340a729c76d0ef2394c6ce4f55861e2d9a78cc5410a8a065c2664f0fa362194a767c2c104ed2d9e5b3840916a939762cd91871cba3672765c5831d93009412b4ec38a86151c8904eb18a82150c3aa852a9d5701342d483d09d5315042a38ea7821210d2752c5450a8611548af80130aea1bea732c56f0525398e2a0854303ee14b272ed16b0dee461272ac5450a8e2352729c1990e064612715c5450a86151c1fc83f7002a36ae2bb845a9b47150c2a380a30bfe0ffa6cec5410a8a13326cac3950a5535fe2a1854707f20fdc6aac00d0ade0f1a69fc2af03f134f62a2854322490af606982bc9a1f15042a181f50eaa14ba65dc5430a8231de0fa852c963334e469d8c771976199c687840b02122c6263bc5430a8e0fdc1fc8d3d0ade00341e38c769a7b150c2a3912115a62c642088d0e9a77151c2a084349a7315042a384329a6f46c432a4ca3876e0ba2650d1bf108131b645b873297072f6c0384b6f88be2c1c5b4c5450a862c825a7c68322bd2c86094845495f72bec8cd8ae890f72b4c43d896d16252b4e2a18547142b17cc1fb496d8a82150c3ab852a91ab01541ef487b8802103c58048498f121cda294c79d0a52499a41cc521015e08b43c391fb244d20a615a80c68fe3017c8e747bb8f3e1c22385c79b0e151ed62c086db0b911e0e92a84568da30d241a584d28d5701341334631853e211a302c2991aa917061b39146888f001c1e044458eae17d4155862486e717d4310431f8582470a0e5c57504e905c63338620823b0ac4312411b8be60fea054c291011f15cc139408b8bfe0ff2032d21104a5012e0b584ce800f00dc01980390032003c006800b087e15ec2b7859b0b321654003846308de045c054803f1b3e44e446a8ad715b234c45698d9515aa0a7c8d587fd100a200485987e10f9e22a403285690ace19d422186790aaa102c6c383fd07f6139420e841f082e35fc1ea80030096011c04581c9039a072c29a820b0e5e0c7a045c13b016a05ac07485e1087901968d587ff10461ff443581170aaa102c6c383fd07f6107426b8d7f089e168424284cb0d8e172201fc00b001a003c00c800708d211bc05481170ade15ec2b6843f007e39246e991751c86019412987fd100a42cc43587c71d4a387c1f083e3082e121408d808b089e135c2aa852b072e14b2045c46f0af611a472182530ffa42cc40287c70ffe208c7528e1f100222a43f090b516422c9408b85690ace19d42238679154a155471583ef0006022c047837302d605b40b884d504161b1c08e85c486e704ec03381c901d214d4195c43d0e5e1924307411b887e11bc8ba857b08d2390c6e9856f00ca094c3fe90b3100a1f1c7528e1f0ada0f8485a811b0ad2111c33e8df1082e15bc5528e2b07de02446f6829306e60dc427d89948237390c03282530ffa42cc40287c71d4a387c1f1848510d6045c6d54065822e0a5c14d8ded05260d741b380651be100fe005800d001e0064003846908c611bc054803f1e663cb4794856f08163c641fd84170af62a942aa8f0f0b420114875885121661f24450806b0b8e03a408d40418aaa10ca01fc00b001a003c00c800708de02a42b7857b0ada00fc020905707f6105c19582530ffa42cc875841d20790cae08b8019001a0a5c14c8f7b05260d741b38fb100cb19f431882f48083045c2378019001a021c020829705323dec149829106ba0d9c1608fb11eae19f402187b505e90106043846f08d241ec2319075022e006400582530ffa20143ff90b50f5a1f1c3e78823008a40f41f083e30926010420b80871a2a346403880e90aaa108c21e86490cda171c3c0856507de135c3a1852a808304e403280b4807f002c006800f0032001c234846308de02a408b857b0ada0a7c12987fd100a1ffc85987c7104600fc02085a1008a315454b83d30f5a1b1c0b58485010e134482540418016102c6638cc32096414481283e107c6109424a804103ca3a9a08dc649087901060058cc71986412c82890250aaa0f841f184230a5a) (q (ReplayFast.packedGroup 6 0x15042a286d11552007c52c84bb09724552368c56b18d61db42a287790b7e06543848c370db62742221c5bf0da229e42218c7d009610e2221c6d114f20c845c7804b0b062d3c63285bf008e112457a8ec31e32317c554801f0212110c65d829b17ea01fe0f8807e888701142f2807b0ffa42cc3fd844307a529e653c859b0b7e0f142244a79826a3972368cea90b7e29e4368804b1e32112253cc3210b0216fc010804b008e10e457292bd163d1b462df86d1151128be15182c106ce477c2b9828e941f165c2fa88648f5f3aa45a78b070b7e1b4602580468ad700bc0298a2e87db00bc02987ae839716fc02580471d522ba2025c3ed169e072c0148583141e0c842a085450ad61b446328aa908d2118c12a8c7118d6201454d87c70dee012c54b46d1969e00a42c185410a8a11e42368ccd157629e412a86f7100a133c3e390ee8ad70fb45a781cb0b060c842a085450ad611e42368ccd153e1b1c265456b87da2d3c0e580290b06283c632846318d609542b586c7230915ae3ff88230b0601ec2a085470b8a192481943ed839600a42c18a0f064201ec2a285430a8e1b445e48c8308de3194892845522be305c0888015002615d4337857707fe317c1f68aa922c20c4c13982f30f6e15ac16085ed17e91b460e58583141e04d403d85450a86151c241847f16f234245f6912508aa457c6188111002a004c2ba866f0aee0ffc66386d105e60c4c13a43ed8b06011412a87fd21661eb43fd83ed21d51b463db856b0bca25b468c41cb941e16fc5578adf026a15042a2854303962bec241847916f22fb467c84550da2457a57dc5410a8a150c5e48c8318ca11ec22a915f18d61b4600985750da1072e11185450ef2150c57d8bc918ca449422a915f0662004c0e54afb826a088c2a287790a86120c23c8b7917da33e4892915f07920cc42ba916095bf2abc5a78b9e94f330fc09a8abb22d629e2557ca0f08da2e3a54dca9b0afa25b463e4a9b9552007409a916b186e29e68b181750d8e4552507c321141e15c48af859b14f2398c8828a9a941f461c19085450a8646a45078a9b826a2a6c55d846f08c62b6472e8ac0953704d48418d7f15362e7c2378463177239745d24a9b808a160c54d910f152d2a6e2c1807b02d605dc09b82550ffa1ffc3d688230b921b1c8b18cb1010e2c3253cca791a1211bc6694a79890211a46714a0f9eaa11524a6c84f10091bee00e8bee87931db42a085450ef245ac53c4321864215142a38b7c86430c842df8047141e11242a085450a86151c5b48b350792466c37d8c5908ca2dd464b46fb8b7e011c507844916d22cd42a385450792466c8d18ca708ce398c64b43c98b7e11245b48b350792329c2308e5317b10f262df844916d22cd40238a0f006a15042a190a5179211945ba8bde8643284454d801f0a8a151c1908b3508de11b42348ca70792466c5e4859b16cd0f267588c96864325342a28543224a2d3c22a915f0642329c00780130aea22e424186fb062631645e683c904ee42b450782b70582327c4438bf8929b045c08a894d166a1a3c1904a11821a34ea4a6c5450a86044408b845b166921963a982b10c3d19e60f892388acf00bc04b87b2864315142a38a1080f716842d1859f0b7e253456f8bd915f632445578bcd00f62a6c19084490cf2394a03dc1a100f50c862d085a316b6329c2cf8aaf179a25342b085670a8a150c00e886504aa1ff4410832108de2cd45df84548da31b4413a4b5b8b422bec64881350b462b7c72e8bd895f716842d18b5b090611b457d8ca6977f004c13a432186260c8460d811505e52d6e2d085a315be2f644a685bf08922da433c8b3508d6329a57dcb4f16692b7e2d085a315f6329c5a78adf166a117c6484afb8b42168c2df846108f62bec59a4adf8b42168c2df8b4f166a118c023927f141d25362d085a30b7e2b7c5ec894d008e283c5ad8b3508be1184648927f194d2dd60f9852c96b716fc4a68afb96d21122508cc1b23362efa4a6c223042a2b7c09a81a70b42168c5ec8a1102f21de42df876d0e121b6c2a0894f0a8a253256fcafb15be04d45aad16b1b392cd62a2854717aa466c6454adf966a2b7c2df830708912cd62df8b351ca6112259ac76d0ef216fc3818afb166315042a2813522d6133a57dcadf1a7a168472a8c8b1e32470c2d085a308da11bc6489291194d2b7e56f8d9d04461de419885a10b46167c8b58e5522c22f3256fc2230ef20cc42d185a10ac2167c4328d9d02d6065c54d801f04aa20143e38aaf179a01b401e8274955f15142a383dc953715142a38aaf23362a6a53cc703099d28462a285471872466c5e14a0f8a8a151c57d487ba1421efa432c5450a8e465a3b2c097052119e637b91388ceb1f2442844398892011c33a843923462bd233ac047087221ea29bc04324e901ee029807a887315042a38667087111260238ea915bd10e60848438862f15f494a4047862e2b4c2248047062e35fc2088b8e88932ecc023c3171632489c0238b750a6e11245b48cdc8a6f15142a385a30b422d52224c5370b06150c2a384490bbe0fda29bcda324521ff476544498ff619f43388c29060e3462023cb35062e368c913922916322ff46048e2b0a8e15141f38a7923862d6c2248b3123362d3404280250a6e179c2c182530ffa1ffc85790b30ff6208c14086790cea) (ReplayFast.packedGroup 6 0x2972918c7770b6648c49885339847a08d44a04ebb9d7611ac74d52f199d24bc44a053378f2a194a49cd2f119d224e286cc7932375234e11e87970aa6436446953358d461c0a98ac6a30e0947463ca8651123b22d48e44735a63208d4117891c83a71c540d881d30e69412e10b821f014a426a7fec5f7083e0fda7fcc77f0efa17e414a9315013608a2703ce3d0816412a45dce071ff222ec209840f1ff9235e0268268897f1e1425f88d6a09f14948e846d38da6413a999c4c5034d239e11a822b11cd4cc62f7861ca65f08f42a9507f8f2e41fa099c13308b14cb62918758a6574bf42545329828a456a993c37f22bd42f602690bc87b300bc03b406187b201825edcbdb00d94bc625e92f09443002c5105325a4220942991cfeb1bfe10447de53218f2a0eca98ac09f26294c7e094814aa63b101474e40d781ae018298dc01b003a36c27a3c04500863d1a98cc23d046208dc48b5317927a12bc4a253158bf20a52989cb7d12954c462d983dca61f092c2af530d81ae058c03046478ada191a985c5a31e8d25ce49c822b12e54c263c8879514d54c1e52084af1491191e2b78646a60b1ab492753038bee0fea39bc22f0e6d4c0604a809304514bfe005800d01cd4bf602c83e0a5ef17e414852f3813e08a2957d09b255e005a896c4fb111a10fc89652f18976299a974c00d05214b7e00a814aa2930cfc25f85172291060619f84bd03014b5600883e0a58b17e414752bd90f2210a95cc5ab0bad4abe09f81a2a45f0d24917524f845e224c369924ea52b15d42bb8646830304e411a851f112620fc42187e30fda0602943c14f0d5e1f92399c51f0e6549f62618b7c840317bc30f41818402060293ac51f24d606c441b52598bde1882404c01f10122f7a54dc6411535493e3c286990db9492e75e845f1d3948fe50184af141522de0e283988e6f14743c686990c0e1cdc45b83b2a47b3f847dc84111bf548ee01a814aa4631294250816507c148be17d91f0a453189c2535227837e11622a5c7890a95485e0df81f8a0ff08f483f454b8a2a152a430c4131c150586253816109411fbe22b84fa836f06dc43087188e671ccc0e9c7ef03a548561bc89b28fcb1f9436e520f86ce0a3a8fec78f0aa547560578964a387005400980e6a3370bdc871519782ce0cd28c5c22b0f0a146425f8849a46221228c1c15509110e868c583a0a2d70d3c3815167808a4a7433a806aa2c70de48afc2fd0621437667186aa82c3058422c431b829e0c6a279c4f909e6070422b507f8a2e437483f448b8d5a122a89cc7930aa544963c9854a8e27224c45b8712a21f011464f92e0a20342ec0b44b83803e2e0a877c12f045143968468e011be6100c6fb4d9b9b36360c2058d2ca17b16a41ea5097803e2f7c0228808a0af228485086aaa067059c1994f5589861c2278cd1010ff91aae2d486aa9dff414c722840520313b2e8398e39082240320fdd25508b107661b3831083af075c0fd81d89d8700a412942018402074a731c379052539761b383989cab016c13a4815812a2052715cf091ba2101478b4dc7838a0dda69dc05f04e5337602d8cdc9a33333493380c69a13168c92b90b10b8d33ce02e849507c533a625d9258902b07840604267902a099a671c80f109e228a66ec32304e9060e25b8182998f08f466348dd801a2372669c36b052533360fb80c6998f1e5c658d20f20fd327e8a7806a992f1b5c83a4c91802a0302327c8af0c9d32366468eff0816370a646c4110806371a645c097018931ae80e9057080a392243dc0210086495c43d806a987326644eec60d13b930c620f9108985301541f04c1b822a10e2563c01f158d1e0e5a78782981312dc6464bfd8a7a493a5fcc58725712a7e2c08a9e929f4a1c8b3494b9296253a5fac02904a921962cb88648e170e9c3854bef8b461ed25ebc3a317ad2fb6123923c8e33034c90b41b7836e1c625e1c29d17852f7e00f8cba93e300b44f84bd9898a49f25eac22f23a92f3612491fc97930a9485e4bc3810a179c1404bbf89be0ff213fc58104fd2df6361923e96f3164c379918296df16ac2d6878086371abc18d4b67802a003c08381ed01852d6e0df84f6961b01741ef4b07842e083c0fc4afb8b660f82574c77f0eee15140b284a715bf01641144ac797b6019a557c54701b608a253ac2350301237e1178239046a237a4a7d097129e425c2588a74953718f42bc48bf8f2e22fa539c6090f0e194a4c2c24d0f52157a4c1c0a109ce0ff248dc09705251ebe3b587730eb111263cc870088870d5c0d344398ce60bca0e5c4430872072c5868eb119d210246588ad3082633ca0e5cb4f0f5e072c7588cd283971ebc19084390396110c03d85bf090e166c1118545042a087475891a3089207e44c19187034a2b1c0bb891a93072c4c01180af1306461c5634983808a05dc1e9867500d11ebe1908439039615042a28215043a150c27e87af090e468c0fc89830a2e143453949838a8215142a189830a02261253cc30b034d10e693f81ca855b0ab406241cb8886150c2a385bf0396012c023843914f22c346798403224232c253cc5bf0096112402381cb16de16fc025844916d2072c2df84490a82150c5ba845f08e2334a4e8c2af24991b461a681a68397012c2218c6b064216fc023844915ea2e3c5b48c65090e160c63583210396))))) (q (q (q (ReplayFast.packedGroup 6 0xb8aa12c1f1021248e2a11c5910cc6187a424c7891091508630d8fe31faa11ac2378fb9078a3a2aa0fc2d3086d158e7c188371f0d099e042941f0ac615841338280a83f094c78c87fd0aca42bc14052118b062f7c9088c549e333c64129454f8a3208c42a748838a12136a43ac88310e95076335870894f30c3c53c50c38b5e0f720e1c523218507060e181c0a7cf00bc9f3541b82ba506611f81a4a82f165c30e54158e4615e41f884f8a49f0cec92746818d021a0c5ad541399b611b463d541180fa2a9aa07c5930d514ffe46085d8a7f7165c9fd41c18382005a9fed3fd27fd5036a06847708e6118463784df18c55036634846b08fa332c26f8ce6a8170d5c0d45409815e24c2a03c21909f51c8e39187270af146f615a91bca5bf003496f54058b5a1aec2bc5403858234eaa00c47d19cd437615b90dc90ff201c43f53ff96ca11ec67353fd88e612045af53fb8be615e29fcc2b315c5024629f853b012217b41f753f78ae618829fac79f27e71adc38053f18026052a9f7c03327254fb615780c6a7d7221415b82e2a7d30abc66651bd806a46f29f3c099002d2eee29f853d17754f960948016a7c742cc94e53e1808a0f3a9efc80717bd46f60f891bca7bb42bc0468283036a1eb29edc67d05e501ce039914ca7b3006c03553d58ffa4f529ebc8512166201c9eac8a117be182c97042bf898e01ba069c0d3057d185e1d486b90f01184e30986168117028c04553cf80be4f3a9e9c6b70e0525860078960a113422413b53d1a34e07e28eac0b123a94f3e2dd83e0a79b1afc253524586da49129e5c573279315bc2ec4837890e43721b2c1b1106e0d929e3c68b0d0e1e029e2c6bb0f021a2c25453c388ce3c0278ec46b1e394f062d88274a2ef1a0433f87808da708e43c886d30765075611680ad03a9311e06991769887311c6218228a18b09243ce90e3098a43142af8523026532c63ca823d19614efe35a86b30af129d611c8a74a77b3f547f1846b1f714eee0ad82490d7246641a881a7060e49c236fc6ad096e1b7a8f6c3570bb547161a891e294eb471407a46dd82a21ab43c883b3107e1f8c43b88bd14ea47b423786dc8917054425b848a97af0fcc21448998f321d6226cc1a700624e4a1d1c633074614ec41f8843107621dc5eb889909b21222038c49b00ba0f8a037c6b7094d0006038800100dd4ee61ee9311276f16dc3c053b596de174a9d9d13d03f14ec6315862d14454ebe3d084c90abd41a6232847d20d14eb60a1813d0756038411481bb23fd4eae8a382caa413482419a53a980b20f7a9d3c23907694e2e13d938c857f18cc93d938b057d4e968e280f2a747056c0d153a18fe20b2a8ebc02904aa1f7e3ef813a81df08e48eb80eea21b165c886861ea73f1a0c229539d8c5647a29cdc98505d14e6658681a4a72f0e24174539585260b2a9c9c05500f14e462fd83f6a71f17c430f538d857a49ec9c5c867103d072e0e58b18a3d31e548f483b0a71316bc2eb45d58b2215cc2f886e90ba92dee0218b7b049d4e1e1578ca2a70b0a9c1b9538388fe11b47175367822e04547c3535d8b1e4d9a9a9c1f326a5472e30191ca91cf08cc473431b867a0c6a20dc633083548be35e922ea0671b0c8194d3b8b7634ea618c5f7186140ee29f903a86530eac19451398c8a18e41704d379a6e44e257dc42315f5195e32b935c9db30a7c76c53818942137c0b04edb8b5616542eb4de39bc60a7c14e8eda9bc7378c14d8dc29eef3cbc7bb8e44a6ff015457d537da61e10ca9b1c8c71d7211e422f8ebea3d716648c351b380a64d8a892c0a109da071a7b8c65f2249379e6f38f70a24b0e4c8f54f0f8f1a30223c9c7931e1e44922dac5b504e1194e3c991b30ca54dee4db89cb0676269a9bcc9b713960cfc4925377a2de271a7b1c9b7117e271a770c583008a44526a2cefb1c020a647b14d1f9a8a347a6f3cde71dc20a746e54d45853a0a7c6a24f719ee238ec14c8f26916b22d48e45337916a0eba4d5c9b913560cec4eb51eb87160e5431491ea916b22d499b5375a33a046a9b9c47d08ca363a9b8c04d218d396e78e8e5b08de3cb29b7d09b23114db622f8f20a6d7162c79853699d063a4c2358e88a6cf161c2c08f2ea6cb160c2c4858f20314d8e2da8272a24716d48915361a6c2120c2368fdaa6c33f042378fb6a6bf19c43398d5aa6a700d498f51eba6a626dc4e491eb12b14d762d5935b8b22175a9acc043158d4d5e26a84cb02ba12a29aaca59096225028c9c9b7138e464c4ac49cf939e272a9a9c9c90c1626429a8c9b7198e271a9a7c6a308914d0e4e584b9138d2ba61ee8afb24624d0c2718ae89a3f347c14d8d1c9eef0a647bb46059a5e18146a7534d808644526f3c29b1bcd40362be858720194d2e021934aa62b1dac3bb9314a697162488a53499cb205d477b5115803e44529a3d09b03554d169a2900f203a11848035345a68a117c23b906aa68b41d4235905ca6872bec918801308b14d0602280431e9104ce3478132a67f111c6c6533d848a4c5a8e5c587035925ce7ae829b1de51cd639a89729a6f1e4c69b4ca18f2a32848e548899112206c15e5319836224c298bc1a3035205742655287867a4a1a8ddc793262d20d63c982372375207641a881d057925ce98c89728efb1dfc3be933ba4aa115298bc60b2375297698b84bd0962) (ReplayFast.packedGroup 6 0x469c7394a81a34e39d201fcaa5083a0f1c005800d17ca0f82003c007001e0f0a003cb5d1502102c2098ba1178a2a0409a840b0c06029c952803f078215bc55283c3001a001c1fd8fa1082e2c2201fc0631f320f0419c803f07852f1622b8bc9091a2f145ff90db254a3e725ffd2a51f552f267cd90db1f492f162be8457090a2f1486d8bc91ddd2f162be8bc51dd52e865ae840b082611ec2318ba117fe436c19c8f9e978b2f147c84bff86723eb25e4cf95178b4f5c94e4ba186723e8a5c5cbc510092d762b883c0961315f47768f9327ae43aa55ed0b321d52a0620584130d091f7634190da8d0b0f0488283c30ade35746ac800d000e2efc6ad426184c20c6c7d791a31f190c6e2c985951f1d098673e85931d01094635c91c4822f053c3ee831a8193032460e8221044a1dbc109821b07521dec1d2811706060bfc6094117819230745c58049074e0ea434282fd001e4292064c12704420894109821b174203241848c43062a09846778251022e0a7c14d8b0925ba2ffa128cba1024e084c10d8221044a03241848c43062a0c3c67a858d1716012401c8297072209443fe90a1104210e4002811f04d233242d1931f19d64a3c0d542619742049c109821b04420894064830918860c5413082b1022d09869588bff1716012414c92351611045e1d4898a819303245848ba1022e33bc9588bff053202145c580490b322d7408a8029024e2dec8c38abc822f045c0648b0917422d740148127074e0eac8d5829f0b121ff45408bff051e0a342ef808104c12a065d080c9161246ac3fe8589053e045c5ae8029024e02142f3826198fe0c2c1308cf4822f03245848b5d022a2e840148b8b0092049c14b83930722045c0198abd17922ffc0428b7a822f0ac41c8839319de2f245ff8ba101922c248d587fd215e0e441c9829705d62e2c0248a81024e0ea41d28085110e38a415d8117066e429418840c9855e2e2c0248b5d174200a463c8c7f061633d4423858d0ffa318496e8bff1716012401b81270902179c67281f7019202041304c7f824e0884112821304360ea46218315131531e696e8bff17422e2c024829b18c348d46774c139886069c38288b097170efc6098b8b18b70c3c1324b8b971633bc60984050ea6165c656811d8be60472619c11108b1304e67a8b8b19de0e9c1d2847d19ca1d5c24192d316b92fc62c886610c392e2e5f880a7077e2e2c1324bc9874e0e94151839897172e2c1878cf497170e9c1d58b8b17fe4a8c2018cac97172e842418b5d08d6332492e8c1d05362e2c5e48bf188222c225e4c3a9055e262a5c5c12704420894109821b062a0c246214261904219cc08a87fb0f5a098421c4b438a8a4862578c68905f929fe2b8861c926302cc4984a73858e09ca519c49f07c907f61b482fc81ef00c49f2408f8582023c5e440f181e207f407b4335842608840d242fb8d7a0bec19a48cd919a22bc53949e18cce188a0fdc0e5278e07ea4d2c28d01364bca4cfc6a30e0d262635c870892d708b4898489da6c24da2449c11f27b51f9e2c182508e63391436b8e488dbb1ddc8d983328cef1b5c70f45a78be60ff21cfc2350db90d86880822886bf1dc425443438b1e160c7de43418b0e16042c5907c863316049b542ed88be11dc71a42839f723f542368e8a84bf15cc2b785d284bb2df469d903282bf0ea40af90ef04b71ae419841739bc63da478482991c2104662aa88ba822f009412788050ffa42bc5e18361022e0464176825a823325544d78413134a08bc449878b18d9045e012824f0ffa42bc5e185e70b12201420986730ff6097c12e85a30b4e1ee408a8955004a093c40088a9022e1cc41cf87e72322269208bc589146632843074049874a0ea41cd812714fe2e2c08b829705460abc158839107262fc45788c7918b600948d588870ffa2014410804918fe05cc08c8c3306122d0c08a843904b7096c3dc41198bce46ac3fe90af050620044548803105a20143e78821110e0ae415d8589004a04620b9c04918fe0e9c1d48c13214e0c0c630846f168504662f3835f06c219cc18a82f3000a046418c834302e608bc115834082e702d411c896a8093045c1518bf1056231e42f382af15e2316c14b8b8b23561ff48578283100222a4401882d1042049c44382b905761624012839314fe0e6c1d483a5060a0c3c1858c13168630cc1af8361022a0c5417986770f5a01241a181cd02e6475a1a1c20b108622741a18a332392183a1a1c78b0f0a0d0a08bc11717164b8c57892a117e20a6c4cf41178752262c08b8c1313c22e2c09382ed062a30cc184830b1686099463f802918b6211c3fe81270756262208bd2ed0752262c1d483a7214e31845c581270602009462d81170756093c3fe89898f5a096c4c449e19716049c1d383a9075650bca188b4304ca00a462d92e313c2096c12787fd0f5a045408b8c13214e3182a18d42f074e263409392e30602304c18a830918654b8e5c580a7053e4b8c9548c78a85f0ea41d389a2a85b168c2e351c18de64702925d0071d8a403c236905ca00f492c23c8463200d50ae1a491e2a1870d248194d03813243f265ac5a3062a172445090a1104209a400282f298e302143d64b138a8a151c8614ad39d522c4c2a0854715a632d42058d030cce10ca569cad31a0610446bf8c70a853121c94e5427821a)) (q (ReplayFast.packedGroup 6 0xc5a226c117000e10440558d5700d23e2418d8f370086006c2058f8508263e2c0898f590bce0a7460888a1114a42bc85087c71786319c03682b902fe05f49ee8bfc822f001c20880ab1aae01a47c4831b1e6e102c7c284131f16044c7ac829d0b4615f408b8f8f0daa17244538377900e0dda08bc007082202ac6ab80691f120c6c79b840b1f0a104c7c581131eb20a7408b844d0012107421a843305b62642226c4df25121a0c1fc84530a5a10749c0941b0d6e4bc208bc411000e012460b84131f16102c7c28559022e137c0a992550fb9045e2098411000e3e2c2ab8f890156355c2058f8500d20c6c79b81131eb20d840248c1700122a9420e93b924620fe45a187810a461adc35440098822001c021801b010a15f46088c151f06158c94e91670572214485980ed102e1ef43e48009114238a46338a97036a045c62a40ab80d2001c208831b1e6e168c2be84131f16102c7c2810d01560fe41fd8437086a4a0c26f85730ade15dc32485231f123e1c6148f83009a121c23083d31f1e42cc35488a10d8e170a055c411000e04342058f8508263e2c034831b1e6e044c7ac80850b46105c20e8f83009a19a432d80ab21510cae37184ca8157102c20880071f0a104c7c584e7042e3e1c18d8f371f06013403481131eb2179c042829d0b4615f4426884b1152225c1958f890946121c52b890b089a02ac3d8432b8aaa0cac364466989be2efc2bb91691ce2008c334885118660022334c3d5090a114a32dc00708220c6c79b840b1f0a10747c1804d0842105c08684131f1601a40898f59010a01f40248c17219239c401193670f62212c85441138092305c2ff90bf2502260c5df841708423e0c0898f87056e19a46ab865b106e3e2232dc10d0cb601f2334d0eb216e495a32dc19d23710c6e003841108163e141308f8308263e2c1b080690092305c18d857322ba0fec2ab866d082e10f4074810d1aae011487588510f924f6218dc00708220c6c85787fd0ce917464c18228863709642058411000e3e1418d91df1aae04842e881131eb11746003841108163e141308f8300d243ac4288807053a0dde5ef8ee88243102c20880071f0a105c06990bf02410c6e0038411056e0b04090cbc31eb101a6208800708263e2c2058f851f1a048473880691e6e16c433585d70ade0c6c774829f108e1ff48578377177e11bc7c34377881610440038f850022028c1398f59056e2f0a1b0c5fb09ca0ff2130c41d279d04462e893be80d3001c208840b1f0a01a4210837701fa10da034c007082204847c684131f16102c7c28069083e04447ac85ff0146022c5df84e50cd6012460b85db218223044634113814617fc87941118822001c7c6866b0822001c2098f8b024239c401182611f0601a420b808508163e14089829d0221044e02685a9244a1ec2088c41f26ce137c9b381110092305c089843d0aae07369e384588227105c02685a9004603a421691fb016a4b943e54069800e10441308f83009a16a40908e71004630442098f8b08163e1485f8f59053a02142f383610aaa3e241bb843701d204346ab817700d21efc3e190af21664f743d687cd17860f4408980b505720aec0e6903a86ef001c208866b1f190d860038411253e3e32130c00708223e340248c1708263e2c2058f85083a452c008805d07f2139c1148559253d048620880071f1a102c7c282611e6e196c1bb815302423e0c20e914b00220fe20a9c09d08420fe2090c0070822104c7c5865b08163e1479b8377024202844c183f90ae615bc21585d68243104c20880071f1615640248c170aaa3e242058f850aae0ddc7fe86691f0e121c0458f59010a0a743f9939106c207240a98d570036228c42887d1016a03a409047f3809a16a420b83d510a2201c00384110ce90dde003841108263e2c2aa8f890ab2155c2058f8509be139427385230a4a3e1c1bb8417083a3e0c2d4804d090e0f5442888070ceb46ac77443778822001c60b80491f0e3e2409a840b1f0a42fc1bb87f31f0601342438361043e128c0a98d570036228c51c897714be214405792750f9208ac03443619f123e1c60b80490fe63e0c2438b6f21762cdc33a814b25be297400593030c2e0d8233ac049182e05ac8648d570036228c33a8a96966f128485586b725be4f241fd47f396de4ee48a592fd02ca08a232dc0070822012460b84131f16102c7c287f309be13947c3865b0d0a23047c790c108c23e2232dc65b083e10ca3f9c4130822001c63b8f8a8cd34f1c4b142618822001c7c68049182e104c7c5840b1f0a16c41308f8709be258c7fe8571278e1a1c33485570ba643a429542618822001c7c682610fe52c2627293909503139c0ef852c8fe716c434290a30d8e10440038049182e104c7c5840b1f0a15ec18d85d11dd211847c485550df21b9c020841f0f0246ac27288030a5622ac5a346858cd6176a130c411000e3e342d8813508163e140248c170cde19c41308f8f0af217dc2fd93fe82a70434090c66b086d001e8d3800702424a9473e41218816104c342857d0826102c0038a811612469c73d8e4d02420a7c73b909727ae03a4a1490eb1cf2105c94141219612011400d857d000e104c73d8b3b166e10fc26f808b1c9a39a414f80850bce425c9ea93d70f5a03b407593dd253a054c09087f29613001c2058a81007e) (q (ReplayFast.packedGroup 6 0x11442890b30f92228403684bd253515862e685610b951f1600e87c489b316cc9db444189b211026efc5251309110e35b8443098e0c3c3824dd585360a7c6ea4dbb9b760a7476a46cb822a19cc3654c979e6a0a646ef4b7b8436325a574c4731cf5195631686548f6700bc3d941638f46058a519c797265d225e2db8a3283fb04bc0fe43198b1e0c62441c58317e901ce0ac8072863f0a9c18f42a9812e0aa243ac5b315d11e0e3418782897f08ac25f47db8162182c3ed484f803e2dea406c603266d0afe0ae82be9017034453a42f181a20bc23dbc12109a1145e10f82ca89b7034490044d990ea136a21cc6b111050fae28b90f4836b131c0da43598c7e0b2a178c79114e906d635b90fb02ba091c16e835909b2446a0b7c6730b52162c0108043062a235c407880d1016213c3e387b7112e3aac54b806b08720bc431783eb01a205ec0b781b520753e0e24687f09ed30b041704f658dc61bbc3c04f5983e63cde04c91ee9e4b488408190cb00a2013c4644f098cb219948bb4eef8a0a478a36ec63b0db93bb62d185830b913bae42380290fbd3ae63bb876b0e01307635a85bc918f3ae44638c1318393ba6019807898db1e2c63683b09d17030c8f7802f24f114c65d08e2f081641021c2c3850a61363e9af8d5f0cfa363a73ec5a926e139ee23b846120051176239847108ba402273cc4fb09ea1c7c29a4e77843e037c07181ab01ee069a73ac4d516f939ce2c8861c9ce304341744e699dee3f8414d8f5e9c9b143c45f48418fae21041d742a985524912715c3050e0538a626493ba88831ac42204e1f8ea2189268fc7992669181668f8604905720ac3ff47118d720cca387c7110e1e225a708d0931bf924c60d9850d126131ae63591791ffe102c7094de384664a1a441c44110ea220a6aec23b057202c490544418882460a6adce0d1c5e11ac7214d59843e10a26abc7a10abd33d610b8a7899df118c8014ceb88ba3a5a672c4fd21e9158e2b1847708be3f6a3cac217034d19563ca8654999310147f94cbd8c0e4d121d0c1b307411a9e35393a6996b3bf47b282991c0520ce419926a995b0b5403c4c97843a1e02646c0db1c1531fe14f8dfa98f3199c174432f8d720cba3d9c1f70f65113e29e853b089d31860eb822d23a531268248c491fee102c7054c4988063122133c02504cd31262088e2298671dc43b3870491af16a446b4c1d9d8e11b482f45018c5a46ea0dbc501036d304e25593629823133473f84a897ff0c9413a48cd8f0e18ac4668bfe8897112c7084bff8c124a125fec15d0945153611d854d111e1f5c9324bc984924eba5e2d059201611ac838434f81ca42e20b1c34f0d720ea4198832f0446058c89187809743400c8ec906296bb43b49e84b47847e481a59dcc8d1c552cde11f92168887057426384429473003c00681e5038d228e3c084eb0399226e3a5873f0f01046e20e811a909310ac61445058b6e1b0c5de43a1846214141d0483da59e342a41bc411080a32f240bc519046247723f9c5b70d6e2ef23e8c63926fd1f362f785f10f01144628888488f971a6442447c38ece1a423dec6a50b391eb67818f1b08da396238bc68308b11b363bb876b0e1119d69b2935d1e1215f478346698d3a1a842bc465b9e4a1b5c794464d992e41ca2e8c23f275a069a2b1cfb708c23f0224fce9f08e63a6a226c44d1d8a11dc769444d88f2120c83a444b9c76117c71940db85da38b42358e3c81ab036c06a83fa86ef1d44a0b431b888e0f0a15dc60b0a2e194a15cc23b23f905f60ad8e54826719cc65a41218d86465a085c4df026502ae02192a680d3495426f933b21b612442bb85d08013011485987ad08964a72003c411000e104c7c5840b1f0a01a405580a31eb20a74004855902163e0c0878435082e04846ab90eb06ee2142090c009021e43440554117a3aa23f2085c559083a043c21a4009800e10442058f850156027405080110092305c2098f8b045200247c1841d15f6044c1f0849f0ae60fdc27287810aae19b42194009800e10440908f37022e355c2058f850156028404e8049182e08a40a6810b1f12028c7ac801500d230442098f8b079605f436a8f8f0fba3e1c243800882fb010c00d85e7053a15f48aa8c5502fa228485790b327ba2f0c87582b9057640ea090c007082201a408b8d5708163e1412c82611f063ba42be93d727aa43ac8578120822f001c208840b1f0a02ac0508049182e003408691b482271074586410b8822001c2058f8500d2045c055809d014200440068049182e044c6ab810b045206345e5410b8216067446e41178b46168479b82611f05044e00d8411000e104c7c5855508163e14055801100d215f408984cd099605ac36391551f0610741ef41138822001c2098f8b00d215f400d8555090a158c208800708263e2c2aa840b1f0a02ac04e80a10092305c20e8495189210d2055c0690afa10440038049182e104c7c5840b1f0a0c6c79b85a30156355c00d80430226155408b8485089a158e7c1929d22ce42cc07488a1184a10f2226c361083a124c98180410cda1e0208bc555099a132c0b586c722a5044e034800708220c6c79b80ab1aae010c00d840b1f0a104c7c581131eb2168c2be8c11182a3e2408b844d0b8e1724326864b0db61b3425b806d0f7e42bc8508e2918ce20f4413889b0e2e) (ReplayFast.packedGroup 6 0x8a25a7c37104512d368199170968f076c1144b4196822d1c75f847d1d2d2d1e23284671d3d2d0675d8ecc966b027c1144b318d7245aa2a7c7150a9d2cae4ee8a090c0e28324eec60b13b92c661fd83f90bf613da589c59122664e3a12fc5970ea60ac43318bf1271e08042a2825e95bf2b7c57acaf502fe05dc7274af59a8e05e46994adfa6923532023c04715bd136602384d895e3011c7924ae5808e3c2256cc0471ec91f3602387cc9147011c45141cd808e0732569c047168d226e023889a8ba3011c2e84ad1808e43020cfc047033d269602389a49583011c5784069808e01a20afc04702bd2aee023933a956b011c9e24aa9808e4ed2551c04727592a5e0239300952b011c9e34a8f808e45da544c04727712846023908892db011c8da45d5808e175230bc0470c2d253e02390c89193011c5b7470b808e1c2a2f0c0470bc11a2602386889183011c92a4781808e48ca194c04706511de602390d28edb011c464471d808e1c72394c04722b91ba6023894e817b011c05e4671808e1ba22a3c0472251151602388c08a87011c3944541808e42ea26ec0470f0108a60238228896b08fc58381a6836f27044d089c7136606dc4e243c9808e2b7c1f042238f42130c9f94215821a317a0e5c379051d011e508804680f715d42b885d6809716a43fd404789ba2b4c758804700960cdc111876d0a82151410a877900f606ac3828fd480f715042a3807b253e394a03dc04b066e2d52023c07b2006012c19b84dd15a615042a1852d008e4a940fa83c8808f01ec8018047003e072c17788050f8e12d46ce816b152e2a8a25ac0470a8201ec2a2846b0906308417788050f8e163c00f8537152e2cd45b48ea51699072e2a1854109ba2b4c295872f00f6400c0258047003e15146418af50b1a095440288030f8e22ac34d86c70dae133c58c816b16262a5c62c407b8ef2012c19b876d20061c1411182150356011c26e8ad30a8215142a1894b0a5a33e40e4858d00f633045b09277000a475a03dc4dd03ea2b4a023c4dd15a601ec5958d0f008e2e940258337044608540d5876d0a8215143bc8c6480f7011c5d2804b066e088c10a81ab1682118c5cf404780960cdc1118215008e04d40d18d9c808f01ec5958b89008e2c6437992b3177211ac5c7407b8a821de403d8b191626072c5958b6926ad072e0258337166101ee0258337044615042a28215008e068c26740478b7e04d402384b515c9012e03d91851512072c03d8a8f171e412458c91b117263aa45728a95008e25b45d9857d170235fc5cc808700361b1c37b8bb90ce2012c73e813722a92a3e7548a8915ca01ec0e58a8f0dfe1bdc023848317712a3e8c2807a951301ec0e58a89230a007c36386ff21452a267548a89151e2aa46bf8ab512da102c568496d89ba25b45694a8f95763aa4544807b03962a3c023819917092aee241846d15b22d3c55d44b589ba2b4c2a0854316e901ee25a807a86431ffc41192e080f72b045d285410a8e01ec94f8b1880f715042a3807b06424aac2c191150ffe03a44118f790b8d0bd633e82f497132e7c5b48b2a9547329c641858f0a6d1f0600f8be0896b072c2a08545139e0d5c113d355095a12ec49e421d948212d449b41cb842a088c3e0813503462a8c5c482270a8a08746ce8c431fee31f45a781cb127a30fc58991f896831db42a085450ef22d3c63247c197122a8c11382230a82151410a821d168241646218c37099514de00f853683972c640e587c1255530de5a08b69187e1b1c85286f32566314c2358c36a14b007c851cb1900f62f8282cc4dd15a6088c3b685410a8a08543bc84ab0356252c68787049fef089c111876d0a82151410a821d0ef21c147fb4cc182fe3302824c5410a8a1bfc26547c18f823ffa801c4dd1d622b4a7ffc01f008601b27fbc94b18853f564a58ac09f570cf454b4893862a224a660c2270446085410e8cc09b5736ac1ff4da38ae6477a69ed1bf14c5317e0ca807c970b15042a28c5e8ce319c43398b85173d2e062f285e71732368c5c04b859a7a2e12753c10905c534e617482e705460b2a660cc43158205d45b04c7d82ee05e45514c658e0a252a62fc6ff099d305e0808b1f805e4bec03c485b8aee15c431044dd89ba34e2190c043008a0c8226ec5470a8613741fb85410cce3a9c42d44dd8cce1372580c00b25f52bd6338867318ca34f460b4881944a145451544dd89ba216c4408af51982100463e4af5881a101c62f48818ade46a242fc2a51915216e42d8b1f0812330242dc413080e2c0226ec5430a8e44846bf84dd18fa104c57a44dd881a103c58f441987860f04005910a87d306cc1f4841510b6217c44084190ebe13720fdc6450a8e0eac0fd4fa58eee1dac320863d1f473e6438246b18d62460a7d0cf331ef7392414c8f7a9f3b0e241704f9b8a2a22fa7ccc6a50d3e15e27cacd3b16f93e4e05692529d370a74799481d9d82421474d41d58fd2075213dc27b103a498a7c8d09b03492b7e02e8ade9f1b02bc4d64f8b815a1a323e9c0a30bfe0a423adc42b05d103ce079875b24361f4a7c4c42b085a0ba27c3c62b0c1622d27c2c0e3002d3cd61a4922c8e271e2c3068712855b025c15647f7a28e0b3c95143d18fee0f4276ac58926b10aee11882ba9cf71ddc3b5870299c7338c46b45cd8b62175a2e5c021253a)))) (q (q (ReplayFast.packedGroup 6 0xb5616a866b036e1e7c2188de7095a0d5c1858de727ea089a256c7090d6e10be4e184ad138d0b56218842f04f20b5416e8ce5095626dc4e389c1134222245194ce58cd610bc85f81b70f3e10c46728d550ef6379618587009aab10c40db879f085e42fc16a866b021e339416e830b052e1e7c6728357066e4fd493b828d1fee2692672c7090e0e1adc4e38339138612b46244b4f93b2234c4df4ab5808e37941144a8983da4f4c54444ef8f3e1c049fa8ce4836f043c336865f05ba19ac07e810d05aa0424218842f01d206dc1d48b4f1aaa13bc9e790c319ca50aa277c10d021203a4217843105aa03f433582dd0cbe19b408781b7169e35545f891330996056c1d486c315fa2ad426e813109dd44ce6f39133279e2df44e75133a186273a6aad2f109aa379a672c77115112d3e14b8b4f19ca0ea48e4836b23a533961d4828f134a17f48e74b4f87520a5c6728bf102b636644d28b4f0995339614b8ce5246244cc6aa4b4f87522d3a56fc29f15bd44ce8cd84d312960f741c08ed90c1a0e0c8994ed99b2641cc7938ee12061339685f83a9052e339476c8b4f82ce2d3c8714ed989a6252c6244ce5a17e0ea492e89a52292059c2698c48836f043c16e80fd021a0b540848431085e339476c835b036e469c941928789564a164db88d3138d4a0e6f39279139d06de0db833724ef0e0483f41b7836e0d6a277c217095213bc22c41b782e60cdc18481b704ca103c7b141b7866e49dc4e78de7036e067a93bd0ab036f41fc0df81b69db304249bd8d44935f26bc4df833b13bd378656083109a8b35146f0829d1db137866e0829b1bc131fe7f08c7f1ded3396087866d05ba043416a8109086210bc672507f936e271c83f895899cb339493b4d55851e355414652318ada15cc9184ce586160a5c8e48ce4a4d705743624ce5a4d626dc4e38ce50eb149de85f927725060f0c01c9316a5074dec872527791620a5c85f90e50786003414892758ade0f02935d37b24cb26dc4e68f9b138d498e122920723114976147828d0ae64b52858d2e12162235a92ac6b702d1494e54b8678a49f4b7c33c43318d7a0cc2874c6bd23e1346e68d90e899a7027c6694a11a2da4e8c5085233a28e13ea918d2e9078d48b624c84dca44b18042bc521f842608840d1521b813e0a4a90cc5910c41472e01a81a88b17162c2c791cb1e65485e85d8ecca41702642144a118b622842903c147255d47f617b8398a3f71ddc3b58704a3f316bc9e64725874e13742a18724a3ef1804a024f799ef226928eed3bf0e01467e6a688dc94730dbc2748a3884ef467c38186b904ed47262fe91c89b8f1cac6e34ff780223fda8e9c229239f0c9c26e4e0d9b664e0c70651c986da0a3a8e2ca9508ad46fe71c86d71c792cc63d18b30a3771e8c8cf51b9808e0f8a8dacb5504dd46c612081f8a32f1d0c38f9391117546463948a10a30b1abc92750ef8e8643ba8c1c211177220428bcc34b1f321c0a8bbc05704e939960068e64a2d715d422b515d83ca22ea8a9c34923e145262559312a267257c4df892d13be45244ec51318e5209d283dc32509b9405680a907aa25311fc5a0450d9682120c8b943e98a1a0fa2392c7250af1448e5a186bf0af1445e26a93d3099944563348e7aa0b30a4c712c57320b1350676e8d4102f2364a326d25b0c99346e7128d1b02f234a2885ce011bee101c6fe5101952a43de4608456a1df1d3c26e50e99c4a3482869cdfb0daa37fa75ad31d1d6936b66d48db7080636b2865d0cb08fe12047e050cb9f76120c7f450c988fa3a32860c4830902402a85dc47908f611d480b50b989b20f8235ec6c10d7a15e2144c3ab05120dac84d8228a16f0a4c852c57705f9428e2fd84dca113113480750598aee1b12824c6e50de2137280ac48309024052801c5f50af13fde00a81689fab0dac04f91ce9ef30dac114421d843a29127b9c7410e9a137237ec6eb0dfa13727b5c211043e2ee40d14f65816602c44744f258312064c11441338dae15fc0994f0d8f9a226c3124f09812a0302771c6b90e052ffe2dc8bfe8a8f151c30f4edd82fe05d47624ebf9cf214b275dcfef1fce12047484eb18dae3dca0f6c7710ece1c0a0f1c1ed03c608a2754c64925c13a9601b8c8a9c3f165c70f4e97847e42aa2a3d3bf0a8d39f62cc86209cbb160c9708e53914e201c9554de5892a0f7a6e2c19b03162a5a6cec19b031608a26bfc0430b464b9a6a6c18d033a08a26a3ca97018934ce90f82289a1f041407c822899f333e46e8857d1b9d33e62c185891c89330688b8758920b426c87b4901920a244419d890691f323ec47c833b1201329e72e83109907189c2544c7d838213da27cc77509f10da61b481c698cb16345fa4c5f814202744a743ff89e20ffa621cc4318be387414c8f6a98bf0a6c14f8de48cbb197495c43ff8bf60ffa62cc4ef16f50dd61ba829298a71c8c27c4c439b8a3c3414e8edc987f3b8c6e6829d1e5530de5058a030966281a5c7c035030a064454b8b8f0186076c3bc4c21842247da5f8c3a902b608a25dcc13f028e03825d9d40524512e961f88727280e10a25cfc34926512e663308b938b224e225c7ca97006a47fc0614b898f3a148c2af4b85893213842718b74970344148d381a496eb13740238afa96df09240ae933296d303841654b6185821f4a5aac05b00ae) (ReplayFast.packedGroup 6 0x46de72982e907120e2c4e488ef138e4a248db89cc93d741cc6c98f511e4e4aac4f59256a49f394c2ed4dcba49e03a46e593591b263d44807858f26994d6614f85891a524d346ed4dcb9e063c9c2088dcaa49f379c1748379228e3122867c64526c5394e9ac866b0f761ae435a86c70976433c13882d3232a394a867d3590cd6493c25d87bb0d721b1c72990cf07124652927c66b09764d643dd86b90d8e394c0db924f2329394e3248e52a6bb06dc063535989764d7457a93590cce379a9acd35d15ea4d6433384bb26f239a29aec4bb26c24d740e5c3890396433e0db864911de25640568e391b96376c8678d2883970b4c33193cb0396379a9b1c0e505954d869ac935f89764d769bc9350a6b306dc927c389018d433e2c192ab1f47168c94c4af585820b7c1bc828f1f460a323f6cd1b0fda0a7c57a4ee780164fc274dd24f0f461a222fcc6ed1d36151446485f91f313a6e2ca90cf2489374e6e98e9b1dcd429e3a98622969b2d34853425f84be47ec2d6524f8f460eec30b923782560bf2082c1f101f300d4927814b01f204142a04a1b85d2286c16f510d86f20a326a0c7532219286e07e82ca919f042466648af82120ba23f6cd4114351fae18787068ca31c1c351862283af1e1c30480b30a42075c3f587ed115e233c91b8650a3173fbc23b8fbea1a70b4c69d464fa1a6380a25fc609046e1e3c28c84bf2316449c44786d70ebe193a729cfdf1ace3bdc72985609247234c49152f7858a4bda9aac5ff05954d2635b87baa10b0e941d582de9e471ae43dd4cef84ba09bc69d827102ca4f3230fc7a319dd12ee49284bb138d16b68c785910c3e175c2d68f7299df1e7c1744c398c1630e23c9c5150f250b86335870685bf0b7c0db82e099d73c9c2068f22903b421440e847519d520768428cef1039402e805849ea6674ccc1f14503949629142818a429b8f0a8c6e341c183824b8a72ccf1b1cb211bc794533b8ae645841ac5335a66a3c2a99bc4611c114cd678184611e014cce89b84d8a5fb07bc0f28228a1ff070427d50938e7a23227e6c77b0ede1c02097c1eb03c208a2095c12b025d2d0687f86228a1b14345a084811f9926263d089889d6b12c46244e958d721c02708c77b0ede1c0a6fbd0931c224bf42008df69b5b36b475a840b08223a5239cc5970f9a1ce430f52138b06484c12943f78bee0fda997c57707ed436e5df857721b54c7662c8788a63317dc1fe50a38f321c0a297c6690a5d17de2fb90a2a20f4c0c8834eed89be1152032ceed0b060192989c61722614b462b692d0a6032bbc627c411189d4bf68498df29b5300b46d445fd8bfa0dd297dd18f1ce54bce0ec9146a5db1d7c9015225a31e48625f2c41d17ca30a2883d10709b91c9e98183fb07f21c9c824521788ae231a8fec5d524311b0636091de8217438c0858afc8a9f27344d989c70a9e25628c7c5730ade175a8b9d1fd062144ce01391329b5300940148da8a2cb009478c51298ee21d9c38046918eee1dcc3488a9aa0bf119482f48358c5a20d20e9c22b0272147c0e950ff8b2e1d143e68620a18315b49fb4a7f8aee29fa7eac00f22c91c4e1c3835a8a17142c389444386ae110a73bc2111ced099e14c8266954708fc5514ba588f6430246cc23111b118f631e8ba4973f056c5cf42ab85563f5244bc05d112d42ee26f856f07fa00542b88458a0db185430885788e53096439446a7845a1a9a2f7c23f276517562f785d4a01711c4836449fa01642ec24f500ba01640442408e98a013402474184631f6d41b623b9216a013117c23c8e8883fb07f41884fcd88d244a48044fa38ae6381e008827299ff381c83a45cf88063f32097c12f045104462e7879f02223e8a58dccff081a103c58d4cff99fe1044587502d8f3e1c0a4dacd61082235aa4d8c40b1f99268e4d889a3067626d2788cdcb08163c426c8d359158536168368f23205a425c6c84d2fa30248922a5c5150a95349e6c28d27080634ba6c2c411080a3612286d1730a1a463c5a04789918207322a5c78921fe152a974ca0b13ee0cec4f652e789aa0322891d12309b94b96188838305f94b8e05083f881772d5413940b7816e02ec00b4ee59dca312296ec4e10a5547de50384b9141505266638a18828305040a48016923f1dc48fb42db828e04fc00b41b785b606dc4c8439f931e266c48f833f131e266c48f839f13254b5670184131fd14b4e4fb88d3140d18d631a86371f3239ea967d27322e2371a958c25904e21ca60938728a54f2c3495345438ae615dc3628542a5374a6c50352af89b246e2953cd3b24d20f728aed11f22b94a6e66389f69f2b3e540905289939a271c28c895889f3086c27c52838b2e1aa293bc597151d449e3c491268d2f1a5c7bf525d86de0e640df9134a4631e4498c51cf895644644e74a8f951e1aa20dbc667036d472e0168dc0a26700ac6d045bd8d7e16f2863cf5d1be60a64779501588fe40524aac95d12aa0cec4ab427d84fa431a64bcc971dad430e4e78de69bd70a6c14f8dea9dcb39d42694e4d8ada15d43544d55a3964d1a672c39905fe371a56fd09b002e15040d344318bfa137216ecd1b15be350216ac29f1f7d06de33581b705aa10c416e879f0d720d2c943870885ab042416a4889936e39344e344ef8f3e1c043bd84ee85ab10c416e928705a912b66e7829d1dc9)) (q (ReplayFast.packedGroup 6 0xb760eb85910cc6463c31041d785ba02b40d481d70fd50b7625d8553015a075c383830f124a23ac16e87ed1fc112ee2a980ad03ae06dc383830f124a23bc0588d1a83af4a940eb8073179a06a4335807b22b20c3c25d89c886cb0d1c415825483af4a948428073015a1e840eb82df0cd60d941748595231e03f4987872900e602b493886b9232a421403980ad24e21adc35c82e9049631fc6a28cd304523fdc149918b07062772394c5930a8a1d542eb85b105960db489b85250731075e039866b00f6463c1998985077642142df80ad11ea49c435b86b9103e24b41c58729026a07d44a886051bce05fc48c894303ae251a4a8ccd304523fdc731492d81fa0b8c072941e903f49c435c86b70d6a30cc1998985077635148d08cd3137608a47fb829105a2507c1a78bbf103d23d605680730cd6165419990850dc2164c2a2830f0bae16bc47a8d4505ba249247ac36d1242451c168834f283d207e2b18c7e8e5343dc46345418f4a06dc68c40ad80e623d403985530e522f3405689291bcd02b60398729049223640568d9917e24dec49640ad8e5206a48d3892d0e5206a42a980ad05a21f4c62489cb0db20c3c63540ad8aa61ca403988d9049206a440f898503ea1ea48428541179a0b8c16291c512b2272c47789c3015a0c3c06d84af1c15207e0d48073130a07d427e8279036e10ac169895911de27044d08f8d057b207c15e492d8e5201cc2a98c7f12572f34494c9cb095e270a394c0730e5223d6446866722220ba4987879d0c45223688989848e53154c39487cb1bcd1ca62a987cb18fe4de42a986850f9601cc44688f518921ca404587d31c76377c1688f6491eb10ac85f8c49111b31fc8d38339111923ae30589c8911b0b74675892a8f97249425e89ca8e530e2c61c465b939a471c4e240bb8e5202ea24ec49d21ed154e03983658666042417487a51a310cce60c898483974f3c199407384be06a403987eb04be0d948a6815d139e072c942436583960d9417441cb84be06a40a2825f00e606a43f5838b04be091c0e58603239e272c4e3928912b2273411887ca86cb199c0e5c25f0ca2097c0d480730fd6072c12f836505d245340ad815d0aa6265c4cd8999131e262c4c9833b096632c22a9c36504be072c174914d02ba154c08490c28aa70d9416f82b704be072c174914d02ba056c0d4807312523da44e789bc86cb26441c5825f06ca446c0e5855313ae25744ed88ad13bd154e12f81a900e6273c1878e690cb6193414d8eb0874319149d0834e86cb097c12381ab029a446c86a81a9026a366447a8997133625444c589930f1e08c435784b306ca0b443e991c90742154c896899486cb12cc357878f12a204d447582b9074222344ca8877091210fc1b2837d0e3e48ca1b2c951046209e409a899d0a320d941bc898c91eb097c494911b21aa072c039892d035223d41688d5506fa4b141478e251241355612f81a9125a01cc0e5911b048e24a447a82d1239203a41de8d99239e4abc61c8ed891eb0e2c18789cf19d6275c4ae89db11ea421c4ef4ceb98fe4d64326492991b206a44948097048a35520e5cceb00e6072c6b987bb0d6e372a6b9c1cb132233ac9a18de6839701cc12f81a90fd6072a4f5c30f0351072e0e582df05820adc675807304be06a4181917f13224d0c4decc7f135627ac18788d326b226f20e5c25f048e0b4c8e790d5132224b46cc91b5039633ae12f81a903e24d722d6c9cf250901ce039825f125a16b2039c07304be33ac8a6815d1ae6372e4c8842f1bcd37263aa85349ae70424675c0730cd61a1412f88d905d20b8c12390d5035605649e08595059512ee305934480e7097c6cc892d0976091467585f90cd61a142ca80730352236494f84290146481a675c66b04be057488d914d05d124b61098221035524a601a80972542426c3b64921877a472426e48d9842244aa328c145035117e62d791b88b5b198c32b85ac8b2b47ec2c992b88a6f3b7c6e4829d1e3d0a2e14582ca8a2319141a780e5275512fe4cb88eb12a226744c691f311b1097e12f8990897719ac21e43c5a63a08a212fc4bf1ca60f1432883c5097e394c25d825e878b12fc72984bb078a1c1c35191b718fe379c57a8305061e0cbc16e8921125224b43048f51062a3e9a1e2c5110b2a12fc72984bb019214dc6f385f923f6463c2eb91a10b5e10cc1e292f3085114de8d28511897614dc67584bf0e0e1a8c3498603124a271c4e682370a2133ae25d8e53097e14dc12fc0c904bd14de25d853715ea46dc6f345378976394c29b8dca93771e8c1dd8b750d6e46e229bc4bb1ca63d7c29b8d93137635ca29bc5371e06403c7a285890536010c9a58f67119603a404b86791d3114de675858f13763d449a6853701d23b744eac1f1018d26ee305840d187227548b7838b137533ae4678cea9ebf3f847dc8c7f1e7a359c77b934b081a03a49f48fdc897f4d848ec84bb1ede46dc57a8f5f26f212ec72991b71ede2bd425f8f5f9bf643847af4333a0660f7458685b706653dbe25d8e53249e4d848db8f6f26f212ec729924f26c246dc25f8f6f9ace3f7c6fd8f3d1f723dbc15b82df26c70e2c3114f6f816221ea758ceb11edd4d8625d91b718fe4de425d91b718fe394c25fc38b071212fa9acc65b053e46fa8dbc109236d12fe4e48925138e272c4e684bf12b1) (q (ReplayFast.packedGroup 6 0x6249299159134a05cc1778dd308d614da30ac379074a308474d83108c23097c269807309560e24264838b06f2264a1c7c3911329044e333811284bb1c8c27d411389a6097c0d984c909564d44269825f05b201cc12382d3074a044c32f825d06f60e3c0c489a50c21097612f82d90cd6044c0b581b70c92045c12e438f80e6131c12383a50346055c1c789210c2335144c8438f8d661b8c4cc4113855e18440f8825f09a601cc26484ab26a2097c308915b02b2055c8b684d30cd601cc26390850f3e19241c781f70cbe1a248e2811309ea1852344c9730c33264430689cc8c23097c26980730992421430c89ef0c21186694380728c2306dc344866b04be134c03984c9095642143cf82510c6a0e2c1bc89931bc1134e26983910c220e5426946158f4e0dec99946118cce134c12f81450c22097c269823f27460e249bd461184be134c8ad823f0c2245b40ab921f184242ac30a850d13321a3c188461584be134c8ad921f047e45b461090ab0cd606a40db8389262e10ac58684ab0c921a4c4b986d30c1a2642308c61500e61554255861104be134c11f82df210a18649d192e9070226bc4d587151345186609e814303be0384792461580e612ac308855526a118461c484d389a60e4c3c2861909a6097c3088b350f0a01cc41592868c23185430886bd26f509766ff8df31a42375c2c080210086168c12e46198f0a134c59a8cb10c3206cc25588d091db255c05788ec996301cc255866711a31fb42aa92848f0b0e2c269c66709a61e1412f82d919620924468937a89a71e140d984ab04be0b6459a84d3179a270c4e589cd12b24c144db4cb18f0a0b640d984ab132923468bf830327451e164c88b3519621e14415c25f03660b7c08c863b10563e2485f4785836e045c47789cb139a25643c2860d0a4208b446892148db31b6436d8e46996332c494381b2996306dc16981b3095623bc4e389cb132235744d04c9184763e4a59ac2af26b929ee16f865f059527be01a81b705b23c2491c81b301263c924efc229238a027458c49db884a0f224ebd09323810cee4fd8a19067627ba4e9c249274526f602382290792037c00b46bd8d7a478a4ddc9b71396269c4e6918512b126564db928926ed23d604d8b3490573dac1654689801e324228bc189152e48e212fc66704bd10c635b8f5484bf20ac335825f0862145c3d282d9132a465228bc43111ea20aa218c68904be10c441581b30856197c08c83e7217e26ec8ca82df0a2e1c424ddc2d306f226444d089c1271626ca4dac3dd07be26362b98a7a8d13097c41581b7085626449bc838906f20e2c4e088ef124a26cc4ac89cd1eca034411981b10a4244ba218c25f085620ac33587a5055e06dc063865f210a0e2416f919526f20cbc38886b903961ef434482f7043e30742bc843106b120ae33381b304be267412f882b03660b3c0db80a711de24944d08233019e10ac2aa89c10b9e0f9c906927a822f3d9408b482b8366097c2aa87ed036e031c0d9825f0aaa1574215866b210a19241c482df056e26342e79109223e15cc1e4867512e61034415499d8aaa1fb2451c48f1145266e21082289333115c44e4995865e1ae4715492da5fa14d22a7c37907160e242a744d38a6a1fb212fc25f125a4a1212fc2d904be0de41c584d3071219ac3cf892d222e264e349854e80c30594030498f882235d248dc0932415038e0f991ee80c3038c03048afa1963a0c8648e9288634a84218891a89a7263c16c88af116240cc2698667036522be333866b131e24b432484d5115d263e26a825e931b3eec7f28d691e7e160468447ed8fda262e4c5840f08223f9a4c5ce01081a37f2415cfbd1ac2342479d45cf931620ac20685ce93173efc7f384011fa11b4e4e989bf13be1b4c47b49739f8e3fac6b58e5d1df51c5630687150a9525764b98fbe925b199c25581b29257026406241b3836619ac03982cf05b224ac4ae892d26f64de40ad9091035609248c9495d836601cc1678d3b0cd60a5c4968fdf1ace3f847dc8fc30042403477b8bf904a524b633581b300e60b3c4958cef04b2049c4968d9911b2273c1248bf1236925460088360925b19ac0d98073059e24ac6778a5c92571e7c36691430c2e4ac2475c2cf1a7509768a885c6836719ac0db8073059e0b6412e879f0e0e1c2435b88eb03520c1c4958249035605344db89a111de270c1ce8239019e14f40d9492b8cd61e7c38486b7085e4a12475c8eb04ba1e7c33586cd2286185c03982d9232923ae12e879f0cd61b3438486b72286185c383807305b20b3c0db8649115e23ac0d48307136e268447789c3134e0e7406782390a7a05540d9c1b3028a25620d9c0af0fea06cc0d889c51b8e26ca475c66b0f3e1c2435b84b1938612c4492425d80e60b64335864904ba23ac4968d9911b209245f8937a91d701cc457892b0f95097603982d911d6254412e86512325097603982d9059e09724a8c8eb125b01cc47ac2d926f123ae039866b0c924d0c457c2971fbe359c7f08f3d0b4640342e38ef727be229a415cfbb080e3ed240fca9701851fb67df8fbb082637ca2b1c56327791ca654a84528b2b002c1f1425da6f609744e742dd86721c1a0ebcfcf0daa3f4a039c073132102b64da8d2080e7075c03980ad0f420b74383888d0cce0ba498785538ea2188a25dc667115d) (ReplayFast.packedGroup 6 0x18600080fd140a09140db806125524e14311885b0b2e04ac9d181a302ae4b92030c00100c210b485f80b3234e0462059c00100c210b485f85550ab628145e680fd048a06dc0d1916d243e055c05982d11e52472427a82ab0eb2196a059ca05048a068c0ab93a30002018421690bf0aaa156c05982ab86720462059cca70eb21c6c9724061800203f48428061016604ae1558f248167281412281a302ae00049d18061036e4e14311885b0b2e4b92030c061210a000407e80b302563c9404f92f70bfa2b62095d08500c2131c07e824501661e0c0008a0522da0ce401d936f014639e429688ba8167018426386c7210a000407e8a05048a06dc07480b303123c9478483671ed2094409591a70cea027c0b5836b19a60e649038577167631ac8ac872f007a27c412a880510061f1c45580671b1e1a6a1b3c24505a23de2059ca05000212ac12293a30346055c94282d106ce0c42030d085000203f450280b305824cf40c48f25013e06dc21984cb00c2498a059c001210a03f4502824501650aee52388d314c902ce98b81891ef100060db82bb0992176c15d80010aaa13240db8d41132225644e4851d0166182c7204001857615542ad842d140a2f3407e8245036e421400091d90c46216c87b899b09e626444ac85070166356a000d085085a28145e6816b01d21c843d791a7000226d445d47af848a05ac07481a3161a1ebc000c00113211ebe122916d036e0f041e1856f0ae2003487b83fb09ea196a390c721234e382a390c7590e421ebc12293a315820c42705ce0b0eb10aee25581b7250a0b4415d400180021814010817280030c646a28605095a0004621910f0dae182c7d04f2f89e20ff2796d03304a2132a794d0f7252a4712279c71f09e50006256860518863b940008c549e3b4ba494d4f1b8a6a49ca787c03b209528161db8a05085a0cdc785c1b7136e26444e489c10c164e721b8c24501d20f0418d857121ee264430284ad18863b8429b412b813e04ac1b890b69e13451c782c1c5011528161a989ed866e12ac9a84615859241ea220c9f513da280c2208a048b0b1854254434186823c1480d858520313c162be857f203900068a780009b57155c1dc42bb934225644e489c7057626423b3c4e725c512fe25f840b1ff51ce63f882cb219e4c42098c1311b5509ae3b887670e71035e135926901ad36ae05084ed1b55368e8bf8da306610d9e1b390a5241d3c0e1db82de81af0f7406b4ee99dca3cbc2c28f309dcb160c2bf857d1e653b7e8398d931e4e425c8184edd9c7e41dc205904c8c4316643109259218242b42f9800b24a13ac612c80d69bd7272430389cc895b3ddc6f584ac9d3716649c24deb9bd63dda15dc62d0575196e4e089c90cb6256247bc22f1f0d23ce479860711ed37b614d8dec9aef13b41fc4d6f8ce60f42691cd771ade102c6914d79874a35e23f7c52b0d92178c24687ee84bf031c01a825e9d330d4c1744ca38562245e3338ca291bf237c48b4e63900e32ea538c5390a7a14fc53840a5814a01ba4cac45f1cad261e4c389949cbb084410f8bb9034d394e3e3800500d91f362c193250b911bbe96394170dde1b8c3e64a11a3c228426b8c4ab201520765108d708c8312ac40e45bd8c8216f2218c7a108610a2e15988c281bb037414543ff81420ffa721c4fd117538ae8a48ee4923f1ddc48f4a899c222a22712c1e122b9284690f8a109c171d048cb4de18d7245e2326c3370c99029610b821f0149377e6d98e4308de38ba6e5d2f709b9371e8458fc09b1711dc9b64d7987560b9205ec259024e02f230ac7690c29264e4c98d8a83af075c7e54d759b6238f42378e2c9ae7014c77445b5a1320d3c2da47ab8ab61eaa4cccff908510c664cc83191e1615fc78343c58922123c1e24d71a5ea4f9a1dcc3b90f5527be02389ee80cf007c0334d5d82424a9a427c085022a213a6aad1f900de354268dc75f224d254e05789529a33114c46345078a0e14744bc4627952a189a30ec5570f9a1872677c1e91dcd29fe53f92d10b2e4fec9988428817f02e405f823f23fe3e424b9c50f12e5257e057895e8b6b34ec13785b500ae10a2675c0df1f092b060958ac0942b4df421b499ba6ea28522dec3d70b79260e4c1899a996307a40d24bc59e3611ac7944b359f3e10146f841e983d2077c1144ae984663c3a313d16909c248b44d740a5814a189a3dbc7b706b526ae2d18f1893330c642c68583203520ae4cc882b135527be26183de935f2a548ac49a3a57a122a4c3d0691345117622e898693574f0c78549a3a00a119c80d497f8a3614744bf49999e5a3c747824995a0f2404c235906093274dcc6b884671af1134e2fd82e688bb11744c9847d09a5264e22e905f2021261e5e28ae9202e117c83249738a0e14744c348d1837e13d2416c131224920ae23e84651e411e1605780f08da7043417346bd8be6260a344c357235918563b887770ef6448a308c349235917ee8679099069d134e2339000897f10142089052871f17ec884425f83ce351a0eed13b1aee104c69141b383ba45b2089c1130562044c1c9825f05b2134c0d984ab09920e3a089c6670226134c12f8073068f1324943411384be05ac26986c702260eb41a3882d100619ac03984ab036e0e24264838b06f212fc12382d3074a131c31a879f0c221c0c0f686b30c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8e084843c873f199c6bc437d834246b203cc00f002601e21b7c04f01cd0d7e1be930b205d0cd61eb84a685f7031c311852908790bb61a784290432084410f835f232109062de872283a32464290894681b70bb406d8e1282cf273428489c4824308b405781d081af0dbc1c480d7066e06cc978935081af0dbc28380fd1e0609041c48395070206cc1ad810905fe06dc074842d01ae4bf419a855502ce297476c8c39073d035e1898395160e46c40dc81bf223e38941dc89910b162bd4669812105f649a42b780d707ca116c1e39083036e03a461c85c9267e319c40787c70745162e07483b9036e482430293cf18862cac7708f171e5610246e8450787220dbe283836f07160cdc0d9895926a224e41f589c68a0f0dbc1c585070b150ee632d8edc86df141c0d981b7076e3c0c07e810f06b60e6432383b906de0b141b5836d23a50dbe0db83b9076e0e640878433219e0c8c30a836f155d191e1db858b885a09b2283c58b059a04240d9871306fe0bfc2838f950242059c69d8afd01fa043c114882d023238aa283c58b059a04240d98713070e0e4c17f82970d3610b432385070cae29742998c4909be0ffa32bc1b301d229744bf8d848b170b3408481b30e260e1c17f8297021e03f40d9858b0cae1a6e19b81b312964d422c5c1b301d210b432383c307820c6c005800d0ada15bc2b8827307f604842688a5d21ee162c76f465b8cb6102420990528cb7389c2038e448caf39d469d81208c8f34ec6ae462b80d6453c62a45fd8ed21f0a2fcc1b301f10dce2cc83728b93354c7a98ed71dc23d2219ac55725fa07942928897066905260a489fe8b1738b4205903e8a0f06cc26844f38d6e112226cce051fe2102c7f943ff8a1a155446343c9892243da1d1d34100d50df62d085a91e9d0dd62d1826886e3327c2e4434787220b7a0d9c1b300020e448424245a3fe069a0d9c10d036507ee2ed918f0b22195c97d93bf113506ce00081b303f60e4403941fb836e47b40fd41b3836e07ec2ed807b0002091437f86f3036603f4792822902ae2fc41c0915e83f704340848001028a07eca05800107120d1c0fdc001048a07ec0d281a9076e056c19b838107220b7c1b883c1078615b42b7800d1caa0a4c8678f0a86e306dc00081fb0bde09140d281a9072a36ac1c8830b076e055c8f2927906e2149455d88c686e310cc89c91c5118d07ee000824503f645b498b8555236107ee0db835300020e541858391048a0e045cf818f0c460dd40fc821903760b7c0fd83c10ade0a4c84785fb08661064262837083f7091400081f905be2cdc0db86230f5638940fd850c86eb000412281b703ca2abc0204335879244dc5ba41c183822f1499a40dd983a03747cc4283a0120a0a155c32d0d8247c20d6c59d23b900060868245035a088400081ab06120cd20d6c10d0359036e06d9336835b06b40008073048a06b40009119035223640db82ab00f64acc87b82b1000206a41878001036e0e4c4e48cbd13990aae0d681090002091488c81ab05ae056c15881a9028e0f0c3f5892926f648f20d6c10d076e06dc15581ad06cf10b409541ad835a09140008b8105560b7c0ae821f078215c487b82170ada46e466e856f078600340db8433219e0d3c149808b07063c6a155c2d700020aac184913c8557091407e834921560d5c19b81b7072626ec98389591392273439b89ca835b04341db81ac8383362c99a41ad838210b40d6826d836e04aa0e1c4d907c507061848001048a49e4a0585ac835b043408483090692091400081a524f203f41a9835707260c2c15181ad118e2aec26f8d71137506b60c38f0e81a7349c6914001800212ac16b80d309924a120ccc41f01423cbc5bd40d380020b5c25580d3029b10b494240d383320914086814d2746469c07e8bf1036e04242198199039609149d1815b00020b344e089a1028e034c158811881a70f9c0e08eb101a5053600082d709560534216937b26a105360a691a7036e042400082d7033201049bd89c1136e25644e487ed0c5608bc406414d836e03f400082d7059a04340cc84ab048a46248b69317243e05340ab815d085a156c794937b139627044db8959134226ec4d389c313921e3411781c30d5e4c841d189c483330d5c1858001056209b4000819903420a5c07e8555033e049c0db85db02d603a40d6812702d603a477289590a3a36445d3426d80020b5c4f641ad9592342c76a8baa833300041588199066e000425582d7085a4d420ccc109043606dc2ed8199034210cc2ad8555098a06b401d859d0232028497183fb1aee0ffc4da85730aee17dc63e86c5036e0684219855b04360044986826d064a441c08c41ad836e08641228433098a15542ad8001059a086c1df83c307820c6c006800f0ade3ca41fd839312fe14c2000c10d000104ae4ac89c1139226dc47b899080030424000409f8e8e1cec5bd40618b1606b202fc05f002d00060db8061000213242ed400180c2000407e81b7013e0004030812b0bea508c9548a05048a4c5c37386571ee504ae030800101fa06dc095809f83120aac37386f9013e0e941b3409fa10a0b7c8c78f25058a027c1ba84dc855706dc2ed412b80c2000407e8a05048a06dc0d1916d243e05742fc92a5086600ec9b780a308520d3c962812b06fa14d445d412ba27210a2059c6472571) (ReplayFast.packedGroup 6 0xb42c790a100863ffc633914527b2171c63882330d5e053c3c6833d097a04dc3f242ad854e199c207899484b73bc412d8faf0cd60bec6f891ab1f620dcc7ad82a70bea39f415643739de20bec6f880250532093a1b6c2b105c50bee12d8faf1de204248d28f8f0b1e1fe414b82fb1f620a6c7ad80970cf22fd474042fb85160e5450e425b9de2096c14082ad85de3e3a140c2971de20a046f88299053e3d6c7d8866706e50a0614b8ef102123a947ad829b246a3ec212dc7e71de1082e15882fa82a300c40cb931e817700bc156408d808a4f62044c08905622b22044c0bb185a0b240448faf0b6202340828fb1000e37c40a8816382124e1a0a8c0890cd63eba082c6630b22151c8c6408d81123ebc2d880bb05823d6c16482b7185a02346f881051abe01cc0a88fb10cc646345898ad082a33bc400f85890536179c12987fd215e0a0404094250621041604683ed1be1023605d82c11eb60adc0468d5f00a604141058fb0820b02247d7913f021a16c4331918d05d22c4c0b1408d81123ebc05d82c9185a018c039868515a2001c7d886631625022604680891f023bc41b68d5f0b0602ec1608f5b056e041414d85e717be1ff4857899b050237c400185f911963a02082c0bb05823d6c778836d1abe022404680731f023ec40a882991be204147408175140a07241454105985a04140f8816d8326145a0a8cfb101760b047ad8ef106da357c044808d1f02160c15b8c2f18562f7c3fe87ff215e208c4428f9f062246f46f889db0911023612d836d1abe02ec14b8ef117be1ff4857899b13750226778836d1abe160c05d82c11eb60adc6178c2b02da0a5c5ef82b10ffa3ec485790b30bce266c44282811f3e000c046808907ca202411987f502a24a741308f9682db02ec1608f5b1de212dc6f8816d05363ec41db84ba82db12dc778836d1abe02ec1608f5b056e2f7c3fe90af216622140b68f970642425c1a690eb046648aa0b6cef106da357c05d82c11eb60adc5ef87fd215e22147cf84b71be202642c182c7185a30bc61585bb19ba17747d885e70502000c046808907ca202407482330eda3a040b687f48bbb026408d44b79de20db46af858301760b047ad82c9056e30b46178c2b13b60a6476487fd0ffe42bc411899b05023ec42b285c70c92020c3118f9721320c947b9436d86da014c05d82c11eb60adc105436d80a63ec44a5836d21bd122614085650bd617a42e387cd0f1a1b3c2ee436d80620c4212dc2b11f61082e86f8ef1005e221c6f840bb961a0db45ba80bb052e096c7d78ef1185e30ac5bd89ff01072f7c3fe90b3003e011484b9211069a43ac94e80ed01d61e3435684b702a2020c459800714ed020e43c820b010612225bdcef104b63ebc05d829717be1ff4859801f185e30ac6f882b3054a3ec47ad85e71a763e5c0229097069a43ac94e93dd046603440a887f496eb02ec14b825b1f5e3bc45ba8d5f064227fa5bacb0d23590c862c1832117bd2c3605d82971de2096c7d7816b1a763e5c1a68d5f23be49842b6857321d2252c564cfb1055e2abe0038df08ad7160c1908ec2869b160c02283e4817715ac16f80bb1abe477c930856d0ae60d34874456b81760db68d68d5e8177096c7d78ef11a763e5c05d8bdf212e1ffc0748aae81770b7c2b58df11de230b414c8ac91eb60dac1b683bb077a02ea557c823155d2b26778829f05323ec49028f5a955f096c7d78ef10b0634ec7cb8ea905c52a8e35c90a2940b3bc401485832556475c7298804820b30b4082456b9e063e0412d8faf1de215ac6af8583185a34ec16f80731f2e0eec02288cb1d0207c407c85178366145a4ffcd3b1f2d15ae8ef856b24c23c0c2b6815b1b4517e60f880c703e230b42fc49bb855e37c212dc25b1be219ac1578ea684b7476c02d85b104e230b40038fb10cc646344dd825a93370adc160899a93b7021c0428f9f16c23d6a4ddc2b123f9266e5e18f5a932b44447d6497f81d2328a4a7cdc511b9252e0868ca2927302848cf492983d6276c097491d805e205433c8093129e237247bd123038522ae4a68bde9137044c173416182c2346244bc04307c9218620c93cf022516561e083c30ada165242dc55d005e040c3bc83d9031a351a419c02f020625b21e4c3c90451048e0918d0e905b07b43ac480f83962bf2406d12125c607e206dc0db1919141667585052139200e01881a686cf0d9c333843d111a31e23f5c379038d1ebe22b845c86cf199c31187af021e06cc2c88367269e1e6435b87eb044e4a123f5d1110abd0d9e33387af0fd606cc1b3935e8fd7199c3e1c3950c451ebe08687ab876e01ca282c7770a0a10a23c1d0cf087501d60188075030a2a8a39bc75124ed1cbe397847913291cbe78084631ca11c860d984c90879080631d82008e37198490c47138c2e495237cc4e10f111b9e0db807c8d830c3c92544338abe1e9421b43b9877210ca2eacbc909921d5438345a5846a12dc356833f0b49151e2ea854685ab3bcc16a8df28d3749146e5465b9b4a36dc14d8da08caf36a4899465590662f52323c91d0ca9172635b8c828a13142484045bd8822100c70a458ba12a3eec7eb845f1fb914262848861201d03c684f80f08a5301f40394509881e103471d45078b5e435a22dc8c10fb910d6292926687cb007c5ed40418aaa01041dcc1b70869)) (q (ReplayFast.packedGroup 6 0x141e10c850693770b5c3d5449d8b024b82055c02101550e8607283a084bf4b2c12f420f841e12724cdd2cb171d26569658af091671e7445940bb820602ea02bc05714e50cd635f83348caf0efc32b496f81be2f5a095c1b70255030601a80c11243079c9658b469147228c8e248f78e92275a471c3a5124100060008e8a9183198c6aa449d843e1272459c71f265908ae115822d045e238a409cddf1026016c2348e349027119c2408dae8beb396c2fa8e6108d23c822fac4670902395a095c12b029b0a9c1b39384825717d416882a7102612ac0a6812a8beb17d41538f028beb17d41538291240a204c50781b325be0762409c39524911fae1c487ea8feb129425185b707c11f461aa82e68eaf1d5c3c7879114891d5e533879714910b6e16d917a8b63450c3668600869b25bc26f857702a611645b388c080b70d3474f805b1da610442068db918323b321f2c41d0081016e15883e5021236e402d8623069a3a7c20787571d990f961f28db9011b0acc0464587856201ca1f2c2b100b60f4e3118395022d0d36952834d220a350a1a6c34d23b23b4a1a6c34d07a636e4730829f13210d3676883d31b72018c14b8e6117be1ff485983e50fea3ab41a6921117364a721f2ced1052e39841e98db907ca3a4c0318ec702fe1fd41a644bd8db605fc8aa43e59cc21f442be83e487a73b441578e61006e016c084892b1d4a48d475b8e6f1da60a6c5ef87fd215e4faa02dce610cce3b4c02d8e6f0b623a7c2c384bd1a86192414d87f908221ffc3358db910463b44970881307a5016e2d88e9f0cce3b4c25e8d430c9219ac7688e6107a61044a018db91d5a0a9402d83208b6316c43338ed311ee36e44598e6f1cc20a7c25e8d430c920f4c19094031d5923de0db88b31cde00dc42f48b38cce3b4c25e8d430c9219ac76888b31b7239841e9829b0642204e75688eb102634ea459c6671da619ac768829d1cc2199c76984bd1a86192419087d1881622cc75644bda20a3a7c0db83bf097a3ab402a87d111ee36e44bfc02f272523de2088ed30cca23da25ece611d3e00b425e8ed10b0606dc32492e1114e201c65d829711de2c7c0588db892970264017881d0eda426c0f148f796ee103c2028ecd1d6e2a942f9841d161223da459c03f1d6d204e2d881b7018e2c7c1638b77025e07ac0f08d43058222cc02d8812916718ec32483211d5a16ec84c8cdd06520c42409c6671da516c63358ed0820b16c415881048f1b0abc78143e5866e0f4c1f28297053e016c6dc43e5808a007c1f282531026484419082330ffa1e3460493e280b72ddc14d805b1cdd21e602990de90132b443388072897b12f49478e9e897b202433585db00f6043403e80791d8e21e40868b9927263b4c01784bd1b7121e61df82bf08ae304a404c66b0bb61f9e086872100f91f96017892a897b04349f7887887a7399c3f383d31b7212f48768e9e897b007c65d87ff1046160c2d19145101212f444b43d39cce1f9c1e987e51da61fd443cc4111d3d1fd601f840b1d6d0f4e2d18043003e32ec3fe90a104d220143e390b300c63ab41a6921106420f4c84b8fab15d11f9673387e70b061f943fa88098b46010c00f8cbb0ffa428413487ff104620143e38583228a01aca1688970f1a378a3fad1d91d3d1f9e14b8e670fce1fd46dc8109011a3b4c14d8e6f1d4a333474f840d1d990236333808c8feb160c00f80b11afd1f9e14b86490c163b4c0468db9053239bc8888e9b1d9a103c74f47e5803e094c40287c70156303c4bf8e928f9b17cc26f8bbf1ffa005422c81cd0ae21d2c3328a7c8eff01145e8929c844b08943bf84288f87102c75747ad85b22642120c24122451db61ec8a37009e01440f1413ba6ce04ea39cc7f1219e4ea439c46918d2210a213bc79f04ed1cbe3978dc71fd11cbe3978fd708d63eea397d08b08ce3eda389c7a524cd1be614b8d788deb0a5c84246cfa56a342a33ccc9b153e342a2fcca7b05d117ae0cb8fd507b2135491d8051009e090c5a345e984961be4987458d836610da1a6cd43069a3ab22a3c2cb05460ba228bc72f0f59141e10b821b1ef112ee0938b87154231cc60744b7808a232a244c02500c90eee13a8575246d0dce0d9845908a645a403c927882db1ddc3b887690016003c389408fa2861b34989405b8582023c16f805700b60eec7bc40f982da03e21b6c2c1054a1f4a19ec2cb16d2084410f880285f7084410f81a6832706cc0c98189103d0ab601990de85171bd42ed4281895601ca133c58d003e0952044c10d2725020e0448fb101060424557408381063e3c0448fb104ce10446f8426781063e3c13380351d0211fc9f48fac84cf020c7c780891f62053c2018f9e84b7105c21b414f813243e2041c08321da37c2041c083220a357a041c28101123ec42058f9f007e020c7cb4089a3b2022209bc2b12221020e7788c2f1856020c9528fae8107020c19040898cce02246f882b3011b1f0c14540899f1e02340748088811b04dc7d7814f1abe029c12d88050f8e023459a8f9702360044283408981123ce47c782ad1eb63bc409b8faf029e357c0218267056e199c1b6414f8cce096c3fe90a101123ce40868b931f2e1aac15b836c826f0ab47ad866704b61ffc41188050f8e1ff40448f391de204dc6af810d12963e045f78fa9081e2a0c7d641378b46) (ReplayFast.packedGroup 6 0x1dfa1e8c1270b46010c00283c10af612046018c930bce0f421cfc005007200dc5878b2309022b6a043c00f000a0f042b8856d007200dc005830104421dec0648fcd14ba129c2528c3b08322a9422c86f9082e135c0438b2308f62b6a043c00523b20064043824f175e0dc62058b94810f0e9c00283c1001a0eac2b7829523b200e40438b5108f6330a043c7fd216a021c20583ef0bda301a0d2c1a5066e12ac1d29350834b001401c80330602088410980c9034a3f34978432b86720012180d2a5000909960028447156d08ae11588e711bd098e6428c9b08162bda09bc40b16a104ce5768049800e309a002c137000a01249658b1480934b6402480a7000a04dc41e400580920eac1d2800504c6099409982df06fa0ac4064841108f22dc2099c26302660124180841115990c06158840f22262b0a132c3090009098e002813304ca4b2c10a8a84800b00142f180050092313c002813315420ac42664005800a06cc1b881b300924214975829705620c0445388070ff21b4c13143018c9206cc09385a3009216041d483a517de171406486c7032e24041328391015e2552002d0850562012400281370655001609385a300920c0462d8263005a3dfc96587fd16462bb4850831500090cae09380a7004e104441b8b1b175e3dfc3ff882317de03242aa83e509aa1b1c33c4133826e049c195830118b609949658b1516462bb4099830915dd0cae8428755036603a40248137073e0a5c25d832a8eab012409b8c73073e1d5403183ab06e212ec1714755824e168c01086491afe171c20880b1114e201c5ef87218cce2eba25dc2b109751b4e2088bae8977029c208830907220e4c1858b1b255a11321cfc0a709760e7c158883c873f029c1cf883c897706dc053883d081e0ac48888cfa8657018c093804907520e94195917d0975178e9658aee899b04341cf439b8cce2a0a1b8c12704b20eac1d2889a8657010c01085810b460dc20b7c555222d04de02481370b1e1bd4016832b0cd60c242f182530ffa208426692cb0da605bc208804882df0c0c02481270736316c5918a8515da2bbc23b889302de032423e8b0315ee2c3c94b81f51dcd1b4e024858f024e05ac20888971509178e1d583a50da514060d992ea899b012437a81370cd6163c9468127210a4bac15880e9181e2b3209bc04925962b842078411174e2ebc33581368657421415884cd04ca0124208832a899b0e941d5866b05ce06cc842826505624b2c024830b099a2fa4379850108222dc2266d30100910cae68a848316e1027e2aa833907ca010421184250bc60cac26584cd0fe2027c37b872102262ef40cb8d4d0aea1dd43aa875100261fba3aac049106e09922f1c041084a108c1f28555091a1254249809f1d7e4bf43ba87550bc5027e04f86c8918b1ddc2aa804108464d5a45cc8c90e112206246867a906b1b5c62a40d7836e176c06b422f845e0d12315c49f174a35c423f90708a03012423c80c882e317cc0b842d7808a18aa168c10d21a22f9213dc10d129d074e16882d7036614041c4838b06f2074c41a892e83a70b5c1bc838b036e0e2428082d11656074c13d8a27144628ac4b38a1f0a3a23320e9c965141a28244fa878703a509ee1bc8389139a26cc4e0827b12b120d6499893b128e246413d89348f274b14471462d836e2722280c42d021a26ec255838b05a20b5c0d981b7165620d428089411266250c4a3862d0f2514062808a6d14ca1c541bc8a3c8a0314045128a69118a0de451d4501846e140486c88811a3628aa41ac1b3036e281c4978a09106a2792134c575245e09d2002c8b9000a09a24edc55503ee3722009c013001e437a38bc5a908260e0c18d803f206a40a41e3d0bb078e003400790da8b5329241c1833906360f047238e312176120471f44bfa4ea0fea1c1c603097e100c20589db140a383c2d48297095a469c38b830b1c8e36d418d83c3078238c4006800f0ade15c422c92450526334c1c1838123ea11ec2aa8e388e2f0ce41e183c103b239922d4c4bf0806102c5028e0f13b61c5c2d48a49a34e36d22d4c5a91c7211ec19c8e468b530f04882833907860c6c020856d0ae234b4723800b001e38c420b8457108e121424687fd1c360d3c859804507aa16a41398ddc943b048c91d4a059832276e25f8403080e404c20590ed1c7d1c5e25f84031e0e12fc20590ed1b9d12fe78a87171f9e276c7138413209a180c25f8cb70b120a7c50291a70aaa0f048828eb300820f0c18d85711b0605d4007904308b2115c270848d091e40840228ac701d210f431c8a1c940b0ce482a9047234e11ec759471786123acc50289db1c4e104c8268603097e3c5414f831b208644146c18717208e15541e0833900820f0c266856d20aa105c0058485091a211c810834f0ffa011485983d50b5209cc7a547178c06276c71384bf0e2e3aca502c9db1c4e180c25f91a70366276c7138413209a180c25f8cb7140a15541e083c30636010421e8571001e410c31c845708b2123c2708a1d8cda1372502c9db1c4e180c25f8eb3208e1c5e19c847b20a9000650281b325ea1c5c33d84e1000208442ac843d077218e491684288003057454b8000940b155c3a3853493ff197c21e49db82124fb48768ffb081a07dc82649d78a6a39fc8774123824a048c97a485f8212217a471c2a311c5))) (q (q (ReplayFast.packedGroup 6 0x16324a5c14516dd200e0ae823f04c6200c88c4943808e452a49cc15d094639dc21448d38956234a3c3c78724bd194e3048652926b0b34039428b8cd60a2a499c73d07911c862ae87208e73196c14e829f1c950b9639c82e4925f06c41b149298bea204c14c829f125124b6955801f171524a67368f7508d23db248ec8f521f9246608082af163d23d6049809511e9001636283c880030014000427b800a09ea480c00513ad035e00280d69173001445c434d800a0d3247bc0051b39048e00281228bd300142f443bb800a0eea082c00502091f3600287cc8483001412048f5800a467a473c005129517ae00285ea8edb00143b648e3800a317a0c9c0050325237e002891c81f3001407c48cd800a24a2464c005127122a600288f49067001441948a7800a27ba39bc0050e6d023e002808e90b7001442d469b800a1a6a0e1c0050385116e002845a85db001417641fb800a07ea451c0051961185600286148ddf001437743c5800a0f1240fc005103d226e00289ae912f0014677461d800a1872313c0050c4d224e002892c83d300140f4484f800a2b0241ec005114520de00289828e5300143944811800a23da404c00513bd078e00281e2900300144de420f800a083a3f7c00526651fae00291c48fa3001498c47b1800a4bf2135c00504d51e2600290f6825f001409745f7800a17da1fbc00507ed1c9e00287268f030014989477f800a2d023bdc0050f111de60028f728eeb0014891476f800a3de23aac005151d1c860028ab48e3b001456f4717800a43ba37ec00523711be60028f248deb00146a646d3800a42e2367c00523211a6600291308cf300148244671800a1bf2337c0051d2d183e0028b848bdb00145aa45e3800a3c32023c005008d17860028ae48bbf001456c41cd800a07320cfc005033d174600289a48b8b00145a14069800a01a22a2c005157514060028aa889f3001454a44f1800a25b226ec0052155135e00288c8899b00142f044bf800a1e0225dc0050ef1110e002871c87c3001433843d1800a15121e4c00509b908a6002822887570b248d943a9800a44021d3c00507910e9602a855087434be4a07439f941625f451f8a6b122225ac51440c988fe03221b8c4570657001494a8a948653087c99542f983660b92128c15b04a246641a881b31c520be419587a3048e110c1828303166246ec5f68a1100ae28bc86882c906520b4c30b87eb09e20e8421d432ba3320c1435c835103660ba4335902c8603001440442fd800a00c43c0819102950a560028a1c84cb160c4d54263800a08fc699422582b61742110c2491021086e20e89b484274a8c4cc41a589921aa20d1c47900b504de12d90ea826700dc495412780c601ca064c47d00b5021e7fe841f0a460ee2025d057093901261b3817080730b7c0e982e2800b001418080390266012c1808039024e04dc84282970442012410981a317d2021c5c38c4d167a2a842c18ec3008620143e387c50aaa032209bd1050009012e1808039000a012c099c3391c21012e002804b220a0cac02480390442084c0d18be9167a12046284087a5e24b9a025c32b00922d8c01c8d05062211bc95b4039861600e2024d1a7000900e601c83c3000900e604380490e42012404380050072192418081270cce342c5b88d151dca3e8c6324049810e19240028039006600dc00c800f001a0e9c1d48603009210ac0d28589074a094c3fe82250436179c02582fd02660994131813715b5099625f800484c704542c482530ffa180c18080050706099420c826284cb049c026832118e22a12025c005006e003400581270aea19bc2bb83e100960fec1314225801a00141d383ab24ea0a520d2c6030602049c1d383ab15c22a445938ee925b6010c0d2822516fe4a8c1b84225810a1ec20d2c3011756049c411942c80930c040028039006600dc00c8127074e0eac1dc841700922b845488b2717564b6c021840b172a4a8c01f8b7f172202146554049810e0ee43248005006600dc00c800d0b1201241d28253073e1ffc41181a50602049c5918b150b461a642e241a5800a00cc00c83a5007200dc20581a504ca0f1c55841a58b12094c3ff88230ffa42cc20b8301000a0f4411281a5078e12ec688846f19a912eea16812687a316241808005024e0f2ca16871684370c040028aeb180a2a74205821a874b001401b800d074e0eac14b829f05360a34575439f8b12180c1808005074e0eac12988011152183c2ef86cf0bca179c14a8a9d04372fec190803f17ed0126301876f0eea1d640028037042600e410d81f90772105c00783a7074a0f041cf857109ee13e422b803f090a012414b8398873f00141e08571063625cc22c8cce834b049c021830116d642a45a440878dea06942808087000a0f042b8856f063600e4007800d07a210b42aa83fb09f211641cf43d1834a140404383ab0fa213442428005063600e42aa8437082e0124246839f999e337c2408b5680930e9c1d4800f000a0f042b882fd001a0eac2b782950af6476401c80330602049c0248b6b15162d2402d8b3316722dc42d180430bce35ba024c005074e0ea400783c10ae20bf41cf800d075615bc14a803300320124561848115a9012618083d10092120467d43d1824e302c5da884f0105012600291d9009200148ec81150ce60f4464d8c07010a) (ReplayFast.packedGroup 6 0x2ae20a7c7750482139439184e10b76077a0a6c48d0435046e23e848316c902860a78d170142023459240a1976e02840fd8c8081430284606814f1a2e04ac2078d070cce0e6c0a640a1823633140508ad7029e345c14c83250b222a946898ca511562eea192c11b198a053c68b82ed856205c20fdc14f23b2345a08dc14f1a2e10148ec8c808143053c68b80a1198a47ac640811b080a2c9208dc14f1a2e07ec02a81030236199c21e411b82060f640028828814307ec0a78d1723d6320408d841d013a02841dc872105da33da0fdc14f1a2e0c94689810d0cc210f48d6868503f62f22192cca5029e345c8f58c811776213442b8325198a10140488b2501763032192c14f1a2e47ac64082ed19ee0c94683840f01922c941598994864b053c68b91eb19020bb467b853b0a7a14e435e80410aaa1f3420f842114b2298467086f512de11b426a805b00621722176c14f1a2e11c422f82ec80930ac402442ed99c21f3468342138562439a0f2cbbb10aa02420a7cbb7042632040a784111649053e0a78213190207943fe90b305ca32940848403198a1034683834d1eb20f9446342e58a7e14f49f041e5829e007c2c48253021216240f2803517ea016a109c21321da2c92109c213254a344a109c29f029e14fc5ef87fd216643ac2058ca5007e33120a7cad7021a2b5c0a78b2504261044640428f813a2322109c14f164a009414f8589251e344c1098cc5007e32941228d7317d509162d0853f0a7a0134129894d07a9084e0a7840b1649053e0a791051901053e2018cc5005e040c0a741e5852e0a6c6458c0c83bf2bf417641bb92c2031c21a81cc83730a3c3c985d10ae615dc0ad926a831f06cc8ca40b99de6104477d400587220e2400281b30eb500160d9823f017213142ad81df037215540a284c9072a10dc0f2821305a618ec1678245000a06ec58f8b0105ca063c09742e5822609d472683fe837708fc1ca80b9099213140a285550ab606cc21b821305a618ec1678245000a07940ef81b903f206f40dd821707fe0b2c726830b22c245b2002c3c116ba15b42b8925d000909161229105173d09160d981e502b6084c05c84370c760914165823f17e206ec5698667059e15540ef8145101a13142ad81b909920e5417283c9226a1d541ff42e5864a274c87e88ba848b07940ad8ad3047e2fc40d980b9086e084c16781df028a13142ad81b909920e5490d856f25920f041ff421387120d1a0f2c1450172155411f821903f2087c5ae81b3098a156c0ef81b903ca216c8ad830b07fd07960a280b90aaa08fc10c8d3e837315143948427086e18ec0dc41df828a02e42aa8b3703ca06fc2ad84c50366077c4b087eb09ee13d41c7842b272d07963b98c31209d077e05c8555028a0abc59b41b98efa470c22a418b8dae1a5a09dcc4918d6102c20884611fe9039e01487df04ad02fe11c93a4817308fc0d980bf03be02e4292813b032a062c073835300f239c43d2865f039a29e446340e7871a02fc09d818b01721ec40dc800b03664344073924705cd039e0d9842b059e039a0dcc23f017e06cc05c81e509e1050e1a78212827702fc11f813b043e013c0d3814321bd04ee05c80bf02b215440dc81b3027610da10bd0590d3504ee05f81b3047e02e40ac8245034e085c278801921a2199c335865f0f4a252c0dc815b0a4a15140ef81c90702213c1fc816b0cea145c12a88050fc236b46248479027506e611f80bf0172056412281a702b6252c0d9842b0372003429283950aae0b941bd838d0fde0b8c1a783fd01164cea172c2e905ce0a8c2fd933b07f906e605c815921be02fa0acc00b002205640f48904817306e405c800b0022051448240b9817e08fc0d984330372037c2af876b0e2626144018245034e12d40ab802f27ce005c21480b9012e0b92122c143030a098a06fc23f043e013c06f8244837308fc05f81950372086441981f8837302fc0ca823f036610cc5e481df072a23dc0dc8439083a423c5ec856f0aee1aa490b4439817e062c11f855f0ed606cc219871303be0e54214813d005e473445d41dfa20a02fa09ec42500aa098a05fc13d028a17bc0d9941902b202fc389939a827b149409e81df06ae184a0efc1df087214941ca81b3028a06a41c88337247e142c2578a6312221104537450b94be242c52b84418472142a0efc1f503520d5c0fa941902b608fc29281df09fa0e541c8858d21da476419c831b070235d472c905d053e11022c6c8c72592387c30c924a887314941ca858d0d3e07d4a0d941902b629045258a43146210e41c08a348b1b163434fc3b70c2707d40d441df964247942a2413d847e184c0ae823f2832228c09e814303be016467588010fea15d48b4458d847e14942c68357260e184c0a2941b10921a7c8a04849847e06cc1c090d1069214941b983910aea15dc1498c2910920ff4269469f828a08fc2c68357260e506c292861300aa05743b487710da610943d8461382ba128c25386bb06e516362928395047e252c98387a1070207d40d481a7220a087c0ac85450fde292c609894f0d3e1b3438486b50b1a401c306839113ed16361ca93fb13c210a4309858c929f08fc0d3821f1c520e043d0894f23f6213c188494f872a14941c0894b0f4208fc0d381590fde087c4a7869f0dc23e9421483d10fa20fd4396494f8cd6)) (q (ReplayFast.packedGroup 6 0x126c12e411b8092468c3a88423023631d404f8c690b2e155c215861d0e6e1fcc2728aa689eb077c02491a318de13d427cc41318f513d61588049234614fc29c8b8d09ea281c500842d08560f4a27ac04905322fcc3338a0e89cb012429e8539061a30d45c686db02fe4aac43f84c0888b012422284b5a346315a222c049089e13942c984f710a2201c27a8c7b088a198425a8c5c89ef14fc29e82e5079e2a9c01e8be689eb113c8d58b8c89cb113c272846b88d631ea272c44f18ea2eec22284e518b911160248597109a215c048840917e6111463744e58cce01242cb84b58ea629f2239c437072a107c3ba897688d731d45dd8851100e15f48818b8c889f468c02443fd97760b9456543a18b5e4a4c02443678cfa047c22741df83be2b74120c30f009107ee024859727f205c20efc1df1622020423f8af283bf01240ef833915e5077e2368479160a2c2c2aa80490d06054458e840315fe1f7426f8aab002a14ac24787470fa105462aa86830ea21bbc59692dd0cb2177a08dc661074239cc2f883d08143027c02440818672012629f80a103be012408d808115ba4a948828ae3162e2a1c95587fd216643ac57c83c30782002c2b683e308de2c14246847b1615046e87680488103469c024c1df009202840408367023605445798c7b18de11cc240846718d22d146318b8d03f61ff413341fba16607ec2038c5c83f704a401a892b1e6e053405e8c5708c22f1a0a8c11b01020124050847d08d609046808cd11752099c3fe90b305ca100c64a814d1965046e08d8aa7010231bc0ef8af306ce0284239848108ce31a45a2815118c5046e1b38081014207ec23e846b023609045628cd102a333640a8838d80a2013c49041fb814202040ef81fa86cf02040ef836703be028423e810916210d9e0848af2868f2b142068ace810302841fe84b518d2020423d8b4481ab026404b80d481030e34272804907fa31ec1b380a10a7e14ec9a981b313360d348f78aa7171a317404085e5068e0fba1c6c0a1096a0ff41c644e583ee0d9a25ac36703ee0ff41b38295168a02845c684b50ffa42d42378c63069a31740488bf3054a230a25ac3670142211c14b88c287fb0d9c1fe84b5052b00d40f98193052912d61b380a108d612d4241834d16b112d60508049090612be5b9840316a50ff61b383fd009233c4050846b19960d342018cae805700840158a8c88ab040c3b6881d11ce001421083b88873266c9a94427869a32ba1b3c1df01422bcc1b3848315b90d9e0ef8049163a0d9c58283fd16161554213840315fd109e26f8c7687fb11dc050434790a6099a192c101103907be018808883bf028421381df03de09049fe91a718dd07be0ef8347014207bc20883fd234e04a42058c5d09be258c1928eed1ffa15dc343868b0b8a2efc87d8557001a365498f43fd882210e423d8b45078e0ff221ccc69078e102c65741ef83de10441c641efa34e0c6c21c847b1995077e050834703be11542aa83b9095e07bc631846f168a0d1c2aa83b9041e108420f8a810df207d448041ef8aaa083c26f84210a5a07bc03444af88220d1a230c53f0a7a42f222ac1df084e0d1c2088c6e888314f429c8a58841f102c2088c5c83bf109c05083470a7e469c0ef820f17522d94318840b0ffa32cc859803f254a441464a8cfd21d62b12107c43f234e0f0495283c7078644142b8800f08ae1234107844107f9083e205820e888314fc318840b0ffa32e46438abd1565077e1a380a1234e14f421c846f173a4a9431883c3220a335c20587fd03be32a4859803f253a322221cc31b16b1109e209834687fb102c5a943e585462bd21a3c049068e31ec1f28cf100922ec429f83c1254a0f0c882831b0ae234340078acf19b6115c955848d0ffa2af464e43e580920d1c63d8049014211ec8d38b72868f0124050834708ee33c2098c48d083a0f7c53881310aba011a1b3c46b01410d1e02480a1080a11ac65f8cdb068e11f468043478a7614e42aa84df14c10c9620e940d265e258a107cb9717520f1c5ce41e5853e2f7a06acbf301223172024c6670091021e27c889b22d2123c27083c88093476402482b101aa0234579911103c9012606a8405011a0284158808708fa2c442aa83b9064a11ac58280490a7614f429c8a5914c2123424784e1069e0f2432c8038810f03548ec808d0142021c107824188ee5002107caf303cb102463740878562028404691d901aa0d9c043832504820a3c2f1834707ca2d14634846118c613e48ac820f0d7e23048018c7503ca2fca1f2c40508ee2c2a1a3cc5708ee323a120c2b1064a0d9c147808723b202841a3862704820e36634846118c5090615880a1010e09021a3c24116890c96332874b0c450a3e32c925884830d9c235847719962d7c333862324b21d2c31340d5a3b2012415880a118ba11f48898cb2810f028415891d9090612048898c6e809317cc15880a10e3605c42cc8667009231d423e911119f9012615880a1011a01240b88599154a199c2b8853d01aa2bcc5c68c57010e318c1208aa7021a0a3c21e84370b4e157421084ed074d0906012916701d20f4a043c6670c46119c637839b0aaa1cfc3a58087036639fc1e440d58cce035423e846b2222334206ac7cd01aa07ee23e8b1081ab1f3433385f3023645a427683d301aa043c1d341df888e) (q (ReplayFast.packedGroup 6 0x30e0408049020e030c55382e510a2201c09c8c7b03be31745c681e317e60a6c5ef820f18e9078e040806f0a7a0db42ff82a5178e43743b241df80de012420383d48273023403740c3820e0204037810311ea00bc0248683018604e42ae800507b23f5491384ba827304e4037802f020623d4061853b0a7a14e45348a590772298428d849108a231bc67581e2827301bc017810311ea030c1cb90fc820f01240378107005e040c47a90fd01860a5c09c8397257504e60f48107175a14fc29d853d0ff21ff485990b508c20f3c1e681df0006159423f83ef0271041e0f481fb0092041c0f48335257e2044024433580921bcc0fdc3fd10a2201c1778bac83d307ec5dd90b31142168408380490d060f2c037802f020607a20fdcbbb10a2201c0fd827f152507ee5dd8851100e012403792ab03f62ca423f8ba9069a05445cb8403176107ee5dd8851100e4aac03780a7052a2ea42068401176207ec5cb41e9893a451432486c7086e4afc1ca8a9b1236030a09cc06f027232e2083c1070092164c2cb806f1a1a28142068139869a33f2083c0490b2e15bc341806f03d20cd465f809921e2442409c84ed084211fc1d38b73020e079c8f7433580de012420089db1a0107a6024806f0806103409c89db196504e65dd8851100e01242cb856f0d0601bc618834d21e244245d484eb09da10842ef83a70aba04e4955834682731bd426a413180de111419a813118d201bc024813903d211a41eac9db18dd04e619a813118d201bc220836710da212c2308bc707aa04e455343d5809214fc29e8045253a0f5463a859f2381110622d8048866b04c4024846303d211041b3833488b70c1c60a4445a4fe0122220c86d109604c402491a309ed10fe1b3804903d20cd618391a3182907a60378049029749fc5a2413188be01242368131061e2d7a098c46508da10fc0a5836710da212c098414b87961d8c0ff82090eba052c01082e5008a214485987c9100e22840f4833516522f7c24e87db00d50cd619a806e83d301bc0f48335852a01241838c2283d3012429d853916da2d9495d85930de61554020873b0e8e23142208a610c7a1dd20a5c1e900de01240a589db16c9052e0cb806f02063f540a541e980de2a3414a8ac4829701bc017819703e2052a098cbbb08c201bc024813103be1bcc5bc810d0bd62cba0efc06f16da2f8c09cc103178104c623082e515320ff45bc8048823727a4024406f80de090408d81310aaa04e40ef846d16bd077e09c845f00dd04e602481390262046c2ac81790aaa09040378b5908f2332a0bcc4df02a6116a098c06f066a11fc0bc8ce708da33440988c9503be33f45dd8851100e220c5d441df80de0cd423f817919ce11b46688131192a01240ef92bb0ea613d422281e910a11116024846116f22f7219ac24100de077c2078b64826304c409c420f90224aea0bcc24100de053e23c847116c904e6222811b0aaa077c0378405048201bc2398b5282370cd409c811b02f104e608d85390272083c0a7897a841f06dc29c890e829f02bc0ef4139887a06cc09c8049088a083c1f888648273046c120806f03be14fc29c89811292103c09c8b648237046c107811b0092165c3a983910c4a17cc222411b809213e43a8852b009213e42cb83b90882149433285e10c72198c28b814f0be2046a292c3910aa5145e3a88597036e199431c86630eaa328c9a444f989f20cd2285c66d079113e6120806f077e077c2028411197e2dcc26f941289eb09040378b7308fe3402239c479195d11ae4378366888b01bc0ef8405081e32ca1ebcc4508e2312a19ac53b0a72298212ec7510be6505a121c767161215642ab80470da5083e03781df0822103c6804205a31e21920e7c73d0cf1046e3a885df250501be08d81df0a7e14ec29e853900de295c52c8a4d085a242c0578977013f14940df824303f101be08d8081168a077c024853f0a7614f429c809f00de31bc0e7897512f625e4216842b0812104c62e8c7b07e2165c53e87450e3e11ca037c09f023602045a281df0a7e08142aa85590aae31a403781b3085a25d409c893a80df14fc29d820f015e25d40378978841f14fc29d890d121201be231806f0c1e318a102c09f02f33724024409f823602045a281df009214fc29d8539040a027c0bc8a6114a2149c0378c69257631d462b8bbb10a2201c4418b8c80df0124255846318c61a0c26f820f18f6165c5968a9b1ab201ba0bcc53f0a761554292800518d2293c49f842d02ee504204fc0490a7e14ec04f8c6902f215642ab8525149e108c21284630ef6318a0bcc049013e31a429f853b0a72298452881bf083a108c1eb8425041e19bc63d894125e2165c0bc87230cf230d2102c08103be14fc29c8c6f040a0cd412e8a50866b0204637811b03be14fc29d824303f206fc527825d883a102462e4205810231bc08d81df009214fc29d8205072a090c0fc8219037e293c2158a7f09f108160408c5702362c1c0ef80490a7e14ec29c8a6114a21a040df8b3703f2084410285970b2611aa102d415153615cc19a84290b0a135427585de83d3201c8d58ba88237077c09a84f50236012434987610a7e14ec10281ff0eba14e45278a510a4a148c4ba873314a9046e0248445234614ec29e8539083a10941078c7b0b2e1d4408d8a6114b214d436483d703d2) (ReplayFast.packedGroup 6 0x165c59686c705de2f843fe859f216a400c0488c00810314f4036c48d1385017e001804900be2204000806f0802103465785dd19e1017e0018129000211fc2008b5f029a2d4a001c05f009214f40018081014230d4637806d18c612344408f8322e22f1c9208c15062a26a2036c469010231d400f8b8d25561ff4435843e80bf0c2c024401f803e017c0008abf00562ab40508ac500de0d1c20085dd1565017e00f806d0b02000403780931746040c016805f10b2201c1298bf5052e237c5af405f800201bc0158c8f00be02ec657409380de040c47a8092812b321c2018c9c812704e4037406d805601bc64c83a51595007e015806f0092000c036929118ae2e3402a801f244221645a28807110631d2036c06f009249fc553400380020124634859b0005007647a801c8007000403791a918d1000600184790001007608180c3005e007202fc09917c9000e015806f0092000c023d27f18ad007e0378103018600bc06a801da1362744002813d0771000e040806f00060e9455340038102000c1d08c74800702045c692ab00920204000846318c61a0c0bb801d0a7e14ec29e85390ffa201485a87c710fa3ffc03684c1178e000c23a86c704c231bc62e8b2d07de179463d400180de0124000814b000201bc02381e700be4b7c0d98191089e03545c68aa710b2007c40380c7052e093a02fc06f03ce012402f806f03ce06cc8f74047800202f403780e3012602540ed804723fd025600080e3036601bc8f7809380de0124049809509ba0c1c90e927f01aa318c2358c1481c701bc07181f125bd038e02480e300bf468c024806f006a4c7c6318307061a305461a80bd00de00d408f867d06ce21cc41282f3062a048c02f8bc681c707c403740bd805612d402440018482000205bc129006a06cc98f81db03ce02dc9378165045100060378109020e00ac5a580e3095601bc024853f0a7202f4098817f14a21074978814f283600020bfc13100562d2c07184ab0a7e14ec0bf8a4f029e15642ab860e82ff00ac5a5806f083a10ac5a9820b08062dca098c02b16961d8c29f81ff04121d7429e853914b22934485841d08562d4c52d87db0806280c1588b72817b041c05e8131037600ac5a580490a7e14ec29c8a5114c2108c0bf86788377041c05e813100921bc407184ab00de14ec29e81bb14ae10d497a867a8377041c05e813100921bc40158b4b01c614fc29d81bb149e053c2ac860e8377041c05e813100562d2c024853b084619e44e2817f81c613840a7413196da2a34255853d0a7206a459f817f0db624f44a08431128902f60838a8d00562d2c02484ab0a7e14ec29c85930b5e04c40dd8b3f02fe24fc4a0893b0e46108c21583d1017906ee14580488263012414581a8820f00ac5a5897f00dd038e120845f16b1030e02a83d8817b164c2d785d281570e348bd402b8a7a04c406180ab017a038c0158ccb1572172c66b402b848202f405581bb0056160423c8b6c805709040dd810703e6038c05e802b015611e45468b6d03d212f46518b3e83e702f4061814f16be11fc67340e3815601bc0f980e302062db40988cd7017a06ec4cd935308e233f20f9c0bd177642cc45085a10376038c098804903e62d643da825483e701bc08180bd0376038c0f98b2900de266c9a98471175107ce0378103017a2eec85988a110a2201c2d08581037600b43da81f304f643f414b825683e7038c05e80c300de0f5c21c8b3e837702f405580c319da2eec4288ba3100e09fa071c0bd0156030c098806f01c6332c6768bbb109a11fc42b81e30177100c0488cf101763002071c479017b02ac040806f18ea2eec426885701aa02f407187b3154d038e040806f018631a40558c751776213442b813118c6035405e80e3168a21443e480450f8902f604080c318d202ac63a8c6f017a2a9c23a84e5168902f604080ab18ea2eec426885700de03540988c630206274405e8b45071a03da05ec0810262318c0618c69015631d45dd806f109a215c06a80bd178e43f414b8b8d0b0600a412240bd80de040c05e8475168902ae024806f0156198c15a8593051e430413583d11aa1041e084806e815702040558c7b018633c4120847916e502ae040813100de02ac0838c63080632a4206845519a1041e024868301560434301859301860f2c037810725ea20742b38a3708ae247c87d4107821a012408380790cf5041e086806f020e024c04a866f11b9041e037802f0092164c06183cb21fa48a45d983970d6e4b22071d3530366038a055c603018604c40248107080610340f982e5037621443e481fb19962f4c23c80ab16b209561868c3c83f704c40f982e510a21f240dd80c30092078c23c81e916ca2f7418680ab07ad07ce0378ab9158a0d3455941bb8092164c0dd80c3026201bc0f98ccb1952334423c8f5916b107ce061806f03c611e40f48cb316ca026405e41e9818601bc024834d095e4d4c0f9800083c701bc2138ce6817b00d409491ef017a03120ddc1b70b99041e040806f154e19ac084808105ca214440380490262318c3418593018601bc21e843715362e342c48107052e27743ce81ba820f007c12940c3826202040618c63020e077e654840300de023466d41078262030c0378099020e2ae409cc2af21f9041e09880810186318c5ce802d0b1e0b94428880704a9))))) (q (q (q (ReplayFast.packedGroup 6 0x363478f92ab0ffa428487982b70582495c7a641dfa3b2469c0ed81cf0672077c18d81e3a0d6120475e41df83b6073c18d906283b712342ca41cfa1da0c6c20c83c10ada0f0c00583e3091a124c67984250846073c0ebc5550e2e224a0e7c1cf080e104c01f8e20839f38bc205803f20810736151869a82cb12942508165229506ee27084e9128612820c3c0cf01ea46bc93d41379baa325a001c0031ada061c8f58fef026e0abc96a41379fd247ac7f78033021a04dc7e9892b25a904de8f584071fdd000e77e8003254a3fb2001c1bb1fc6061c7f4817f00063f2487681cd17be15ac84b87fd0c9203a48598136800700fc7e981cf235215b4679800313e5073e2048e02839b380c65a829f02823fba0ddc17f030e11d47f44187830e44146b64187a3b23fbc9528fed1dfa061c7f190ed07860f04701831b001e15c40f28fdb08ae1ff4242848d21664a747e44187a54a018c8ec8fef02fe12ac0bb81a90e0e251418d8fdb078e43b40eb840b1c0505fe0c38e8302fe47647484187839a369c0c384051d0d061e0e781871d2206ec2f983770376061c74883bf0f9a22720e7c1870cce3a420e6c187011a3a420ddc1cd1b4e06ec746840f1d0506ee0e68da70376393c8ec8e9108163a1c01f8e85039e19243358e8f220a0c8469a41cfa3b23a4472781cd1b4e102c743803f1d0a46ac3fe90b303764a9474791051a6a425c87580e904b506ee727829f03763a420e6c08d21da3a0c746840d1d2106ee14c81411cd5061e2088da7055e10344678e8c82ff05fc02d81871d061044201840d1b4e3a1c746834d13b60a0a0c3c33900b505fe349817f06363a240dd8e8d078e3a1c205818683771a4c0bf8413030f43b46d3417f9d06227445784110806369c1a68e868043009c010802d1a3905a616987d282cf274c8d3811282c31824901415781a202fa0a9c20d0f29054631f86431cf644542cb82008283199c153812b26c631e2078c2a3219d02ce06e8053048e02cc0d3913f22c2055c2ba838b22c639343d1808e81bb014c5f340b3848e056c36840a5832e013c0288896807706cc0ae91192282069c02a90d101ed00de01b842d02a100de06e810903a606dc3b9876b0c521ddc08681b3028202cc166803705461a1476d80bd083e108c3828c490076087472190f5267203c4532403b814a0c2401d40b383a644e405940dd81ba054601b80b281bb074c89c842d03a606cc06e83910e6905062d581b726b503761dc86450956074c31485bf01ba34dc52280f18b7e47443238ca10c16181c4b489e7072e28b206ec1b70956074c15d40b38d0a0ee405981b70ee61dac05e8edb00f616ac9ad810901fa043c3bb80dd0082130c3c48b5b07ee22ea06ec76b0eee49b48fd843510ea0c240b040b383a609b201bc1b7059a02ca015c0f105710076335803721da06dc15780c707122c0400e879f0c6a0b7c0a080dd011e06dc01b82af018e0e248768635028200ac3cf89610bbe1c340a8842b086200142aa838f0fd623444c889cd124a26dc0b388ef0c1a08cc9014151836e0abc25580c707124a1206ec6350226037487e4141836e2c043cf87070092247408940c5877201f4868800513a100de157866b06ae0d2c01b90ed0a8206dc4b08b010f3e1bdc261816904be0ffc32f87ea806f1e7c33381b7018e2c041aa801d077227fc48d82df018a05041a780e5006e054437b86eb0ce21f441b084eb0a1905463de830b0e0247745ff9354829f0d5c2d88f9882371c0c0f6805d8d724ac200fc8eb00e5007633581b702a200743cf805d029e2bec87681530226347c38187f10b76434c4758f830d4a1254392811b003d054e3cf805d15f605440a783c9036e0d2c1aa909905520abc2fc82df0432084407288a70771054602e879f029e19ac6f287ba80bb06dc02e8059025e28820a7c7710d6e070a0a6d06d0eb1052e027842880ef003400888e300ed04f67888f2682733f847ee84131bf502ae4cd80ab146d04c641e87eb039a314c2478c588247119c234805a81ff237401783d9102a03fc25d411b89521094194410788420dba081c24917e1038e1dc863d0a59035604b924c8193144417140c3a84e01ca05ec59309ae175a05dc2c3051902de7968f348143108c1ee406d943601b416f407580ea0b7a04ac187030a062403940018002227a049c749126502460a98068810301448bd406f8bda09d2036c61506b5017e6b8849f0c560324760404983da1e02015c69d0d4246040e7802a808f1fd41ef402b8e7a1a8434e91810bbe1e7c8c083c90d6a185c333802b1a5e0abc0db87e500e500ae35a81b7054a3a9404b8b0121fa3b3c089401f825e0e62001c1e11199000600083a100050006015806f00920004647801f13b6325200fc02b0002323c001811b193a01bc8d2840d18ad000e015806f0092000c023802b00060004647806f0092007c64a8295169611b46448151069a025200fc02b0006007c23f8b4a803f00040158003191e012400f806f243a124405b840d04be0ac464e401f8056000c2328c88800700040248003003e017c5d18ccb08da2d7c1838c1f05de21c41b3405f8142007c001806f0a7e017c0368cb308060234680406d88ca077a02fc41d1381007e000853d003e01b45d1401f80921a0c00f80030042000402f808119da339c0f1840319e2) (ReplayFast.packedGroup 6 0x235c189831501061a3c0fe40aba0a2008e8829075203a008c08080ab034509ce14b8c16804709346358e491e664074016907d021a0b4481e85a1004609ec38389110162484a011c07d032a008a126c66b0041084613d87071395061e8d38339016a0b340d992a507820f0c2b6856f0ae2002c007827306224c9c1bf8b4d15fa13443d08de0829b16a472240c78c6e1dcc3cd8305029900ee33580c700c6093416c82d3036e1ea4108842b111a0ccc2af91ad220a13f400281170076061c4d088ef1382256413c89ad057900ee46a8c2907b600ec0ae84990fe9061e33a81b70c921eb44d088ef1382256462184ad02e6033c4d6822d0b42318440c81870462100c1504211818e46b412682d905a6031c0c681b7048610ac868836f0ede305c2aa8210818f0e2406342118f5a041e1528076818f0b6408386670422044c1f2838b036e031c3d68959139a148403b4211820e10ac43086670cd60b640db80c7234e045c14d8cf9042238646d98d2b096e3732083c555020d07ce11680af03e50a9614d83950a36273214ec30901ad0a6e28e895885330e4c1744295861622ca081cd9911b2040a147c0530bf10a0e290882e83bb0774695898f1b2d09fe36d89ca804300842ed4077987e01dc14d829f1bd109ee92d864d001109b631d8b6884d719dc70d425f855e2752083c2d90f5503ee07d810681bf037c46c42558afe20d2096c6b5117101c60968070812f003404b40a18b66028205dc09b01750836106850684a71e6441641998bee0662127c15b0555064e1e283a8806b00d40c9424585ee0cb2121c66704860ac473842438cce0ac49b142418bbe1aa2118d2991105087621086f480e3126c8b58070842b2ef43f8811284230edc6fe420b91c202bc48a4209a5da22d20eacc912486080c0ea888a840308c428c86090ca61d7c40b4097802a025c5b441fb883a090c1dc41f38c0e1e1a0f2c00908f205fa093c10127d9044628f86a680ef390414c8f7480a31e8477140218cd6043401087a10879008e844844d1d3a11ec80e4021821a01f41ab80210cd6008c35292b90b9a014417d8d3906ae04341c381e480a30c3c011c10d00fa0d5c010866b231e434403c8c3323f6185c89f8023032212fc10c805106f20e1c9ca82e280a3086469c4023821a01f41ab802123f630cc30b913f0cd601ec03c82fb22c6151c94540218cd61f9a00dc02113e2352400d8dc28033008c828810d0046006403b805100a60b6a00cc1f31f4a0064093405183e607ec383810d004601dc16d8051040217fc08891ad032220dc5e4843c840307cc0fd810d08423e941658707251619ac0ffc387007107ee18780228103061404041f3842a008e8418657220a36a46e180231ca107a631d86370c72381c98141e79ad210342078d6b011a34820b8c17123b235120b8c1e702e2431c0f48299081e3d820f4d0c702e2079c2078ef883cf351414b911282e3351414b8667222235148ec8df302e2380c23e8dfc82e30a5c2cb81710cce154c8ec8df682ab06dc01c414b93fa06dc47d41398d9a3072052c197006202945e54127a1be038602a814a8077057401d84a6818306cc4cd40b383663a62021c6230d721dfc55140098012359c02180530aa203b402180091ace049c0868c79016614a2021c1270012359c30d8f3d1dee04340aa8fe10b1207947ef80e100863ee406087f90c923e8a070c0091ace049c0868155027243f463f40c18012359c086812705c60adc79e861b03ca3f7c2d18ef702aa3f842c4852900f243440f38031030a437c070803d018237ec63f916483cf00246b3810d024e0ba4294824702aa054c41980ec83cb19ac8d686850cba463c03c90d105c6187c9df869b0679055609381410cce31e4171888d0f0504e663f80971cd1049e15782b101db00246b3861b230e48f2075c7a1011d010e0048d670c36461a004c009055e049a004c127056200247ef92a524790026093829700863f840048f3d1dee2f7c0768fb917f2100c07540ed80863f8430d91a91bf604e4205833903e63f2a075cfc304c23f2a021c0630b0d0026031800903d2079a004cfcb0c3600241768fe080133f2c0048dfb021207ec7dc840d1fba0d347ac82828013002407580ed02a9002600d8043001201ac0ff87be82ab05540f281ff9f96168c85990a124ae10447dc803f1f8643ac18b938c82ab029c301923d1f9615f4021803f1f860554325942d1a1222843198bce82ab3f2c01f8fc3188205540f2c7fd03c905562b4801b008642cc85090eb253a0dd492b938d02aa0a749ee903a8013006c7e5804300d610443df8fb92166428401f92571f8643ac9c6927b010a218c43b800883d3102c6fd840303d23ee2004c04521664284004929d0d620dd20fdc61b23520ce46fd81fb08163f2a0fdc603027207ce1e3942083d3186c8d441e78b0e3f820f2c1e51ded078e2c48fbe81e708e406880f30d19077e39c865b1cbe0a647364047884a011a0edc8fd059e240a0ebc38320ed048e09181e2839f143c28d89d8816b43b40ef83c300160f0420c856d19e60f8c2498555016a18e421281d6816b076c0e781df23b20c6c9529067220a363478f92ab100a1f3c71983c30032002c0f38f6d0532021421e80e9036602d40e48afb1201079e0e781db254a44141e1800d063647641e0856f20ce)) (q (ReplayFast.packedGroup 6 0x41c0c786b902be0fdc2fb837107f64674074806101264d92074c1b701d22e0c0bd89c9136e37ac9d888b4820f42fc03b816d02e6103420780450b1e232c232847d03be38cc90e8e4881b3016c01b81d301af06cc8ca80cb93121ae4049927080b703f43d0803700860424125842d021a06dc074805b0fda439405680990aaa2c2485f876703c604b46a280cb181e185c367826680b71e8401b824b085a043495283390e0e39ec54485550326469c18d8ef51fb23f5c02d8d64817b06cc3e5407b8836338c62340378496035c05e8d57036e041c03d80d90d6e10b401b83e10376463c38b8533072a0e04396410781ae041c06c410fa54a0ce411141078616088a06cc1b7085a010c06b87a101b20cac125810681b70e0c77f40d9817a036400683c30616043a06cc0bd00da042421681b701b20a2c8c792a507f6036c09d934481b3035c05e806d021210b40d980d9021e1c9c4e18eb51249043e18488c681b302f406b86c7021210b408681b301d2469c1e091750636420c2bd84b11b12416c16b9026817b035c3d08043021210b40db8555098602f41e0831b078615bc006800f07f60dc41df82a50a6102f606b84c30f42010c125842d036e02f406c410781fa1e2206cc3090dee0ffa05ec0fd0179035e184830b01ad010e125810d021203640218255021e0b340e9842d0366041c03985550ab6064c268880f116205c409581230e5e469c15d8eba82470ce412141078616010c18480d680870954087824b021a04242168043126a355c036810702ca048c0a8873b0cf10596086810f0086092c06c89350f420ea42f4867902c9054603681230cf22c240db81c102a22cea0e0c9dd08950546091829f0d81048e9a280db053e0702083c24b00860ce49529129021a036449a87a1021e0b340e981b3036e0f0c0a8800b0585010e3d08255021e0364084824b0aaa130c1d48043077e469c19c91d906360aec0918ba08087095408482cd03a606cc0db821b020e04ac9128043232a05c2083c55504aa04242168119217e041a10dc7a10496036408784c3075215543638255021a042421680e900da1bdc37f83411326261c00d82d7023205b685f821b1885059608780d9085a059411141518f424a941e083c30e0215bc006816d05260dac114410f821a042415b82cd036e03a43bb803705920b14087877f06720954256860502e621ec09bcc97026e36ea087c109058a18fc01b82cd036e0a742aa810f234e39f40a8822307860f04007857108ae24a44c8415182120b3408791a7058a074c0d980d726f205c44c8410f853a1554084803703a606cc087815101ae4de445740d7821a01b406b4151859a143412580d9058a1dcc1118e7b02a222642a2809f19c9043e01b810f061239ea087c2cd036e043c7b88622821f06cc0e9829d26f2043a14ec10d006e24d475c806d05390bb652e8008821f0c2417691a7021e03f4084899d0366090c0fa85350e861d3c7b884cf15020f2424b822885df0a5c784817085db0c2408491a721c905460368150823f047c17a407f820201fa120d13704810b8e9e9845684f706c4171409180123b2c13d86d701210b96004804104850a667898f2b08163732133cdd71e82104479d4213821e156421e41759bee1fb433382131bee090c3f68667086e107420b8141041e05d41528dfd1f8a3f947b08ef91ad243ac4a690cc84871fb4095817104860956166899084871fb40e992d6841f090c3f641d183a245ea0bac2a51f75016e02d817504ce1ffc411846704aa12047514175890205fa02dc00300b611a40ba892d205507460c88031032a065c47184210e3905de0d98298818701e427890d1038d02f61958788817317fc1ac409981723702049c6850cd60bb4061838705da030c173810d05de1b8437682e50b26197405e80930e1a0c3c1c8919505ca0a2c1078693013200240bf817703a224dc636894681870a2c10780c285df0a2c2c985cd060a0cba176c2e50516083c2c991ad0b9a01cc49a80f1086d0b96126820f051627aa12ec7a52239081637c813f038d02661028d6b254a358420684031ad2358c9528d6104ba35ac04c84111a4102663358593186202641d183610aae0f44280425d8cc209720f1c58f03c50a9e3d7845d0252017a0c1c14102e100861ab84c90d46267c98a8c33072600841804001854e060c022800085c702bc14141658f421adc26181650bd20f22000c78b073a1b7c24585a50d5a15fc97085a10d2a228441190b30ff61c3c854862f00010b6e4c889b711de273426d89c080db0ac40368916820b01540e1406d856203f40e982db036e04ac50d83090616041488881b30c461d343a0877900da1bac279805f0c42285216dc1b703a618a419b8603139247a44db42c394361e0403642bd8ce61fea15dc5f5053e204a15ac3b700750ab612484c524f1026e04d80a308510aae45f895a80df0b1c5f8806e85532ef46cc86fc840b198c10240d5820203520eac51903a90a661c58298854f08d44d18344854302ac011424f849e49820d1c38723ed02ae6e9829f1bd9024671e84112021020e36d8fc080473ccc04182ad0046407405591ad032e067402d846d20d64074635901509be0242055c551010702ac0298f5700aa40f40278023235a068437a91051fde016c030901d17ea11b43fe906b2142) (q (ReplayFast.packedGroup 6 0xa32047c22905de10a2040c1450956037c0a9866f139d01f608b81e51be501be0db803127261b9c0c88031036e13c403c8081095600b44e790fb09461ddc35d845909da24e41dc40658cd6006688286e7005a1e7c00e81b713fe0ee43338079003222ec20e8421057e01940cb86f50fd60312032c6e7005a0ee400e8667003222ec20e8509057e10ba00cc1b7005a019403c83b900de1eec9a487070fe600643ee839100f901be373802d07720634263819d0032023c10e40658dce00b41dc806f048e06d40718019084201940c6808f0de9019601683b900de1b9c0da8019083a038c00e8667077205a405c81f500ca2642071c66700de007445d8169054a01dc4c8406f8dce00b43cf81b713fe0ee40378197031a131c0ce801908421bd40478193018b0664371850c811f0ee4210841d00d220dc07183950d91006600e86c70cce192406d8019167603a42cf85a30b4208541a791df020e3d242088dd880df1b9c01681b713fe0ee43dd87f300de026c04780c5069e10a414880df1cee038a062d147070202e2047d349003a199c217850880df1eec3f991430f3e04b438393490dce00b400e81b713fe0ee4333806f05f610a404785090c8203141f88f98818b1eec383867f2692114a047c7bb0fe600b40db879f13fe0ee437382fb085202e40ac808f0bf102e629684df00fb450c3cf812d0e0e14b431e86690a6901be0a28031243a01bc07088bb0c0243fc297406f83a21084147402d805a44143738555179200ec03e802f00dd01f601686e7220a06342aa8bc9000a157401d81b7103e01be00f820e805b00b433581b7085601bc03e825d00761e94333801f0e0e450c09680b90ece053a05cc03b005a19ac0db807d000a007c03780b9049201e4868865f00c612fc17d82cb0baa27344d088ef12b226dc3c580cf015e03ba05cc03b0f4a014c047801e80df06dc03e825d085642fc002824900f2197c335802d00761e94037801f2692450c35187eb0a6633d427d406f854602e2032c1731bce11e40ef402d8cd601bc16781b7085600ec031802d139627044db82f111dd00b6882806f052e06dc21580c50cce1b1c4c4926101324c8c13384891be602649918267005a0192037c1b700fa4344882842b018a0974124803b0cce439416f83fb1cba01ba05cc1b700fa4344882842b018a00ec3d2866702aa02e40029051098a04641fd83f90bee15cc2bb88b322e61b1205cc1b70856031403e815521a2441401d866701720fec09590e4817306dc03e825d0856031412491050076199c16f8e5d00de43940db807d00760554095406f8ae61d9c03780b882ab1324170415193f623fc4058a12826b02bc911412b8222007c17c93788223007c9bc81b305d24de49bd813b23060cdc095810304421be40d7813502b64ca40d989cb11de26dc3c8839312b226dc08889cc8277018c09d89b726f206cc00f88ef261208e41da88430fb2236c4e0413ba6f206cc9bd801f01ca04ac124800517e206bc4ac89b711de4c2428e940882574de40d9801f0879048e09189b2824325f44bb897b096628ca00fd37b26f2007c0028145047e4a1c79a401f936e4dec19b8121233626cc87182eb26f2256432a801f0f221d5c8628a6e803f4dec19b812112b24de4095801f179a4a1a00fd033003e2df2095c9b726f60cdc090919b1366438c17581b1036e23bc9d3883b10620d8c38686c326f2056c36e850a824316b40db89b711de4dec9bc815b0cce0cdc124800508561e944ac80af024208840818167027e469c01a8041023242fc0f4880925c64b3c4e589b3054a48c2090c1b711de018c3c287d50fd202bc19b9105085603140ad86dd00f243443d280050fd60484020819705363832090c00504923cd4219813505fa13f40d781208247273432a8958821b051459b4109845a08e44b841078b42168c7a14105854a02c42a640fd8792124c08240e98b061a5a00ac015001a2da414282e881b3273c2658008817b00dc173405b8ed2123c3f54043a5e2331a01bc10d00860e4c02d8073066e00dc1c5888880c31b5c4e5404381b201841c380bd0c5a010c4df88ad12ad0366021803701ae02f601b89c680c306dc03080bd006e2992030c0bd0086074c01b81b30e6a06dc50b8a45116a1d7c03040bd83a606dc05e80d9008603a4100851921ea291a074c9710a2a43d206cc04303a600dc4df80d7a51243d205eca0d008625949218895108a2f540e989f680c3281c534928902c1010e0e9839500860cdc01b92648087018405e81d3072a0e4401b81b7008502f60868391050101860308395017a074c01b81b7139226e44ec8235039e082205ec061072a0e440db82370072074c01b810d036e24d425589c921b22d3c3af854a80c302f403081d3021a06cc49a84ab124502f601b81b3124d01861c8815480b70e2c01b928680874b4c4e48609169d00de0e9804305be0ac4030805b006e04240e9842d03664de405e82e480c3018402d803703a606cc9bc80bd0011018601b804303a6061c16f405b806e074c0d987a100b6018495283390e061ae48ca406180b600dc08481d3021a01840ee855501ad018602d81d300c2063c21680fd0f4200dc021824b036e072c0af927d019615541b8882b061e455a030c05b01fa1e8401b80430212092c0e9842d036e03642aa81190986) (ReplayFast.packedGroup 6 0xdc2fc40e3806e10ca06fc03711e5036601b84d281af00dc08b40cf806e23b2066c0371601032e01b90d0818f00dc27840c5806e4bfa05fc037120d02ee01b88fc816f00dc48140ab806e23c2054c037086d027e25686d50085026e88584131361023e1ef8b6f087501ee01b825b1d5501be01b82e880bb1e7c03987bb22860b3c02e40439ba602ac7bd400180020ad40214001800226dc1c4806f00f6020601b88ef12b2271c0ea899080f70e2c4e6406f85b2010e4db80018086271c047842b075a00dc037807b0456000419b8959075e210c3ec8080811f10ac1d6803700de01ec1158001066e199c4748909011e0d2c4888791068a210c4338295121a24c438c81da811f0d2c474891311ca0604488407b86920002037c043138e0e5402889cd00de48041c8899080df023c028c03711dd00060218313006e014403780b7138e23bc1ca89cd0856023c3c883ad0d8e007c05f80b1132208e41a2883b1036210c433883f117a21dc3f188450c920b3c49289c11342000403d408f885603444e0406f875a0144363801f0f2201bc0218037013e478c8f880a904b20bac11c83451076206c418809b12f602ec52880d1188e3e2c04740bb847218e405780bf04060a0c534879b0e160f2451d870d125d026e215809a813f010c04f89c6811f023c503409f80a20eb4363801f006e08ac1a2842b013d02e68768d20813f210c3ec803712b223bc040c1351381014601b88ef0086271c04080b700de0eb433387a50856272c00e80b90cd60144065833902320fdc187809e817300743d2866b01961c0c2aa833902e9020611c8043075a02e400f8a670856210404040b980de010c05c866b138e1e7c381801d0cce10ac19c811912b20f9c05780f3138102e63cf941c815302dc0ad8667121e092401689d30356155401a91a70fd901be03780b7075a1ae400f86c3015210ac06c40b782b602e2054c6b900de026e0ad83ad003e0ee4124802d13a606ac01a91a70aaa05d2037c3ad0d72007c36184d10d721b0c176404380de010c0ad80b9016d01be0378cc70956010c05480ba808701bc66384ab0086152406283510136089a062c349017701bc6748cc6816f08f43cb806f0766210c4488cc7095622fc0218549015202dc36183eb024102de25580a909fa1e6c2a491f1245e031c1e4871f097234f2054c66b1e4501be1d68337003e19ac35c80b6808701bc021815b01520cdc05cc0492651010e2a483ad0172007c02140b98d7202a419b866b016f234c3dd40a99f362732037c549075a01ba04dc3950cd61adc22487bb0cbe0cdc33c88bf0e3e144c27f8978811f0b3c512408192fa04d4529407d847608cc0848a45000a24da03cc037087901469bc8051232901d608088de80df271c06b89b680930064032804907220e24016806f0dce051411f8075016e0cea03ac02d00ca0e241c88049003201bc37391f7143227ec3c881b711fe199c03191050012054453a818d019a033c48e8ad313ce43940ba81fb0a2101be3738391036e0064032806f0c920e240a58049005a051411f8075016e23e203ac01900ca0e4401691f7198d01be00c806507220e2403792e900ca00b4373823f028a012481984cb1e6901be01680650dce0e4400c91f7047601241c480630292331c78e878f05723bbc1c09039111e27e43eb851101ea033c4f1404987220e24333805307560b7c16386e704d201bc0c686f504c62b4c0df803300ea1e7c128866b072a1ef4024824104e901d61c4839100de0064255802d25360e241c8813b05bd01be373823f07120e4416f81b700a601d40d382250cd605f42dc87bb00de01f4974406f8dce08fc0db839100a60e2403a81a70cd605f42dc87bb05be2bd4163880307da002401686671a8a30da02ac01f26a10066335801900de09cc33586e70cce01540c6819d095a22a404d405581021b9c335806f036e01e48688273052e199c02a82d3048e12b410684bf05f602e202ac01f00a901be01686e7052e01f403780a9011e06dc03c90d1010202ea047c1b7006206449c9808f09e102ee18881d9216d02e63d382d3048e06e414884dd0a8502a6032806f04e601543338061054101be03282970d26015401689cb0db601bc2a782de813701540378297221a0b7a047c36b041a14441dc40818dce056c03e871100aa0a5c1228081003e0b4c12381b8810301f4373917f060a3bbc18982730cd6199c32484ad026e310c77290b080fb014c2a881b71ae619ac00c8297036e01f402982c121a202a203ec66b0cce19d402986e70c9212b40b990df0062077c03e91df049e167c18282310906374a03ec05500df0b4c00f4055852e305c3738055033a064404081b7220a0a5c03e405580aa00b41dc8639052e1b9c333806f031a023c0728d4501760de416f406f80de00b403286e70012054c17d84dd139d01be032806f0dcd015603286e700aa01be0cb806f0011015601683b901020a5c3738667013600346a28425248a01540ae84dd034e1dbc669836b09260b4c221839880ab015433681c2813706dc9c94081a20a0a5c04086e70cce351401683b900ca08fc04d800d248a109405c86f509ba273c07640b98c7205140a9866d01f9026e3338d45052e020402a8cad0fa64392040c6e7047e00b41dc8065010200240c681710c72026c04780e50702)))) (q (q (ReplayFast.packedGroup 6 0x12401c4025811a3efc6818df3012a3bca00bc0690b8201a40488087011a3efc779807f1a0637cc8d587fd2142005c7ae8b610fa63cec15b86ab1f6607ec0ba40179de6340c6f9808d1f7e3df400b803102fe46ac40287fd215e045401283431f7a02142f38bc3056e00f479d85a3017200da01ec2b7049e46b200bcd031be63df40468fbf015a3bcc1a18fbd014a1ff44028083017242848578d031be60094053817f022a005c7ae80850bce2f0c15b80378826027200bcd031be600945b087d301463cec15b8f190d5600f47d98017083a4bbc65680368173208433e811f062e0d748a38f5c814f20846818df3014e0adc3e98f5d0bce0c3c15e8fc0814f00944438f5d16c2451c0518f3b06ba3c6408f803d01ee3eda052c08d1f7e46ac779407f812201a404380ad1de60d0c7da80a11be601fc7ae80a504ae00a405340a5812237cc03487fd014a230a053c07502fd0296048808700d202b402490af110a0adc7ce407f9efa02b4779834300fe03540bf81c9022a039c0b580fe81430244046908c813b3edc7dd82d109be3ecc2d087b90ff601343398f3b1f824984085939e80d30244043806903920abc0ba8ef3011a3efc1578df305463d741c38393110e14d415b802d0179020e2d080891f6501a60488069055e37ca034c091010e029c0ba8069014a3bcc01280a7011a02b47de908d05a23ecc2d09213061e020a034c08d015a05fc05085551de6010403c80490dce0b3c8468dc902d606340ce8013019602747e08eeb106e08a4034936707e20da2050cef3011a3efc84680a1259a2142050c0a1082e3ef41688fb30b4202e2050c0a1015102e60048eab079a3cec242848710f23edc0078eec811b023415880ef1be502b6056808d030502b616a895d005e217a050c02d077102468828087810e358404891d91ad5025615b88868123021c6b080b9012a02442098d688123021c6b084470122359204ac08707863582048c3c70816358a043c0871ad6079c04a8d6d0122155423b8008812b021c6b58107010e35ac2cb8d21012a04742028d62812b021c3a98d6a810f0efc043809503e20abc07c8072812b0efc30180ad1ac205fc60c847f1ad1021e30180ac80e33324811405b9b0234a42058d92806b0e0c0a681d70812414a010c9cd12b220e44db4015861200460088555002213243428011099200540438021006a06248d380c1179a0014181830f00b601c415889e1071604aa043c2b5003d01c68d3830f0b3a00d400d8319060604fc0a3816b010e01c49bd812b22fe0dfc3f880a919d61a4431e83f5040901c61d6838b00e1021e0b5857921d217f49bd8cc1075a01c61c38b2b01ae3744398836480b7006c002856d0ae6167c0a48331130e4dec15a838b070e2cac06b8dd10e622f82010c01101822f348ac8575099215c42ec857722e204fc02d91530cf6005401a800526f60ad41de838b070e0de407d80a9010e2cac06b86450e62040200ac011006a469c0ba4011828e469c0608bcd049223640d58103268e00445e4911d01c626143b5937b0b161514038896e8023092406080050022040c0d591a7002a044c04a82cf04dd00560608249028e4d1c18780210206469c5e6801507162e24590937b0ac5005605480c10492051c9a38005179a14cc06380a10fe209240608147268e06ac04a8387002a02f2063c3f3069e04ec05e4021979a092400287a102a61c1c8fd866b015225bc01085328183092401880c7032a00b40c28031032e092400281250182447405480c90252437c02980cb0112086406c40c9832a00b4054803110f200b4044838706f2032206cc533038a139c0a1850501b1030610c819501821da43b587a90f4205542ab81ef085204cc02991e3234e4dec0ba4155805a02a20a9c2a90b5e16dc3844151834200b2036c6a302a21a8c38383090f323ae427983b900da1ca446341518e0e0cdc037842b1111004600580111dce09249a3414f8d461e64333866b02de094a086c10d02e502de4a980b6808f087c02340fb8cce4b0203ec23900f901b6036829480b71ddc02d409d813a03ea0a5c66706ed00d60a280348293199c96140238046367a02cc57f0315011e02c804681df199c077413b807607fa086c1df0906010a059c3910166027e19b8005076e027c27e8f62813f00141c88395012e0edc19b8f63028a0cdc1db823f03f206f41ab8757021a140c1d8883b1062273418580911f36299c5038a3b14c2479c33582790276027c6f3413b876e27b209cc19315f904c609c8f98825f193c36c91be825305dc8d641078cce0acc853408181022732048c66700f1021e09480870261020e04886d50105025e0a481630f1a18ec15780cd076e27cc0f081f703d619b400e812f0276067c3378bf107020c2c1dc80970b6a09a408382a6812f0abc0768097042d04ee0a4813b0f1904be0b1801d0cda05243c683b713e60d6c097813b81ca0ee2097c1630f1a18ec15783b7025e0c8c193813a8293058c1db89f3000a0074000835a827703b404b81cc826b0e0c839408f80a22564116837f070e0e4c4d989b704f6273201bc037011d005601b8014826700dc0e840c3806e030a096c0370415048601b82da822f00dc12f4107806e04ca064c037019103fe01b80fe820300dc1cf40fd806e08aa07ac037073503be01b83d281db) (ReplayFast.packedGroup 6 0x4b8481b903d00820f0c36b8059069e002c4e585a304ee3d2200cd2a5016a0ce400b801d234e420c00c86671dca0a9400f800d0c920a7c2058321204a3a8436b846f07860f044e5901f001e15c43cf82e2803f003400e801f0b4616846ec826b1c32272c020879f069e046a00fcf7f0ffe208c6124019802e003400e86670c92034c9528d9b0032007c19c91a72106009402c8d310046102c6c34025801a199c00e801701a602d49528d9b0b4235ec692840b1af9007e0068667002e007406992a51b36004c00dc6db05ba272a00cc01d0cce012c6a74013803a199c02d400d8cd6004c00b801b095601cc16c800d005200040098017022600740ba82cf0cda0062006c00d0026005c00d84ab00e60b6421582a51ec60b7400f401b801a009416c801a804b10ac942400d801a004e19b80130049006e0098990801b005c00681130026006c4c8400d87721e9400b866b005601048d38339062200cc01689cb086218d481681ed0c2e1acc1e1917103fa0032019cbcd22da0f0c8b8800c805b004c4c882a5077e0ee401d83e7059e0e4407e89b70f220ed4421886710ba105405b927b138100ae00b866b077200ec00e807307220ce48d387070352272c09780cf025a0cfc047400d801a2c62012c2a50049009e1528027019e02bc155401b859e000400d40298226017400f401b84e226341374013802e0a5c01580290cce007416f82b70cd612b401686c7002605c41f3864900e6181425585611142229485990a10f8e495c09b82611886011487586fb03be469c00d806b054a0414058807701e60132016c013005600a400e801f02e1004e00986670052007433584ad00560004016803f1886168401986c70cce007430284ad06120c2c3e081df008611bc29b83c7090201da019c667003a12b42d08605008a0a5c1ad816b013e0c2418582ff125a035c84181df1dd2010c6de8dd11b7e179c08a867304fa1b2a016c0290cce0074184830b021900ae14b82d31e060e2c14b803b002e01cc25589cd0102271c38a837b136500a614b91470052005c19b8b610226469c19c81d880530a5c3e982d3054a42fc2158f62804f02fc45f80aa804b0f9c02887ad132201f47b189b7059e10ac4d089c124f621a442283ae80334ac44a8826e802f0074333864900c6032c024804f006200cc00980190056005c0bf90e5013200945f28029004e10442b58fc68057004c016806500320124031802b0026019400f404783ca005a009c049009e00cc0098047076e0cdc333801d1c863d8a009c66b235a011c1dc842111ee032c5f283b706fa012402780330016004c00e86670cda01d40cc8bff01da0154284805f07e213b45fe89cf0dca06b202fc0490196004c1bf81c680ab139c1c281c6808f46b41db837d0092032c3d2842b223a01ec1678047217e0fe42918ce4808f0df4335807b059e46b432f8049009e00cc33386750f4a1524018816b002600743248c491b5a036c02385a101ae01542e188a510fa13042318479090a1fac7044055803a199c36a830b18d5011e21587a50092013c019800b003a199c02386d300d216f40388e1c808f46b4024804f00be23dc03d801d0cce00cc16780d7008e01a42de8e1c808f0df48d687a5223a10ac0cd8c2900aa011a02fc37d00f60b3c8d6865f0f4a44740cd83b70092013c06580130002017c51c86e880bf086402f82ca80f746b41be866b0092013c01986670f4a4474215801d018a3c0c47b82970ece036c018801d0cce00cc6d6837d18922cec005864914721b4c2b5801d0cce36b423c8069803a199c26c405f86d60e645c481c680ab15d42708372809f018c034804f0032019402a802b85b2068c4e580d7017600ac4cb4055809e019400f806920fd013e03483b921be013c02a83c300a646b41be88f7076e065403a80ed06160e4c29a805e80eb3c143fb4069878601d401680691e06437c02791ad11ee05443d2911d0182032c009837f038e138c4634075861600b2034d1ad02a20b3c86f804f005a23dc029801304da1e9488e8249056a01a429188b680d3437c02791ad0512030a02ac63901c1007648c801c809346b404f8048809b15544dc401d812e0074157807321da044c3368667009a00ec2158555019a007c0008699071e173a026c9f307120abc03984ab00a9012e68e840b1a9500f66d887c31d8900de27e809b221610247e8402f802a0924156939880534c8c7f583250705009e0178171004e00a401b82b11321009e0178171004e37046ff8581077e375c65d89910b4605d43fe87ff056242cc41180370b8e07ec324807b1be900be0138dc11bfe16040a08e0107ca375c2d18037007a32ec0179298807b050470082970fa60adc3059281009637d201bc3bf21c900be0138dc1250242fc6fa8417009a42a43058e6310a100a601780a305820c7c9518e010052022c000866d0e564ac2017cdc104c237d46ff8171005e38040148649000219b4190898b010e032c1b086e8805f0efc2f981750f9a03d40a585628053180c4c5807904261554004802902f2117c6fc4029801211dc7014027804e472a012c24d010d005e043824d0122021c03480171be600bc0568ef31f7a01d4044817f1f6600a41f68f3b009a099415b80390092049a00bc0a100d2024404380171eba00946818df3015a00dc8ea80ba806f)) (q (ReplayFast.packedGroup 5 0x26dc00489cd046a006415282088017002c1c3800c803f264400f838b003e2734028801b06f20e244d981f312b1008e00489e0802f005c078800c80130e4c1c58008803f0a5c004401d850e0d62000c0010251006e00089c8803300046f54017800239c2009c00101bd003e00080a8801b000405e400b800200e2004c00100dd001e000807880071a2438340018006000404f835713960edc19b888900a226dc4ac842b0f2202bc0ab89c08007000419b80030722023a001c0510cce19ac000800706aa00242158003095604844c889c100da1a8c1ca88b3016203441df895907d22712004c001000e0d5400c40078f96000e0068667003a001c0008c491176155419b80031111001e004865f0cda00041db8007066e003400e82a511120efc262855507860c6c00787eb0a610026003816b00020edc3358337001a007433381350012160c00b801306920c2c17f92ab125a33fc05987fd100a1f1c00580d7004e0b3c215802f15ce25647a380af00cd002e00e86671c76388c6f78e170bca19cc84c87fb0b46376a003c001076e002c335800d003a199c1ad91ad06120c2c17f8313003604d40048013007a33fc95587fd1042306c6f780071f4d006e32f866d0002002c1db82ff09aa15741ad80b5078213443db856d00ae04e2005c001076e00040058019866e2222005c00b0856003400e8667098604641e183c106360efc007857108ae003400e82a5008214c2005c00d003a199c00582a50045002e0068017002619ac3338135003a3124004842b0f3e1b1c3248559021e469c19c803d26363a5438084ef19fe1acc35a80e908de16841af902722ee1e22004c01d0cce04f2001c3b70003003400e86670002439400580190aaa469c19c800902fe11ec0014019801a000400580190a6a005c006801d0cce0004872800b0cda197c00d839300e5006600b800d003a199c00090e5001619b432f801900374a9405a8339234e01042148c21222d00660068001003a199c87292a5002e194416e800125e20022005c667003a00dc04d8fe68003003400e86670016000433580da800300740068667001622ec00b81130032010400085b4803316fc089801d0cce312402e827e80170034952800b0032006c19c801e8047411471b840b20dd007e00e866719fe1c1c030401980164a94006866706720e0c108400ba54a005c006801d0cce02d48d3800b070600d4020842b0c7210a418d8c210032419a005d1a7016a005c006801d0cce0a940058299008210ac31c8429043e30846088019899a13540a792dc80170a9433383391dca005c00e91a7210602d4952800d0c923dfc3ff88230032) (q (ReplayFast.packedGroup 3 0x640a287070422272c009812f0c0e257a001c3b700060062004c01f070e26dc1c8839306fe0bac09140078562008a002c011000d000e028801b016600240104001803e0e1c1268019000a0054001802500024992001c19500060032002c00500320d4c3448611016626dc4e58791066e018c4d3895900a20424357822f107e210c41387d911b6270453a8207063a096400b4005803e001c00c8249049a0e1c004806306fe0014006800f01ca03c40299161077609a42b68311034a03ac0128046800b00141c38e29004a023a001c031032e2ee406e80890006007409840258222003200cc019070e007a00cc01b124a) (ReplayFast.packedGroup 2 0x70012000c00080930622001400c4001801a0c3c00f8003000200640d484ab07220e1c008800b070e0e44088808e801b007c0018009062200640a28393070e0034255800f002313248c9400f8012000c18891a70032051408b8025255a05d2006c00900060c4408b801b0726)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33481 : (runProg 6 (evenMask 217) (s33481,get4 s33481 0) p33481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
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
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4213 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4214 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4215 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4216 u20 20) u36 36) u84 84) u100 100)
  have u38 := (R (R (R (R (R Z5268 u20 20) u36 36) u84 84) u100 100) u102 102)
  have u42 := (R (R (R (R (R Z5270 u20 20) u36 36) u84 84) u100 100) u106 106)
  have good : Claims4 f s33481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7754,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R (R Z5374 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1929 38),Z6331,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2750,Z6980,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨(R Z1046 u17 17),Z5935,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u42 Z2155 42),Z6567,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4797,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1318 90),Z6072,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2350 38),Z6695,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3118,(R Z7251 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z588,Z5168,Z588,Z588⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6176 u82 82),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2544 49),Z6858,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7577,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7773,(R u1 Z39 1)⟩,⟨(R u79 Z752 79),Z5462,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),Z6434,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2802 u102 102),Z7010,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5982,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2236,Z6597,Z2236,Z2236⟩,⟨Z3002,Z7137,Z3002,Z3002⟩⟩,⟨⟨Z429,(R (R Z4924 u20 20) u84 84),Z429,Z429⟩,⟨Z1369,Z6097,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z6719,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3154 127),(R Z7282 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z611,(R (R (R (R Z5212 u20 20) u36 36) u84 84) u100 100),Z611,Z611⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6884 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z7620,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z7804,(R u1 Z90 1)⟩,⟨(R u79 Z786 79),(R (R Z5711 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2084 42),Z6473,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2849 127),Z7032,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z294,Z3863,Z294,Z294⟩,⟨(R u88 Z1156 88),Z6012,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2267 u36 36),Z6624,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3062 127),Z7163,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5017 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6124,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6746,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3212 94),Z7341,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5269 u20 20) u36 36) u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z6246,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106)⟩,⟨Z2652,(R Z6905 u82 82),Z2652,Z2652⟩,⟨Z3352,Z7651,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7837,Z139⟩,⟨Z937,(R (R Z5779 u36 36) u100 100),Z937,Z937⟩,⟨(R u42 Z2139 42),Z6546,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u104 Z2897 104),(R Z7052 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4734 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z6034 u82 82),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2327,Z6671,Z2327,Z2327⟩,⟨Z3099,(R Z7197 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z5075,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,Z6152,Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z6819,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z7430,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z705 94),Z5315,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6282,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2701 49),Z6934,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3418,Z7680,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3498,Z7758,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z739 15),(R (R Z5379 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1933 38),Z6344,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2768,Z6995,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1063,Z5956,Z1063,Z1063⟩,⟨Z2212,Z6579,Z2212,Z2212⟩,⟨(R u113 Z2953 113),Z7112,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4860 u36 36) u100 100),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6082,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u42 Z2354 42),Z6700,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3122,(R Z7255 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z595,(R (R Z5193 u20 20) u84 84),Z595,Z595⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z6188 u82 82),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2548 49),Z6869,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),Z7592,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z7784,(R u1 Z43 1)⟩,⟨(R u79 Z757 79),(R (R Z5471 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,Z6444,Z2029,Z2029⟩,⟨Z2806,Z7014,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z251 38),Z3813,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u94 Z1110 94),Z5992,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2241,Z6607,Z2241,Z2241⟩,⟨(R Z3012 u106 106),Z7142,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4934 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z6103 u82 82),Z1381,Z1381⟩,⟨Z2390,Z6726,Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z7286 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z615,(R (R Z5241 u20 20) u84 84),Z615,Z615⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6891,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z7626,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7810,(R u1 Z102 1)⟩,⟨(R u79 Z791 79),(R (R Z5715 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2095,Z6478,Z2095,Z2095⟩,⟨Z2859,Z7036,Z2859,Z2859⟩⟩,⟨⟨(R Z298 u102 102),Z3874,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1162 88),Z6018,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2287,Z6654,Z2287,Z2287⟩,⟨Z3073,Z7167,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z502 90),Z5032,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1423 90),Z6134,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2454,(R Z6754 u82 82),Z2454,Z2454⟩,⟨(R u94 Z3216 94),Z7368,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z671,(R (R (R (R Z5274 u20 20) u36 36) u84 84) u100 100),Z671,Z671⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6256,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6911 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3359,Z7659,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3688,Z7841,(R Z163 u36 36)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5785 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u42 Z2143 42),Z6551,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u104 Z2902 104),Z7069,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z353,(R (R Z4758 u36 36) u100 100),Z353,Z353⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6040,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2331,Z6676,Z2331,Z2331⟩,⟨Z3106,(R Z7217 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z562,Z5098,Z562,Z562⟩,⟨(R u94 Z1479 94),Z6157,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),Z6825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7451,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z5340,Z710,Z710⟩,⟨(R u38 Z1873 38),Z6290,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2713 49),Z6942,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3452,Z7684,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7762,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z5392,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1943 38),Z6409,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2781,Z6999,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),(R Z5962 u82 82),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2219,Z6584,Z2219,Z2219⟩,⟨Z2961,Z7116,Z2961,Z2961⟩⟩,⟨⟨Z406,(R (R Z4866 u36 36) u100 100),Z406,Z406⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6087,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2360 42),Z6706,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3126 63),(R Z7267 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z602,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u100 100),Z602,Z602⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z6198 u82 82),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2568 113),Z6874,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),Z7597,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7789,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),(R (R Z5598 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2076 104),Z6448,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2824 63),Z7024,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3830,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z5998,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨(R u42 Z2246 42),Z6612,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3037 63),Z7148,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4955,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z6108,Z1390,Z1390⟩,⟨(R Z2398 u102 102),Z6730,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3188,(R Z7291 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5247 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6227 u82 82),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),Z6896,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7814,(R u65 Z116 65)⟩,⟨(R (R (R Z886 u17 17) u20 20) u26 26),(R (R Z5764 u36 36) u100 100),(R (R (R Z886 u17 17) u20 20) u26 26),(R (R (R Z886 u17 17) u20 20) u26 26)⟩,⟨Z2122,Z6490,Z2122,Z2122⟩,⟨(R Z2881 u24 24),(R Z7043 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1216 88),Z6024,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6659,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3082,Z7171,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5057 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,Z6138,Z1430,Z1430⟩,⟨(R Z2478 u40 40),(R Z6763 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3220,Z7390,Z3220,Z3220⟩⟩,⟨⟨Z693,(R (R Z5301 u20 20) u84 84),Z693,Z693⟩,⟨(R (R Z1788 u33 33) u36 36),Z6270,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2684,(R Z6915 u82 82),Z2684,Z2684⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3704,Z7845,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z965 u81 81) u84 84),Z5824,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u42 Z2147 42),Z6556,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2920 49),Z7097,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4780 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6062,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2341,Z6683,Z2341,Z2341⟩,⟨Z3110,(R Z7226 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z576,(R (R Z5138 u36 36) u100 100),Z576,Z576⟩,⟨Z1490,Z6162,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6842,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z7481,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z714 94),Z5350,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1911,Z6310,Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6970,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,Z7733,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3533,Z7766,Z35⟩,⟨(R u79 Z748 79),Z5413,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),Z6414,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2794,Z7005,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z5967,Z1082,Z1082⟩,⟨Z2229,Z6591,Z2229,Z2229⟩,⟨(R u42 Z2977 42),Z7132,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4911 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z6092,Z1356,Z1356⟩,⟨Z2364,Z6712,Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R Z7271 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z607,(R (R Z5205 u20 20) u84 84),Z607,Z607⟩,⟨(R u94 Z1550 94),(R Z6204 u82 82),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2573 113),Z6880,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),Z7606,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7793,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),(R (R Z5666 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6460,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2840 127),Z7028,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z281,Z3849,Z281,Z281⟩,⟨Z1141,Z6007,Z1141,Z1141⟩,⟨(R u42 Z2254 42),Z6619,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3051 127),Z7158,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z472 42),Z5008,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1400,Z6118,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6740,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z7331,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5264 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1645 94),(R Z6232 u82 82),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2635 113),Z6900,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z7647,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7833,(R u65 Z127 65)⟩,⟨Z917,(R (R Z5775 u36 36) u100 100),Z917,Z917⟩,⟨(R (R Z2134 u97 97) u106 106),Z6536,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u104 Z2888 104),(R Z7048 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1223 88),Z6028,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2314,Z6666,Z2314,Z2314⟩,⟨Z3087,(R Z7190 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R (R Z5063 u20 20) u36 36) u84 84) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1439,Z6147,Z1439,Z1439⟩,⟨(R u104 Z2495 104),Z6810,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3224,Z7413,Z3224,Z3224⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5309 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1809,Z6276,Z1809,Z1809⟩,⟨(R (R Z2697 u84 84) u100 100),Z6923,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3397,Z7675,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3722,Z7850,(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,Z5882,Z1023,Z1023⟩,⟨(R u42 Z2151 42),Z6562,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2929 49),Z7102,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4786,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1264 90),Z6067,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z6688,Z2345,Z2345⟩,⟨Z3114,(R Z7234 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z581,(R (R Z5152 u36 36) u100 100),Z581,Z581⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6168,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6847,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3258 127),Z7487,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z5365,Z719,Z719⟩,⟨(R (R Z1919 u97 97) u102 102),Z6316,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2739 113),Z6976,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,Z7744,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7755,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z5376 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1930 38),Z6334,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2753,Z6981,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1048 u17 17),Z5951,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u42 Z2156 42),Z6568,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2946 113),Z7108,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4803 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6078,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2351,Z6696,Z2351,Z2351⟩,⟨Z3119,(R Z7252 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z590,Z5178,Z590,Z590⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6182 u82 82),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2545 49),Z6860,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,Z7588,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z7774,(R u1 Z40 1)⟩,⟨(R u79 Z753 79),(R (R Z5465 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),Z6435,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2803 u102 102),Z7011,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z5984,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2237,Z6598,Z2237,Z2237⟩,⟨(R u90 Z3004 90),Z7139,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4926 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z6098,Z1375,Z1375⟩,⟨Z2377,Z6721,Z2377,Z2377⟩,⟨(R u127 Z3162 127),(R Z7283 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R (R Z5235 u20 20) u84 84),Z612,Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6885,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),Z7622,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7805,(R u1 Z91 1)⟩,⟨(R u79 Z788 79),(R (R Z5712 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2086 42),Z6474,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2850 127),Z7033,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1158 88),Z6014,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2274,Z6626,Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z7164,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R (R Z5018 u36 36) u100 100),Z496,Z496⟩,⟨(R (R Z1416 u20 20) u26 26),Z6130,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6747,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),Z7353,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5271 u20 20) u36 36) u84 84) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z6248,(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R Z2668 u36 36),(R Z6907 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3353,Z7655,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7838,Z141⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5781 u36 36) u100 100),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u42 Z2140 42),Z6547,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u88 Z2898 88),Z7065,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z344 79),Z4740,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z6035 u82 82),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2328,Z6672,Z2328,Z2328⟩,⟨Z3100,(R Z7198 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z555 79),Z5077,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1470 u30 30),Z6154,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),Z6821,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z7432,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,Z5316,Z706,Z706⟩,⟨(R (R Z1815 u97 97) u100 100),Z6283,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2705 49),Z6936,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3434,Z7681,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7759,(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R (R Z5380 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),Z6346,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2769 38),Z6996,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1065,Z5958,Z1065,Z1065⟩,⟨Z2214,Z6580,Z2214,Z2214⟩,⟨(R u113 Z2955 113),Z7113,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4862 u36 36) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6083,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2356 38),Z6702,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3123,(R Z7256 u82 82),Z3123,Z3123⟩⟩,⟨⟨Z599,(R (R Z5195 u20 20) u84 84),Z599,Z599⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z6194 u82 82),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2549 49),Z6870,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7593,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z7786,(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R (R Z5472 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2064 104),Z6445,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2814 63),Z7015,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3823,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u94 Z1111 94),Z5994,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2242,Z6608,Z2242,Z2242⟩,⟨Z3018,Z7143,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4935 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z6104 u82 82),Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u106 106),Z6727,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3166 127),(R Z7288 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z616,(R (R Z5243 u20 20) u84 84),Z616,Z616⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6892,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3316,Z7627,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,Z7811,(R u1 Z103 1)⟩,⟨(R u79 Z793 79),(R (R Z5716 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2099,Z6479,Z2099,Z2099⟩,⟨Z2860,(R Z7038 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z299 u102 102),Z3875,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1181,Z6019,Z1181,Z1181⟩,⟨(R (R Z2289 u100 100) u106 106),Z6655,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3075,Z7168,Z3075,Z3075⟩⟩,⟨⟨(R Z507 u106 106),Z5043,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1424 90),Z6135,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2475 u40 40),(R Z6756 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3217,Z7374,Z3217,Z3217⟩⟩,⟨⟨Z676,(R (R (R (R Z5275 u20 20) u36 36) u84 84) u100 100),Z676,Z676⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6912 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3372,Z7662,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3697,Z7842,(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R (R Z5786 u36 36) u100 100),Z960,Z960⟩,⟨(R u42 Z2144 42),Z6552,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7070,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z354,(R (R Z4768 u20 20) u84 84),Z354,Z354⟩,⟨Z1235,Z6042,Z1235,Z1235⟩,⟨Z2338,Z6678,Z2338,Z2338⟩,⟨Z3107,(R Z7219 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z565,Z5116,Z565,Z565⟩,⟨(R u94 Z1481 94),Z6158,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6827,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3250 127),Z7459,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z711 94),Z5341,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1874 38),Z6291,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2718 49),Z6943,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3455,Z7685,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7763,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z5393,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1944 38),Z6410,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2783,Z7000,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),(R Z5963 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨Z2965,Z7117,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4867 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z6088,Z1341,Z1341⟩,⟨(R u42 Z2361 42),Z6707,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3127 63),(R Z7268 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z604,(R (R Z5202 u20 20) u84 84),Z604,Z604⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6200 u82 82),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2569 113),Z6876,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),Z7599,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7790,(R u65 Z65 65)⟩,⟨(R u15 Z763 15),Z5607,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6454,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u63 Z2826 63),Z7025,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3831,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 Z1118 88),Z5999,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2248,Z6615,Z2248,Z2248⟩,⟨(R u127 Z3045 127),Z7149,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4956 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z6110,Z1392,Z1392⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6731 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3200 u30 30),(R Z7292 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5248 u20 20) u36 36) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),(R Z6228 u82 82),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2632 113),Z6897,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,Z7815,(R u65 Z117 65)⟩,⟨(R (R Z887 u17 17) u20 20),(R (R Z5766 u36 36) u100 100),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6492,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7044 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1217 88),Z6025,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2293 u100 100),Z6660,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3084,Z7172,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5058 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1432 90),Z6139,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2479 u40 40),Z6777,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3221 94),Z7395,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5302 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6271,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2694 u100 100),(R Z6916 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,Z7666,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z172,Z3706,Z7846,Z172⟩,⟨(R (R Z966 u81 81) u84 84),Z5853,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u42 Z2148 42),Z6558,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2921 49),Z7098,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4781 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6063,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2342,Z6684,Z2342,Z2342⟩,⟨Z3111,(R Z7228 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z577,Z5144,Z577,Z577⟩,⟨Z1491,Z6163,Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6843,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7482,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z5352,Z715,Z715⟩,⟨Z1912,Z6311,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z6972,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3462,Z7739,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3536,Z7767,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z5414,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),Z6416,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z7006,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,Z5968,Z1083,Z1083⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,⟨(R Z2987 u26 26),Z7133,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),Z4915,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1364,Z6094,Z1364,Z1364⟩,⟨(R u42 (R u38 Z2365 38) 42),Z6713,(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u127 Z3151 127),(R Z7278 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,(R (R Z5206 u20 20) u84 84),Z608,Z608⟩,⟨Z1553,(R Z6210 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6881,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),Z7607,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3614,Z7795,(R Z87 u82 82)⟩,⟨(R u15 Z767 15),(R (R Z5668 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6470,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2841 127),Z7029,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨Z1142,Z6008,Z1142,Z1142⟩,⟨(R u42 Z2255 42),Z6620,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3056 127),Z7159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z5013 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1401,Z6119,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6743,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,Z7333,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5265 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6234,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2636 113),(R Z6901 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7648,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z7834,(R u65 Z128 65)⟩,⟨Z934,(R (R Z5776 u36 36) u100 100),Z934,Z934⟩,⟨(R Z2135 u97 97),Z6538,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u104 Z2891 104),(R Z7049 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1224 88),Z6030,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2318,Z6667,Z2318,Z2318⟩,⟨Z3091,(R Z7192 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5069 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1445 u84 84),Z6148,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2497 104),Z6812,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3234 63),Z7422,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z5310 u20 20) u84 84),Z702,Z702⟩,⟨Z1811,Z6278,Z1811,Z1811⟩,⟨(R (R Z2698 u84 84) u100 100),Z6927,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3399,Z7677,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3724,Z7851,(R (R Z191 u84 84) u100 100)⟩,⟨Z1025,(R Z5887 u82 82),Z1025,Z1025⟩,⟨(R u42 Z2152 42),Z6563,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u49 Z2930 49),Z7103,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4788,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1265 90),Z6068,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6690,Z2347,Z2347⟩,⟨Z3115,(R Z7236 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z582,(R (R Z5153 u36 36) u100 100),Z582,Z582⟩,⟨(R u94 Z1529 94),(R Z6170 u82 82),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z6848,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z7488,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5369,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6318,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2743 113),Z6977,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,Z7745,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7756,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R Z5377 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1931 38),Z6338,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2756 38),Z6992,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1052,Z5954,Z1052,Z1052⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z7109,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4828 u36 36) u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6079,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2352,Z6698,Z2352,Z2352⟩,⟨Z3120,(R Z7253 u82 82),Z3120,Z3120⟩⟩,⟨⟨Z593,Z5179,Z593,Z593⟩,⟨(R u94 Z1535 94),(R Z6184 u82 82),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2546 49),Z6861,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z7589,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,Z7775,(R u1 Z41 1)⟩,⟨(R u79 Z754 79),(R (R Z5469 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),Z6438,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2804 u102 102),Z7012,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R u88 Z1105 88),Z5990,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2238,Z6599,Z2238,Z2238⟩,⟨(R u90 Z3006 90),Z7140,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4927 u20 20) u36 36) u84 84) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z6099,Z1376,Z1376⟩,⟨Z2378,Z6722,Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z7284 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z613,(R (R Z5236 u20 20) u84 84),Z613,Z613⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),Z6886,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3298 127),Z7623,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z7808,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),(R (R Z5713 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2087 42),Z6475,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z2852 127),Z7034,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3866,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1159 88),Z6015,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2275,Z6627,Z2275,Z2275⟩,⟨Z3068,Z7165,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5019 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6131,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z7357,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5272 u20 20) u36 36) u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6254,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R Z2669 u20 20),(R Z6908 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z146,Z3684,Z7839,Z146⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5783 u36 36) u100 100),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u42 Z2141 42),Z6548,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 Z2899 104),Z7066,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4741 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1232 88),(R Z6036 u82 82),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2329,Z6674,Z2329,Z2329⟩,⟨Z3101,(R Z7199 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5078 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1471 u30 30),Z6155,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),Z6823,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z7433,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z5317 u36 36) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1817 u97 97),Z6286,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2706 49),Z6937,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,Z7682,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7760,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R (R Z5381 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1941 38),Z6347,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),Z6997,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3760,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1070 u81 81),Z5959,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨(R u113 Z2956 113),Z7114,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4863 u36 36) u100 100),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1330 90),Z6084,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2357 38),Z6703,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,(R Z7263 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z600,(R (R Z5196 u20 20) u84 84),Z600,Z600⟩,⟨(R u94 Z1540 94),(R Z6195 u82 82),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2550 49),Z6872,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),Z7594,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7787,(R u1 Z45 1)⟩,⟨(R u15 Z760 15),Z5505,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2065 104),Z6446,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2815 63),Z7022,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨Z1112,Z5995,Z1112,Z1112⟩,⟨(R u42 Z2243 42),Z6610,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3024 63),Z7144,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4936 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z6106,Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u106 106),Z6728,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3175,(R Z7289 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z617,(R (R Z5245 u20 20) u84 84),Z617,Z617⟩,⟨Z1606,(R Z6223 u82 82),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6893,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,Z7629,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7812,(R u1 Z104 1)⟩,⟨(R u79 Z794 79),(R (R Z5762 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2102,Z6482,Z2102,Z2102⟩,⟨Z2870,(R Z7040 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨(R u88 Z1211 88),Z6022,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6656,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3079,Z7169,Z3079,Z3079⟩⟩,⟨⟨Z512,Z5045,Z512,Z512⟩,⟨Z1426,Z6136,Z1426,Z1426⟩,⟨(R Z2476 u40 40),(R Z6759 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u94 Z3218 94),Z7386,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z682,(R (R (R (R Z5276 u20 20) u36 36) u84 84) u100 100),Z682,Z682⟩,⟨(R (R Z1786 u33 33) u36 36),Z6260,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6913 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3699,Z7843,(R (R Z165 u20 20) u36 36)⟩,⟨Z963,(R (R Z5787 u36 36) u100 100),Z963,Z963⟩,⟨(R u42 Z2145 42),Z6554,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7080,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z364,(R (R Z4773 u20 20) u84 84),Z364,Z364⟩,⟨Z1247,Z6050,Z1247,Z1247⟩,⟨Z2339,Z6679,Z2339,Z2339⟩,⟨Z3108,(R Z7221 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z567,Z5123,Z567,Z567⟩,⟨(R u94 Z1482 94),Z6159,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),Z6828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z7477,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R (R Z5342 u36 36) u100 100),Z712,Z712⟩,⟨Z1887,Z6292,Z1887,Z1887⟩,⟨(R u49 Z2719 49),Z6945,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,Z7686,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,Z7764,(R u65 Z28 65)⟩,⟨(R u79 Z746 79),Z5404,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6411,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2790,Z7001,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),(R Z5964 u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2224,Z6587,Z2224,Z2224⟩,⟨Z2966,Z7129,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4904 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z6090,Z1343,Z1343⟩,⟨(R u38 Z2362 38),Z6710,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),(R Z7269 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z605,(R (R Z5203 u20 20) u84 84),Z605,Z605⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6202 u82 82),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2570 113),Z6877,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),Z7601,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7791,(R u65 Z66 65)⟩,⟨(R u15 Z764 15),(R (R Z5653 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6455,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2834 127),Z7026,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,Z3832,Z268,Z268⟩,⟨(R u94 Z1122 94),Z6000,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2249,Z6616,Z2249,Z2249⟩,⟨(R u127 Z3049 127),Z7150,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R (R Z4992 u36 36) u100 100),Z459,Z459⟩,⟨Z1393,Z6112,Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u106 106),Z6736,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3201 u30 30),Z7305,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5256 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6230 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z6898,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,Z7816,(R u65 Z118 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5767 u36 36) u100 100),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6534,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7045 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1218 88),Z6026,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6662,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3085,(R Z7173 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5060 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1433 90),Z6140,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u104 Z2491 104),Z6791,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u94 Z3222 94),Z7396,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5307 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1791 u33 33),Z6272,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2695 u84 84),Z6917,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3393,Z7673,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3718,Z7848,(R Z188 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),Z5858,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u42 Z2149 42),Z6559,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2926 49),Z7099,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4782 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6064,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2343,Z6686,Z2343,Z2343⟩,⟨Z3112,(R Z7232 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z579,(R (R Z5149 u36 36) u100 100),Z579,Z579⟩,⟨Z1493,Z6164,Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6844,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7484,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5353 u36 36) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1913,Z6312,Z1913,Z1913⟩,⟨(R u113 Z2733 113),Z6973,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,Z7742,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3540,Z7768,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z5432,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),Z6430,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2800 u102 102),Z7007,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1086,Z5970,Z1086,Z1086⟩,⟨Z2231,Z6595,Z2231,Z2231⟩,⟨Z2992,Z7135,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z4917,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1366,Z6095,Z1366,Z1366⟩,⟨(R u42 (R u38 Z2366 38) 42),(R Z6714 u82 82),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u127 Z3152 127),(R Z7279 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z609,(R (R Z5207 u20 20) u84 84),Z609,Z609⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u82 82),Z6882,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3293 127),Z7609,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7796,Z88⟩,⟨(R u15 Z768 15),(R (R Z5669 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6471,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2846 127),Z7030,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R Z1153 u24 24),Z6010,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2258 42),Z6622,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3057 127),Z7161,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z486,(R (R Z5015 u36 36) u100 100),Z486,Z486⟩,⟨Z1404,Z6122,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6744,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3210 94),Z7338,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5266 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6242,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2645,(R Z6902 u82 82),Z2645,Z2645⟩,⟨Z3328,Z7649,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7835,(R u65 Z129 65)⟩,⟨Z935,(R (R Z5777 u36 36) u100 100),Z935,Z935⟩,⟨(R u42 Z2137 42),Z6539,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u88 Z2892 88),(R Z7050 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1228 88),Z6031,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2319,Z6668,Z2319,Z2319⟩,⟨Z3094,(R Z7193 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5071 u20 20) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨(R u104 Z2498 104),Z6814,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3235 63),Z7424,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5311 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6279,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6929,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3403,Z7678,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3730,Z7852,(R (R Z192 u84 84) u100 100)⟩,⟨Z1031,Z5891,Z1031,Z1031⟩,⟨(R u42 Z2153 42),Z6564,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2932 49),Z7104,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4789 u36 36) u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1287 u81 81),Z6070,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,Z6691,Z2348,Z2348⟩,⟨Z3116,(R Z7237 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z583,(R (R Z5155 u36 36) u100 100),Z583,Z583⟩,⟨(R u94 Z1530 94),(R Z6172 u82 82),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2542 49),Z6854,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z7568,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5370,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6328,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2744 113),Z6978,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z7746,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7757,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R (R Z5378 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),Z6342,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2767 38),Z6993,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1053,Z5955,Z1053,Z1053⟩,⟨Z2191,Z6571,Z2191,Z2191⟩,⟨(R u113 Z2952 113),Z7110,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4849 u36 36) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1324 90),Z6080,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6699,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨Z3121,(R Z7254 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z594,Z5183,Z594,Z594⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z6186 u82 82),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2547 49),Z6862,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z7591,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7782,(R u1 Z42 1)⟩,⟨(R u79 Z755 79),(R (R Z5470 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2013 104),Z6442,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2805 u102 102),Z7013,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u88 Z1106 88),Z5991,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2240,Z6600,Z2240,Z2240⟩,⟨(R u90 Z3009 90),Z7141,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4933 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z6102 u82 82),Z1377,Z1377⟩,⟨Z2384,Z6723,Z2384,Z2384⟩,⟨(R u127 Z3164 127),(R Z7285 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z614,(R (R (R (R Z5237 u20 20) u36 36) u84 84) u100 100),Z614,Z614⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6889,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3299 127),Z7625,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7809,(R u1 Z101 1)⟩,⟨(R u79 Z790 79),(R (R Z5714 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u42 Z2089 42),Z6476,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2855,Z7035,Z2855,Z2855⟩⟩,⟨⟨(R Z297 u102 102),Z3868,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1161 88),Z6016,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2278,Z6628,Z2278,Z2278⟩,⟨Z3071,Z7166,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z5020 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6133,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z7365,Z3215,Z3215⟩⟩,⟨⟨Z669,(R (R (R (R Z5273 u20 20) u36 36) u84 84) u100 100),Z669,Z669⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6255,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6909 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3357,Z7658,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3686,Z7840,(R Z162 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5784 u36 36) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u42 Z2142 42),Z6550,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7067,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z349,Z4757,Z349,Z349⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6038,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2330,Z6675,Z2330,Z2330⟩,⟨Z3105,(R Z7201 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5092 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1478 94),Z6156,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),Z6824,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7448,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z5323,Z708,Z708⟩,⟨Z1871,Z6288,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6941,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,Z7683,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7761,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z5391,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1942 38),Z6348,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2775,Z6998,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z212 1),Z3761,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u81 81),Z5960,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2218,Z6583,Z2218,Z2218⟩,⟨(R u113 Z2958 113),Z7115,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4864 u36 36) u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6086,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6704,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u63 Z3125 63),(R Z7264 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z601,(R (R Z5197 u20 20) u84 84),Z601,Z601⟩,⟨(R u94 Z1542 94),(R Z6196 u82 82),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2551 49),Z6873,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),Z7596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,Z7788,(R u65 Z62 65)⟩,⟨(R u15 Z761 15),Z5587,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2066 104),Z6447,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2820 63),Z7023,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3829,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z5996,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨(R u42 Z2245 42),Z6611,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3025 63),Z7147,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4942 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,Z6107,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6729,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3177,(R Z7290 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z5246 u20 20) u84 84),Z618,Z618⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6226 u82 82),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),Z6895,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,Z7631,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,Z7813,(R u65 Z115 65)⟩,⟨(R (R (R Z885 u17 17) u20 20) u26 26),(R (R Z5763 u36 36) u100 100),(R (R (R Z885 u17 17) u20 20) u26 26),(R (R (R Z885 u17 17) u20 20) u26 26)⟩,⟨(R Z2109 u33 33),Z6486,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2880 u40 40),(R Z7041 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1212 88),Z6023,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2291 u106 106),Z6658,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3080,Z7170,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),Z5052,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z6137,Z1427,Z1427⟩,⟨Z2477,(R Z6762 u82 82),Z2477,Z2477⟩,⟨(R u94 Z3219 94),Z7389,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z689,(R (R Z5299 u20 20) u84 84),Z689,Z689⟩,⟨(R (R Z1787 u33 33) u36 36),Z6262,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2678,(R Z6914 u82 82),Z2678,Z2678⟩,⟨Z3378,Z7664,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3701,Z7844,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5788 u36 36) u100 100),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2146 42),Z6555,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2912,Z7081,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R (R Z4774 u20 20) u36 36) u84 84) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6054,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2340,Z6682,Z2340,Z2340⟩,⟨Z3109,(R Z7223 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z573,Z5125,Z573,Z573⟩,⟨(R u94 Z1483 94),Z6160,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2526 113),Z6840,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z7480,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z713 94),Z5348,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1897 u33 33),Z6298,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2727 113),Z6966,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,Z7687,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3525,Z7765,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z747 79),Z5412,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z6412,Z1977,Z1977⟩,⟨Z2792,Z7004,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,Z5966,Z1076,Z1076⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,⟨(R u42 Z2968 42),Z7131,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4910,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,Z6091,Z1345,Z1345⟩,⟨(R u38 Z2363 38),Z6711,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3137 63),(R Z7270 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z606,(R (R Z5204 u20 20) u84 84),Z606,Z606⟩,⟨(R u94 Z1546 94),(R Z6203 u82 82),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2572 113),Z6879,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),Z7604,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7792,(R u65 Z68 65)⟩,⟨(R u15 Z765 15),Z5661,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6456,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2837 127),Z7027,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3847,Z275,Z275⟩,⟨Z1129,Z6006,Z1129,Z1129⟩,⟨Z2252,Z6618,Z2252,Z2252⟩,⟨(R u127 Z3050 127),Z7151,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z5002 u36 36) u100 100),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1394,Z6117,Z1394,Z1394⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨(R Z3203 u30 30),Z7322,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6231 u82 82),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2634 113),Z6899,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z7817,(R u65 Z126 65)⟩,⟨(R (R Z889 u17 17) u26 26),(R (R Z5774 u36 36) u100 100),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6535,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2886,(R Z7047 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1222 88),Z6027,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,⟨Z3086,(R Z7186 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5062 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1436 90),Z6146,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2494 104),Z6808,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u94 Z3223 94),Z7397,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5308 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1808,Z6274,Z1808,Z1808⟩,⟨(R (R Z2696 u84 84) u100 100),Z6920,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3395,Z7674,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3719,Z7849,(R Z189 u100 100)⟩,⟨(R Z969 u81 81),Z5870,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2150 42),Z6560,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2927 49),Z7101,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4783 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),Z6066,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6687,Z2344,Z2344⟩,⟨Z3113,(R Z7233 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z580,(R (R Z5151 u36 36) u100 100),Z580,Z580⟩,⟨Z1499,Z6166,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6846,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7486,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5363 u36 36) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6314,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),Z6974,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,Z7743,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3542,Z7770,(R u1 Z38 1)⟩,⟨(R u79 Z751 79),(R (R Z5444 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),Z6431,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2801,Z7008,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5978,Z1095,Z1095⟩,⟨Z2235,Z6596,Z2235,Z2235⟩,⟨(R u90 Z2995 90),Z7136,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4921 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1367,Z6096,Z1367,Z1367⟩,⟨(R u42 Z2367 42),Z6716,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3153 127),(R Z7281 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z610,(R (R Z5211 u20 20) u84 84),Z610,Z610⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6883,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7611,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7803,(R u1 Z89 1)⟩,⟨(R u79 Z785 79),(R (R Z5670 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z7031,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R Z1154 u24 24),Z6011,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2261,Z6623,Z2261,Z2261⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z5016 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,Z6123,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6745,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,Z7339,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5267 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨Z2647,(R Z6904 u82 82),Z2647,Z2647⟩,⟨Z3351,Z7650,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7836,(R u65 Z130 65)⟩,⟨Z936,(R (R Z5778 u36 36) u100 100),Z936,Z936⟩,⟨(R u42 Z2138 42),Z6540,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7051 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4733,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z6032,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2326,Z6670,Z2326,Z2326⟩,⟨Z3096,(R Z7196 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5072 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,Z6151,Z1464,Z1464⟩,⟨Z2503,Z6817,Z2503,Z2503⟩,⟨(R u63 Z3238 63),Z7429,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R (R Z5312 u20 20) u84 84),Z704,Z704⟩,⟨(R (R Z1813 u97 97) u100 100),Z6280,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,⟨Z3417,Z7679,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3732,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1037,Z5915,Z1037,Z1037⟩,⟨(R u42 Z2154 42),Z6566,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2940 113),Z7105,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z4795,Z390,Z390⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6071,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u42 Z2349 42),Z6694,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3117,(R Z7249 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z585,(R (R Z5156 u36 36) u100 100),Z585,Z585⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z6174 u82 82),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2543 49),Z6855,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z7573,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5371,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1923 u97 97),Z6330,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2745 113),Z6979,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,Z7747,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33481 ok33481)
