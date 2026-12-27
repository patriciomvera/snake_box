import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s32558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940022800) (lf 828743701202665492) (lf 57349)) (node (lf 303139) (lf 981896879154085912) (lf 127557308317784) (lf 303139)) (node (lf 130305886871749) (lf 963883577471844430) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781975) (lf 1062972120894373958) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268778629) (lf 138549404860462) (lf 103359999082532) (lf 10268778629)) (node (lf 102816619602099) (lf 119857237147712) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 860278797688422412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 6789068426640514777096) (lf 2023647) (lf 2023647))) (node (node (lf 1220629) (lf 1135030262339436640) (lf 1062942977796276266) (lf 1220629)) (node (lf 35737953542169) (lf 123158993305646) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 111057050353700) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7305793433487435923464) (lf 3162411) (lf 3162411))) (node (node (lf 828750302635278472) (lf 117655261069328) (lf 1062950674377670712) (lf 828750302635278472)) (node (lf 11806492703664705601592) (lf 1008918478931623990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980484331) (lf 846777891391242296) (lf 16980484331) (lf 16980484331)) (node (lf 3162451) (lf 828739303424589836) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335431) (lf 810737553325326360) (lf 8560172037099036901396) (lf 1335431)) (node (lf 10847144912192639614982) (lf 8265123213309972791320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858300615) (lf 1135043453861691504) (lf 114912858300615) (lf 114912858300615)) (node (lf 17249018089) (lf 115462681124946) (lf 17249018089) (lf 17249018089))) (node (node (lf 11476885643) (lf 1116991671687872547) (lf 1062960569982205988) (lf 11476885643)) (node (lf 33538661834789) (lf 1008923974744932438) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978123) (lf 1044940126306500620) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 114358336389128) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537345173) (lf 1134990677302771728) (lf 8560172053591711318066) (lf 10537345173)) (node (lf 1531963) (lf 918834391621746740) (lf 1531963) (lf 1531963)) (node (lf 1941733) (lf 860280998456541222) (lf 1941733) (lf 1941733)) (node (lf 3424565) (lf 114358336815112) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 1134992878205894680) (lf 909830484728037436) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 1008918479200059450) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856946281) (lf 882810542942093372) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 936857583540027404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 98966515908643) (lf 882796790993436708) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 117658213859374) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15034097868) (lf 860288693024784392) (lf 15034097868) (lf 15034097868)) (node (lf 16846250171) (lf 1044957723190165586) (lf 16846250171) (lf 16846250171))) (node (node (lf 918820095354028164) (lf 981886984287633466) (lf 7231952430489609371686) (lf 918820095354028164)) (node (lf 12416622741) (lf 112162266054702) (lf 12416622741) (lf 12416622741)) (node (lf 778319) (lf 891817739512496148) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8560054936911655288840) (lf 3178765) (lf 3178765))) (node (node (lf 10268893331) (lf 119852807602192) (lf 936852088934596664) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1008905279020466228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 105014501277734) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 936830095748923404) (lf 3277117) (lf 3277117))) (node (node (lf 778267) (lf 918833290231054360) (lf 8560181070686570725444) (lf 778267)) (node (lf 4765294601) (lf 1008923970718318656) (lf 4765294601) (lf 4765294601)) (node (lf 16577880275) (lf 122609506746436) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 846758097832935444) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9597689991) (lf 138549405122684) (lf 97862440861732) (lf 9597689991)) (node (lf 15906349197) (lf 1135006072613863476) (lf 15906349197) (lf 15906349197)) (node (lf 1728661) (lf 945830694914506760) (lf 1728661) (lf 1728661)) (node (lf 1056879) (lf 1062977070374420584) (lf 1056879) (lf 1056879))) (node (node (lf 1812111379) (lf 138552156643452) (lf 828755795830571050) (lf 1812111379)) (node (lf 135802102669491) (lf 112162668757038) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 1062930883168428052) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 7453313342881852227592) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 112162400288784) (lf 8560181064089500958776) (lf 48929945329673)) (node (lf 12685107357) (lf 9150566944242804670516) (lf 12685107357) (lf 12685107357)) (node (lf 15906726059) (lf 882810542271004722) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 76971719819276) (lf 3227975) (lf 3227975))) (node (node (lf 1564823) (lf 9150404799263056248856) (lf 909835982286176326) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1008923977966157910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072805) (lf 909835982755938374) (lf 2072805) (lf 2072805)) (node (lf 3219847) (lf 7453250299084138692628) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 102265520603152) (lf 7305757411287486660628) (lf 90119)) (node (lf 1368227) (lf 1135019266484961304) (lf 8707908153360427843666) (lf 1368227)) (node (lf 114912724033677) (lf 9150566958536455831630) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 1812045835) (lf 837768491234181172) (lf 891820483057057828) (lf 1812045835)) (node (lf 133603213615283) (lf 138548935098432) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901719) (lf 1004403881369075724) (lf 8120901719) (lf 8120901719)) (node (lf 9445859000902036996286) (lf 7453151213295266594824) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1243022086067363858) (lf 85772107710480) (lf 936849889508655154) (lf 1243022086067363858)) (node (lf 11511308769138242404404) (lf 1008923970718318638) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1990819) (lf 14966980644) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 882780299661443080) (lf 3326251) (lf 3326251))) (node (node (lf 3959644171) (lf 136347495825424) (lf 7305793462074738245692) (lf 3959644171)) (node (lf 565315) (lf 9150512902146787754038) (lf 565315) (lf 565315)) (node (lf 15906676941) (lf 1004410481391730744) (lf 15906676941) (lf 15906676941)) (node (lf 3293523) (lf 7305757406889440149516) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597579) (lf 112161126023192) (lf 909808494495481876) (lf 1597579)) (node (lf 1515687) (lf 1008889886931681304) (lf 1515687) (lf 1515687)) (node (lf 114912858267791) (lf 860264503768612872) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056315) (lf 14966980696) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 100066497396790) (lf 129756331606052) (lf 1155085)) (node (lf 33538930286613) (lf 1008926173768187994) (lf 33538930286613) (lf 33538930286613)) (node (lf 999919527894007962) (lf 81370236092436) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 1044909887320260616) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 10469507088) (lf 8560199075189475590194) (lf 10537312389)) (node (lf 67624059232299) (lf 819754095744565300) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 860290894061338662) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 74772965425160) (lf 3522871) (lf 3522871))) (node (node (lf 6936696433977169445004) (lf 83567179055128) (lf 114361826476092) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 9298167921729048674362) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723048) (lf 103360469073980) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473761) (lf 909804096448970764) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 102265521406010) (lf 846770192460890148) (lf 10000343173)) (node (lf 12550758539) (lf 136349911810094) (lf 12550758539) (lf 12550758539)) (node (lf 12470404365078690807826) (lf 882780300131205128) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727732019293) (lf 14966030424) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3154255887) (lf 13691543616) (lf 936856485773213734) (lf 3154255887)) (node (lf 31339772796967) (lf 1008905279020367918) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 7231925392399170682888) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 138546786975760) (lf 8707709980683172020280) (lf 12282159251)) (node (lf 35738222026805) (lf 981896881033134132) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196226605860044900) (lf 1004410480452206634) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 8559955859918876213260) (lf 3440961) (lf 3440961))) (node (node (lf 778255) (lf 8264952076524132401176) (lf 8560199085085080240196) (lf 778255)) (node (lf 7047159877) (lf 1008926169741606976) (lf 7047159877) (lf 7047159877)) (node (lf 16309182643) (lf 107764958036036) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 114359141695508) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208351879) (lf 4295344163) (lf 882806686598234148) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 1008906382558887990) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106587207) (lf 122604674023432) (lf 48934106587207) (lf 48934106587207)) (node (lf 909407) (lf 6789032397843495747592) (lf 909407) (lf 909407))) (node (node (lf 3422773267) (lf 981902379597906006) (lf 8560172049193664806954) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 102262098051118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 105015306240036) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 828737104401334280) (lf 3522847) (lf 3522847))) (node (node (lf 84628054144109948558278664) (lf 117653516058640) (lf 8560199078488010473528) (lf 84628054144109948558278664)) (node (lf 16980091061) (lf 1116991671688364084) (lf 16980091061) (lf 16980091061)) (node (lf 16846250155) (lf 1004411580500721714) (lf 16846250155) (lf 16846250155)) (node (lf 3539273) (lf 747674509863337996) (lf 3539273) (lf 3539273))) (node (node (lf 1318945) (lf 837753101091291160) (lf 108857825886278) (lf 1318945)) (node (lf 129207314784459) (lf 1008926176989413466) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 122609506762822) (lf 2023543) (lf 2023543)) (node (lf 3539325) (lf 7231925398996240449556) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260637044752) (lf 846758099980615700) (lf 77978150488493595035746308)) (node (lf 1315106070263537698) (lf 927825093638864920) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 936861435992506508) (lf 1008923971792142422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13872528070710259417176) (lf 122609103208522) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 2885902347) (lf 927848737702264884) (lf 1044942872669356068) (lf 2885902347)) (node (lf 8929061901273753084066) (lf 123158993797216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510288921) (lf 1004411577950584844) (lf 6510288921) (lf 6510288921)) (node (lf 8658067553) (lf 8707529810309797806088) (lf 8658067553) (lf 8658067553))) (node (node (lf 86321931657363) (lf 83567178874896) (lf 7231970451485188653106) (lf 86321931657363)) (node (lf 12416639129) (lf 123152819290158) (lf 12416639129) (lf 12416639129)) (node (lf 7047258181) (lf 6376063012) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 7453376393276635529224) (lf 3522863) (lf 3522863))) (node (node (lf 12550643867) (lf 837755302798901272) (lf 8560172059089269456956) (lf 12550643867)) (node (lf 1614019) (lf 1116992771199991862) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 1004418177973239864) (lf 7584211051) (lf 7584211051)) (node (lf 3473751) (lf 8560136003903971360780) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 963877532842246168) (lf 1044949472692207636) (lf 1089541)) (node (lf 15637733513) (lf 1134990677303492632) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092566125297806) (lf 105012487553032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255135803) (lf 127557308317791) (lf 8255135803) (lf 8255135803))) (node (node (lf 147335631970308) (lf 963870386754863158) (lf 6174736420) (lf 147335631970308)) (node (lf 11363464596172608782356) (lf 1117015863360159840) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 191321466445914) (lf 1004396185324437524) (lf 191321466445914) (lf 191321466445914)) (node (lf 3260675) (lf 6789167505832317108232) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 10469900304) (lf 945853784188928050) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 918836590645035060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 8707908112678497615880) (lf 3359035) (lf 3359035))) (node (node (lf 846763051944411276) (lf 981868287690653720) (lf 8707809062073997606972) (lf 846763051944411276)) (node (lf 127008023044231) (lf 13691125824) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986896947) (lf 891820491177246788) (lf 7986896947) (lf 7986896947)) (node (lf 3162467) (lf 945832893468000268) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 13691486275) (lf 945849385739436068) (lf 13221666949)) (node (lf 1053944578863022218) (lf 98966516006964) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309215443) (lf 1004411577682149384) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672121417788) (lf 129755190755416) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706439) (lf 119857706909760) (lf 909818390100131878) (lf 13892706439)) (node (lf 65424767508503) (lf 837769590141796398) (lf 65424767508503) (lf 65424767508503)) (node (lf 12987084341976450695200) (lf 1004418175557320724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 7748434226463977652232) (lf 3490065) (lf 3490065))) (node (node (lf 14429905047) (lf 112162266054672) (lf 7748515317645549535288) (lf 14429905047)) (node (lf 1423172670715281460) (lf 1135019268364009524) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1925227) (lf 122606955724842) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 801717702841630732) (lf 3547567) (lf 3547567))) (node (node (lf 1319055) (lf 6863008534118911098904) (lf 1044949475913433156) (lf 1319055)) (node (lf 1477237858288320520) (lf 136347495825472) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 2072819) (lf 122608700588100) (lf 2072819) (lf 2072819)) (node (lf 3252619) (lf 1044916484390027284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 117658683621422) (lf 945857082320945188) (lf 13356032135)) (node (lf 32439284441139) (lf 112162669559866) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 1044909887320743944) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 7453115184498247565320) (lf 2105583) (lf 2105583))) (node (node (lf 12013707411) (lf 1117010366271782998) (lf 8560181056392919564330) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 113254932676654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 103360468844580) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7305757404690416893960) (lf 3260709) (lf 3260709))) (node (node (lf 84122774184073) (lf 117661435084816) (lf 114361558073400) (lf 84122774184073)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 105015306551346) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 8560090967907697573900) (lf 3260747) (lf 3260747))) (node (node (lf 4362346513) (lf 927825091357048856) (lf 114362766000202) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 123158993436768) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896951) (lf 108858027212870) (lf 7986896951) (lf 7986896951)) (node (lf 3506559) (lf 801722103438393364) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 10939662352) (lf 7453367392674450538516) (lf 1335429)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 1008926170815397978) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 113643749955258445145505848) (lf 1044946171204460618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476770955) (lf 981891933230809140) (lf 1044943972181000228) (lf 11476770955)) (node (lf 1482805) (lf 963883580424634446) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 105012756414476) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 846751500763168776) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537312403) (lf 981868287690473488) (lf 8560136024794692288562) (lf 10537312403)) (node (lf 16711622837) (lf 138546787516462) (lf 16711622837) (lf 16711622837)) (node (lf 6778560549) (lf 127556167467044) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 8707754990291166740488) (lf 3277107) (lf 3277107))) (node (node (lf 12550627467) (lf 981870490875019288) (lf 891816086218522684) (lf 12550627467)) (node (lf 1613893) (lf 1008908577555349562) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 122607895248952) (lf 7449731119) (lf 7449731119)) (node (lf 3244381) (lf 882782498684698636) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630585349) (lf 1116982327987077144) (lf 1044916484390486036) (lf 4630585349)) (node (lf 15637880969) (lf 102265050841134) (lf 15637880969) (lf 15637880969)) (node (lf 123159329751244) (lf 1004393985495842824) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980598971) (lf 115461539430482) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246853) (lf 1135007172595253302) (lf 129749620588580) (lf 10537246853)) (node (lf 103915996995733) (lf 1135043456009207928) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7453250292487068925960) (lf 3326211) (lf 3326211))) (node (node (lf 5838675991) (lf 102258474074128) (lf 1044932977064902706) (lf 5838675991)) (node (lf 102816351084699) (lf 112162266153012) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 945860936248999974) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 6936642381429482881036) (lf 3506491) (lf 3506491))) (node (node (lf 270351) (lf 1134990677302951960) (lf 1062952873400959036) (lf 270351)) (node (lf 1035945575395639430) (lf 981897974504865856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023667) (lf 909834883244310596) (lf 2023667) (lf 2023667)) (node (lf 3178861) (lf 8707908114877520871436) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4764803079) (lf 119857707450458) (lf 1062942977795899428) (lf 4764803079)) (node (lf 15906201741) (lf 981883685282988084) (lf 15906201741) (lf 15906201741)) (node (lf 16309182611) (lf 114362028195848) (lf 16309182611) (lf 16309182611)) (node (lf 17249050813) (lf 129749620613212) (lf 17249050813) (lf 17249050813))) (node (node (lf 1224996691971784712) (lf 138549404860480) (lf 8560090984400371990570) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 100063074762798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709957996704) (lf 122605479362580) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277077) (lf 8707664918298619166728) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 98963563118608) (lf 8707746009480191049784) (lf 31337759301641)) (node (lf 1423205656265465908) (lf 8265105214304626065460) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 7181262891) (lf 860288695843356722) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 891789696731217932) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 7896026202248525037592) (lf 107758314258500) (lf 1269903)) (node (lf 12175328519692063694914) (lf 981897982155374670) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980582581) (lf 1062957277017636932) (lf 16980582581) (lf 16980582581)) (node (lf 3473785) (lf 936839991890591764) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13745036271621) (lf 123151745310766) (lf 1062950674377408548) (lf 13745036271621)) (node (lf 92487031319406406334308386) (lf 1135009371148746810) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 860268902083624972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 8559919828922833928200) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 1135026963804553306) (lf 114360618516522) (lf 12013756563)) (node (lf 66524279136309) (lf 7516717102) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 108864469516324) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 846751502642413576) (lf 3211559) (lf 3211559))) (node (node (lf 6789122479188201341064) (lf 136353133035536) (lf 8560235107285029503032) (lf 6789122479188201341064)) (node (lf 516143) (lf 100063074844726) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 1044957721042681906) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440975) (lf 7453313345080875483148) (lf 3440975) (lf 3440975))) (node (node (lf 15100813469) (lf 83570400428056) (lf 8707908148962381332554) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 138552156323952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 1044943972181205062) (lf 16712130775) (lf 16712130775)) (node (lf 10939293760) (lf 7231952420594004721684) (lf 10939293760) (lf 10939293760)))))) (node (node (node (node (node (lf 90117) (lf 98966985670672) (lf 8560117993903508357140) (lf 90117)) (node (lf 319523) (lf 1008918476918358040) (lf 129756331606104) (lf 319523)) (node (lf 112713566560397) (lf 9298122896727891165262) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 114362766843978) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572078723204) (lf 819754099167117364) (lf 103360267517988) (lf 83572078723204)) (node (lf 100617462112403) (lf 123155772080192) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288983) (lf 860280996711710732) (lf 6510288983) (lf 6510288983)) (node (lf 2023615) (lf 6936642379230459625480) (lf 2023615) (lf 2023615))) (node (node (lf 29138736029701) (lf 136350381572208) (lf 6936804531906789441586) (lf 29138736029701)) (node (lf 66524816023605) (lf 13691125806) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 122609103093796) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 828750302635262088) (lf 1117010363385823248) (lf 1044936275599786040) (lf 828750302635262088)) (node (lf 96718788228421268288241696) (lf 1117004869988712502) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726093) (lf 1004406083345154104) (lf 15906726093) (lf 15906726093)) (node (lf 3195219) (lf 8560117989505461846028) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597575) (lf 819744752580083736) (lf 8707745989688981749780) (lf 1597575)) (node (lf 12282290311) (lf 981868289167409176) (lf 12282290311) (lf 12282290311)) (node (lf 131405666967755) (lf 107764958093380) (lf 131405666967755) (lf 131405666967755)) (node (lf 17249018041) (lf 115462680338514) (lf 17249018041) (lf 17249018041))) (node (node (lf 13624369291) (lf 1116991671687995444) (lf 13959364644) (lf 13624369291)) (node (lf 33538661834773) (lf 117658214072406) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 1044957718492545036) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050849) (lf 945830694041714696) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268876933) (lf 10469359632) (lf 891810588660383794) (lf 10268876933)) (node (lf 33539064487979) (lf 7600878312461798129716) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 860285396503117862) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 1044949471886901256) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 810731499300438040) (lf 909830484996472892) (lf 88521223348365)) (node (lf 1630279) (lf 1117004870257147962) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 882808887433527356) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375457) (lf 891789697939456012) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 98966986522676) (lf 91265370996772) (lf 4630683653)) (node (lf 10994736881380318601250) (lf 119857237147694) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 828737104602660872) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 1062972121699680338) (lf 16846119099) (lf 16846119099))) (node (node (lf 1171471) (lf 102265521045562) (lf 828753596807315494) (lf 1171471)) (node (lf 12685058197) (lf 927840484519739438) (lf 12685058197) (lf 12685058197)) (node (lf 1843423) (lf 891794096455729172) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 8707628889501600137224) (lf 3244301) (lf 3244301))) (node (node (lf 10268893319) (lf 123151745138704) (lf 846777890921480248) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 98963563216948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266164902) (lf 1044940128051331110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 7748299120674179547148) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 7600869289869380583448) (lf 8707755023276515573828) (lf 188431)) (node (lf 7047159879) (lf 117655261069376) (lf 7047159879) (lf 7047159879)) (node (lf 16577880243) (lf 945863686705791044) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 882786895388770324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 98966985670702) (lf 1044932977064558628) (lf 10134560903)) (node (lf 129754989936780) (lf 837769596718497846) (lf 129754989936780) (lf 129754989936780)) (node (lf 1613973) (lf 1004418174752014344) (lf 1613973) (lf 1613973)) (node (lf 1056863) (lf 5460866824533992112136) (lf 1056863) (lf 1056863))) (node (node (lf 3422724115) (lf 1008919577168183374) (lf 7305793452179133595690) (lf 3422724115)) (node (lf 135802102669479) (lf 963872580610506798) (lf 135802102669479) (lf 135802102669479)) (node (lf 827459) (lf 1062972117538930708) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 936849886690082824) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846101) (lf 927841584031383568) (lf 8707755016679445807160) (lf 48932092846101)) (node (lf 16980091067) (lf 1008905280094470196) (lf 16980091067) (lf 16980091067)) (node (lf 16040943819) (lf 882803389875388466) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 76971988254732) (lf 3342663) (lf 3342663))) (node (node (lf 1826967) (lf 9297978751853001097240) (lf 114362497564742) (lf 1826967)) (node (lf 120410416455883) (lf 117661435297878) (lf 120410416455883) (lf 120410416455883)) (node (lf 2072757) (lf 1004413780866187334) (lf 2072757) (lf 2072757)) (node (lf 3375485) (lf 765693306419363860) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155655) (lf 10939269136) (lf 7453331363877431509012) (lf 155655)) (node (lf 1400995) (lf 7896134288639582126104) (lf 127550328897624) (lf 1400995)) (node (lf 130306155323533) (lf 9150593980134220103758) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528440295513) (lf 111056580591679) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2885787659) (lf 98966985769012) (lf 909834881834975268) (lf 2885787659)) (node (lf 102816619585683) (lf 113263389147214) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401625) (lf 882810539720867852) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 936830095480487944) (lf 2105473) (lf 2105473))) (node (node (lf 10182836929063844724740) (lf 83565970915344) (lf 828760193877082162) (lf 10182836929063844724740)) (node (lf 11511308765289750364184) (lf 117655261069358) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8929278100447367282850) (lf 115461539381284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 882780299929878536) (lf 3359023) (lf 3359023))) (node (node (lf 6107389979) (lf 85772107890712) (lf 936856487249608764) (lf 6107389979)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 16980484301) (lf 1004411580903374904) (lf 16980484301) (lf 16980484301)) (node (lf 3342675) (lf 936852085981806604) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 112163273506840) (lf 8560199058696801173524) (lf 1335443)) (node (lf 1368201) (lf 9150593950447406153752) (lf 1368201) (lf 1368201)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 13959422044) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206973497100812292) (lf 112162401181750) (lf 115454627168292) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 119857237327962) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868826) (lf 122605478903828) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3187075) (lf 1062924286098178056) (lf 3187075) (lf 3187075))) (node (node (lf 12147990677) (lf 13691486224) (lf 114361155387442) (lf 12147990677)) (node (lf 32439015923739) (lf 9150404814656219037748) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 846767995786592294) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 1044909887320686600) (lf 3178809) (lf 3178809))) (node (node (lf 720662262378037388) (lf 112160386957336) (lf 114361826508860) (lf 720662262378037388)) (node (lf 127008023109831) (lf 117661435084864) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200706664) (lf 103360469106748) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490145) (lf 945870280353005580) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 10940022848) (lf 882798990016725028) (lf 13221568645)) (node (lf 15772115115) (lf 138548935098414) (lf 15772115115) (lf 15772115115)) (node (lf 12470512451469747699730) (lf 1004410478170505224) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68726792364093) (lf 127556167467096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5301739535) (lf 13691805760) (lf 882796792335859750) (lf 5301739535)) (node (lf 65424767508531) (lf 98963563118638) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843297) (lf 114362028294164) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 7305712368694143107080) (lf 3375377) (lf 3375377))) (node (node (lf 14429642899) (lf 819754091852234768) (lf 7305793459875714990136) (lf 14429642899)) (node (lf 68723839311931) (lf 1008918478797406260) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016103) (lf 909832139498405930) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 8707529812508821061644) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614215221262) (lf 810731503327019032) (lf 945870284111102020) (lf 86441664369572614215221262)) (node (lf 5973254153) (lf 123152819290176) (lf 5973254153) (lf 5973254153)) (node (lf 16980582643) (lf 107758515585092) (lf 16980582643) (lf 16980582643)) (node (lf 3482023) (lf 945837291111481364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 10939269166) (lf 891813885987192868) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1116992773615976502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254355) (lf 105012488011784) (lf 65426915254355) (lf 65426915254355)) (node (lf 115457138689183988937637950) (lf 6936606350433440595976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 8707746001783609655338) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1116994970222805038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942147) (lf 122607492284452) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 8560117987306438590472) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210772) (lf 123151745286160) (lf 8707773031077955321912) (lf 84628054252200188107210772)) (node (lf 139100905971869) (lf 1135006070466281524) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772246187) (lf 909832140035276850) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 7453250294686092181516) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 9150422813661565763608) (lf 1044943972181147718) (lf 2214797329)) (node (lf 120410282221707) (lf 119860458553434) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479)) (node (lf 3359103) (lf 7305712375291212873748) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 117658683621392) (lf 8560136008302017871892) (lf 1106053)) (node (lf 1315106069256880132) (lf 9150512885654113337368) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707800064226900869260) (lf 9150593984532266614870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13872528070710259417144) (lf 111057050501194) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5033517067) (lf 963869287243235380) (lf 1062957271447273508) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 13691486320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 909832137485139980) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658067521) (lf 765686706262540296) (lf 8658067521) (lf 8658067521))) (node (node (lf 99516071190675) (lf 112160386777104) (lf 936852088531943474) (lf 99516071190675)) (node (lf 16711622839) (lf 1117015860944044078) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 14965997604) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 936857583271591944) (lf 3162419) (lf 3162419))) (node (node (lf 14698127515) (lf 85772108038168) (lf 8707746011679214305340) (lf 14698127515)) (node (lf 1630403) (lf 9298276005921082507318) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 101160975851576) (lf 7584211023) (lf 7584211023)) (node (lf 3342681) (lf 7305793435686459179020) (lf 3342681) (lf 3342681)))) (node (node (node (lf 872488965) (lf 1008895936929988632) (lf 81370035191828) (lf 872488965)) (node (lf 1515657) (lf 9298275989428408090648) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125265038) (lf 74773166325768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599027) (lf 127558315802728) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246859) (lf 981884785264377910) (lf 127550328864804) (lf 10537246859)) (node (lf 103916265447603) (lf 1135030261869674592) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567320846489067610) (lf 860285395295158292) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3285391) (lf 6936741458422261956616) (lf 3285391) (lf 3285391))) (node (node (lf 1677910035) (lf 136349911810064) (lf 97862709608498) (lf 1677910035)) (node (lf 103916399648939) (lf 8264979113515059462196) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 891817740720455718) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 666609713080860684) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413179532) (lf 1008889885857529880) (lf 103360267747388) (lf 846764701413179532)) (node (lf 1035945575865442498) (lf 136353133035584) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255332435) (lf 891820484734795844) (lf 8255332435) (lf 8255332435)) (node (lf 3228003) (lf 76971988680716) (lf 3228003) (lf 3228003)))) (node (node (node (lf 882786900221427845) (lf 113260637683790) (lf 93464394285092) (lf 882786900221427845)) (node (lf 1548459) (lf 112162266906676) (lf 1548459) (lf 1548459)) (node (lf 14430134419) (lf 909832137216704520) (lf 14430134419) (lf 14430134419)) (node (lf 16980599021) (lf 129749620613208) (lf 16980599021) (lf 16980599021))) (node (node (lf 113259295359110) (lf 123156241842240) (lf 114360350081062) (lf 113259295359110)) (node (lf 30239992635415) (lf 100059853537326) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450662432) (lf 105013293285396) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522833) (lf 801715506368626696) (lf 3522833) (lf 3522833))) (node (node (lf 1253401) (lf 963869282075574288) (lf 882806687940509752) (lf 1253401)) (node (lf 11658900736126696767540) (lf 927840486801653812) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315742795) (lf 93464864456746) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 828739301008506892) (lf 3178821) (lf 3178821))) (node (node (lf 1564833) (lf 819738699360550936) (lf 1062963874422947908) (lf 1564833)) (node (lf 1477237858288304136) (lf 138546787516480) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1990837) (lf 1044942878508122180) (lf 1990837) (lf 1990837)) (node (lf 3375481) (lf 1062930883167944724) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7305658333200028598407) (lf 119857706909742) (lf 101160975794212) (lf 7305658333200028598407)) (node (lf 32439150206995) (lf 1008908581582143546) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215052822) (lf 1044957718224109576) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105567) (lf 936825697433911304) (lf 2105567) (lf 2105567))) (node (node (lf 14161191059) (lf 1117010368419266646) (lf 936859784576581674) (lf 14161191059)) (node (lf 1515577) (lf 117653516058670) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 107764957872164) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 7453331357280361742344) (lf 3309861) (lf 3309861))) (node (node (lf 88520954912905) (lf 119860458373136) (lf 1044949475108126776) (lf 88520954912905)) (node (lf 532543) (lf 112162400370742) (lf 532543) (lf 532543)) (node (lf 68727060930661) (lf 122607492595762) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293515) (lf 6936804511016068513804) (lf 3293515) (lf 3293515))) (node (node (lf 6509830161) (lf 963853888912883736) (lf 114362766032970) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 1117015866581385312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 122608834773062) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 8560090972305744085012) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 136350381572112) (lf 936856484565254164) (lf 1597573)) (node (lf 30239724199943) (lf 963853890657894424) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 13872528070709319761976) (lf 1044957722653294666) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 13624254603) (lf 1008905283517022260) (lf 1062958370958917668) (lf 13624254603)) (node (lf 33538930286643) (lf 981897978934149198) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 122604942458892) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 882780298319003656) (lf 8657969249) (lf 8657969249))) (node (node (lf 12147925139) (lf 1008889885857349648) (lf 7305793456577180106802) (lf 12147925139)) (node (lf 136901614280857) (lf 1135043453861691438) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906709733) (lf 127550328922148) (lf 15906709733) (lf 15906709733)) (node (lf 3309875) (lf 909801897425715208) (lf 3309875) (lf 3309875))) (node (node (lf 14698111115) (lf 1008892088639291416) (lf 8560181066288524214332) (lf 14698111115)) (node (lf 1459221259480481796) (lf 102262098100282) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 1044940129259290680) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 882782498953134092) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1409392645) (lf 1116999920173121560) (lf 1062930883168403476) (lf 1409392645)) (node (lf 127555698213000) (lf 10469507118) (lf 127555698213000) (lf 127555698213000)) (node (lf 14027440332) (lf 765686709819359240) (lf 14027440332) (lf 14027440332)) (node (lf 16846315739) (lf 122609640079442) (lf 16846315739) (lf 16846315739))) (node (node (lf 112710479093893) (lf 102265520652346) (lf 1062977062656868388) (lf 112710479093893)) (node (lf 12685058227) (lf 819754091852234798) (lf 12685058227) (lf 12685058227)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 936842190108573704) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 4295344144) (lf 8707908135768241799218) (lf 3691175955)) (node (lf 138001260109995) (lf 927840484519837748) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 105014501244966) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 778273) (lf 6715425574329711493144) (lf 8707908141265799938108) (lf 778273)) (node (lf 8486466157489704943750) (lf 1117005965339246656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056435) (lf 1004413780731969604) (lf 2056435) (lf 2056435)) (node (lf 3195245) (lf 765693303332306964) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617368583) (lf 123156242333792) (lf 828760191729549348) (lf 2617368583)) (node (lf 1548429) (lf 1008905283047260212) (lf 1548429) (lf 1548429)) (node (lf 8929206034056095482002) (lf 114358336872456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980484285) (lf 129757338239068) (lf 16980484285) (lf 16980484285))) (node (node (lf 1224996691971768328) (lf 113263389204558) (lf 6936804527508742930474) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 1116992771199516718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589668512) (lf 1044940126843371540) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293461) (lf 6936804508817045258248) (lf 3293461) (lf 3293461))) (node (node (lf 18143619751945) (lf 1116991671687872528) (lf 7453376419664914595896) (lf 18143619751945)) (node (lf 12685107381) (lf 9150548929844295155764) (lf 12685107381) (lf 12685107381)) (node (lf 16040960235) (lf 1004403883919212594) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 909804095509135372) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 8043600154838469885976) (lf 1044942872669519940) (lf 1564827)) (node (lf 12175256455500754599946) (lf 1008919579919646798) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040037) (lf 1062957271447494724) (lf 2040037) (lf 2040037)) (node (lf 3506553) (lf 6789167512429386874900) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1677860873) (lf 10939662382) (lf 882808885621522468) (lf 1677860873)) (node (lf 92487031301390908245950482) (lf 13691486272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 666609717040283660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 8707493781512778776584) (lf 2056415) (lf 2056415))) (node (node (lf 14161240211) (lf 123156241973344) (lf 114360618549290) (lf 14161240211)) (node (lf 35737953558553) (lf 136347495432238) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 108858027065380) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 846751502910849032) (lf 3227943) (lf 3227943))) (node (node (lf 720660063086346376) (lf 963883575726948368) (lf 8707809059874974351416) (lf 720660063086346376)) (node (lf 1564859) (lf 1116992771199598646) (lf 1564859) (lf 1564859)) (node (lf 1639378441399517284) (lf 1062954527366152242) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457359) (lf 936849886958518284) (lf 3457359) (lf 3457359))) (node (node (lf 15100813465) (lf 1116976278525181976) (lf 115462680281170) (lf 15100813465)) (node (lf 114912724082885) (lf 1135043459230433400) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130743) (lf 1044957722384859206) (lf 16712130743) (lf 16712130743)) (node (lf 13691543619) (lf 7305739396888977145876) (lf 13691543619) (lf 13691543619)))))) (node (node (node (node (node (lf 155653) (lf 98960543219728) (lf 8707691946493453205524) (lf 155653)) (node (lf 352291) (lf 112160387498008) (lf 127557308317788) (lf 352291)) (node (lf 130305886871693) (lf 8265123242996786741326) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577650871) (lf 114362766057546) (lf 16577650871) (lf 16577650871))) (node (node (lf 1138699) (lf 819754092724666420) (lf 1044938474622779428) (lf 1138699)) (node (lf 133602945179827) (lf 10469900352) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 860285394758287372) (lf 66526963769431) (lf 66526963769431)) (node (lf 1958111) (lf 7231790284410349322248) (lf 1958111) (lf 1958111))) (node (node (lf 10182836929063844724740) (lf 138549404860528) (lf 7231952437086679138354) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 136353133035566) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 13960208420) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 936856483759947784) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1008926169741606928) (lf 1062950674377703480) (lf 1269787)) (node (lf 11806492703664705601568) (lf 1135019268498227254) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127590605) (lf 882810542673657912) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227987) (lf 8707691942095406694412) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1204363) (lf 837759151089598488) (lf 891794095985967124) (lf 1204363)) (node (lf 15503646887) (lf 9150566928849641881624) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300559) (lf 13960208479) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712016057) (lf 122609641062482) (lf 16712016057) (lf 16712016057))) (node (node (lf 13624500363) (lf 1135006073083625524) (lf 13959397412) (lf 13624500363)) (node (lf 29140480991253) (lf 1117010365802020950) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 1062954524816015372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018081) (lf 74772696563720) (lf 17249018081) (lf 17249018081))) (node (node (lf 12147957909) (lf 98966515908624) (lf 8560181060790966075442) (lf 12147957909)) (node (lf 67624059232307) (lf 7896026217641687826484) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876165) (lf 860288695038050342) (lf 1876165) (lf 1876165)) (node (lf 3408183) (lf 945830694713180168) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638229) (lf 819738698689396760) (lf 8560199080687033729084) (lf 103914654638229)) (node (lf 5839118407) (lf 1135019268766662714) (lf 5839118407) (lf 5839118407)) (node (lf 1657386792662171752) (lf 909830485197799484) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408225) (lf 8560181039900245147660) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 98966516031540) (lf 1044926379994693668) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 123155772080174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 1004403881100640264) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298289549712696230074) (lf 12818546776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140973579) (lf 1116994973108994106) (lf 7231970444888118886438) (lf 1140973579)) (node (lf 846777897163571348) (lf 963869282075574318) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 3260685) (lf 6789203534629336137736) (lf 3260685) (lf 3260685))) (node (node (lf 12282175639) (lf 7516569616) (lf 846777891189915704) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1116991671687970868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 882810541734133802) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 666609716570521612) (lf 3375425) (lf 3375425))) (node (node (lf 516119) (lf 7896017195049270280216) (lf 936859786321412164) (lf 516119)) (node (lf 5973270537) (lf 1117010363385823296) (lf 5973270537) (lf 5973270537)) (node (lf 16846315731) (lf 945863680263340100) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 891794094777729044) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208302727) (lf 100066497314862) (lf 1062947375842476068) (lf 11208302727)) (node (lf 25841409253391) (lf 100066027634742) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 105012487979016) (lf 14094467220) (lf 14094467220)) (node (lf 1007727) (lf 630578717038575624) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 113260637323342) (lf 936856486041649194) (lf 5570207763)) (node (lf 100617327796375) (lf 981886979388424238) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 105014500835364) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 7748461248061741924360) (lf 3473695) (lf 3473695))) (node (node (lf 48932092846089) (lf 1116992771199516688) (lf 7748542339243313807416) (lf 48932092846089)) (node (lf 139100906021021) (lf 9150593965840568942644) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 1044912086343516172) (lf 3457353) (lf 3457353))) (node (node (lf 1826959) (lf 837753097870065688) (lf 1044949476047650886) (lf 1826959)) (node (lf 129206509478091) (lf 1117010369023246422) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876149) (lf 114362498408518) (lf 1876149) (lf 1876149)) (node (lf 3391869) (lf 765693306687799316) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 13691543568) (lf 936852086518677524) (lf 155659)) (node (lf 1466531) (lf 8043708241229526974488) (lf 1062977062656868440) (lf 1466531)) (node (lf 130305886822541) (lf 8265123247394833252438) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440295481) (lf 111063492919370) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033271307) (lf 98960543318068) (lf 114362363183140) (lf 5033271307)) (node (lf 133603213598867) (lf 117661435658326) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 882782499154460684) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067577) (lf 666607517547266056) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243022085866012676) (lf 810731499300257808) (lf 8560118010396182773810) (lf 1243022085866012676)) (node (lf 12416639157) (lf 1117010363385823278) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 122609640030244) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 8560172030501967134728) (lf 3457327) (lf 3457327))) (node (node (lf 10537361555) (lf 810733705034629144) (lf 882808886963765308) (lf 10537361555)) (node (lf 614467) (lf 8265123229802647207990) (lf 614467) (lf 614467)) (node (lf 1135037413930598604) (lf 1004413779926663224) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359063) (lf 7748479264659274694668) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 927831143637172248) (lf 114359142121492) (lf 1597587)) (node (lf 1908903) (lf 9298167903037351002136) (lf 1908903) (lf 1908903)) (node (lf 8781650092566125297862) (lf 666607518017028104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615675) (lf 14966980700) (lf 8389615675) (lf 8389615675))) (node (node (lf 147335631970314) (lf 112163273752630) (lf 1044950569250865188) (lf 147335631970314)) (node (lf 33538661720085) (lf 1117012564825276506) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331803290) (lf 860278798225293332) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847))) (node (node (lf 12147925125) (lf 119857237147664) (lf 114361155420210) (lf 12147925125)) (node (lf 67623924949035) (lf 9297978767246163886132) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798631) (lf 882810541465698342) (lf 7986798631) (lf 7986798631)) (node (lf 3211577) (lf 1062924286098604040) (lf 3211577) (lf 3211577))) (node (node (lf 846764701413228692) (lf 927825091356901400) (lf 1044949475376562236) (lf 846764701413228692)) (node (lf 118211393151111) (lf 119860458373184) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990771) (lf 1044940129527726140) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 114358605250572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 13691486243) (lf 909820588183601188) (lf 10000375941)) (node (lf 15771984011) (lf 819754098697355316) (lf 15771984011) (lf 15771984011)) (node (lf 12470512453668770955282) (lf 891817738707189768) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14020102025499227553852) (lf 127550328922200) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301985295) (lf 113260637044800) (lf 8560172046994641551398) (lf 5301985295)) (node (lf 31339772698647) (lf 1116991671687872558) (lf 31339772698647) (lf 31339772698647)) (node (lf 70925010313305) (lf 114359142178836) (lf 70925010313305) (lf 70925010313305)) (node (lf 3408145) (lf 7453286321284087955464) (lf 3408145) (lf 3408145))) (node (node (lf 12282159239) (lf 837768490630152208) (lf 7453367412465659838520) (lf 12282159239)) (node (lf 68723570860085) (lf 112162266546228) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016101) (lf 114360618573866) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 747674506507878412) (lf 3506497) (lf 3506497))) (node (node (lf 1319067) (lf 9150395792063801491480) (lf 114362363347012) (lf 1319067)) (node (lf 7046995977) (lf 1117015860944044096) (lf 7046995977) (lf 7046995977)) (node (lf 2040051) (lf 122608700555332) (lf 2040051) (lf 2040051)) (node (lf 3506545) (lf 81369766330388) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208417415) (lf 4496818222) (lf 909828284765110308) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1135007172125491254) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 74773166784520) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 7453376411968333201450) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1135009369000722478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 105015708942372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 8707691939896383438856) (lf 3195173) (lf 3195173))) (node (node (lf 84628054252200188107210760) (lf 7516717072) (lf 945870283305795640) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 9298276004821570879540) (lf 16980091037) (lf 16980091037)) (node (lf 9224444023324234301610) (lf 122609506598962) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 936846588423585804) (lf 3195211) (lf 3195211))) (node (node (lf 4362346521) (lf 9297996766251510611992) (lf 1062958370959065158) (lf 4362346521)) (node (lf 129207314800843) (lf 1117012568046501978) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447)) (node (lf 3383707) (lf 7453286327881157722132) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 119857706909712) (lf 8707709960891962720276) (lf 1138821)) (node (lf 10773348927598900822020) (lf 9298086838244058185752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062963875027697804) (lf 1117010363386036310) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13872528070710259286072) (lf 122609103241290) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9597722763) (lf 963877534721294388) (lf 114362497417252) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 136353133330552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901657) (lf 945860934504169484) (lf 8120901657) (lf 8120901657)) (node (lf 8658034801) (lf 801715503818375176) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268876947) (lf 927825091356721168) (lf 846774592386596914) (lf 10268876947)) (node (lf 136901614297241) (lf 1135030259721961518) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693637) (lf 12818546724) (lf 7315693637) (lf 7315693637)) (node (lf 3195187) (lf 891787498916200456) (lf 3195187) (lf 3195187))) (node (node (lf 12550627475) (lf 112160656261144) (lf 7453376421863937851452) (lf 12550627475)) (node (lf 1663171) (lf 112162668806202) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 105015709204536) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 7453367388276404027404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1044916484390453268) (lf 1409359877)) (node (lf 1908921) (lf 98966515908654) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 122604673597448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599019) (lf 129756332286060) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479093899) (lf 1008906383028650038) (lf 129749620555812) (lf 112710479093899)) (node (lf 101716973740181) (lf 136349911810160) (lf 101716973740181) (lf 101716973740181)) (node (lf 191323345494106) (lf 1004400583371014164) (lf 191323345494106) (lf 191323345494106)) (node (lf 3293443) (lf 7231889363602151653384) (lf 3293443) (lf 3293443))) (node (node (lf 1677910023) (lf 138548935098384) (lf 1044932977064869938) (lf 1677910023)) (node (lf 103916399648923) (lf 837768494254080052) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 1004411579695415334) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 6567707499954620760076) (lf 3440955) (lf 3440955))) (node (node (lf 270363) (lf 83570400280600) (lf 1044938474623008828) (lf 270363)) (node (lf 963883583311200390) (lf 138552156323904) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255332403) (lf 1004411581708681284) (lf 8255332403) (lf 8255332403)) (node (lf 3342691) (lf 1044912086343942156) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 117658684194902) (lf 93464662720548) (lf 1105927)) (node (lf 1400973) (lf 927840489754443828) (lf 1400973) (lf 1400973)) (node (lf 16309248211) (lf 909801897895477256) (lf 16309248211) (lf 16309248211)) (node (lf 16980598973) (lf 129757338239064) (lf 16980598973) (lf 16980598973))) (node (node (lf 1224988445433233416) (lf 10939662400) (lf 1062940778773020710) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 963870381587218478) (lf 65424633258023) (lf 65424633258023)) (node (lf 141302345375905) (lf 122605479329812) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 801715506637062152) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 981883680853491728) (lf 882806688208945208) (lf 13745439023113)) (node (lf 1423205656265465914) (lf 9150512901047276126260) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315742763) (lf 1044940128319766570) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 846753699786424332) (lf 3227973) (lf 3227973))) (node (node (lf 1826977) (lf 918834389742698520) (lf 945863679793578052) (lf 1826977)) (node (lf 1663051) (lf 1135043453861691456) (lf 1663051) (lf 1663051)) (node (lf 16980582629) (lf 1044942872669577284) (lf 16980582629) (lf 16980582629)) (node (lf 3424633) (lf 7231871355800711905300) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 123151745138723) (lf 101161244229668) (lf 1122313)) (node (lf 63225878454323) (lf 102265051283514) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 1062954524547579912) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 630578720528236552) (lf 2105535) (lf 2105535))) (node (node (lf 12013723795) (lf 1135024764781297750) (lf 909820589123387434) (lf 12013723795)) (node (lf 35737953558581) (lf 119852807749678) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 107758515421220) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 936852085713371144) (lf 3326245) (lf 3326245))) (node (node (lf 101715631349909) (lf 123158993305616) (lf 1062963873617641528) (lf 101715631349909)) (node (lf 516155) (lf 927841584031465526) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 122607492628530) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 7231952416195958210572) (lf 3342667) (lf 3342667))) (node (node (lf 6510092321) (lf 981868287690801176) (lf 1044946171204403274) (lf 6510092321)) (node (lf 8634004080183119200394) (lf 1135030265090900064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130803) (lf 122608834805830) (lf 16712130803) (lf 16712130803)) (node (lf 10939293712) (lf 8707664924895688933396) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1138823) (lf 138549404860432) (lf 882786896731209748) (lf 1138823)) (node (lf 56628003266567) (lf 9150548914451132366872) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339945998) (lf 1117015860944175200) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130793) (lf 1062960569982378058) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476787339) (lf 98966986162228) (lf 111056580591652) (lf 11476787339)) (node (lf 31339638579237) (lf 1117005967755509838) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 105012756447244) (lf 67626206978131) (lf 67626206978131)) (node (lf 8657969217) (lf 891787497707962376) (lf 8657969217) (lf 8657969217))) (node (node (lf 86321931657349) (lf 83570400100368) (lf 936856486578520114) (lf 86321931657349)) (node (lf 16711622809) (lf 6863008549512073887796) (lf 16711622809) (lf 16711622809)) (node (lf 1908965) (lf 127558314950692) (lf 1908965) (lf 1908965)) (node (lf 3326259) (lf 909801897694150664) (lf 3326259) (lf 3326259))) (node (node (lf 14698373275) (lf 85772108431384) (lf 8707755018878469062716) (lf 14698373275)) (node (lf 15369609413) (lf 1116994970222854202) (lf 15369609413) (lf 15369609413)) (node (lf 16040911055) (lf 1044936275599810616) (lf 16040911055) (lf 16040911055)) (node (lf 3293533) (lf 8560172032700990390284) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2483134469) (lf 1134996726496591896) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 1400875) (lf 13691486254) (lf 1400875) (lf 1400875)) (node (lf 123159329751244) (lf 860285394489851912) (lf 123159329751244) (lf 123159329751244)) (node (lf 16846315707) (lf 115455097012306) (lf 16846315707) (lf 16846315707))) (node (node (lf 13758472325) (lf 112162669617210) (lf 6936777503711955402790) (lf 13758472325)) (node (lf 12148170901) (lf 837768490630152238) (lf 12148170901) (lf 12148170901)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 765686709349597192) (lf 3211529) (lf 3211529))) (node (node (lf 5838659591) (lf 13690585104) (lf 7231970454783723536440) (lf 5838659591)) (node (lf 7010609527555859234970) (lf 963869282075672628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 91265841168422) (lf 16577781959) (lf 16577781959)) (node (lf 3178813) (lf 7305577262904345001996) (lf 3178813) (lf 3178813))) (node (node (lf 221207) (lf 6862999526919656341528) (lf 936857587298123844) (lf 221207)) (node (lf 5973270597) (lf 1135020364117164096) (lf 5973270597) (lf 5973270597)) (node (lf 1990867) (lf 114362363183167) (lf 1990867) (lf 1990867)) (node (lf 3244397) (lf 801722100888141844) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617434119) (lf 123158389817440) (lf 846774590507466788) (lf 2617434119)) (node (lf 1941693) (lf 98966516400180) (lf 1941693) (lf 1941693)) (node (lf 1728709) (lf 122609506254856) (lf 1728709) (lf 1728709)) (node (lf 1153060609606910140) (lf 1062977068226936936) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1204243) (lf 117661435715670) (lf 7231952432688632627242) (lf 1204243)) (node (lf 101717107957927) (lf 1135007169977434158) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564843680) (lf 1044916484390510612) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326229) (lf 7231952413996934955016) (lf 3326229) (lf 3326229))) (node (node (lf 31338296188949) (lf 1135006070465789968) (lf 936857586492817464) (lf 31338296188949)) (node (lf 103916399665309) (lf 9298122882434240004148) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 860290894866645042) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 114358604824588) (lf 3162439) (lf 3162439))) (node (node (lf 1826971) (lf 8264961083723387158552) (lf 1062957271447437380) (lf 1826971)) (node (lf 12175328513094792527882) (lf 1135020369486250062) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16711983285) (lf 1062972120760156228) (lf 16711983285) (lf 16711983285)) (node (lf 3539321) (lf 6936741465019331723284) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9739988966106397196292) (lf 136347495284771) (lf 909830483788398628) (lf 9739988966106397196292)) (node (lf 92487031319405306755432466) (lf 113260167282752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 105012755988492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 666607514057605128) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 1117015863829921888) (lf 1044949474168602666) (lf 14161436819)) (node (lf 66524816023607) (lf 138546787123246) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 122608834625572) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8560136001704948105224) (lf 3309863) (lf 3309863))) (node (node (lf 828750302635278484) (lf 981897974504865808) (lf 101161244491832) (lf 828750302635278484)) (node (lf 1564855) (lf 1135007169977516086) (lf 1564855) (lf 1564855)) (node (lf 1639378441600868452) (lf 1062972119552196658) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490127) (lf 7748461250260765179916) (lf 3490127) (lf 3490127))) (node (node (lf 123156108116120) (lf 1134990677303099416) (lf 115462680313938) (lf 123156108116120)) (node (lf 130306155323595) (lf 8043744299713359953998) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880279) (lf 1062958376529264710) (lf 16577880279) (lf 16577880279)) (node (lf 10939662403) (lf 7453313349478921994260) (lf 10939662403) (lf 10939662403)))))) (node (node (node (node (node (lf 286725) (lf 100066497314832) (lf 7231970434992514236436) (lf 286725)) (node (lf 417827) (lf 1117004867975446552) (lf 1062977069367787624) (lf 417827)) (node (lf 130306155323589) (lf 981897975981359182) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150697582724241866934) (lf 122609506795594) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1006739467) (lf 837768497676632116) (lf 1062952873400696868) (lf 1006739467)) (node (lf 102816485367955) (lf 136349911810112) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348761) (lf 860288693293219852) (lf 53332287348761) (lf 53332287348761)) (node (lf 1958079) (lf 7305577260705321746440) (lf 1958079) (lf 1958079))) (node (node (lf 1243006692703223812) (lf 1135043456478969976) (lf 7453313365971596410930) (lf 1243006692703223812)) (node (lf 66524816023577) (lf 138552156323886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 13959421988) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 7748515291257270468616) (lf 3309867) (lf 3309867))) (node (node (lf 3959644179) (lf 1117015860944044048) (lf 8707908139066776682552) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 8043708257722201391158) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980484325) (lf 882806688410271800) (lf 16980484325) (lf 16980484325)) (node (lf 3277139) (lf 7231970430594467725324) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 89620398735384) (lf 8560181044298291658772) (lf 1335435)) (node (lf 1035927981061849222) (lf 9298140881439586730008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 127558314950719) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153058410315186360) (lf 13959422040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7453250302387237781643) (lf 837769597188259894) (lf 127557308317732) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 1135024764311535702) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868874) (lf 105013292859412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304157634784) (lf 74772964999176) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 99516339626117) (lf 102265050841104) (lf 909824987169898546) (lf 99516339626117)) (node (lf 33539064422427) (lf 8264961099116549947444) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8560235080896750436360) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 837753097467314200) (lf 945870283574231100) (lf 103914386137229)) (node (lf 47834057990151) (lf 981886980865081402) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200723052) (lf 105015977639996) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440993) (lf 8707754992490189996044) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 100066498150454) (lf 828755793682972708) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 10469900334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 882810539452432392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072701) (lf 6376095832) (lf 2072701) (lf 2072701))) (node (node (lf 1140973575) (lf 1135009371618508858) (lf 846767995585265702) (lf 1140973575)) (node (lf 1499191) (lf 981883680853491758) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 6936777487219280986120) (lf 3293453) (lf 3293453))) (node (node (lf 14429659287) (lf 136347495284752) (lf 8560136028093227171896) (lf 14429659287)) (node (lf 1548349) (lf 1135006070465888308) (lf 1548349) (lf 1548349)) (node (lf 8121098345) (lf 882798991828877354) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 666609716838957068) (lf 3408193) (lf 3408193))) (node (node (lf 778263) (lf 8043591147639215128600) (lf 909834882774548548) (lf 778263)) (node (lf 7047012361) (lf 1135024762163740736) (lf 7047012361) (lf 7047012361)) (node (lf 16846315699) (lf 1004418178778546244) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 909808493555646484) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13355786375) (lf 102265520603182) (lf 846777889042399268) (lf 13355786375)) (node (lf 61026049810471) (lf 112162401124406) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 74773166751752) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 6567671468958578475016) (lf 974959) (lf 974959))) (node (node (lf 3422740499) (lf 981902377450422358) (lf 882798991359115306) (lf 3422740499)) (node (lf 135801968418983) (lf 1008908577555300398) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 105014769303588) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 828737104132898824) (lf 3490079) (lf 3490079))) (node (node (lf 84626873552489231146975240) (lf 13690732560) (lf 909828285704781880) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 9298167918430513791028) (lf 12685058205) (lf 12685058205)) (node (lf 16846250187) (lf 891817741525762098) (lf 16846250187) (lf 16846250187)) (node (lf 3490121) (lf 1062926485121433612) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140627507527822) (lf 918836588765986840) (lf 945864779305205830) (lf 8191210140627507527822)) (node (lf 113813212455051) (lf 1135024767532761174) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135043461781422260) (lf 114362497622086) (lf 1135043461781422260) (lf 1135043461781422260)) (node (lf 3416479) (lf 8560054943508725055508) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 13691805712) (lf 846758099712180244) (lf 548875)) (node (lf 1315079680977813508) (lf 8265069170114444247064) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1062963875027697860) (lf 9150566962934502342742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500640313) (lf 111057050468426) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885804043) (lf 112162266964020) (lf 107758045659172) (lf 2885804043)) (node (lf 6863008549520194945170) (lf 119860458913882) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967257) (lf 891817738975625228) (lf 8120967257) (lf 8120967257)) (node (lf 8658067569) (lf 8559955857719852957704) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243022086067363844) (lf 819738698689216528) (lf 8707691962986127622194) (lf 1243022086067363844)) (node (lf 101717107974297) (lf 1117012562409111598) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315726437) (lf 12818513956) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 8707745983091911983112) (lf 3506479) (lf 3506479))) (node (node (lf 10537361547) (lf 819740904289386520) (lf 882808887232200764) (lf 10537361547)) (node (lf 680003) (lf 9150593966940080570422) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 114362028589112) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 846753701665669132) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 963859940656201752) (lf 114359142154260) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 1116976278525575192) (lf 12416508041) (lf 12416508041)) (node (lf 8191291231262545068174) (lf 1004384089891045384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332411) (lf 127557309030504) (lf 8255332411) (lf 8255332411))) (node (node (lf 147335430619140) (lf 927841584031490102) (lf 1062964968028782628) (lf 147335430619140)) (node (lf 11363464596172608782372) (lf 123155772211296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227907) (lf 747672310840082440) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 123155772080144) (lf 1044949474705473586) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 837768491032854580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 1044909887320719368) (lf 3277113) (lf 3277113))) (node (node (lf 846764701413228684) (lf 963853888912736280) (lf 945859281747066940) (lf 846764701413228684)) (node (lf 127007486173319) (lf 123158993305664) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986896979) (lf 1044957721713770556) (lf 7986896979) (lf 7986896979)) (node (lf 3539297) (lf 1044949472155336716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 13691543708) (lf 114360618139684) (lf 13221601413)) (node (lf 129205167022219) (lf 837768497206870068) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698602707) (lf 891787499385962504) (lf 14698602707) (lf 14698602707)) (node (lf 14020102025499227422780) (lf 127558314950744) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892706443) (lf 117658683621440) (lf 891803991590617126) (lf 13892706443)) (node (lf 65424767508519) (lf 1135006070465789998) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555800609) (lf 122609506353172) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457297) (lf 936846588155150344) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 98960341893136) (lf 936856486981173304) (lf 14429642887)) (node (lf 68723839311925) (lf 1117004869854494772) (lf 68723839311925) (lf 68723839311925)) (node (lf 136355080093924) (lf 105014769680426) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 765688905285795852) (lf 3522881) (lf 3522881))) (node (node (lf 1319063) (lf 9297969744653746339864) (lf 114362363379780) (lf 1319063)) (node (lf 7047159817) (lf 1135030259721961536) (lf 7047159817) (lf 7047159817)) (node (lf 16712097973) (lf 107758515617860) (lf 16712097973) (lf 16712097973)) (node (lf 3539313) (lf 81370034765844) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355901063) (lf 13691543598) (lf 114361557778468) (lf 13355901063)) (node (lf 1466419) (lf 102265050890298) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1044940126038065160) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105591) (lf 7305541231908302716936) (lf 2105591) (lf 2105591))) (node (node (lf 10403094675) (lf 117658683834454) (lf 891806190613872682) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 13690732590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 105015977410596) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 7231970428395444469768) (lf 3227941) (lf 3227941))) (node (node (lf 84628054252200188107194376) (lf 136347495432208) (lf 114361558040632) (lf 84628054252200188107194376)) (node (lf 1135011022429913244) (lf 837769590544482358) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1941613) (lf 945860937054306354) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 801717705391882252) (lf 3244363) (lf 3244363))) (node (node (lf 6509830169) (lf 112160387104792) (lf 8707908146763358076998) (lf 6509830169)) (node (lf 129206509461643) (lf 1135026966556016730) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896983) (lf 108864469663814) (lf 7986896983) (lf 7986896983)) (node (lf 3473791) (lf 936846588960456724) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 123156241842192) (lf 7305793440084505690132) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8043744270026546003992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062962225558880396) (lf 9298276023513268551766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872496543862660726840) (lf 1044946177043005514) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403029131) (lf 981883685752750132) (lf 108857557303332) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 138552156586108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498008) (lf 945832893937762316) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8658034785) (lf 828737101985251336) (lf 8658034785) (lf 8658034785))) (node (node (lf 99516339626131) (lf 963853888912556048) (lf 846774592655032370) (lf 99516339626131)) (node (lf 12416622745) (lf 136347495825454) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 6376095780) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 8560181037701221892104) (lf 3227955) (lf 3227955))) (node (node (lf 14698111123) (lf 963856092365504536) (lf 936857586761252924) (lf 14698111123)) (node (lf 1728707) (lf 981886979388473402) (lf 1728707) (lf 1728707)) (node (lf 7449960495) (lf 101161445818424) (lf 7449960495) (lf 7449960495)) (node (lf 3178845) (lf 936856484028383244) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483101701) (lf 89620399128600) (lf 1062930883168370708) (lf 2483101701)) (node (lf 1908873) (lf 100066027552814) (lf 1908873) (lf 1908873)) (node (lf 123709085573325) (lf 860278797419986952) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599003) (lf 129756331606111) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758472331) (lf 100066497790006) (lf 127550328897572) (lf 13758472331)) (node (lf 12416622771) (lf 138548935098480) (lf 12416622771) (lf 12416622771)) (node (lf 191323345518685) (lf 860290892853379092) (lf 191323345518685) (lf 191323345518685)) (node (lf 3318163) (lf 7305676339897124077576) (lf 3318163) (lf 3318163))) (node (node (lf 3691192343) (lf 98959536537616) (lf 1062947375842787378) (lf 3691192343)) (node (lf 138001394393267) (lf 9150422829054728552500) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 909832139229970470) (lf 15638257831) (lf 15638257831)) (node (lf 3473723) (lf 6789068428839538032652) (lf 3473723) (lf 3473723))) (node (node (lf 270359) (lf 1116976278525034520) (lf 1062952873400926268) (lf 270359)) (node (lf 1035941177349128326) (lf 963883575726948416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7718199347) (lf 909834889686761540) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 1062926485121859596) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 117660831678550) (lf 1044928579017981988) (lf 2617319431)) (node (lf 1941675) (lf 963869286773473332) (lf 1941675) (lf 1941675)) (node (lf 14698569875) (lf 1004413776705437704) (lf 14698569875) (lf 14698569875)) (node (lf 17249050861) (lf 127558314950748) (lf 17249050861) (lf 17249050861))) (node (node (lf 1224996691971784716) (lf 136350381572160) (lf 6936777505910978658346) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 1008906378532012078) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668560) (lf 81370236551188) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227925) (lf 8560090965708674318344) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 1008905279020367888) (lf 8560172056890246201400) (lf 48929945346069)) (node (lf 1423205656064114740) (lf 9298086853637220974644) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8255266859) (lf 1062954526829281322) (lf 8255266859) (lf 8255266859)) (node (lf 3260741) (lf 882782497342259212) (lf 3260741) (lf 3260741))) (node (node (lf 1269911) (lf 7600878297068635340824) (lf 8560235113882099269700) (lf 1269911)) (node (lf 50033081278475) (lf 963883583645859918) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072825) (lf 1044957722250641476) (lf 2072825) (lf 2072825)) (node (lf 3449251) (lf 7453232284685629177876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 123156241842222) (lf 1044936275599491108) (lf 13745036271623)) (node (lf 92484965266054652776169490) (lf 1116994972639232058) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 1062924286098661384) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 630578720796672008) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1008926174237950042) (lf 8707773023381373927466) (lf 14161207443)) (node (lf 31339772813337) (lf 123151745286190) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876131) (lf 122608700391460) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7748479262460251439112) (lf 3162407) (lf 3162407))) (node (node (lf 101715094446217) (lf 13691125776) (lf 945857082723811384) (lf 101715094446217)) (node (lf 516151) (lf 1008906378532094006) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 1044940128856637490) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359055) (lf 7305739392490930634764) (lf 3359055) (lf 3359055))) (node (node (lf 10805813401) (lf 1008889885857677336) (lf 1062960569982320714) (lf 10805813401)) (node (lf 8634058123378647646346) (lf 136353133035632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130791) (lf 1044943978019749958) (lf 16712130791) (lf 16712130791)) (node (lf 100066497421366) (lf 6936804515414115024916) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 1204359) (lf 89620398587928) (lf 882786896999645204) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9298122867041077215256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 9298276029010826690656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130745) (lf 1062972121162809418) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624270987) (lf 98963563241524) (lf 1044946171204288548) (lf 13624270987)) (node (lf 31339638579221) (lf 981902376980660310) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278171) (lf 76972190040076) (lf 51133398278171) (lf 51133398278171)) (node (lf 8657838145) (lf 909801896485879816) (lf 8657838145) (lf 8657838145))) (node (node (lf 99516339658901) (lf 1116976278524854288) (lf 882803389405626418) (lf 99516339658901)) (node (lf 1116994424628740248) (lf 819754092523339828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15638241477) (lf 129755190755364) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 8560199052099731406856) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 1116978479696379928) (lf 936859785784541244) (lf 86322065875085)) (node (lf 13758931077) (lf 981896881435787322) (lf 13758931077) (lf 13758931077)) (node (lf 131407344877774) (lf 1044957721445335096) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342685) (lf 8707745985290935238668) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4630618117) (lf 10940022830) (lf 828753594659684388) (lf 4630618117)) (node (lf 58827831894059) (lf 113260167282734) (lf 58827831894059) (lf 58827831894059)) (node (lf 15034097870) (lf 801715506838388744) (lf 15034097870) (lf 15034097870)) (node (lf 16846250203) (lf 122609640112210) (lf 16846250203) (lf 16846250203))) (node (node (lf 13758603405) (lf 963872585778118714) (lf 6936804525309719674918) (lf 13758603405)) (node (lf 12685090997) (lf 98960341893166) (lf 12685090997) (lf 12685090997)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 765686709618032648) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 113254932529168) (lf 7305757431078695960632) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 981883680853590068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 122606687289382) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 7453151215494289850380) (lf 3244349) (lf 3244349))) (node (node (lf 221199) (lf 810731500105793560) (lf 891820484265033796) (lf 221199)) (node (lf 7047012421) (lf 981902372551442496) (lf 7047012421) (lf 7047012421)) (node (lf 1990835) (lf 114362363404356) (lf 1990835) (lf 1990835)) (node (lf 3309933) (lf 828743699055018004) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4765048839) (lf 10940022896) (lf 114361155076132) (lf 4765048839)) (node (lf 1941645) (lf 1116991674104348724) (lf 1941645) (lf 1941645)) (node (lf 14161584277) (lf 945860934235734024) (lf 14161584277) (lf 14161584277)) (node (lf 1056887) (lf 1062977062656868447) (lf 1056887) (lf 1056887))) (node (node (lf 1543675923) (lf 13691543664) (lf 7453313361573549899818) (lf 1543675923)) (node (lf 101717107957911) (lf 102258876825646) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1044957719029415956) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 7305739390291907379208) (lf 3424537) (lf 3424537))) (node (node (lf 31337759285257) (lf 100059853537296) (lf 891813887195267128) (lf 31337759285257)) (node (lf 139100906021045) (lf 981883682330198068) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 846774592856358962) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 945832893064970252) (lf 3211591) (lf 3211591))) (node (node (lf 1237135) (lf 819738702581776408) (lf 8707908145663846449220) (lf 1237135)) (node (lf 12175328519691862294538) (lf 981902380201885782) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2039989) (lf 909835989198389318) (lf 2039989) (lf 2039989)) (node (lf 3187075) (lf 7231889370199221420052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268778631) (lf 136347495456814) (lf 114361826246692) (lf 10268778631)) (node (lf 92487031319406406267060242) (lf 117658213859392) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553853078) (lf 76972189581324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 6567707497755597504520) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 1117015865977405536) (lf 1044928579018358826) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 119860458373166) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 111063492804644) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8707709954294892953608) (lf 3326247) (lf 3326247))) (node (node (lf 828746454143238280) (lf 1008923970718318608) (lf 1044936275599753272) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 981896881167351862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104127639757) (lf 860290895269298232) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539279) (lf 828739303156154380) (lf 3539279) (lf 3539279))) (node (node (lf 1335331) (lf 963882480644571160) (lf 13959397464) (lf 1335331)) (node (lf 114912724082829) (lf 8265105228598277226574) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880247) (lf 1062958370959122502) (lf 16577880247) (lf 16577880247)) (node (lf 89620398407696) (lf 936849887495389204) (lf 89620398407696) (lf 89620398407696)))))))
set_option maxRecDepth 524288 in
private def p32558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe341ec444d871e1132969c37b25a515f6262857ca593130c96452af898e4aba965c20b25954b161bd92c4a5cf07cc03652e58d3e4a0a952c55925494a562e49294a5130e5494452718a2e49c2971c1f924fd496e106925aa5030dd4940527d872249f2925c391249549061bd9240886b132421a43a187220e82253c4c5094d0fe61ca83f887e70e541f943f1872a0fc215ac20d056910be264842e885b13242164433899210ca175c37d05d50bbe1be82ee85e30df4178434586f60d1219fc37b067d0cf61bd833c844f0824113428f841a0a3a149c20d0525116e1cb845a87730e4c1dc4481898e120223fc4c708fd11f6263847c85d30df417442ed86fa0bb214bc20d052d0a461068290852b083414a4251841609421ddc39307750ede1c983b687670e4c1d943b587260ed21fac39507e90fde1ca83f688f3131c23c447b898e11ea255c4c5095512a626284a8895b131425644d98986136226bc4c309ad4b5e1c992d6a5ab0c5496a5257898e495a0d9c20d036549ae1be926aa45f013c91752e18a3a179a96fc7a70dbf1f5c36f52dd824205ea96dc4fb0bcd1c9e3eb8726a5b306440d452d780e215041dd52d586fa17ec0a282eca42f066490b52d38c720cfa269c4bb09a54b461be814505d14b3e3d387d58fae1f52966c18f016606a2965c3950ad6142a26dc4c303f61a8c26d434186f60d02964c1fb09b51c263a187088a7f4b1c0fb81d7035914ee29f853b0d1109ee103827aa58f07dc0bc52c58c720d0235fc7a10d7d48f62d4870ba47a1c2a961c0c904d94b0629685b105aa13b411086bb0f690d0e1bd8342a57f0dec31c8342a57b06440d752bb840a022c12351eba3d6476c1e391bea3d70f341e091eaa5734ae40b281611e6d4ae67bf815f1e892cae4e992b925762c7c1838b2aa5770bec17f8b44a573274c4e689bb05fa26fa95bc677256b19b431352b397d62fe42578bf0a5631a3c32752af828e11f2956c37b0b7616fc1a25237871a156491b92a4a55700fc1cd52a9839a075c0bd52a786f616ec2df833ea54b08140498246873714541cd46ab8a2a15541c48205011600fc35547598f421d623d9c1cd03ae0602381d25302151b6e3d086da8df71d6c36ec7430db91b3e27c84fb0c8917c627884f30c8904ee0f9869b097616541bc80c906421e8c3d487ed0f961b8c38587eb0d9e1f24951826d01ae03642d385a9047a14ac02b808b0066155428782470e0e1c0c3d087d10d6a1ecc37d801109da088409d85f1039619ac0c2862906854a8e2ca8379019209aa950c693070501b625d869b09a101a605f80b300da01a4017529f8a2e1554102808b24e2091494ed2390dd54a6e38986d4a53318cc3508688a52f0e4c26484c707751c4e3ef87128307142c2e5858c82ff05fc0e78182a52b03f422d42d986ee0b62941c37325054a4e3a292918fda1c2a947c14703014a3634d84bb0b26107c2d4928ba47a1dda319c6350c66142a944c09b07ed4a1e25d81f525061344942c74d0f571eb43d5528383ea0e1a940c63103160cba93fc4c309b549f602883a08367172407e8292836306c40e681b2842b144c10a527b8dda1af63f086bca4f3011c0605277a4e63b9a93ac7010ddd49ce1e69152842308041085271840200f410b526f87120e6a936c5550aed1ef60fb817c8e031f443de450d877e454a109d0730a4a454c02282010a1a1c0410946b78eb21adc934c6f324311c0637986b70eb241cc2929153008a49a2355c2470e021aac3a9839aa4d718140a882eca4bf025c92f5269871214341cd476b8ed61f7c3a95267846e3b9a932c41b0875498e3b587df0dd5498601f82050a32084a92fc01d002a0254041925d82e605c40f3525b8b8e190c14a525981ca043292bc60502a211f292ac10d24a71bc436cc7c30db14946057924f8ed61f7c360524d8c3a1884344524b809e0e82924c1390bd605b4923c6190fb71b843d687da8c6f0ddc09b85ed05b6186439187ed0fa515f631b84aa89bb130c26e45798afa137c2bc52458aa615ea921c391080e0e82920c641067d03b607780ed03cd01b60cf81a30166079c0768209018200bc0cf806ca44748940c0406d834601b237fc20d057a488a218c4c908611aee35d86fea46b48d4380523f8cd616a43f5923d8fda1f123aec7df0ed5001e355875c8003001c000852b043d48ee2aa8553209948e63ef87008f6f155491c4787828e079a359c6b30f0d1ab635687b6a45f147c91747198d661c623afc6ad0ebd1c563b787d10f091be637c87e10e2948e63dc857aa46f0f743b98706a46b1f7c3dc52338d1e16a2918c7e10df148be1c8840907411dce35b87728def1f7c37b472b8dee1f7c39547178e2e1f44381522d8f5248ae3e586cea453052c0a7802ea44f05340a4802ea44b050c0a0802e96f718dc0c984aa93c3032406c438586e60e1215ac2b501e20a4a4e9c9e116f60c1417c89d296f727845bd82f713f5278618182f506022782911c0f10b7e0a4a910c1cf03ae06ba90fca0717e6121c5f2521d83a207640d7521b877e0f341e48f14a43308041095215a42a486414d82a720bd4866889829d20fd485e33a866d04920d0a90ad10920de0a848a0406d80da079a909c311028a05fa908d211242600cc01b8f32a427484473e803d1cc5484601a803b00823992907c1f50705) (ReplayFast.packedGroup 6 0x4e26364875aa70f0bdc9a453858ede1aba992c1f909b14926320824b06852db629e83b896cb0f8c26c84d7039a19b42564b4f828a05f252fc193035d228e12492489143297c45080bf169d228652f88a311422d3c992858b26ae06c2450cb6d14be22845b281f911461362450c8a114bd4e0e06580d6a7031a8c26b535788c61062924c28b005d2da60c6818f005d2d5609b816c968b107c1e185a88ed31b4c3b448a391462d3a372d22b0dc9256e3e285a69147256c9ab8b69114610dc52f9325017e49245b68b55168949260fc80bf035e063c0c986a30b16197431a83f924914dfe0c892bea6fb07dc9bdc12102f94da60c68119035905be26992df02dd49260d88acd88c6105a451c8a316ca2da44ad8a5f159a2d145a780c916da1a6c0f99325017e162c910936909a649249519379847a098a9bbc66f0cee19729b4c5950f461ea4948922b0f924a8c9af87950b4e16a404585550066143c057857b16b71b243e04b3784a2098a451cb65169e297c05f88a196d21a6c4ad81f3264a228c4508acd168a4da45ad84d30f5e04ec3a78b3706964c329b4c1f3264a228c45092e7261204ec9b453758bfa1a2220ec5990839170e2e18688a6e7166413553718e9a1eac269536f807e02ba9b6c06701054dae320834296ab1a7452f81f912b64c945aa8385257a4da61a58b36a4931c3c94886d10e8a0364972807505e605944e68b6183ee06025add3252442492425781cd03ee2d844e6848716b64d9e22784ab0cee11f2924d325095e49240d753658d521bac10b53638d4649fa3f8c0c90b2a1fc29b0d2f101ad4d7e06480d6a6bb1a44268535b8c721a8c32e5359a57e08f49514787898e1e1a9a9c7c30e8d04763b287a882230474088802ea64b4c945a7534d8f1e11ca992d34d16d2297c1a393530d464c945a2895b0d3a07c45aa9310a6a7256c9a9935783e22d129aac07b01b14d4e52f934d03f22da45b6868f068e2d1498884d916ab1d2c3e4874d0efa1b445aa534d94be0db49a65351824205fa98fc193263d4d369a68b4ea69f07d498452fba5f6169a9a6cb6d16d22d9434d8a5f068e256c0f98b45261212bc9888b610e9a064c3d584d3017e4c6c24889cca697113c957534983e601ec24884d325be05b205dc0bb025206aa328c69b0ca24b9a97cc07b0f291eee35687ba96ab2d5497c534780f6124406d922d09a54d1694886caa687489c1775341819a107a99fc74b0f921d34368933d8d3a16543ca933b879e16a299cc483074a17cc09f8472a66f051417653078b264c1a5aac43716aa164c99ac0cb083e0f1c2d4533381924cba998c04d01814cbe1c2930f01ad4cb697e85a6a65707440ef817aa6530514177532787c612a2992c1f909b94c8e0c984aca64315041dc531f87c612b298ed2750af54c6e0fb812103554c661f380a6a62f1f342d4531587c64c4e0ce8643095916ae33f847e8b4b16ac33085a4a6231a741c2530f8da21d32986c69f07094c2e1ea8416a6131a7c1c2928509a14c1e065841ca60b097412d8418a60748ac06c53018f9216a297fc593074a107a97ec74f0f9d4bee97a84d28dc31b843a652f981b2032c5aa8437169d4bde26892f58f561f32979c7ef01b14bc63bb86caa5df1fbc2d452ed8d661d5a975c10d25bb003405747a583be0602328c6510f861e92961d2e7258348b406c52a1805e4a1e08a817ca493064c5b052378d721e8a907c06100c6079a3f9c1cb0f611fc606b85a70fdf1b4c3e747ed83ee4b723f5c0b5005d1f9e06580d88fcb0544302925708a20bc407e82948fc303f42e4829482770dec09d4069809a01a20c1c52103051f7e10192c08faf1234924463785fe18da3e8c373250d1f2e04992368f5b0de496147a186e64a821cdc38907350856100821484ef081c13b420f8402083a1c3c373070d09ae1bc826a848708141214247840a091a122c20504890f861c683e08f2b07c44f044d18976134216dc37705b508861018220843f080c10f426d86f209b2134c37904d10f761c683dc8483081412042178402085a13fc20704fd09f6103827c84f3081c13c475186e6483a1c1c37307050e061b9838086ff0dcc1bf444b871e112a1d4c38b0751111e1c7844688930e3c224441d89821072371c7510dc51d3e3a8874e8e771d4439d47298ea21ca2388c7510e211b4e3a886d283971eb40e5477d8f5a1df23b3c7ad0f291b463d686d08e871eb43b346e18f5a1b82008c74300211bd63a186f48d931d0c364471d8e861c7235ac7a10d691e763d0879c8d8f1e8436347898f421e223e4c7cb0f911dee3e5877a8ecb1f2c3b2470d8f961c32390c7d70e411e3e3eb878e8f871f9c3f247338fce1cca374c7ed0dd11ae63f686b88f1b1fb43c647778fda1dda398c7ed0e611c8e3f687228f371f0c3cd47418f861d02397c7c30e5d1e663e887988edf1f443b7473f8fa21cfa361c7d10d851cb63f0872c89db1f7c27646a98fbe1aa23c0c7df0f0119ae3f7866a8f6b1fcc33547b18fe219aa374c7eb0cd513b63d884ec8dcf1ed427641cb8dce072a372c6e503951b8e37481ca8d731b8c0e540118d72004235ac6b500211ac635880108d5f1abc00846a98d520042974c3f907ee108420c432f86ea0cba198c3750661129625e84a488e712fc239441f8982107a1edc38d07b50f7e1c683de87b3)) (q (ReplayFast.packedGroup 6 0x520c289851119e5520e6e985191a31516e27c858c985730dc615945aa90303ac354547f86f60df40788296a8fb04e49ea87db8fb605aaa3dd4130e161eb26fbc3c125120f346fb54798a02179aa3bccf904560f1c6185475842e1bcc3ac839aa8e708ac61e547186f60df4a37c291051e13ec00f8226a8db0dec1be941f1ac151a69449461877e0f34a30545ba8b6374c115946918dd51ae04c8250a8d34a241e08df6a8c7022c055545ba8b6518ca33c22b188d51961158c52a8c74a241df946184563132a2dd289078e0f346d8544f89f2089a90fc6f5243133061bd8c658ad602941284c2b8a4a30aa620c55509d930ae61b928903c21a0c6608c6508fe49f492583a1009631346158c41185103ee90f8be101f627fa9b2c22d186d31966608c65186d392e2ac83dc98cb08ac6324cc1998230da6f7ca071acf516c5c14cc180ea4a241bd837d24fa492c1d08013002a005c018822709f213ec29b8251052e513c6f783c51bee330467c8d6702c2494a6f7ce4b1bde343c6698d4f1ae20e2c02c82010a26022c15280e326c9487e233921f090a1234501545f89f20fd2a2ec49b151d516e17d82ff1765516611384fb052d515e01b8214a8ab1234249897e9307260c48f8487130d3106a2a816304523102a2ac0a918ca074c0f0817b28aa117462f545583a6076c23481ab132d514e26080cd0395514648782fd12211af635e86ed2431494e07182a524a5513e6508c8f078e30a2a0dc6b50de54a261be8d2d8a8201c41134d238abe4a2261bcc371a5a348ca0d544d8a2e085c93a9244a897147c93e4ce5810600740604c3799ca011428c8c3728930a64a1654478de61b1c057544580ce0ee2a21c0930ab20f7aa20c08d015d348e6918ce5008230dc14c925519ca30dc14c9408a87f2b4c17f89a8a87b043469cc6d90de25022691c0e501c634e4691943b86f60df4a1cc0fd0b920a5aa1bc55f0b1950d602583a0a82b1c042ba4d439a7602aa69bc40d074134ce0018005048e1c5c13e4d2997a20bfc5bc4d258f8a16a2690c08b015d32b61918c818aaa4aea61bcce52842348c69982a5053a0a846568d251a5230dc3128d430a2634dc0d38c81007a48646908d3b8d861bba69bc37b282934861bd81a7190202bc042808b011a348469b856b04a130dea108d231a660a94656829d1a4a0df418f8177186e34eca1a83cb1a5950d6a108d231a660a94a0d4d339a6608d4a1a4a4f94a2293c1a58a60a86b50d461b8d43079e34eaa1ac2331a65494e0859253042934ce6999431286634b2a0cc041283150ce0f081d308c605f2a18c519285f0114a16c217284b1bcca0ec75924dd505e29a83b89a8316dc075844a9a6734940f0837d0d062caca0e94250a9634ec6a08d2d0a320f2c1de8217186e34cc379806707721b6c23e941708c232b2a0bd4172857058c0854d419a760df4595867d0cea074c0ed84630bae11746568d4124fe12ac0b194299392509e4e384af139d50961be8d251656508e33a86830c4d50760228041283950861bd837d283f16fc148541d9a5a506e2318caca833042c36c86f1042d505e1bd837d01ba038c1478d22a82b175c1b7431b863604940be54138b2a169aa08c34f0f41503e1ba862d0dd150361a5813f0be609c417a82d90f421c8c3a2532f8d3a07c4997540b8e9e1ed22e1c5c70b855026020820ea80f1494925540583f6051ca01d27f0cde11faa00c5eb091218429ffc5950b511e460e884308ef715842c6441d819a1072330c0cb0f221e343bd87a3083e19849f5527ba4f6085a9fec19d0c8612aa0b7c1ef00f605ba9fdc6a525c54c3e9878386a7f318b419752bf86c64afa9fbc6a30b164fd61b1865ca7e7180c17853f18d2212bc26853ef8d4a49fa9f6c69f27d54e0e0f99382a7d707cc26953e98e4e1cd2373c6f50dcd4f9e2578beca7cb489c017828305d94f8e1438340a7c34f84515848914314f86245849518254f7e248848f133d305e2478483181e12bc60b53d989224f629eec15109014f6e25789a0a7b3123c9ebc48314394f562f5861481f7124c90f40f781f603dc0f353d3889e11e25d3c62d0c562e9a9e8c1ed069e1a4c1808382a79f0dec0c881e6a79b06441a14b5580f62d529e5ca33095e28929e4c0bb275200ba9e3c18f2633033c98c5399827e4e629e2c54f04754dfe1b2937ea61b07d498653c383224b129e0c2f512c94efe0f892a30d3a4a443a2838692b71ba44ad53bd87f2105a091d22d01ad045608a8123005d1b9637280d682af07cc25d80d90d9648ac35c87a902ae134a9ddc44f08f948de25d8487027248dc26953b1a762065c14753b98a42179a9dbc05704414ed622b8464a76701ec0b653b183660a442e384aaa75f012404153ad8ef61ea29d5c0bf06c24af29d4c18d023206aa940c27125014e8609f93a0a74f03c414753a582a211fa9d1c14708fd4e8625f83750be609c416c87290f694e7e1cf8052a72f4e5c227867709554e761cb839509514e6e0c881ac8fd7075c0a18141263602ec3f553998be60b629cbc44f095211f41f59228a72b0fac0cd84aca5434a840c0817f02464892950c07f010248949504b458b261b2c36887770f9a2d129a6c01f025d1de69a68778a72704fc2f987f2a72301d406c538fa5e203629c6c3750e621ae4197813104de0bb29c5c44f24ad) (ReplayFast.packedGroup 6 0x6741a1532180e24c82976d2cf0c290d7e1af92c4a53726649ed899aa5130c441774983a8aa260a399c733065d49d63759218a4d313a422652658a2e486292cc6c724d1495629a83b6a47b039424d8d21089a1e043605231a4aa49c272ed259089a1e0436a4e218a26486270bc2ad1bfb495410b4df78ad60fda6f2d2651b6302342a983dc9af70f1c8f64d6b8a564eda6abc55524324a7495d4d4b8e0649c2699c60527b9348e27884ef08420edc68fc01d07e91cfe10b83570e7e1bba68ac03d006e39b263ec24903320cf263cc0eb054209f463e82168e331c6427082110dd648e43898c788e3309e469987190de2083a382c0410646038c123870524721c64375827d09c2085a685c519185532de976926e996714640229218994b48c43764c7984f209dc274800d048d1f7613084e3194a31e43ee943105420a9465b47dd8a3201146598d5d055a085c37986db0fba177c659867503a6076c0878153035a35c493f93df19cf125455847dd86fa043c67381531ab21f7418f4cff82f608e40be4ce7821e058c6b84c858a32011410b4c7984c23294271825b190a31e4672c2a52861329e38d8614994b09842718d6119760a94a048d611976038c152804124a931f638986ea985303ac2db844c93770b2418547dd8c4a35c41e48d768f13003413e471b8e9e1f72130c4e319e6098467682351a3208cc1e68c308dbb1a641c3440d85860dba130cce9042a0b2463e867d03b61b7427085151a3e10346738c29137609846528ca708c2342c0758ce51a2a12ac13d8d230e3633fc3c48cf989361132652c0e30086042c94d827a84c31034673821505920dec1be830704c22dba4ddc40d19ce26ec130c32304c233ba4ddc37b06fa2c742ef8b708dbb33a436e8c7d194e30a44dd8215059211846858d0f0b6e03ac13d871b0f12122c2254c29853632924ddcca7042a0b241be8c29137604845264c2986fa0494095898e8dbb33a40718043053e1b7408586d90eae49ba36ec1631a1d138e61484e319e6508414c82bd191e329c021926f0eb61b740864ce5880a345467f80930ab2126c226871507bd3256a0e8c94994b096c6774c958f7e15ea271cc2928760dec1be8cf30b7e0a5c14882bd01ba342c65380430a22145427084e3042a080c1bd837d0b7e0a5c148801f0532346463e8d1f081a339c08686d50f02112c22684670932158467f80930d52017ca0b8cf8985309bc614851928da0a6415e8cbb0082323ca1e4c299852011464a942c994313ec279854e993b011c6724c9586f60df414c941e992716fc15d8290991f0374a434c83897e112a63ac51b0a9d31ae1bd837d0b7e0adc1484c2998d609bc65d8c29008250ec6e182170de61b6c92c4c6b86fa1bfa62fc2fd060e2692629c017003e020a626c017004a0302615c045284a4862614c29928d915862028d22881b0dec2b0946a842b36c4a3b8c29006e323c2068ca10a2630ac20483fb042a32146b58c3d811a30dea239218842b30ac64783fb0812101ca3b8c29006e328461b837b06fa50eca388299042a1bac379875d0d8e16fc14b8025003e089c27c8251187a5104a3b8c2b191e101c20483fb287630a401b8ca1186e51c414c82150dd61d741bd837d0b7e0a5c012801f044e13e41288c3d0de61b1c6908d4a987b329464a8c93193a320c2a980931af530a661b837d1aae30a461e947f09f6089c0328c4c987b51dc01e8041008a323c6158cbb081231e2614cc371aae51c414c943b191e3284a3b8c2b042a1bac3ae8e1708120fec61e8c750456317c6148c5318d6377e0468d7b89360f7a63ac55328c930f66158c8f1c2e10242038c371aae51c414c94771942085437986c7187a31d46908ca49aaf1034a398c36987b103461b837b06fa13e42808227003e019414b8c3c98eb103461b837b06fa35ec6ab8c7504a201940129458991f30dc9448c8f1bc915de10892750aed323e61b8ca1045648f2206d4771942144c1008c2b1bee36c464784090806377c1c5852924321bac2068e030aa613b42db845d1c4110366d88c2b191e10346fe4ddf9b6230ac64784091bbe30da647cca1186e08ac6478e5d247b0f1c62c4e5d986e323c6efd2891bc9323e6d88df728ee32842898c2b186e4a241fd92191cba1bcc6478ddf0d8e510272ecc37045637dca3b8ca10a26486472e8c290de61b1c6158db107f637dca208c529cbb0f1c6504dfd994230dc9448dfd04560f1c63a4e17994230dc944946128ce30da6d8cc371c2e519c6508c37251236c270bd469194137de61b822b189b51dc01b803d008a328461b92891852523c6264ca1986e08ac9b28c6f1bee4d946508c2b081238ba6fbcdf71ba532869b28ca11cba31bc9b28c2b1bee374c2038e2e998302341ee4ca1a6ca3284a3b8c6f006e330470b808d288e51dc28b8037243133069b2949528ee328428b8c6f006e33046aa921901161bac37986ef24721b1c3808245015615dc2bd85950d1e48f43d654958aaa154c6aa8cc11c2d524e1918d32a91f30ac61b9289291e0f1c2048c58a8ef4d9468c8c37251251daa48c0af16b649123ddc7bb0aed523e6238db1878e36c2a46c70729171b1c6905469a8d230da6fbd3651bee30daa26c64b289952261918d44985730dc1168c2aa90f0dec1be94858b7e0a5a6dbc08b011a35146608db6a907))) (q (q (ReplayFast.packedGroup 6 0x7540ee801119b233240d5808d08da338c601845d197e144435b4c0399b202a40ea81dd03561314668849b151e333c203846497db126c614446d811a11ac287846d19a2117465f86b7807e300c937446d8aa611ac24d8ddf0eea1dc43ae87090d661ee46148cb508da32c428792450c96094c65c446d88d6143c64092450642191c3258cb905760dba008c46b08c6118435b8bed011608142368e491c7e38546e8838f0ab2144401f926f0ea61d6c91c8781184e30ac6ba80eb0b6e112c00884ed08d2015429392971be911b6235846308c21adc5f6846d1b76144401f926f0eb61bd49308d0288db15642368dc70936377c3ba87710e121acc6148d65184e30aa236c5590a2200fc93787530eba377c2368d0c985716fc07882bd0529309e19092ba97db35241e48d508d6f118423180a90ce6130c2638681098a095c20b86b7184e37346e38dbb1ba2126c2a98bdf17d2377c24384850ee228045f686b30c4e0c5461486ff1ac9309e1c492ab0eb61b2401f846b288211b468146b78152105c23586730986131c34084c51c3e396c72a8e431bba126c288803f17be2fa49378487090a1d4c5008bed0f02189c18a8c290dfe35f2236c03d0a261ada235c46b08d9300e3ad86c9015d0e6e690938907352f9e023808288d72f9c23584091c6511ae22e8e411c9e11ac2318cdf02c231cc4b48dfb08d2130c26381d503ba06ac2488aa097cf393c235846319be05846398a9b8a4a50d2513c49b15360e9454f46b18d661ac2357c6af0ede36c2512d2cf0c311dae3b5839a942b154c3c286b30ede1d5c1ef8003073511ae235846d9bae11b47274a0fa4a20f7a4e6c55309360f624b4c4c709925082236c46d139911ae235896903c6131c0ea84c908ba118c7208e4f02f611a4a108dfa939b0ef46fd46fb898e131426483f307e20094280845a8d8b1b1436c81068ac3131426484cf814a15ac1fc44cd8b7e0a5224fc03b01ca0e3c37d92aa88db131c26483cb076a019c639446b941e27342b08e57098628b42628a27099228544b48c27097211847278e4108da11ac26784cd093e127451889210b26032c3f94a0f8ac227342618e57098a282494d81d503ba02fc0d549cd9cae130c2628561253607540ee8be7139a096c0d549cd944a395c26184c50ac24a6c5f38c030d26273415f89c7068e0bcc08081a71946283c25787510e92118423187211c82375c1588c290a2a00fc65b4a0f9cae2f9c26184c50ac24a6c0d38ca3144a300c4e682f30992283c2318dd70a2a00fc937875b0d9202c4a338a28944b28945f34c03898613144fb8c01895e27d25f3ce57098613142b0929b03aa07746d781af0c96097c7304a2584ba398250cc12b2535271e26184c52851158668e856119be178c4b489c7054a35e45e18e41144a28646fd4a258992131c72b856119be178c4e382a51af22f0c72084c50bae0ed450e80671c36126ca128a249787131c2629294943b131c26284c907660ed427c801d07f128662348e4e8ac3158468e865b08c639846eb8a0b8a2e30aa2b0ce5712d219ec33984c303aa0774262865d141628640d785611c36118472085d70936393c51084851449286650585e3138e36bc4b48e4f08c239042348dfb143203c46bc82a11a39286626484c7025e004c1da4a0b8cf619cc32e81d503ba06b42c58994850b0bb41778285044a142a4e6ce570986131450589c7139a178c94d49cd9416271c6cf8e5703aa07744e689db825606b24e6c1e30d0213141b582bb05da27344ed89f505fa177c51249cd898613144e689f713ba0bf42ef8a2a939b12bc4fe89e305fa177c9e549c79cae25a426184c51392271c25789cf0bae27342428e4e941725a468e8d9f03c6131c34084c905560a7466f8d790dfe393c23082ef25ae39042348dfa92d3130c26384c512d2367c5058a171432395c2578a1f0bae178c50e89c5060627ca5dbc4c3099210f25c5c0cd26e5282e0f181d512d2282c0be4aa7898e13145ef84af17cd282e72b84c702422e2c50585d71c9e123c5524a0b9416131c5534b8b824a367c26184c716b2078c33984c3098e075434086270302304c17c8b8b04560bba551d2f509a1282e26384c5095e2a7a37dc6fb020d25a650584c712d20bcc5e184c7099230042618c1103c6075434f81f525061d3436889810196036403a817b02422a8a4b4c2f3098e1324a34869b12d22edc0fa92830e9a1d2c3d587c9098a13242638bfd0cf619cc9f885a5180615bc54c836d0cb925a634d82f3098e164c2d487cd0f9e1b443a792e512d24e0c0549454a8d30bcc26184c709922ffc5e0897f28cf1a742c981f126034c041c354658d364b9c97ad2f50b51518636186aea8b31a741c05455898e0774972931b14fd282e26384c31432132450582f313e626bc50d869f25061664980d3010e9550b60fa869f0c5612bc1a7941126a6193aa12c1e30986131c0ea94250912123c24a8a1902f604845505425898e13142648e4f18d20f341e38e291b9a37cc96b83b5076634fc0098055003a007c27784f909f6080c1fc845b0742384471d840708120e347248e551936126c2a98033011a0f7c3ba86bb002235ac07280eb058e335437f8d72a52b0e5c94a542180ce0ed29eec6a325c54f6e2f581390d320c1c1c387490dbe1e3c3ea816d08e60f1c30c53658c86) (ReplayFast.packedGroup 6 0x1de2a30c0e51ae91f6ea3080ae8c2b1f6c30a50fda1fa0f3487254d182a20bc2a67ce731f5e0f347cb54cd80ce10baa65c1cd09551de63bc841ea9930c1c17d8b90a98f407481283bf206953160eb82f0a98704dc96b54c18d36134a8f5c1c3083d3cae8f58f2a8c6f151c24a8636a97f0f341e39088a97b3a8484683cd214d49ee93d807ca977011493754b98a5e0ea2a5bc15105dd18de34a86368e870f4c3a187cc9f4f3ee47cf83bf1f4d52d67dc8e7b078e3e9aa59c49127d552c679891df078247baa57c3650cb95056a0a86eea95b0f148f25499a06a0a9489a546381f2526292cc03d24b2518aa55c03d24b202b2a54d1c31e5a3c641de8f0ea38752a48e183c523b952a61e083cb23d95296a528e8ea94f010490c54a5854a3b5a60acc1d145e121c60a54a392be0be44a754a193f20c145e8549f8096020aa4ec0630901526e34b8a24a48f06741a2521b879e429a5aac5ed248e2d52795cf2b24363c22a4cc3350529525e0f79496a70f04dc9c35497892617b4976c69725da134aa4ac7d50c29523e3468614a90f17b409b87f2a8ff1a5c0f7849309a551f6a3e947f1d360ef474e547f878a0f2c844475183ea1d42a2ec01528b951f6752908f0782425a08ec11d09a51f6601a8e9a8ecb1d943ec547783da51daa3dc3a508e551de2498750a8e703c4149547181da04baa35c3c7079a470a3a8c69f26e21d42512c48f144a134a058c5ed0c3102b60588003015951a60339254a59f4b3c26954678faa1f1aa2ec01d0105515607a8292a8a7019c1db4069841201a235ec0370d791ac610386b08aef145c2bb4c798b6e31e2918c03d2461352e01e8d4a8e0b0a8c382542b891a51f291bc1ef246d4d1e0f593469c7f07c471f53db89124f6a929c04124a505be248816ea6671654a3d4b5583d62d523f5c1cf0fd5395e0f893329c3714c472b4e179c36385a69ac1f31a6950a601e92189a9301046a45425807e49ba9fbc51524894f5e1bc9452a6bf07c49af530983e64c22721c14d1c854a260a292889a2b011468a53cb8c724fda52fc1f914bd4a3e0fd928ea5570e2495547518d3e1d425b2c43716c92dee2628b7aa74b212c430834b10910916045855504894e2630293a4a6e714c4299868893770a744dd53578a3e50d299ac51f24954b5e2f682d8a52f113c941c193095549a68f491e709364782930ce9d1dbe0aac743525189fa13d42a7521f80de0ed2730c1d7039e06aa72dc56307f1395e2ad851b0a15393e29c83b69c9301ac0f34e4384460bba720ce411fe20a847e64e41855a0a8c8304e3f86fe4a4c3d64e339c6638fc70d83c723a138fe70b8f049c6738cc70b8f009c67386c8de4e1f81c635d270dc3cd0782479270bcf23077e3c4a70ac2151b3635546bb832305921c6235ec6bd00f937f62e18294906307b40b5482f905e20c42854dfb83e207b44844561890a15826fac7990f0923c6478848711f937461a48a5a856309c41584dc18b26032c3a6874b0da21df43e4933501b135462cd850a9a6b032409192e68fa31a7c3e84c038196164c20f4a8b8b265192513c2fd05f628aa2b0c69727a90e9e3d7874f25c90e2e601838b03aa077426284c90a8a370422e8dd11a6a326c71d8011007604040d58e49144e3774a2e8e110ac20fcc6a88085040a02bc5478a8b074e1b02513ce49098e13142648e2907f6289c7084ddd898e2a326ebc4af1411374660183c31b8237445dbcbb71c5137462048e2899f3039467c4dc1997e300a6ddc2b7052536be2de845a9b3f0394a0c4d7d8b7e179a6bac0411bf935261558216999313b42a88cc89a6f126c9348dde9a6b0f0c6014c27a53a4a92601cc271805314601b8e20984f309c4b48c509a4f010470b4c3981ca50aa117c5290a56300c117852b0a52309e1e78c38845f309c294852b045d337e020810a845f25a41178d34984f14ac294854519be328c60183c908c6309a66fc1e303aa04040be85290a56300c66f81630d02151433986270c1e130c51584c727ad31461158d349873131c2648c5125ae30e266fc4c70992362c96b8d2699a311a460742dd85ba0a42667c523009e34da664c4c50992026c1fc4cbf87860efc6e64c41840a143c6204caf85260d12008ccaf002232aa657c01108d61bec2318cf68df70f246894011802211ac6ba86fb195d32c6012812e995f287470083c31ca91bee65880111aea11ac66f86fb0ac202a41318cd1071e32bc2aa8513040233242768cbf0b6e32d2664c03d0a2649d265fcccf071e32bc2aa851304021314264923909da32042d6832105760a5401283f307f6332465f46fb99be004423586fb199232fc1fd8cce999333241df8cc499bf35245db846b19be118c6e04d499aea130c264843f01524d5a658c0110ac232c42b0846b007a144c66c86f30eb249bc2318d489af3144c90f4d75898a0044264855f07f2021401e846b0a2630da69fc03d015d3476078812e99c71c4c13c421f8a56015c10f4cdf879238a266cc03d1c41332626384c9079a0ed40338c2e99730a4c1638220995f131c264852b0a5232bc96b8cc4994711ac66a83cf078630bc4b48cc498e7318c4b48dec888b315c4b48de2874f11141d386a8984f131c264852b0a5234c496b8db48d630e345f680eb0d61300e26384c91a7e4b5c6f9446d81e20a52008c0a908d6)) (q (ReplayFast.packedGroup 6 0x56c495455bb83e20e1269dcd3b1a41519e2a3859528ce5002adcc1f10d3a37041c2470b8b2a09b4385950b8d2a542a3c7c599083a4cb413644738b261a542a385a90f8e1f343c78472ab6f4c3c06b55b5828a05e29e2c20909fe13dc9e244738efa11caad9c5350a9d56c6119817cab5f04840d65467a8ce16a2392c3b3077201ac21841b7836e06d439255618e921d1439387312ac20b62abfc6952afd56b611482f0a6e31a640fa92e5091e4dc2ad5cb8b083a4cb63be870e87170e2c235410f8d3a4cb41c04109821e0014084541b8402015ca0d820eab53148c203858c91e30e4c47853e3814a31949f1802eab4f0d2c55b556baad62a0a5e9c69b0d222f4aad2d14f079245caacec2492b39564e28c9592aa6b1a5ca9a555583d65552a74c5fd29d1549634a9524a9870bfca6141518c0a05429a0c5992681537e31d94dea96f17f430d53c38c0a52da1b2c36527854e5e9ce9396a93b019ca4e5581ab025302727c4271c9d568e32d82c491e314e4285416983de05a2475c8eb11e220e2475d5a31066123447555a38926121441751e5a3ca46f41e191d0a3cb0f241de91e4ab4314c42cf559f83ae12aaacec1992aa555eeabd8bcca5ef1a6c97b85a6ab2b5654abe50df8aa6155486f559b824a05faa8dc539084e167aa8cd51b2a315666aca9310ab2f39bc1df8e78a7b707b49ed5595a5fa55d2725c0931c95564e28a85112175564628985170a32477aac7c0e301ca3b4235ec0570d792a8e34d8aa2ab1b453c77183cd22e543f687e8ebaab173bd48d683cd2315275e17e89d6ab13145c28790b2ab0f3f340af9072ab0b010474255838a2e085aac0c69b25e955a617f8b748c2b0bfc30a5539aa7255a2aaec6992aba0e1aa9cc3072a7155fea60854725e9542e2a385a896e319fc29c814f2a15289e5138b71060e2772abec69d070d55ee5e0848d13ed55e623f93d8aaef0bf418389d4aaeb1a742d3557387823e92ab8c69b25f555be0fa869f09a64a149864ff782c23fdaab6d2fd26210a1618692df050929ae5359399154955ae559834b14e555a653582fb133d2dc65138b8e93d727ac17d8b70aacf2ae41a58a76aacb28cc17d8b92a9c714846be473b8c36538a2b0c697090a4b3c2b0472983ae077c05392248e4b1c9496b437586ea17b417c82710f6a1ca439d9563a5ae55860de832eaabf064c98d4b95869a2e52aaec71b0c2d556e02f822097370d3c5cd4927825606c2399c92712511c963998724aab3073c93f5557869a2a22a9ac6992a69504632f93d8924f0d2c49353d58d1a07c418194110e364f52aaac1ed1251554e1ad8342aaa32d1c17c8b7c972f18ac5cb4a81895e2a02aa7cafd157e0d3456f554d9fee440c1529066aa9707d42694b9b869a2e6aaa4c5870a15551eaa3896faa9225bc1828910aa930c04181891eaa8f22844a78307121953ee18182fd1575528e17a8adaa7834f04a51896ea7834f0418182fd12954f069e088a0a58f047c96354b9850253ec1a0545180be52e24b2c96528a20c1c17f895e92cb25bc48f82fb12c9551649a834f12492c362438b0caa87124c2468b089307054c4c155418fc230ac232553f8c960d5aa9ecfa3078e3ed2a9dc1cf05dd5446790951122dd54e64c982fd131d27464f282fd13a154de7e6803d1e8954d63468bcea4cb00f4932450da2be14348bf5533a07242dc1529138aa630924053411d823a0f42a97c271170154b647e8491107154ae1a58a70982b3054a96952b145154b6249848d182154ae2428a1a877714e41dd55298b7e0a4aa93d5011509549634b8699179553264ef82fd13f134a6a648d28aa47114c23e51e39e42478c1e39200aa4307d40f78992aa3f390c9f24f29a3b23ca41e091e8a387470c7965499a93242caa8eca5914b612bc53054e7897e539aa8dd51b07920f3c777551ba3220f2c77e5519a36a46341e68ef8aa2f159412855159e4247341e091e2aa273c848e683cd240154460af902caa1f4e249ec550d8a3a3542a50d4a11685542e29c83b2aa0f008400e80130446489c03954d3a12e3a941e390b2a7c3534c50153d9a7b24f8232fd4db0cbd29e61a4834f14f123cea8388f311fd541e2479506aa13120c55248f3890623caa83c48911d9541628d8d50aa070d3c55c550194ba0d2453a4687869e292a342c34f156d063e34386790d0a19c40c754ff812e02540f351eb8026005406944738bd60e948f58472a9fb09c49cc418f8a76089a0c6c1f7023e0c5c29f81ad010201fc0c6818f005e0834162435f85020d7ca7dc1d705d953e623285bd0bcd53de1e68e74a55b4ab42f354f584160834468924711752d262578b48a9e7073c17654f1824a0c5c0bf54ef89f614042cf4615826e17b430a54ed86022282a75c1cf08f953a6228847ca9cf17aca0754e5809a04ba96fc209041a0baa6a8c5310a9d17262ce8d5085130a241a04169a5be05a20a8c1510b9234caa71d4db0a15538680e902507823a32a6fc455250517262e482f08163151c05854dd88a2053e23e8479029e0edaa6dc397072611e2058c2fd0161536684c83c12121197e914847e8c37114495746178c36197c30b54d7832606aa512c5ed016209c451287d3036e1c8c96b54d5a40247341df91e2a9a712545f94c1f8922125460f4779819a04fc3bc5477860e51da3bcc3a50be6) (q (ReplayFast.packedGroup 6 0x222624884d2910b1654415c69b25ea5752414c8cb119200ba402c82b105200ba38cc71929da281a38cc303060e2702386c51304211afe2af83f68d1b27bc5b982f7167115362a5854d0a1519ae10582628c5f1044ae384188b6313fc27b854e8aeb146428991568aaf00f46a1821689d7141427b858c89bf13bc1dc432d89f213c42a743258bf60bb2120c5fb265105765b481a880bb00f4a23820e80b709046d082531a8a09746ec855504b6322c6db8cf300b60a6493886eb2472091c37787010de21cbc3898215253e09941338517007a0da41018c2306e20df415d82c3057e358465d8d8506560cb407182c904f613ac2d886a900ba0c940ae9418864b072c3a687b1064a2df49888574864b1a4c34683088483016c14c8cf30482351412b82551bb2322c9388db7007a511a120c05b053233cc1bd837d04820c8c6b0943909c6370c01e8c6b1856361465d820f0de61b6c61c8dc884830df41bd83251ac250e46e1838f19e6138c01e8db700b60a6410a8203041e1bac37992390482137c10d86b501ba521226fc4e300b60af4054834706f6074c0ed837d0352298a192c05b053233cc10a8557064a3614164821109be1c62192c55719e618bc01b83248c5f016c14c820f19e5155e02d829919e6085437587130c5e155c6c2462f8592338c00282768aaf1bac2ab923900b64aec16087dc8aaf1bac389805b053213a413e80e3058232ea02dccf3042a080c611837b06e20df4a36805b0c5e36841508abd163a2cbc44482c905aa0b4c10d8d85046a08cca418c47129a2cd4108803703e20324abe8595277e1a74375874d0e8a072c37485572bd518be02d8cf304a6096c12e8d451916376403ecc8124721bac932405ba8da33cc03e8c8b007a016c1508da104ba376493286f30d8e094c6a28cf301cf00f4690407d84aa096c716405ba8da33cc02d83231a8a095c12a8dd9191649c46db944680b7016c1be8371042a308c679946d01ce36141018da104a6096c12e8d45191637641968db724e24a7c37586f304ce1afc31782d504361aa444682350466374c623889f0b46502c03e462f99e6096c6458db7042a0df4442941b064b08cc623405b80b651b407584611b85039e164820f15762c7c37586f70e26252c59481f10192165434e862f04f6002c0c380e70442072c371852d0e9a1ed419295ba8c5f03240f884e70c5e16c4110866b0dd21ed402e870c80b751b467982150406308c1b8837d19761f740718db7100a3614164940915762c7c44286eb0d521c4c02e805b12962ca413d81f10b2a1a7431785b10dd219ac3da870d8e8a1c3437195bb064e09aa402d46d197633cc40292d70c4a494c6e952d7a8da32ec0718cf303c2074c1be831f19fe520ca0c48058fba36dca368cbb01c633cc10a8233188e506c03d88049c5b52246d04bcb884251a23f1c03b015d1f4e0f681f112351de62cc87788e6b15542bd4723898e1324b0f471f8986132421f8e2c86eb148ca1b41b785f209c42f6862d0d1a1c8c38f87d30fc60ac4157948f0c26193428781b70e6a0cbc0c3804124321bcc36d8495020d06de316868d04e20be439187e30c9a17b43e986130e3e0ac4a4781012ac206dc3d086cb0e4e530c96b81c30262071c1ba85a1091e58a45e5562b8daa041ab14c9f903f605ec03a80d912d9558e0fd817c836f0be413881b68e471c8c3989562ac4f5754942957cac4b064c0fc81acac4717e423c56218bb61734285561f8a6a0ecaacfc44f2b3e4eea0cbc19b032d57de02395f6ac3b051cb0dc1f702f55866b08864cac2f195c5df5615897e12ec5f04bbf8a4216325b2d60b0a160fb42564703a81201040718702942f12f425f8bbf060e285a54fc4bd097e2a7c5b28a8cac2706743218340ac231fa43a78384ac1f14d4a225601872a1484b004197832e00ba1f4c3e9094d2d5617f8b5497bf12fc25e8bdea9d717e4a75560d839e1362b05c63b0c7e142ab04c6f524c9581eaf987712c0b1e6c25856038d4a135a3c9c6f50f2558062af850a87c3130425e80930ab20f82affc4bd097612c2afec6f30f3a12c2afdc555263957ce26084bd2be557e612f8e5eabef026c01755f5812a026c21843d9898212f42a983d8abe702341ed55f18de248626fad5ef1bea12c2af7c4bd097e039422455ed87b61d743cb40f381e600baaf5d2390122091c0c386a880fb56ec1c281ed00f9490e2919242abd3154c1ef55e78d4a4b223c7c0cd0f1d338e164820f0e321bac2748ce28bab172c2ea85c8abcb0df42fd868896ab12545aa4df7814a37daaf1c0712bc557863c884d8a9b307ec26c50e3a1c643a41e38eb4a97f5784a5f94d8abc715041db55e19d523a6c1df8e9cabbf180423f55dd8b860a42aedced31d960ef476445c58bfa1a242e284809b3316ec2dc86889b2b36646ca81e68beb17dc2fa850aa7ff1a743ca87ef27fd4ece1c381c30e921b7c9d955498b025522aecc5930b4d4c3e0f8930eabaf0c54994524fa49e36c2987d30f01b14ece0f593b28dc31b84abe55d58d364faaae9c69527d61e9c3d487d50f921844ae8c6670b51573e18392e4ab9b17e423f55cb85ea4e82ae4c35d2799571e2af83f8ab8b14f434455c3a6e6153aae0d2a9035511ce2448472ab7f07c4acc4daf9b5e1192ad8c0bf03f20484ad855bd8b2a542aad8c1ab1cc2) (ReplayFast.packedGroup 6 0x5c40bb847b22a600b4153829d231a447ca318c2b273a0c8419988e921ce0e943e5402d87260e541cb8899112a4e7425383a503b219e421a889080530e5c0148d0b215500a61ef8393072a00a48f083bf046e47d2014c44d1a16008c00d83df01060e5c1c88465024a05dc283802d09fa0e4c84b83bf214642cc118904300be00a47b0803f011a14bc358851520c242d4149824118e900a624d83970722119409283df02ee0484283802d09ea00a400d80c1081642d450a8bed20c20a541499329048219bc33b93f50bcd14be1c990970a5e017c283802d007e0234a1286b10ea6418437b8cb8901f0a6415e82c3223e463461485b701d61e2c38e86f504fa083c1088323007a145c8738f9904b24772226c391072647648f483bf089a482a402c4db2bce179a3b9d3fb0bcd139620d843e889b08dc1efc507005a0e441c98f2b046a08b4a3e83df058e113478a915f237e433c01b85190592448ca248292889b0f7c163839107263caca3e822d046a141c0168395089a470c2728f091e363b9c75793990a320b24aed8293052e0a641908257042e309c75e44e5858e141c0168391072a00dc1e091c722a6432c164911f05260a5c14c832109ca4a7410744e584ae4a94873444d87be0b1c1c883931e5608b411a92510a0e00b422683c122a6432c164911f0bbe0a4a226c39107263caca3e851707be0b1c11682350a0e00b47848ee71d5e4e6416495db05260a64a3a43df87be0e4c1c88f2b045a0e541cb844d238613941e091c723aa432c9c791d90dfa126c3b9944304ae439a272c39307220f7c795947d045a3c2475793990a321392226c3df07220e4c795947d045a145c2268f091d5e4e64272d38f283a1bf2226c517072200dc1e090cb271e1bdc93a43df87220e4c795951528fa08b49288f15237e433c28c84e523da0e4c1ca91e10aa60e448df8039072e479c9348a1524de1d4c37b875d276e0f7c273800d089913961c990cf072e479c1c891bf072a4784402840b23d23e8ca1287530dee1d749db84e51bbd201601680230052006c4568a63100a01ec4074b1f85020bac1748677163d4e6601c80451d494e3e297955aa6eb032499cc1f301ad134605480d6824707cc09184d0a5af141c27a8391072e4b5c23252ff805a0e4400d839708ca177c09752f58cda129a96cc5f929b54b5e09585e6a577123cabf529f87260e5c91ac14708f547ae36880d48cc30e9499c84830cc1424e0eb81cf035939769c193451715394626687e101f215f2722c315169d38e60fb93ce9c5b07dca6b4765892a123c4e443d18eca0f42706c48f0ea30c0c3a84dd986c24b626e9c60505dd372621491ea8c0b14f430294449b8749740d54db7833254c208ec69b0a8e123c08e4da78a7a17e4a224a7787f629da2adc55b0aba1a226d0c5890b06142a6c2c3670361348e350862694eb2a14ad38a7489e313c4a3c49df93be348c17d82f7168535c60a58ce29ac331941ad93e29a9f17e4a914d458cfe19c431343ef819e0fba6a1d5912b26424c287909093cb27f41a689e49a47272c17a89f893bf2ca44ef830116f10fe627c83f88f130c8c3c4824687df0fbc2184d0f8fc249aa679c14719c717e423e4cd38196120c97f93ad2ba932ee30294d0994f52346404a258a8e289264cc34d04e24a049f49398991f1504114926b044d322e210921e94f31084af14a779a4610841d08013002a517c1db4a6f88420eda531c5fb2bad1f7617d95948d5315ec91a92a4843b08746d387dd1a1e00f45318d4f0116511c68786a924ca3942531c21d04a6369a354c21d0d511f7612d8c988cfb15ecb0487c0843b074c0ed8347043a06b45378a63068e1f7433e86750cba162c5294a6f843a334c1568d0e94c708741a387dd06f6074c0ed81ad149f293c53c955714dd1f763ee8d7114c60af46694a639a1e1f746b8943b1c72039414c804128791f76687821d03a619d493f87dd1b4e322c6a7832304de08541bd81db06fa0b140d682f314de298c53982d503ea1a7c18c8387194e29da10ec21d08c6016a645cc8b007a095464c4c8b86f6319470682571ca21f746d38299289a39123eec2531a9e343c14c825b19321036045805c843b0874728825d1b4e343c2068d71054250c228dc51b0b191aa612e8da6881b14641bd837d185616fc6698291191e0aec6938da6843b0dec1be821d1ae216fc687829104eb0a64a18421d9a1e08740548cbb1a9e14541cc80450fba09d410b86f10e8210340d38da71c8a0c8ca9f440d9976353c28a804504ea085c3778701043a02a41cc87dd0e6a191c2068da70646322a206c37b081909d610e80a907321f7465d8d4f008a14541bd82990542369c0d3836f0c8e0916afd9218843b32ec6a785550a2a0e2410a8c99007e022c6878d210d821b1c91c86f31902091410b820304ea09cc276821d0d5132b665682a124721bac9384cbb997601146874cbb84a6369c1bd8c651c1a095464c8d0f011a0a84a2392709917118463c8e38988f09c48814c39898e4dd2611c4f30b192cbe6948a2e83731464a1240f381ca349c15684e11cb9036e02480f281ab03540dc80da8c331a543a4874b0faa1f24ae88618944b123c34d8a2486ef0ddc09b86e2963f075c1a04b1d83e2232e065938f18050a2631e8288836f0d340db489f84be06ba446c5fb0c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x208c45288b9118e0d246234823841a082c34a82091976194447388ab030a0cf40da82b10d2620fc1c28745252223e496b8855100e229c45b92a30656062c88188b30602113c679882290ab083434982b106f200ac104820b00320bd488190bf21b6553413382d508c21ba46798855025d23e6948820d0416061419e82b106f2200c441889d110e4a8c2ca862d06561ba43d682cf2205239e106820911ce20fc6af8d2b1b0233c4164829d1105239e25e84bb114a22e448088f905ea1dcc65c93a51b0122ae328820d041232ec34a82b106f2082c45588a5120a207445c85950d3a07c417a957d0e9a1d1447382d30dd20d24314833f118d0b4e1588379041a082410582f5220642fc86d82d304ca072a483c2b106f208344018883113a03242ca81cb04da0b4c166910291571a5432888ab107f0d3c41f48ab8ca208341048cbb0d2a0ac41bc88ab1086200442387e9019207c417a874d0396440c16990be91571a4c10682091976082c93a8773104a1d143a387310f862154326856f04c602fc94f832f111e09c445548558c5218ac31692971181209698695bb102d194634a88d91016235444592d70bf2212c93a87731176234c1a688c90f4218b432847a1895e234491093ba8d2b1e8434a88bb24ea212a34ac20d058a0ac4105869502564e9465c833f067a494423086770c5206140eb885f0b2a1a7423e8825108e0ac41bc880110aa03240f8939291cf1d14948874d06f203240f887ad117f0b5c0e54825897e12f44734695841a0b14095820d058a049434a47e98d2656ec40046958f4208341628101053237ec2ef84630d2a1a4c41e88bf108e49443f48824917f0bec17e8838907b419ca18913c8fd308341048cbb24a222fc462830728551a561588905103a231c41e89070192494434a88b88f431fa43d08860919302fc46447e98fd21e8442547e9841a0b14349834b217a1fa43a795bb070a20040f6811f0ffd42f610682c506961a4c316820b0c9a15bc131812b01520ac41a586931cae2002479c32f11e60cc210dc2b1041a07fc104820b04e2435c82e90bd22320cbc763823f0436314401b95eb0dd51e8610687a0a5b300dca0d4c4785ea311a96bc50909ee0a642f3483f907e49d41a7884285b3083410482d8a56307dcad7529f909202fc45e529d807e3482934c5b7292631e2928c20d0412082c19f833d0cee531234ac695056216541bc820d041632e419f833d11f218a40c284bd290d1946158820b0ca234d4832c56f0152098a479c23f0fbd23ae09882e88a0b08341048cbb0a1213dc28284ff25a20ccc47548818bd2503a43dc69b0b264bbc9c148779fa60a7c832487383e22852438c8d3104e121c467486f81964c3a435d05f20de0a7c7e4486783e21a7447948658b260bcc50a854727f6206a431c1f12af91dce28484f70ee520fe44588a50696221a40fc34b2b750ac6435926911020ac41a5883f24ea219a158c87b24d20ac4440886b0d3a20fc93a836710ce4944316864d0fd21d3ca2c820d05e61e8609582c48563142427b85e7056221dc9fd883e856321ac4408863069e13dc28485e7041a08240fa883f24ea219c31687a10e921d1c39087270f864ac4257887310de02fc158886505b30c4c19942b190d6064c98d881f060204dc13882b129fa0b6408088710bd239849dd47a190d60d3c10682090f424f4417982f5103e4b444325275841a082c1b0802ca4d320fc1b6886f0cd7162c05f866aa4a3082c2b78263017e21ba65cc19d1971479e0fc81aa8f1b0e943bb878d083e199ca3d51d58bda52528e1c22109ce09e2058c495016143c604d9330a19f18149944eaf8bee150a6e0d5151d5e37041de8f12a0c30d3c54b4f1584a60d12757cf051b830f141e591bc997308341058643068932de2278cf291bb00ac00c888f1052237445e88e1281a22aa06dc01b03be033c068818101b605f2613cdfb06fd285634e930091ff23fc77783c7232123fe1e083bf1df923ce6e0957c906301ec98746e183da1b8441847f183e61fc2476c3c722950e9e34f83a691d33b7c1df8eea915b0f041e69160913316a410c85450475225620b843a912310d421f48358b2a20d242ec0cb25824faa396c795268a1eb2376c72d0dd9215e1e690f0907704ac1c94835843209b2417c5fb05dd201612a93cc8d631a54283c54716a9140e0f6957c890319fc24044fd85fa4b921d3c3a72a9513d634a9466872f07cc960439386b60a04162435d86ba4e6a1c8c0bf1b09006e00d8393072e0e44a6d847b0cde073c93f86b0872313d427e83912bce140c42e44f58906140c42b439189fa23cc1cb839108ca049428384f51009140e27e8391072e048423244fd89fa140c476882f27ba4fec96b482f89fa215c281c50325fe122c244883a8a07140c44893dd25ad140e9fd848b106913f628384f50a0613f42418491105d224641a848d11fd09062db8240901f07dc0d4871783ae05f2373c69d0b511ac696c86b10922125447f46b1a53e4b6441a848f107514be31586930c9d11360468559048d0f7e0ee8688872b011428c8cb717d90cce2fd82ea84fb1bdc9c7424181d60c8c13e8717254900b60c8833c805346641df91b48047080428b85530dce085a00dc3df0a0e008c1c8801b07260e541cb844d010600a48df91c723aa423c24d8465101e) (ReplayFast.packedGroup 6 0x6aa460c7af0e9e573a45dc0d1005d0c3e1878b4e9173064c95848b3817202cc31548ab83e64b0a453c51f0807013c20183a0914713fc29b8535112701cc01747799476299453e877914fd222693f81cf277522060f5807b10e34bcca85485586da06c241fc5392b89116622c85bf01fd006e00d8d609047006c6d0481f803655222a6c01b0a99206e00d96209013006cafb480780362d923fec01b2c15065e00d819682bb006c0ae47f780362da22fac01b0be91fd600d93428bab006c2ea47f18036488a394c01b0e510a1600d82848fd7006c45147d38036541a3d0c01b2a3d063600d818c8b93006c2e447738036386a3a3c01b27c9044600d8110822b006c08a473780364f2237cc01b0fd51b9e00d92a080d3006c034469580364a620c1c01b030518ce00d86328cd7006c913465180364892315c01b245100be00d802e8a17006c28545fd869a4a022f7c01b249a15a4b10457d84ba0242296c57d06dd0f7e0ed83de8a0f07c41c345058d26207a27ec5950dcd13460f7888887df01c4647437583ea589a09ec5fd02790cae34f954a85a7144c6a4423f83ea1f4a0e0c40106e906d634f8bd2827f166c1f7413d89f65372058c305292d0246048880d012204f446f81f1016204fa048c1c10cd60242058c0b103824f7404840b1827a02c404882b105a60d2444d8803113a07d411f8595036a55f41798505110613f416dc5d711410b4e09e80b1041a082c04892d305622024461888703e216540da957d06060bd4283427f8d361fc209ec8d50122202c0e093dd11a608fc09e81c1024223240d8413d91a6209c249813c847f07cc15885950192082caea95710f5215bc91584d104c50706400823f0562217c2ca884b03e2070211fc20d0416024496988490162210c1a4884a8437136c41b41c1836a4c4209fd311056216540da413d8bae235a074d30d252609b2058c5e301230ac409e82f301222364482881d0b2a1a740f881c0812304f409f809103e207b440087ff24ea0c4418b831d1012201c40181b71035024609f8693027a0bcc106820b070e024431486650c5a0cfc46181b51011024609e850909ee024418b831d0bcd024609f8693027a0bcc1c387450562024405880e90b2a0bcc0e0c1b5070d03a641b80e9116d02c6158820d0412206440385951976494416c88131012539c40d4091827e1a4c09e82f3070e02443a487d50e9a070411f88190ffe086c18c80b11035086e3fa87450e6204fc09e8235046620fc401821b101249d4400423f870e06d415880c9106220da0e0c2b106f219a42ca8819106e032409b81ca81231d1439887490e4e04fc09e823504660bcc158820d041606f40c2833d0122199c2ca88c310321ff441b834b030e062407488b705b6086c133904925b23aca074c20d041232ec16c830d11de240c44e848d27a90246106820b030a0cf40e081bf0e8e1f0c3a29291027e1a4c09e823504660ac41bc826d04d61ba42968091047e17cc2f585ef04fe03a4283832b1d8e4edc65282d28a0f229c16c88c481d3083474c905d276e1be4074427f869620fc18688a681d30cac074827e85a71a4c01b820f24320d3c28b864c847f204c0da88ee81231d1494881bf056209ac048826d041a082c0c2833d0e62082465d823f0fea2024403834b030e0cac10d905d25b23b1a11fc20d041232ec3a29291037e0ac413683790d260704374820b030a0cf40da88b7118620dc16a834b00f63b1a0dac74b0f921d3436882b1041655d4832935e827f04f41588379041a082c46a823f0b2a1a3c09f81b50382061419e88bb0316212c46888c904c6297c2b788d3035e256c97d92f703ee17a43d08870836b04f409f88d50d1e0ac42ca880b019208fc1bc820d041206d44548cbb05b20c4446788d7104e12fc2f581390fe506d609e88d50d1e202c0da888b062e0c64413850711ad06d609e88d5046a08cc425868f047e1fe4158820b24ea232445d8263069a15bc10d87370f92504a09fc80b03d6212c413927506220c5c18e88bb1152222c0db88d6827b0ac41bc820d04121a543288823027a202c46a888b119e03242ca868f25ae12fc19988a90be604fc0da823f0fe607cc425877311a508fe314862b0c5a53d20dac68f05621654106820b030a0cf445d862d2742212c17b88c92636209a09ec8230ca21a54158820d0412082c349883f027a200c449889d03e256ec25f85950e9a1d1494881b5030a23e419e82eb1102221a0dac2b1100603241bc820d0412241c47581ca827b1a54411883f0d261944106820925ae0ccc47381b5027a0bd462383811b061d343a282d310aa07c40f681d703b220044048e390ffd04f634982b106f2201c3fb88b7116203240f895bb0b2a1d343a2874703964a443e1813d25461eb411f884724ea229a11fc7310b2a18b4197940f047e19342b987de836b1a54104820d25ae0ccc4738823107e1a4c3288021004e082c0da8185070a0cf43a287470f862154453862d0c9a211c2b78263017e237242ac20d04160cf434982b106f2082417a8c47220642fc86d954d04ce0b5423086e90c5218ac25588c09047194434a82b106f20834104820b11b22294482881d11ea4b5c06481f1097e0ccc45c82f5027e55f43a4874d0e4e072ca7e8185067a231a328c695041a08241058cbb0ca2239c4558185067a)) (q (ReplayFast.packedGroup 6 0x280c09c81ed27a21d349eb8b00903b19ec0ee834106c60d843ff481990320da41b387fe8637078c26181d50d020bcc40e82ed17e62e0417a82fb16960c6c501481d83c6130c34082f305fa0bb45c0481983aa07742f189db0ffd205e17d8b80902b0bc4a9747198e322ecc4f783051671204e708849b1c75204658384af15fd20369f38bfa90172eb42578bb49007175c07d48019bae28023ffc4c3098a1fee54887f9952e12bc54747e98986131402cc05916a11b4e6b982a51a2517a626384c5093633422d3c0bf0361134e2ce859b0561128e348934885b326441a58992856317742e7850a8263033c068811480b32d245a540218042024402c836706d2218202cc05900420244452836d1085008602c80910946134c16c8059004202442d3836710be0244010805905b2134c2d3835b06ce212434782b10b2a0244010805905b2134c2d3836701920d1c1bc820d041218b43f4884b03e24c443a687450e9e4a443d68859097a062c0e586e90da604c42f482f1108d1fa616c84d3012200841f1825d04b610523dbc74b0f921a3c2ca880d0b51169e15880c901220d1c44e888b0b2a1a3c0f893110e9a1d143a792910f5a210c1b080bf110e18b42d3889707c610542b795be8b4f0ac41bc820d041212f40c586e903961b4c2f4813105e2220a16cc2d909a70164427809106ce223a16cc0590042024421b82d90947200c1b3880085b3128c0f885a705b1128e02c84a3113a02441b3885e8947016434787b70f561fe49f884d30946210c44b94b30326086c41044a381220d1c1b3884b09461fa23fcc09111360d9c42d47b781220d1c3a6931100b2222c048836710951b4e45f87b48b4f07cc0f588d32b62209a2b8c4372c0514263608d2089ef0f1484c44a1878e425a10dc0bf2635016614c80910a1213dc02c85e706da086a1ebc2f914490b660f9885a8437024414c84f70a1201642f386591096086c400869d0562165404883472b761d343a586d10f921e5427e950b00f60f3c41c956f25920b6210dc091068e0ac440c89030192383434c8303261e0b6403d821a85b30ac440b88fd11f6234c2a3859510e501662eb805905b20f5c2508819120a22dc3489387106e0c74048825b08de217a250c05907ae02441a3869b04b612849a788252ade128c40e84af0922200440a955f0ffd128e99f82b089431a6c16c88a910164e1c413831d109611be0fb931b02421c5a1ebc81711f6240434788d30562165406482d9116a08240f882f5142a4c3c2a2807500f608ec18e883285af1a6c2d441ff819222aa02cc6a50042135c9718437109d00ae34e80c91061008604883470562234401087b703fe00ac02c41ff83e6032434d85950efe1ddc36987a30f8a036499d95d480b323440ff87b7119a00840f982b10d3612ec2ca9307180615c402c92f72ae2128425185a680b30ac4064805911560f1c545405985620f5c0f984a1094601649c187f924561ea4a604059871a07cc15880c90d3612ec2ca8091068e0de416b88852982217428787a30066016494887310dd2329c479826c85af0e8c34d84bb056216541bc820d04120f0c2d4923f0f9a1f142f4846f27ae4a4409882d704d90f5e1eb81f301921a6c2ca92a31cba1c3c94886d10f8a0364a0985a90066143ca4845a787460ac42ca8379041a082499985a712b61f342f4846f27ae04c416bc2d705e211fc45847f98562032434d8b45270515c63db88d103fe2334983802105621a6c2ca87f90e1e1f3495194130b52143c2b847f9856223340f980c90da203643d595d5078a300a3dbc1ff103a23544004571a8861d743db41ff91a2008434d84bb05621654048834706f207fc408880b269e55bc98681f52b3212bc324874d0e8a2054374877d0bd24d041d1846f27a6204a0ffc8d100421a6c1588595019207cc3fd81ff0b4e55c43e686d10efa036415888dd119907fe158859501921a6c4668829262e0ac4064859503e620a4387826d254615c42b9869b097620b43bf86d301b2035c02b87f903fd20b660183c7180607cc34d83c310b907fe39c8091068e0ac41bc81ff0066329c690862d0d821ec4af588f2905315c40f987ab0da21df49f880d901ae00cc983808d141d20360f980c90e9a1eac36895d5079e03623fdc2b111a200840488347005755bc99f930c804323440488347101a008447195b911a5008640688d101220d1c010886510a50086472882d11c22344416802701220d84406802b00420064414868f056203242ca8091068e0de40ff95bf265e56ec2b985710e9a1d1445e88db0ff61b443be92910e6218b42608795260e4a8c13686e90066015c04688e6905b56c4158880d019223442ca882d104e22049fd88d6905b0ac404883470d3a56ecadc874d11b220b2473c0af11e657ac36048e5812223941b6885291cb20344688091068e2354432d5b91095203646888011022205c405802100322034ad887ff03da020c9fd88652789237e24685eb060a523a46ac36d01212346158881911a223ec4728091068e2354ab7930d0e9a1b443be879511bb0f149a048d191a2217a46cc6d125f12346048836d06ce237c15895b1106e2064482889d11aa032434983011061233e2ca8a14919319440bd48c788ae046423248c580de3922326c68f060619349a9945890e70c0c43948c38fee) (q (ReplayFast.packedGroup 6 0x207605081e68f430c740bf43f5861a1e821f9c3f507e6159c25548198bf2189a40ac815103205940b08fbe90333a5c0b18e7c902b561c75242118a2e0842008c0111189204e008883e8bdf00442f7481180225772406c0111b85156e008855a9007004471c45c5802217123ffc0111bf91fe600895c28e3f0044a7f46fb8022366234ac0112bc91a26008925c8d0300449b945c38022170a33dc011279d03de00880f68ce70044907453b802214ea034c01100d1131e0088694898b004492644c38022497a076c01101d911ae008868883cf00440f3439583ee39840be438b8022067ca384389802223141db422f807a00ec7df401180221c7a0f2c4931789078e071941883ab246c48b8485123d062e009934c81d3243c17a89108023062c34081e301d20e2c10c82ef03aa1ffc00881530986131c40141dd967e2d042578b4683ab07540748ca30022058c689801101d2328c0ea816308d6144c155942f1b9a117433d41d58022054c074818b03ca078c33984c3098e07540ee86810c4e08ba008c0e9031607940f186730986131c0ea81dd0d02131400881010c4e05f4117d3d91b290046262818b0d02078c074838b04320bbc23586fb0a2608041178ca30022118c23086ff191236246c88d5b071252ec1ca85b70ea633246c644c583161a040f180e907160864177846b0df6203465187ff08c61bfc3fc860f098a228414e83c91ac9131626184c50bc6049450c480d81d211ac37d880b8a26352415588058de61b6c08446fb8df633dc074818b03c619cc26184c703aa1a04231862702fa4f6468946fb81d21bec2354803a7b220123ffc0e9031619cc34086268217038c14f810a8e47086411d44c98eba1e0469b44b994b612bc52c416b9a72337a074c18b03ca078c0ea81dd0e4603a46ca8d8b078a08dc62240e981d205ac0c5822d0e4612e40f184c3098e07549ec8237030112e60c5868103c60bbc2ef846108c61322074c16b01d2058c0b28237185d03a6340818b098e130c0b581d503c605f49ec85df0bae08b4177872301d20774262929b138e06ac25c8cab053e33ac94a84650812342225cc1dd03aa130c0c584c703c605f49ec85d7098a4a6c0d580e90176177c4e385cd05560a746628cb5252a0a4c232801f0812020c25c416b831603a40f184c303aa13143ff817d19aa200c68982ab046e05ac94d8391138d200e340818b0bae1ffc0ea81e302fa08b417785e310051ffe116818b0d02078c17787fe900b062c0f281e303aa07746ca87ff8ffe344a401c1e503c6130c26381d503ba4f645958d948fff118c37f87f889931bfc3ff84c919f91ffe0c5868103c60bbc3ff8db50da635a23ffc4c7077a34c46b28dc705920a742348b248ff337343698d728fd31464155942e8ea30bdc5bb46d38a320a74a17416b83ca078c0ea81dd02d518c6024812e8bd33c541b744b9878a3172222c32324d1062e0c584b912d233f4689844509930ef467b4445831612e44b48cfd01d2117468683c31a1211ac1fd8625088a340a25cc18b03c6130c26381d5186a344c25c8cf708c605ec9ec8625079e11aa25cc18b1a260f2c61a418b831608d423544458986131c2628469093617a42478c0c831703a40c584c908ba19ec1e183cf097231cc318844507f628746f4463181d2126c36989691bd2101c20486308da703a462e84090da518c624d86d312d238043188c908da7077408081d50356078c262817b133112e607484c3098e1314248848b181a12e46f68de909360fec6f1467b81d238ec714840708120fec72a8c9b1c2218c62a9926524c6377a25cc969143a204c0b084b88993062c080851308ca13245e1942f07921b4a0c5c5451946118c65f84c9079a0f240c58c68899332fc26384c91b9a36d41e79421189517ae12f84108973318c24d8c568707041c36c95f0863724d449684af125d062e4b48df282d73654634815f19a903a6074816b176e062c0ea81dd0bae56bc5db831b1bba121454a418b8986131c401416b81d20c6c26181d503ba13143fc8aa7035a04040908801090e07bc09c818b02d61b7c3d394c12565062e262831b0ff207540ee80e9035a048440088190fd20c0440540e9863620642628347097217ac1b0836d10162a9c3f481f50d3e03a45f78b9f281a2dfc0c583830e9a1eac3188801090e4fac4b9463183c60754090831502f9062e40c85eb06da1fa4262831b1016078c0ea82f30602062a074c5eb06da130c26280e92565062e9bd880081d317ac1b0836d063612bc5d2818b0c6213245ee84c510161a7c40c87e9154e12e41a385932b962e1440885930d3e0dcc066923701d2200410c8a628bd712e42eb87fe89730d1c2f58a7b152a0c6c40c8a53097237722f5c34706362064262836d10162a9c3f4880d097312143a8431b8cf6130c0ea81dd06362e8425c87ff06c220140d744b98cf619cc0ee8363257e095c32e431b89862c04190831b098620645a584c517d213245ed81e30d0210f4712849b1c0e1e3c1f883f3043214040128295102a35b218dc4c3175e130c5e1881d174220645a584c717c20dcc18d834910422fcc2f5869909721d141c044b9898613145f4863109922f6c25c86e90b262fc2410c4c310322d2c5e1881d17420c6c41085d717e9208626184c517d2062c2648bdb098e2f8464c8b8125aa) (ReplayFast.packedGroup 6 0x37462b4856514bd35ce277945a8b8b188c6b945ab8b5617126e6cdcd22ae0ef48b04dcd87860f248a54dc3808a370a6e3c42128be514a5acc37d16b1340e2c386a099bf337c6818a02994700fc6514dc3807a010479d4db59b6a31926ddcdf72c2631926dad613099d115622a88c499ab144ca5546a18d4233526d0c1d30351366690591d9077e47a26cac5c9086536462918401286936364c187f498471404611448d922625e424689709b17362c15682a11fe5362e88c82a5202521be349886e9b1354dc01d8f609b0743641528fe69b03427c89482a5205535ce30f855b103535b60e781a891af082c46b4557855a155a06dc1d101b51f760f687dc82bb02440ae4d4f8a2e1cd21cdc03f073533462e38cd087d318fc1f448838b7e36ea0cdc19b1105052e0a58d4e9ad30084017453b843214ea419c83328211f762ca87dc840b0814af540f3808203ca6b3c1f72b811fae10687ea8e8f4b7c3a3428d832a0a326b2d4391ac34d9494a4d5f813a02843444d5ba8624732559cab315060d3c52d4d3985da4b7c3354c35986a08241744d3785d20bbc10689828feb4b7c3fa4d3186c61f842324a27878a452a419d52d092a123c41949e3860e0bf44f14907944e241a3a8c75113bb34c44e482f513b934c617d8301164d205e40b8a02851b02441468342995f03e40f34199804a06646574d2b822605f2539ca831ba229ca694c2870679344e18c836e9a1f39048079081054a4452686c9f709162f02684c99b09162a82681c48b17c10a36125828d068133f62478cf7aa062a1a678c62b08f930e62488c3899d702841284cdf890612444ff4b45968a11aa66ac5f50ca611aa668c3370521332684094312319049e33c865c822f045c093802e998b3bf41e18ef08a77085429d4cbf9cc204a46554023871a008a65cc3c71d4132d622e8ce2832f065c2544cab83ae029c3354ca58686065444e833e8b8b1714aef850a9947010c7994c9b8c02150a648c5232869323e1bd81e6991300dc93d4c73857635f2634c4150741318e4df85e313f9317685181611f9103b6328802f01da05f262bc41524f9312e29283a0988f578c1d9921f27e5268665d95e327110b6616c89a0988b27dc24a8bcc90b737bc42d957713dd216e42d8d669873123c4fd4c3593060bb256dc983266d2a9e56d8aa6985f15743224bf593060bc25f9c9b32a862c4a5f8c51d0caa1fe25f7c3450c7a2bfa5eec09b08692ade5438a5105f22992555cab7095e2aaa5edc63d0c8215325e9c68303c211fa5e1c3cb229d2e8633b8ba0976f1a0c0f0957904392e862b68982973f190c9234b898cee15b25c2c5f7044d16162c2857f13052e0e37d93b8970349ac9904b7d87ce10c25b9cd0f24ad2da600883b896cb144ca0c4b59930611aa5a4cb492b2e0f34ab94a7da0f229f48024b4f9e5a47741e6920c96933e4c7ce83c71cd91d465a0875113ed2d1661c86010a15235646a8bcc967f17b417c92ec9297253c48682fb12952cbe597908907864242597c3c9077a4262496c92d17a92c96a9e8e74920f2ddc4838bcc960f07bc4884aff8c82142a487c90f1d22058c7964adba572398c0b18e74954f4ae4734485b90b60bfc5b949838c0617fc28541d593060752545c1970959159e2b3846a82d305a42684a7d854a443a52fc61f0c4611aa406c1f710192966859908f077e425a512cea521660f348474a1d879e0f0c737490785fe27da482c90702ca241223bc06f08ed286676d913d0796450a507d13d0792450a4edcadb05f626da47fc8ff1f15271e4e39191078646224e3c3bd0792466a4ccc3cd1d792646a58946b1e1e0efc78c4857a1c6264442b8eb693230efc1e08ec091ff46ac8cf900d021a469a47ec8ff11fa46224b4cfb529ee3e624adc90f230124b65be82ff13f9243e0b2815f206d241e74181631df124160af900e92073b6c7fb9142835b07640e881ac92030aaca0c48fda3360f3477848fb8a46101ca1a428d851a142a47cc6570df523d638a8bec91e742141e68e9891df102492548eb8a76089a473c7f703cd2396078802e91c70184a6648e191c23d9c2878f6491c3144c28b8fb891bb415c84f8f65215a1b5485b48dba0d60f0c83948d9899a0a440a488b48f7b19443de48d78516093c01748d585f22dda469c2fd1141234646086f28ecb1d9445048cd849615b2462c7fd094d230601d86db0d8e4baa45fc2c704f922f669494c9165d22de5dd82fb171122d641782ef0a66153a458c299052522ae3ae87812bd2003422448a9a7fa3192452c62b08f5223e2fc814e8673223c45040a38146027c3444335866a0ce4131489d8b860a4a44dc64b0af11aa62aa86a8912f47ec89590f9235209048f846d5807648f2086c0e50076132436a810c911f123c2448b589117065c1f580a6910f221c155829d1fdd221e7ff82a52211220e1f584a890e70a94155910a90cb40b485182a5225521860cc885f832a00ba42ec483167911de23b8b6c907f3be41e09198818301340b881730e3e20fc060819f0ce5216e17d8307170521668a781632035214e8f294d4909f12441d3484b86fa05140f34849918251fa423c0cf087d0fa622783e89087113c9fe483f80421c7c0268111018120e69dd88378cde49fa416c1fb1053051c0be48278a3252ea412c19f03cd208631581291cc1)))) (q (q (ReplayFast.packedGroup 6 0xc641148b8f0122097c2b7927708b616242c185cd0b8a23c4a89958b21fa16e461c82a106464974824849119364b0c4de445ba4ee35cc2e240f784ba095c1198151046a11041fe843f2a3202442c485830bea0c74189831904522e3c17992770b9a17142dc85c91936150c52f842913da169c23281fd149e03dc9b2845a93db04042308d0926ca00b4559910f036a05bc4c9929b0fa127964f28349069e27b2684ca4f24521b3a61ccecf07964472516c2a31f911d968d68ef5078e465a382cd090922120c4cb45b98dfe06cc23241518466095c12f8151046a16e414c94bd21fa345410786f30d8e3484a6745b9846a1c142c1858902a22e3c119825d04ae15bc3b293b90b724a9c18f80911ba21cec967823505e6562c559910f19fa07cc94a4765971e0c440a8823304ba562ca898a2d18720d3c3b247058e0a2e3c11a815104660bcc88682c11c014b4e3ac81b89c03544c2328c3927b2113c700510d862e1c165c7823502a208cc12e825f05e61c140d88121063e544c61c93d9271638069f0849122191c165c782350466097470d951882a310fc0a8825f04ba11041fe8589053208cc0488257045208d418b85d31046172464d93d9056e0b0451294310e0905465c786a7088208cc12e825f087e380418f8229046a374404885830b12260c411815127b253e4969922129c60bc2969cf2b03160ee20a8c37d1976054421385c29c032e3c6e8825d08824b3c0488b8f046608d441194b70b7616e435392772a32380467e8f2aa59f04842d352c3a6ca31f431747b18b2a1ec295cd5350d221a6c610459f8b3e11aa45dc0cf117538062ad951b08d52e3e2eb825d0122195c7008233046a38cc9118b8f00b54ace0908854a543172464d4e018b02162c2c3825d0122178c2e8844109b60c7c700929f8b9210ea94cd4311a3148de1d38b63246e2b2294ad52714e60e9c949d5710b2a28ea945c6710a854a06394817a99370eac64d527b8a76207a93bc05b043a0f2c1e48c6ea4eb471c23e526980f60b622cfc53b0b3d498e053862aa4bf033c05345c78b8e4f3292ecb41164e2b244e487dd16c5494633582f0a47b18642814e49867e0cf433681cd24fd2ea691e8e49069e0d245d4524d828e11f4923c66f244d48fe4de89cf069626fa91ecb33168148de2ca9594a453064c254489187fa2242913c6770cfe2d12912c1b1257a11b272ace552119488e2e886531026207a907cd21015e023482651f38c3e378a8f4c03f1eb9471e33b867f0d062d12382c70521ce15648e340a5814a0cec12851e59142270c1838b3aa023420c15590109c5f2afc57d8305135133a614d82a719d1347e1a5956e97ab55445ea4b8f98b20f34717469791aa22845a082fd164d184634b92cf0d2e18421c4c01103ce0e24067802e813b00440f3809d005d235646a82f506062e3a5b7c9832651207604e881c92d30bfc5b740e981d2252a476c3b3076a13e468f48e992d223a473c83c91cd923a61e583cf1f3922b647688ad11d1444e5138ee72226454a8b0c01f01a62cba6accced05423562899c4311e2a03441dc513180f607cc96084d0902f205c5d750f187fe43c288cc6932c31191619d864497bb02545ee51138782457a887d54512513436a9c8a6513260bfc54348eda2ae23b476e4cab83be32aa60fcc1f1457343451589f69a1b0c141808bcc983f22845a08307139128ae1818a2a946704640cf8011005d28b660f8a2d091e28ca4eecd0d0922120c4f949d993ba4124248848305ea2762886ca0310021f42775ceeb24ee45fa885cc4d29c944262e885e10a15266687f899921cd440e05c80b30fe93bae7759157079e3b72775c3c907963baa67ec33919fa2aca76fc24b2aa5289e76f8a271db920fe41f918ca1f70f942184893814e1ca444950f3a82a4862871d56b05b2124c70850db9dc605847ff46458ad2191285fd5e3217d186e0a38b450b5619fc30d88f09e030f3c78050d98a6a10d22f7c20b0bdd1e960e887a4a1af260c17750bfa7860ecc90f853d05dd11de175847705d135ee9068d7b1e5912862508ea498af315c20950bd88d6204c30350ad93060baa84cc4090881419e2b2856909890a5e5978296973f2e7c94d5065abb24a2c60150619806032c9b04edf87960ef476f5049890612444e250338b2a55c27fbc0f906853e4e5978294988b0a4c0d98d70987330e46224f158b9210b25cad57d070e549460e4b67972a2ed2599cb3306962d9a5d2c349069e2e9277cc0e301ca44c2763c08d21e51c168c6911f21ce3e6480e808b0e093b0680e908f054a447a75ed13320660a948584de9a7fa37a2759d1db286242ca72ed12f054a429a703ce07077139561e490a69c932e641a68bce9c7742d481b82a5226d38e688982a520190ace15982629c5316542c98a3e9c4b47f487d91f3048244b270dce1b14a5340e2c08d029c37418453d4e11aace2a1a703c6cf1025380632b865316b137f64f9848513f535b60eb8d6c9be71ff42554ba18cfe2e826e8c4ef25b532be14a94ef0ffd2cbe07a8cae94b32cbc52c488d8d4a22326e6cdd1103514366e6850c9bdf400c83b82a52219254e4ab890d090e254a6f1c55b1bc5323ea9485bf01f203d464782909bdb13341784de9a5060dba6f1c5d7177d159ea7786fa8ac7158c2b34ddd89e22efa6ebc30729d9) (ReplayFast.packedGroup 6 0x43ce28b90f2a81b18e4a57540b92ce2bbc5d98bb127aa27ba9fac409280d4fae3e9831ea7d315b488453e79bee10dc2674c3d807a30f29f2cd2116b61cd29f1c8bb0fea4f8633f860508694ec60d993fd27610bc633d82f0a7af1244195530388761362251c43729b105be30c886282af1a44251815702dd07163d481c3260506f6333958082af070c0de81c502ad4f56064859511014ece85f9388a47b0c1c91e47e783d601ec24a8699060e4ecc987478d81961f9c3c686caa5bf4b7c17585bf0a154f3e2aa82469947370c65153c9aada13f297ec4fd25fa4c329e3cbaf14060c045a5426180b6342c13053c5a2a6342c83953a5a302454c505907296430bec1808b20824f19c40934a6f8a6a29ba444c44f111249fc33b94ca902311ac1708810a74343ac22040d380c2034a78bc3cb1e2d2a962458aa4974b07645d2539d87561cea78bc3bd1e2d4dce02892429e4b3b5463c8f2489ef128427b8ea8a65b4d049968b8a91d74dcc4e481ed16810b8e23582e311d54e66333949aa727147c1d0538f8b2a566226fc4df07414e0e75481611fa14dee70f8e90a6e707bc0fa89be8c8b0f148f742f19f260bc22e1c5c30c8a11aa87bc08d011643da2e0c52b044111d623a853d0b82181a92cc24d04c534ae0a08d2aa1df4964877467d8a2e19f246ec8dd1fa14d8640983b8a2e30f2c1e48ea89c4b44b48b8829b1c494d3614c836ea1d703dc2c1858b2b51185e2a38616a17b194c32b90bc80e30824038802ea1d30c8461546c58d8a02b25c8c5a5282e3702594c2f506062e42469c8d316510fe61fc83b2910f0fac20b486b910e21aa693c0e31a4d417e82f8eb4a1233a6c1e79090a0bf0f3c8744b2f83b6076459788829d3b194408a817c8c035084a298601255d14b69fe852c94d329a417a8a82888b155422246198a8e1862250c4a1079e0f0c74e4e3381c648c21a2c1d706de0d1410582490ca128b6719905f145a41fa662ccc5079e0f148cd4c17955a305c2448aa0983b30442448c1c960f123ca84423f847e2c1a4b5c23f21d607ac4b54ba583be03fc45d4b67974a2d9a875c23f160e27da540ca8115113e7e875808b1f3d4906012845319e10bfe17f8748960f07cc583489da4822272975c3f309514ae65438a83090a29fa6fdcdfb1325275e4eb89f097ff12ec25f84c117fd4a2e07f81cd02f90a36012828d04a14516337928a90bf0cf463e885e9abf357c08a510da21a46a288bd083222e0a748a251b3a36646bc7c791a1021a403a93dc28b25d54756a1c84649ab332ac4174ce98ba2194c32b927a916f4d3445b438b83b60e2a39dd1c70e75326e6748d58816b02d49e3456b8b3a326a052c56b01493b7e26592b890331a9440c4d318c823b7a472c20d11c923662df88d885ff0bfc8ea4cbf83be32fa00dc20b00352fc61b48d30957319645f84169892205a21c5c1cd071519361a7864c888b0a842224aad95622ae42578aaca6a732ac86b534d860e55a24edc9db15f51e463388790a4c7075c0ef92629d8f022c7635345817e249a3fbc7f7035d32c600a8cb09fef04a408c802e8b8f0a4c7fb8290851f03c4a3985c7051d05760fc815c817b02f4029534382c60594745472380ea1c8a401c46d28e605144014069843208540345317a62e228291bcb5116720d2c5984c39a46e2afc61c8b40a38f19bc8e3533f83e624a2142c98305094cee17582e9266f19bcaac5333845a4f0a997c22505dd4ca6112823aa62f38bc18389a2a6032d0c18389ca926b49f40d847338e6624d23eec9c116422ce456087dd16994bfe67b88a0a5f756b418f510da21a40b2087c665021d44368fd80e52146443490052f98b2616544d64b5d89722d72979c431085e16741dc52ef83f62cba976c8bb0b9210c2975d217005d3f267e4803b00823d727e4cfc9007a3d0296dc31f25b3495c9ec4029938e00a48c652d78a8e29d2961c1a5034219ca8c7d18f2862420a94ac2e1066e11aa940c8bb086549061bd828e9c9f019c7275227a316342c83f4d5b9ab6428a911d3e1091e12445034b7d805e22ec5be5123a0420a948904b6d8cde489c5b6510d8a26349a87ec657244503be0778a4ea093576c88f83c122453fbe1df8eca97e70eac4114b0da03640c41e68e8a9467068c519449397e62c3424989b6961b2fccaa18b0c80e7487491080729c9301ac0694e398ca6195c3fc4e339c720ab41508fee9c0316545644493890a124c4d74ded83f24eaa675c1f9035e4af46754d098072010c73e4c39a0662d0a5fac0b3177f02e40174b8f816602e40fb8111119103be02694e51a3a03bc19e49eda642495c69649bd89e22fd418f47c783b207440d445c5a54e4ee20a8c3cb078a446a07bc23301ee08d42d2825d04be054449393fb25c607e490e92210362046433d866f0fda0c7c1148dec8b4b544c2d283c9079e3c122d2d1d107963c8a0a8c25704662e3c07b823504ba097c0a885a507fa177c14c951901220adc1608e4900a6384453a85470b8a3aca2d2c15106322e3c6118d7302a2097412b823301ee08d4a8c809104be15bc17982b705822efcb0080532482384453a85470b4a1f1c3ea86170b8b125416c81fb2501116e24a8489132d054612e8257171e08cc07b82352a32293c72494e3062616e207bc0f7046a08cc12b94bd04ba38cc0a8831d0626)) (q (ReplayFast.packedGroup 6 0x3224375800d01be03843ae86e501960f721bdc8b713ae284a13cd5551bf5098603f8081005d016ea0e8261274a51b46378d1900b609e466d93a7046635dc3698d9a84f3016ca36941d04c2346413c8ce51aed09e61bd837d192509861308257283a016c13c80f704be33b46cd8c87008a4b4c7104279a83a520c02d946d1b5a346402292190dd61bcc389875904f206e42714279854e355417982151aee3854164832309d209e24ddd2d71c211bb637689ba84c3507493b805b28d6016ca0e826106f602a41318c651936105c6d04c9b84660dec6158c9b1afe33bc3698d5c99370dec615823328be326c94c546da8be016aa35cd0b19dd517e1e4821ca74b4e9402d52d3a5a61bca082c0e3020950ee28c804524321bcc3ac92aaa74f0dec1be82b9274d5076a0e823700b630c49d2c3cb04394db605f84189b430d1c6d08a70a67f1a0431352dda38e33c2943d2dd020d492e1918093279d490619186a8a46f1654136513386d2098a32ec50b0c66156c32e44458a2e111286bc2bb099932760608c9c991350640058c889ae335c492b8292993b4ebc64e812b0715222e013888a9a530e3ca1d4d238a2e30f2674c5652b410e2ea0d838a9973005c9204803823e200a22ac4fb08a90306a0d80c08987506c261489d8cfe2272652c04b26d9328e1798ce8965f0e646514195832a34a24b5c1cd165d08fe4b584cb047d20960d1941b104930460fa933e937b35f44de40ef868e03ba5fcc5c922652e569728b9491b3147446c4a33809a28ca04ec20b01392f4e1bd8ca49117007444545ab97a616aa3fbc0910fed24d6925893488ab13cc22a4b6796ce48da321c1d1017622ea0cec19d0c86554a5c2c6a50c4e22345c24a1b861a0e4a461d0a71972425231bc8a1131a293431b8a5c8fdf11f423d853d076d17ae0fb88c28b2303643f782d68a2340b42c890a2885b277421684830922286c4d793bf122d10b64ee93a509162c244bf93bf1821104e2ce8431019e077c0e8842d075e13fc209804b005e020c11992868827435c20980f70a2217ac6b945118b3a10b429e85351a4512b625690a70a224232256c5130a324742209c59d0862033c0ef81d1085a0ebc1198413095a2f9a209c59d085a0ebc21881d10466077c0678413095b05f427f81148827167421683af086208cc20990d707564ebc62984ef286a14d495b81d9095a36ba5dacbb50d3a1a4c5fc4bb597621a3c5da4c69862e2f9a209c4ef18d2104a86bd45f0b3a10c406781df03a2076421683ab075e1504119946b09fe435c02586e70105435e2a0825f04ba13e427784ff21ae1b9c9d793d9035234349e2546b89f213bc27f90d728d62f9c27f86e6a8d751ac634c04b18d151ae209946b20de342c8a7546b8dce216aa33c66d0bd1517e2ce95e0a8b7012ca6c8082a8a74adc6a2856ca8931084a295447846620b26bccd790ee9510eb048774a47f0eacb1149e593ca48faa1ec1d903a206aa555caab155d50ee1039480a1b3354486c854e829b0534174542fa46a051c23e83b70cfe57d2a15d377024e131a89fd1431db60f1489f4b89971211f2a0ecd0b00b5137633a81d309b927664ec89dca83702a42318260a7ef513c12843538d1e1a741a95379933a136c5574b4791422cb417e8b469c73148471c4b8f80422e3a19ec12106794c5e0fb8121063a05f419ec1f700420d846ec92cd01721942147c191051e0cf2923d0670bde109cad046a19a8a1a828bec4630589440e5408a82913b19bc170889c952f151c06493ff0e461c2a538ca9714f629c41a48a52952f440c2f18a96a2ef02a49bc5103aa5629ea6cbc85328a616926c9d24708f11d6e0e881df02f918161908c648b230ab48d444cf99562e8417744b58c0a0baa24ec43b0836392a1f7c3ef26410e2e0c5806100260e2c0d1867288e3022c36180ae88972d149b040fb888245ca056cce90b0e50441b6864701f6365c8c08d9322a614548818f7f007e2d6c8b3917d036211845bd917725560e6c3a9875b0eae1d54870916f0f021b243cd8701099e02bc05684b5096e15ec2bc8421001a575424e869b09d216448af87a3089611c43745103817e33a407d93dd088245ba07dd3dd220602fc22083df01f6440c05980b919d2161ca08836d01224ddc32f8cf108a600bc033958c81f7161c1b69377220602fc1ef93dd1a4603ea881c58707be0db49ee9377244206c4691846128352d6e04693f716b64dba674c5e319d2175c5954ce98bc6161c1b680910bc24ddc2eb8e4319d20894319865d220602fc38c4e2fa62e38bc1818301136d440e1b6858726ee024442a922102520bb493d8c2a99d3440c91082ee916717ec8819221105d1f7604888b31ad9161e9ee858b0882097c42a941d04ae4dfc674822b28ba162ca0880f70b02161c2b7836d012201246c693a7242a1f72a0ec25f06da249a674c36d01220f7ca0880f719d208eaa08c525282202fc925541b88fa4f62883cffd220e0a94836541584aa4dfaa08c46310a94e9648d89f713664efc51443df8bae14742a785350a6e14cc19683df06da4f74a0888552442178c95984632af2024411a90d716564e92a08d3dd017e110499a889f8a3a153c29a82371b810f7e1b680910b0e160432b86530b9631d4a8287f90a660f7c0e9889e8b97172c2a64da183b63682a07c6990c25) (q (ReplayFast.packedGroup 6 0xe7417186a324fe073c11688b485c71a8c93f81fb27ba1a8c06b93cb073a132c9c0927f086e073c2f185d705c5116e9e4898a85c708dc13c854500421174196854f15722cac93a8535227e549c7148b2b142a265c53f848b0ef1035e2f185d701ad043628b931d2431035e9e5858b073a00849ee86a308ba4e0421b840907f649fc0e781fb01ae0e7c086831f24ae0b8c22d84b7876a0ecc00f84cd27e5116e010831f05c61bec0e9865508d6094c5d042e3844a088c31982e2821b118c22e84b70df60084323857b0476020c62984cd029a2cac46d810d03a6094c22d457b8df608642bd93770cba0894a378b2b0c6e043488388db2a9a145c61e82ad1e6d15ee32a82530a764fa225bcca52bc608ea0e9d3770a86197206bd38107f6102421b93cb0b160e7c22e8b71024e1a8c93f81fb03d2118c9ee864701ae094c11981d30af6167ca5a921121ee12dc61b459fa16a3aac1e2909a896f138428984b68af73cc4322920c896f41648508fd3215e1b5485c41d38d4649fc0fd831f024e07440e784630996191c25b81d30cfa15ec270850f11b915ee33e857b0f7e1b1c1199211241d074e0108b710cfe19e435185510aa61554884859f27e6435c01281d32a2e3ae487a83c521d912de47084b70af61cd42a982531ed512de3df87c10f3a1bd46ae84b71ec5357690c8d558466484206bc34716e219fc33c858f01ae020ca2e8c531c86545c86b8b2b021a236c22dd0df0cfa116c7bf48db91b641da22dcf8307863dda086d18522f63e148b5900514fa043206bc479047608642cf855108b638bcaa380c904da1c3c36880d901ae355427b83cf078a19f48f74d559af619f4a69445b9aaa116c7bf91810cfa41ca6aaca87149238fc4994d398812135a692d03d079e40da4c4cfb913030f3c7db496d931224744c093db12d92a9622d8aa5133d346611592890105016e02d933e8cbb016c32e429780b60a5a682c05b248d1a8602d86a09a07016ca154cff80b638e2051c05b014533be02d92c2903b016c40e444b80b6112a178c05b05e133b602d8d929023016c4084ce780b64d82171c05b05c5339602d90bc8b87016c2e14cdb80b63732665c05b252932be02d8d5e96db016c5b64a3380b628ca64dc05b21f9167e02d859e9927016c9264c8980b6340a643c05b23e5027602d809c8713016c1c44c6f80b6381a30dc05b0c3531ae02d8f928bdf016c2f74c5980b6419a2b1c05b0ac5159e02d8566968b016c5a240ed80b603b255cc05b15712da602d8b689707016c5c14a5f80b6297a47cc05b11f1004602d80109027016c409480d80b620322adc05b0ab51ffe02d87fe8ff3016c3fc471f80b61c7a37dc05b0df51e1e02d87868d13016c344468180b61a02339c05b0ce5131e02d84c6898b016c262446b80b611aa0f3c05b03cd30c61e794ac984b342c7fc499793164de44cf84f5132d2fee14e82ab1fe52efe02d8caf004a4582122c51704892ede0f5935497474d0ca8840cf819e3fda590d2bb0a8e4e6257fcba306962fea4eac9c105ea2752536cb210d19275e0fc92cd26d22efc0d848e780b607dc473490180b605fc04080ec91db07ec37348b7a83e21aa453c5f9277520fe1b389268f63005c1458d388e7f0c4c9d9437d86320d6c1be473d877213fc01746e5884223b2104c521041216fca71850b0ca6195c29d46d38196032451f46af86460a8428b864b0aaa0d5c39e874124721bc41238003042d1a0e15680410e7d19d62e6854c83c31fac11181e08c7b20fc31e83c5077a3bba31ed18907963bc2274d321029601c226ec5dd200e18f480984dd245e403226ec63d20263ce4274900d0bba401c26e90151f821a0c8048a770ce91a0e1e2900e8c7b3f042ee900709ba405431e8e83201a1abc79c8d230d051abe80685dd27ea401a341d00b14ee0f1c804463da01a18f47e085dd200e137480a840907f63ce433acd23201518f631e90090786403a31ec5dd200e4034a1a84ef194a5114a2384408bbb342c7e0428d8122142c128863d0519138e1e38d2489bb137480984e31d06095c7ee85dd201a404c7e08e8318a21bac3ae84070876106c1e3900914ee392c80545dd879a401a271c4e311f64032271cfc104be3ce401e84dd2026144c90c86f30eb2509480344dd846e138c26e900689d308dc74144e3846e3a0c02d900f078a40248068535080e31d430e86211bc5137674183cb201d0df604885fb163e52e411285dd0b9e2bfa14dcf391eaa0aac7b9421d854e0a6c1548fbc82f301fc0bc421594ca29341a78a6c83c3092c1248d8c83b70de43d841d380b64bbc62940df80fe0204430405b81be076ca19805a81bf078406f81db00b6085410c867503a649fc5db8ca5047507860ed80df2845076e26e805b0a4a0df40ed88ef046631620edc05b03a6118c0ed81ab0d06078422e847d046619d40e9927f043a07840bd870486fb31ac02d846301be117410e83cf19b635dc0b0837d054a05aa26ec23301be346461883cf04390df607180e51add03869ef8ce71335037e07080de86e30e3404686ae81c3074c33a927e81bf08dc06f805b03c2074c0ed868308c611740d5821d02f611f438240df80b648bc682805b245e333c71a88a71c06154c28b823718b2506c6658c2509ba02a40f0837103a608d467f8d8f047e057c1558d491202) (ReplayFast.packedGroup 6 0x1c5625e84bb130a118425f8c0d24ae2e342608c0511ee28843588c1b0b9a48fc41146e58d66320a370c7151905071e26084bd097e071c37086e508c22ff4957866f25911b960e3861508c24bd496446e18c2a0fb421b86e108c21b92370c3ed086e071c0fd846117be20dc95741c78c2a04041f680f3097a1184370843710721b945008bdf17d6495c0e382fb16fd1b9625388070cda1d8a370c461098212fc37088070dca2f5a370c461098212f425f8a0d17fa2ee45ec92570dc20bec5c346e1898212f45dc86150cd206ec566856f2b2a301a30ac10107da12f40dd8663097611843fe925711121b842109623246a11e423d867703ae12ac5c68c1b1442125430a46e187da11843fe8889087d071e33481bb038e1b841e48a149113130425e8d670842201c6038bb912fa222493f92c9039e283467187e71811222633484c1097a072433786a5255e30244408a0c900f22243378d7e8ffb130425f851b0dca2f5c5ef87630cda4a0c54f4763897e13045eb92e3153d1b961f684c1097e10dc37292e315311b9625f84c1097a2ff433692831531146e25e84bf09762ffc5f083e3181912ce61586ff098212f425f84bb08c24ff492b8c0d086e2ff21f8c067275d0fb607984bd097638ac6b784b081e71e641f8846301e6335c23183fb080e117428d84b311ba0fb228dc4bd0976384c6638df51c110fb6af987710d6632a461b95ef1c790eae68b8c371a0103ce28d83f10a4a118c3cc84bb08ba50d440383ed01e605fc3b183ab27b2495c37289071b391b961e783c3189e29dc5cb43ab87e2118c292943501e605fc3cc851b07da201c22e83ab0ffa495c37283cf1a1a310a372cd0d1b390eae1f884630a4a50d4079817f0f32146c1f6880708ba12f425f92e3191a3984337847d0dca303c50b8d9c81e71e641f8851b07da201c22e8463075603cc9718c8d1cc219bc23e8bde87db0fb471340f38a4a50d4079876398b60f3c71840f388ba118c3fe92570ec619bc93f81cf03f603cc23d4763a4ae4abc23c80f3863e29dc15f8763186e03ca3fec4bf15191b961e783c3189e1b945cb43ed8a4a50d46338e471c9a30dc1e38e0f14ee37c21d5c4bf09762f841f8852507420064009845d097a12ec1d58677238e2fa425584a703ae0fb43f743ab87e214941d08019002a117423184bd097611f423c81d71cc22aa425592eb07561ff2403c3f10a36201c1f885250742006400a845d0a3612f425d861f111e58545f48ce303ae567c3fe923f25d5223e29285d70bbe50d422e960327de4fec0e681cf08fa2f7c25493fd0a5a29dc5278cc51b51201e29285cd0742006422e92b713fe13e4447960310324fbc21d81cd100e2f7a447c4f91abe23141f6888f17fd27fe29283a10032117425e84bb103617d402d86a517d212fc25d92832b3e2a8228dc3f10a3635ec9c9801913fe188430e85cd0ac615324ffc3f10a3635ec9c980190a4a117411b854508c6363c53b8235065a33b40bf84bf17c62f944ff8495247a20e26c7c46319ad35ee23183fb19af33343cbc7971c5503ce25e80f28a37146c1f884630f3212f422e8763186e03ce6638da51a0203cc7044763897a345c66b8dab01e638f228dc799097a12ec28d87631c263404afe92648ec7237461b8d168a370974259ce59186e38721f8c7991b7e0fc46ea851d045a34bc2598db92be61dd43b686c90ebe31b46d985350a9e33d4682803d1a42351a259cdcf0966146c12e8dda8a37146c0108d5c8a3708b469785351b6631b428d87629abb14742a786210c3a1e7e2b1881a896736fc0488da30306376c259879f0a371bd46ae41838a3a0ff42af851b286e18840c186530d010fc63cc8d7b1bb6372c1e78c491b9e36fc1e18db307e230dc6dc43f187fa157c21094490dca10e41f8853d111235fe336959e9af7373c25e84bb2c0a1e643788d5c993f369c3134c978a42195c2bf8653089532360c991e68f2f32343cb95fe991b1e04af78c7f88ba388a63dc4631b6512ce25e84bb0c9612ca3ccc79918f631fc2318c8c990716dc0758c828a37157c67f851a8f331e6463f8c8c8f33117464b95ef0f0a1e64aff8c9e98ff342c63f4d778aba1312412c06300c220925d6c09b01322eb23b5c76b07b135be3cd8757104e341a6b3c47b266e11e26afc4bd09762fa26aed26519e931b626084bf28a130de04684c1097a57b4aff4bdd877a37fc5e583cb18ed2eb66a38bab87c236e25cbc4bd09763154b038c6c971f05840844997a38e4f4a473c3ff1b8d237626094431b61236e01e8d5691930b2414e91c2907319a45d884bb175e12fc5d584bd175a07244b3883913de22045d986a5111120e625e8bad097e2eac25d8baf03f6051c41c48738c5a2e5a404c25d036119ee33d8c6a8f8307dc01092cd11911efe0f895b68f3b08dc0144703a02e0f0c810467d853a21cc7f846378042020403f88e68b3f18dc119859e8cbb0084214806711cd19160908d668c6f0484b0d8d6702862e3a319cf2b0c660f2478b46338c660f141e18f0c8c673c048e041a9823e586c0a192a903ee0d9c5c781a88b3f56c401081f725c60484414846f0cda19c40bf817d008e050c0a08e9d10124c8c6d7930309be2f720b6c07b03d61e9c3d486df245605b40e18bb68af7153495b439d80224952171c2a50e05035e06b823501ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd721dfc20d24f50eae10693eb0a86235c28543a9a45a575208fd4151856047c3f0941108c9047e2df82b7023e02b21cdc42707650dde09093d886d7097c959858686bb10f49018fad23e22d6c8e6411f823e07dc1b59377212606b41ae853f0e3e0a5c023874700ca0bba13dc0e516c9079629f9093035a18da0edd57b1bfa121c0f24007800e076a13ac0070fe5096600383768483001c9c641cb800e072a11cc0070d7108c600386e282eb001c3da4111800e1ba2079c6590caa11aa075ce6103ee05ec0d581d90c6d026603193ae812f08dc429406f8fde0ed2005c51d0df6142a003c00b000e03cc037825f1ca501be0038a0b1a21002e0038dcb0a4a001c0798e2711de372a003c00b0796001c04c8c32800f03ac04c800700de002c25f84bb0a32025c63881111886058c0c186091a921e4c24b4111812e03ac04c823518e103ae1e4800a812b00840e480470129026e04d88e68133001c07980990136239c11b800b079238c204cc23701e601bc0058043079238643b595f8800f001c04b8c4f00160f2411b8df8812f0f2c005c00701e6002c6d993f51bcd025632892790b3e197421c400b812a36fc0798097189200840e4804700de0404119823719ea361c6ea82d30dd61d745d6800b0f7a49e204bc0951b7e01bc0798035079e375429a8cf5030618946c382ab04be34140108ddb1a8e560c375875d1aba2eaa04ac06f01e61494477879680df03cc0378095199a4fd465e409580de03cc04a81a3012e026c04c823902e605d42318bad19ea31246c38db91a8e1dd401b87090dea4a941078321053a30ac6b1409781e6068c04b409580de08c407980eb00420254120819f00220442120c06f01d603cc04a8097a662118c2308dbf1b8a002c3b886b3190612cc6b1409581e6025404d80970f0e118426084bd097e12ec2548bfd181a136421b8bde81d703cc07580b3047303cc04c809b08c232c42318299057a0b0c6e28db91a8e358c1208da281d708e4231846104b2371414c82bd0582358c6c38dbf046203cc02680eb0b6e320c3c587850e3a1dbc13d800b059231340388d2e84b336fc079804d08c234748858dc51ac61b840054239846203cc0d38091146508c60038c7a80df01bc2308231079208dc66e406f800e03cc0378cc30472072412c83c919b909666668007198614d45e5960f1952331c67980450ed631d4670423980de08c61e58c2c8393019c5f341838a3a56ca037c183079203cc0268007079601bc7188de718b614d4033960f010650bc097c021022901be0e4806f046231c2037c00701e608c4627806f003a026c04c941718aa30ec92b83e10dfe1dc43728c3e80df001c627853500420114079812f022a01bc99890f1081631543b58c76825f14d4010851d01e601340978a6f282e49543158ce308524362097c021009a007c0378275025d01be037801f009a067c0d1838884630084079804d098608c40609279104a4eba118c00701e6130425e84bf07fe209c3a9875d0f02112400680dd07b600bc0338de0839303cc02680071bd6318403384c30042045404141839a0e0f2468d8183079630ca0c1c00719f603cc02681830472019ca3484c3004205cc21480ec8307001c1f88cfa800f001c0c181c9077e39320e4c3bd000f001c6e58183078637520e3c1c90cb6071c0488772839313ac6b981ba838f33fc32984c483771dcc28e8c751aee142a0c1c237000e060c6e583c51891060e1e083bd18cd002e079840b07fe376c1ec8db8800f001c29280f311de31fa003c0f30016001c29288ef1c4d001e00580071b95002e003800b0f061d7c636818301e61494477852500161e143b780f3080603cc71584c11c0a0f844e68d4d04b238da0c1cd2f078a0f0c62482311ba9002e00384c1097a12fcaf78c830892111c00584e707521d843b783c3030603cc02683c508c636fc6b18bad18920af425981c6830703cc65e8ccd245e3372003c3bd03761d4c0038182837712f425f81bb0892111c00284e124dd071e060838b11c906ee3c1875f03070f0463683bf18ce34f41188e4c81e706ec0798807038e06ec0798c8d07da072421b84c1097e2a62079c3ed0376060c1d593e701e61e6495587570f3612f425d84b10736354a0e4c1bb07560fb421d8421039206ec0e384bf17be323454641c9907212f40e48663280a4e244038a0116fe25cc212c2fb1061060e0c1842503760fb41d583fd0abe585c97184bd097e2a3c4038a8c884b03cc72983c91cbd060e1d583ed01e6060c5ee8e52830700840c143ab8f321094af9875d0ea603cc41383aa884b03cc25e84bb1c2612c43cd8757104e34020ddc4bd097610940dd8aa8884b0fb4220842507c61852212c1bb01e60e6425d8417262615bc2c5956b0cd212ec4978aaf2b7e2a0a0ddc1c710120fb438a81bb0042071c0798399097a198c25d8e61082e109421083e30a360f9460c898508fe57349c491c718362e3428e854716aa18cc31b8a208377071c25e81bb0392198c25d81b1068e2fa47168a0312ea20e41c2874d0da22eda38ac4bd09761304602861597fe071c0798399089e11920e3c715038e185425f84bb08c2129c25492290cee075c9dd8aa08e2b071c30a84c1097a12fc25d88f708c230346028be9159a3064290871519e604949579235296e179c33f83ad192d) (ReplayFast.packedGroup 6 0x84c2ab8ee7286a454c3af841b22de45fc286842122ce02548c0825f04ae3dfc8708e4b0eea1b2494e40958aae3b9c8b790730aa635e41ee8db1010a02547bf475f808a41ca3abd2670aaf155c10993c511de45ba2abd16f1efe00cc2ab917f0eae41cc3af915319661bcc363825721c234847bf47578aae45fc9e2875722dd1d7e20382508eaf0f6c1284557a2de155c8c0875f2186084c1e383cd0eae457c8a991672bc623bc20d8f7f1b6200cc6bc90728aaf45bc10990730a2649cc62888ef26e61bcc7bf822f0db6095c12e90e12286022c156855700f604223afc5450e451d5e1e383cd22be29dc8a943db87f610241ed475387f609423a3c463045d1c760d081a503cd1c5e0228d088087010c02087d8835f0d1c9b48bf5035d1c5634f93468d9f1a04367910f146a2acc4428a5c8d9f55bc52d4681929e2d0c55f888516810fde367868084a3094428f83a10032152c40d850107ee147c1d08019253d0fde28f82510a9611049fd86690742006491785d70bde13142ef8bdb06de098a128c4410a3e0e8400c8235002a23b493e922f08761c5438e8717046a147c2a785370a6a14cc196866907420054917825104a62c7c22e847927fa0fdc42d8aa507b51c7628f854f0a6a14cc38e845d08f11c7611a851f0a9e14dc21d87170cd248bc13191330742006400a88ed24fa1c541968545068e0e8400c82bb215a502c38e82790abe2c14552955c8e3b09e49e4896d01921a64add874d0da22edc4ce46998d321a4c61047178882147c650832d0cd20e8400a922f0bce2ae49ad8b368e2b153c27c8c8d23ce0fdc0ec90d88e132d3459c93c9158101be214806e866f11ac19b87fe8cc70104156944c8bd7012c03385eb1949197601d80351cd51646331865c883b1b1c36d9286871b07cc2c8438381920364978841c8407080c1c193f51ea50e0e9fa845d045e080c11b88fb1f0a23847c08f7d0a4a50d47bf83fb1ef20e0c37594a68707126c38a420388ba08bc3848525286a0fec025803b015208ac11b88fb0706020c652805507b61c5c1c68553011a348c8389075207e03946ef820327091c5e8b483c322b50e0e01d81530e2e41b48b2851701ca0e0a38bcd23007641c483a80e5099258aa384c22f11f600ec0548525286a0fec38447158eba22ac4e6846708d2106ca108f768e133e148b5917b230a0fce07283f28dd300eca2046e1836204ea24ec71102e908be3708fff093a1ba479b822f1ffe12748028fbf0dd23cdc6918ffd14ee3fec11b8e81078a400224ecfff04ae101c24e90030cd3071c2e88c22893b3ffc7ed86691d02101c7df8c510dd61d74384849d1ff91c263348e811ffe29dc1e38ffa8dd31b849fa8ffe8dcb00dc2aa86e38c96043235cc65708d519a635c86691ff11b866128fbe8d73342c7df46699f7e08dc8018513199e3cdc6c88c3d1ff908be802822f07f63ff46918fbe845f400c7df822f1c421bac3ae8de51ffa400453b83c31ff500fe30e8563001500e601f8039008a3992127c50103ae077c3158297049e0d0a182c3051775198e4e8830712d119764f58b9c8c4b02fc99a4615967627c417b8b748c270dac9bb455f93b6317ca1f4139827207ac03d878c8277184c53d855f0275184e53d82f302760bf41818a6714a62a4c495813b147a151c0f880c90e164f2410c8347163e29c22c3c74d0f564f5a28dcbdb256d04ee53d8587152624ac42688510a364fb4ab78347027629c228dc587152a124424189950a362a322c3ca93152a2a4449585872bce265403d8a7b0d3a0bcc98780c91479161e51e95e7132a01ec53d869d01924ffc987854505f62234533455f95261a6449588630e921d2c3ea87c90a7f542c2a386670c25146e54995e71522146c3d7874f12561a74add8a71068e2134428813b827628f228dc92b152217e4973934b0bae1fea275c1cd0e2d13061fd8434897f51f402083f0897b12f41e583c91e6112f68ef83cf1e1d12ee8b89090896728747d283c51cf112c67ba83c91f050ec629e83b1197200ba24bc347124d11fe0308434886710cc0ef847e81d704840754485802a0074051808282a3576c0a8904887e353841f883cb078a405a223c16105c510f601b9584887302e402943f389921b04a2043f19d0a0ef474343ed9cea3c6c7528d231e590f860fd884a875f52745f343ab9142296c2428a5686ef196c1bb836318562fc21bbc3ab0b7e0aec1b1829107c203cc292820d052a005c3f08c2b04a60ddc5d043ab8cb216fc15d83630522083432a852507c22d642a8869510221f8492b83af1856096c1a3811f0c8e0eac26d843f1f920fb4851810d24050fb61f683f3160e0fc44bf43f39782123c5e243f1960e30746098a9716110fb62418489183a261c60595b917990eae2df82bb06c60a4414a83e101e6149432c802528c6047c3f0820d177e07f406b83aa87c3096c29285bf05760d8c14a8017041a172472880251cb60f621edd07323023dfc691916687b30e8406b83bf887e10521d7c5250cb219542eb87f88757094c1f98ba0823f0db408f4377841a260c1f283a108c9047e2f0811e86bb18dc963411f8bae16fc08f921d03620af437f8c2b100611842318b7b24ae02b40d8812926fe50341df801d243a200c093937727ba08343238229046608d41d5824b0a164ba41d7841706ee)) (q (ReplayFast.packedGroup 6 0x26ac9e480c90e160d1c1a586d68ee30bcc29fc6c5122628144f788630e961f243a487d50dd22824347853f140d1db62a3848f2ba51ba637480ad02751ba63748761a7ba04ea3abc6c301ed1ba64f78a0305e64b943a687ab06561d2c3e486d1140a244c99e89aa8daf086458f89e68937058411742ed88ba45b200cc01904a2580c00c9393002e512c9ab825108ba177c2e685d705da05fc35c886b13810bb60bf84cd1ae24ff466f8757278e1ae440091fe80331494231845d0bbe501ca1a83a1002a005c00c86c502fe1b5c33786e9093604ec73081b105da0d8486b46e982fe025466f8ce3104204ea36bcd45256e189c34a85f90936337c04a46c5a7f604ea361c52304ba097c93e86e0835b04840d645dd85560a9c2ee46bb819207c434e95bb27921d142a29291106a08ea359c5950d961b4494887cd113248da356d4a11bae272c1818a2e8ce30c1cab345ffa5a217fc23645eb8bd619c2346c68d29f6528c450468d95a62afc17c8afa8ce32de45a182f917a117ae59488d28b670e1498886988b5f2ad4183899c8b5b094c675452f83e2249224dc68d14da2752234cb8106651126125833e841b0834022803d1f2d08368f4908c807300e468a8e9b00663d5a04cc171013100c65ae848314b5001688b918e80031b5c3b08d55165e14bc9088075000a000c01886090ee64adc338852508ba175c1d086c30dd200ec7b1878d11c21b147e483fb094e3d6c24d95e90eea1dc43b686bb0d661ab45f68cf908923d4427385af0b66119c234820d0b5a08ac2f580672842339c7a684370d1600042a4831b23d6001a3c6cb2f0a5e1e3490846e9965e14bc90886e90f1b23ec7e446e98ec21b147e48761165e14bc9088d551f9e3ccc11780310a4a0e8422e86c30bbe00141fd8fc70aa6126c6ef87710d661124233846900421ba42d64773846e48423b0d211046e3554020822f007a2cbc2979211000a000c0188f490bbe149422e83a11e863d1c7e488fb07f63d2c79f849b2bd21dc4359844918520f0c2338f351e7a0834374c0671b4e50842f58d19090610dc5348a5a8daf54dc0208d888b3b166c2ce881a8983008421f84c108811b167b3803b1fa51b0e7e5803b1ebd19c67e8803b1ec916b67ac803b1f8914be6e18f5700763f0a240c46b0bde4ada22ac5fb0fe910be2e685c90989108e9ec809482db12440b694b287b31eac9f8429f8d265844297429b8c5a09c41a6832e805f18ac01788bb075a120421a428da1660ab481a424f99424b82011c233051a08dc1278525286a0fec47784630406137422e85df0046579c4468c532a520a6c8d9829f22290a6e11b824f08c60a3410184dd02c6008caf385df111a314ca94852511de06c43b7898c8047008c21f828d804611743c6829a849f118c011804b049e019c22e86010105093e0258a9b049e01843ad8082849f08dc12784090519093e0258797004608dc292845d049e10bc14d820307f60ebc22a860f058a108c1ec85e6885f13748db9081012a46bcac4842e849f0244452801d049d115630781b108aa01fc55244558046108c02580830536024421f92c911da558c0fd9217028a0a5a211c5d30b7e1dbc450429b846e0a368cb91ad078646a2127c0911a661fbc23c8ced039e19dc9bb84f1049e0b12011ca9b00460a3420483fb0f2e08dc1d7402385361e5c14683fb004611fc02580830466108c84391490a261e5c231845d09ba46c4217c2ab28c10a6e14684091f1e08cc14d442388120fec20d81530f2e02441318caf09ba00ec20e86f324ca41f492787970122098c65786e909b9008e04885250b9217441468423286a11542d6843711de118c338867f0f2e13740d88237045608cc1018627075e104c8dc90832022431c8d180410a56008a209caab0a8e2ab21d7d1bb1f2246946919084851b0a343cb804b0122118c22e8525280e100c471842f082651141d7867f08621b0c0418c6902610ebe95783ae8d870244afa8b7d19e24b740a5937709e10a36292804b07421e641f387970122118c26e879b02a601fc01780dd051a46dc7c790811a960aac1198094851b012c1d0879907ce02443cd807f005e0374231865129b2054c1f2845d25ba06c426e879700ea098c1198b370ee613ac0be875b051a00ec07f845903d20a1c19d8d9510261a2c3b092b90d8a041c1c286d70e9a1b0c36880af010e03623b0c46309ba175c8a0907f05561d823cdc09100960e843cc83e707ca117496e808318a6329403092811b2a19c42e684d727b246a2051c07f01451e6602583a1082a1e5e11b8d91199e23ec8d6919f20fe144c61e8f8a8f2713748d58f8b233e469c1f9c03b07e51e363008ca48f17012c652945d106510be78a842f0b7a16fc5d24787903a098a3c2cd451d5d1e0e18e8ca48ee708dc7c887731f0e0f247c747739f1e0a6e11b8f911ee63d54289846308ba137414d8f8d02c6367a3b7c4dd2a9a0aac14f905c88ff019c23f476b887e11041f384348ec740744608f98898322ec260413182621d6a3b0c5251afa580c22e8a5b0ec233cc2418a568ec3179ca5b83aa8d7354445d190da822b194c35c40a3814604523afc14528a9155e4d78ad505f62bca1eecc1115050f6ead2809484271f8c0069418812b45bc04a821307b64f12109c5571dce23ec9e240958aae3b9c8b7843b046e) (q (ReplayFast.packedGroup 6 0x33fc55c8b6f0a6614d43d286ff2746136c2308339087e43c486c4339a42a11142f183388c6b08d428e86350a6a153c11b817f0c3a1884010811b1036173423092c90afa158c679844117f2587a31ac2350fde1dac31a85d72a1918d623182370ed608b46e08021046a147431a8b6f0dfe1d5231ac32d0c6a13123aac76b046e046c11a87a50f6600842e58ab90ea91dae11b82350f660484231822d0e36298c3fd876b1b811fee33c86ff00421e4c2a5811b04c61fd662c881a8f270b0c2f4476b846a08dc0bf871b0a96046c31084630f4a008401f843511291d5626d92c50ed62cda38dc125049d1c162318dc08bdb17b4268462f857a35f21a0c5e7149e16ec1a0457d9036158c56644d1a81e1c6c36e447d8f8a48ca222d12b21f247ec90191a9088a428a207d0ad165510160f889308087010c7e143ab9d0a0a9476441c59e0a057c80d416982d23b8c12881ef1db905a677181c5075639a476e811b02d23bb20e2c3fb1dd2071477043ab9dba0eac20583ff1dda3ba477085151d2e096c12a8edb1d62198c32592410d5208bc8748ec487570eac12f840e875710147768edd0a2a3ba474b88270eaa1c049828edb0c961cd412a8eb083df342c74b41c588c648bc1178e6907e611747724169a8763a5a07bc1f309a207140b440d183de1244ac040cf81a2033ca1e401781ee118c667811b0a4215f4010847d0e0a0c74188831708ba03ac3c9858b1936196c2c083a119da443400b862f07551e4e119870501ee118c18e83172552333c075845d0a4215f40e08d7d0bce16ec12e8341149e1e4a382c0f708c6333c08d857d004211f422e87f50ff6188c30f85d70b9a321c0e0839f04ba169c88687930e0a293c6788d7118f91fee3fa80f708ba15f423e92db08ba118c08d8521221a40b490090a3087a3be428988651ae91fd607b845d08c6333c08d857d08fa0c646c282bf01c244323f9ca4f00451f662478a5a8eaf428c90d8ea08cd34744864821f1e0918be4418a2c8afb4e8423ec75721d64c943ab80f7080243ac2c585210afa0a6418b8319056e0afc22e82570c5e19bc26c81cf08fa2a9444b462f8eae43ac26b457dac06536426c84d71afa0c7c0e7866f2b59147e28f95b28ab7048440745379dea46b41e791a88a63050407f4519a88a1ecc5b444798b9222446ca43c18a3249c4a0c86f3001a1b1c9b741bb83763fbc76b41bb87820f34892411b8ab608d428e86690afa06ec27c85330a6a152c29b87f304be20fc08d840108ba0e7c23c825726a610ce6868aa50129046e2ad857d03761f643f98535023651746e0411b84be156c2be81bb0fb214d4299853109f219a428e811b19da113c219862e8237156c2be81bb0fb21fcc08d8465046e097c2ad857d037614dc27c82350a3a09740298257058a36346b2411b8a960a64096811b0fea136411b81cf03a2228a3fad3d91ab51fce2ad8235024a1fbe11b817e8fb3156c2be81bb0a6e13e433482350a3a101c20583fd046e095c3f7959b0fb11fbe8569353057a014a3ecc6690ab615f40dd840b0a96101c11b8235107e14d46869112837731d42e781ba8ab709742ad47c182421e820f2c12103c9156e3e0824f0c4218742ad87d3812219d23e0c58b0cd11ef60d987e1278635823d8c69d01921d9e35993748ecb1d3435d86d1272118fe948917704d514fe2cf853e8c771c346429409204115ee31d863f0af518c662993af19de18c223fc08308fe10fa2d7c5af15091ce648289028e3b02443378533001519ce38e818a8bf314d463a44a58122326a221c8f513990f8611a9332851f17e495a929683571ecc3d283e0831b0d9c0c641858b3e061405f8bae830b167c090818510aa2f3a0c2c59f03ee04840d58191173206145e6846f051e0afc5a081b706222dda0c2c59f08de0a3c15f8b4105e604840fb8e45262e175c5bb8b99179e18b40d58e2d030a2f2414d8c990e722f043b3825d1cc22f246718cb5088612949858bae851f04840d841a3915237da0cfc1a3017e11040cf41a3833e02fc11981a30875069e5cd87b083474fec05981a70122068c090804d02564da45198ff7063e22ec3e9419f846a4c940d380910242067c1898233016628cca8791e2833f069c0d193690122067c147867317e90a3e090812b063e08d499281a7012202cc519876504aa0a3c2eb8ba913ca12448f1417b824207dc0bd87c1017235b22ffc5ff05dd1ed647e94bf054e22b23d8cb4306962cd23cdcb4717aa0bd41818b928f33108420b479781ba314c0a994188ed30f2404a43d380f62edc3b483d289ff2ae4127435d8c82233209cc48b027105e618b835c8287050c0bc405b8bee016a277c4ff09dd1e3600a888a8893190422446998d3a1a6229cc1f927510e6e29c839a887b0ddc639411f86d6047a022c04508791dce01287b08acf159c285477191f23392259c4b316491c2e048885e89df13bc95044bb89762892374c20b19b51b5e12d88b887b30f6439c46c586ce4d1213fc13b0a7e244c13f89ef140628143748a090d8a1ba450489ef068e0d3c49389c08d8b4c343db89aa84ff27bc50286e914121a3c054891304fe395c4d5427f815209fc3748a09140a244c29f8a030c9634d44d5427f815214fc5018a05135609fc489453f922627bc0f886e9141228143b8853f0d8a281c38c885b0a8e) (ReplayFast.packedGroup 6 0x9c11a8b2b215a485c46c42d7846a046404a8237053f05a4105c3c522b9048e28e832d08ba33b208cc00b030503be1bd8965117a164c0658c03251a1ddc48387c50b521a2c26b402d89ae1364337953a801708dc005802d0672048c2a5822d0c3a188400282350a3a00842ef89df08fa4b7c129825b0ac635649cf820a805b177c0188021045a08dc30e8621000a0a7c2b1846101de00b408c813a853f008433a41238bbe048a0d2c16502c6282c742412380620084005854b045a08dc08d861d0c42001411a851d1036158c09181a501de1ae440a829f154e11941cf84cf0672243c16b851727f652ac3a8807b09220fb216bc0050236188430e8021046a152c40d85630062048c0d280ef001608dc35c829f0a3a08b41318465073e133c19c8347154e000440a85510bae17342a2955506de0c8428d819906ba10bc678858f05ad0ce611a833885af243c28b810d11b61a3c91987c50f9e4a443a783850c2a2e2c49d81390aad0a7e917846481df188430e854b0bae08dc08d800508c615f412d80b7017e01340c580ef19e20ee431e41a58246188430e8021046a152c40d85630bae00c4005822d046e046c002851d0416118c016811906de146c1ae842f16e210ec6e0411988c61734010851d27f6046409481a1034a1104976839d1b8100b623180210a96206c2eb811b04c618d488586ff27f600b42208b67244d082e2eb8021046a147410586b88247188430e8021046a152c40d85630bae00c4005822d046e046c28e845d08c21ae4091820b8876110421793fb17b60dbc52787388247105c12d80bf0e721ef42248a4e8063152c10587f4801700842a5861d0c421e7c005802100620b5c14f85df07c21204116811b000a08d428e844511b2048a240c005046a151424094650b2a268a240c647131a509c2bd9322888b07cc08d80050a3a15145ed842f088a12bc13f9313141a1054054887a87c3002c14f803105ae177c11682370236001411a851d121a0fa42418123122e0f840a5952887d33c848699203214615cc35e42d78bbe0a7c010800b0a9608b408d861d0c42001411a851d0a8a0b5c2eb8921139e07cc40d8c590ac6048c46c8bdb279a27f41a3850685af00842a5881b00160014a908031053e0084265822d0236187431082350a3a15142b185d7139e048c46c8bdb085e1114989929a82474854435825b18ae09fa018c0050062175c5184031800a002c34881231422152c01889f9123a0a7c010811b0c3a188428e89b50ace16642b182d71cae02a420a827e85af00144da89f900161a442a5822d02360d1c4ce834b007e11f44f48bdb2b91048e00289f900162474010854b045a046c4da80c902450a7e010800b0996152c116811b0c3a001428e843f09020a7c518891d136a1a4406489f902470b5c9a787d102460d1c054826308fa316415842d78a3a18742a58481146208d425783e914450a7e00584cb087e001414f823f0a8a0014485859505ae1f343d5851d0c3a152c0108481124208d49f8891907d315ec217429f8016132c21f851d0c3a152c0108481088208dc08d8005046a15140f984c7135226e44c580bf07d2163c26285ef0af6098c4d88347095e0a7a1f4d5811546120c25789af07d226c2263c1f30d36132c2ca80c9110a2a8c16b86b30f8a4dd494880a9254608f4131834725fa27744fe84af13ea0fa61f4881a89031754263400b846a00140058481068e08dc51489f712361aec4d94481ac06096c9fd80050a8a120421d85cb132609e41a385070c7e26722e5c0210236187431085cb01ae158c20b463f8d260e143a587c9279248cc2c989ac8a0f28c49e489b88903001421b827e801712042ef800527f626343e9851d0236152c31f86cf27f608b431a8507001600142a2867903e20bd410a93c913491b3e0488d028cf300149fd89928c7f002c11a854b045a1874002851d0bbe18fc96f80e88c7f177c005822d000a03a431acc59046a147445a833303ae4dac46c45078016152c11680050bbe11f630e82350a3a277c45a833325be075c46c8c5926d5002e2a5811b000a002c4fc891d136a03242eb8a310d261efc01f80a90b1e17bc131403f8192141c3df863f0e89002e00285450016163c01f8a1527f609e201fc00b0b1e024411b811b0c4200142a28911135200fc131823d18b24a8c2e5929108fa27f201fc23502d20254002867922262f0c213843b017e264a005c235046e02442a5811b0c3a1884002851d098e00fc2f7800b06ba098c31a86799a724cd231aca190bbe2792240c0050a8a28a4240823f13ee233c4d944818a9608b430e82350a3a120445a833325be075c0a48c5926d6177c2664481800a02442a5811b09021d441588c5904c602fc40b4481800a266a1c6c59501920e32222d2f915450ce60b4849b012900c630e8621046a33a42404005846a1fbc11b851d045a0ce453186ff0c3a048431a825508c602a401082350a8a1ecc2a58bef088a19e426284c70af61184679825b0a3207ec2ef8a4f1432001418d8aab006229a4540956f0f620bd42418ad4806300c43674679888a0ce433c846116e119e633c80210a3a10ba222c71b0cf20ce428e80210e0a10bc222471b8672152c11a80210f4a1884231803f086a3704222d5e7087d0ce628e822d024218d412a8021046a0cb42a782370e36)))) (q (q (ReplayFast.packedGroup 6 0x1bdc0e282d31f2e01346de82a706a6003488e80f104ee08042738221219209b4038929109c646f2100d08d006e145c90c86eb0dee013410084ed0596009c8e842cb8b8214a48648071237909de16386fe801b0a9c123808f001a0024121878904ee232416585b5093a09b216ec1c505a63e5c12d918b211a00dc0848517000a474462886eb0dee08a48648d6b058e1bfc88e8c7908c2472a169d08d006e042428b8d568523423401b81090aaa145c90c90f30dd648e46408f9704b6085e10b918a838b07147828109211a009c8e88c510dd648e46408f970672009c8e8908d038a3c1462886ef0e02353c10bc64b239d0716119908d2036010408485550a2e453c15582170dd648e464082471f2e0024006800523a20ce4846901b00820aac10b86f10e821bac37b941906a2071417d85c1219104261918321211a145c0028c2b0b7e474480d80410212453c15b82dd0522432416392190dd61bdc6b5830482130c8c1908c2b203600148e8908d05a61bcc36d82ab05e6042442c91cc838b08ac0e24323865a3e5c88e83230673096c8c5432d8116423493286f30d8e34fc846430584663c12175d307275a4b9a16bd4b7273a172487d42c389ae136433794f283930c0c509419d833a0bac01082d70ba62fcc21f419d85d6393c0338021192e15bc16b82c3012a314c9d781c90532095c12e8daf107e0674664823f14ea0b6433892932ad50bae16b81c905c71e6421f42d785860254a2e806703920e8c03a8437076a0edc85f84f905ae15bc4b288bd06f62c7483285e30d1e24b2161d45d00ce4ebc0e483a3053201d4161843724aa42fc171825707fa119412e8927058a09e4a1c832105d60dec4b288cb11790bae11784b111821bcc3839409208e113483642e3886e0edc27c83b505af201c9de42c38ba64f64010822b046e0b0c21f856b10450b0e9ec945d00ce4ebc0e48465082e113ca2484f925d10a7e18291e484a330044fe41e186de293c01441bd86de1fca0d2c0bf08dd067e1e580948307097c7ba906904ae039e86e80e719b200148ab40e78de61b1c073416990ee41e20a8c2ab053a3fd2091c3e5086902460cf94e4805b00b4528898d05f62932016c02d13260bd44c7402d86020bdc532400b8ede20f2002c02d0122001401382370a3a002c11682350a9e14cc08d8123012a05440b4922f04a21d4c22e839f0362098c1f68d0d05d6078446c82990bc646cc934873282d3054411a8123012a002c08d802d000a08dc0c1846502d22cac1f8863d28fa52a479482c50a2e192ca1c83210d0505a60a8823502460254005811b0a3a153c293802d046e060c11682c70c7a51f415384bf28fa52a4ac186eb0dee50c478493b721950546231823502460254005811b0a3a153c299802d000a08dc0c1822d0a8a05442f18b2b0d5a0bac31e947d18560a9c9ad88a111d6307c0de861082a308d4091809500161474196802d01220014116824f0c5e04ac8568d0c8247002c0028151034a048c0b48d0c834b048c0b4800b000a08b411a93c3154905a6016800b004e060c9ee81f9049e04ac49390932c4a48bc9b494031b5d054611a8027046e05a4005811b0306444c1e2922f0ea6458c8358f771a46456a091c00b0a3a153c299832d005a02440028237030608d49ec957919da118422e9093144e543c9ef8906805b002c0c1851d045a001411a843d005a16c4196854f1572048c85686a702a24f644cb835b07ed054604a83671a1900b601682c30247002c27f402d84ba008411a851d001608b409193c3087a0014013823703061514196854f157233b46e8845d0532054440a833910b6243c21b81a500590546a3e83f105c60542091c00b0a3a10f4002822d046a153c55c933b1ba20d9c2194119937e24344d186bb139500b64b2943106f6032c1e94027846e0464002802d053e008411b80270a3a002c11682350bc60e7c1968d8d1656048a14fc00b065a00b49c08235053e0254005800524450a7e016811b004208dc28e800b045a001411a829f024e1c7438c885b04fe0d7c8568c2b0d710a7e0058ab8805b08dc016420b83961c3c91b402d805a002c12782c30a3a153c29a82350b6208b421e832d215a0d1c0028123117a25942af8dc10d721aec22e89fb19da13d44f94123801614742a78535046a0a7c04a411980161474ad98dc081a335f4278840e805b034401680270016117428f8091009e2294312804f0122009c0058005046a1474196822d1b1a10ca016c02d01a203be23186e081a3002c44f402d801608d40168095046e05a4068851f041500b628e800b005a18bc0d88091004e001411a822d01a20e7c1968d8d1a1900b606884630059034608d8418805b002c11a82c5049d009e16b8005046e04640138025002a002c11a851d0a8a08b46a8928101a24e049928123049e370423184d909ae00b40f4866d01de0dec45e83a50d72567450f82d90c7e27ca068c00b06ba1a9c005835d049e0a6408c8025004e005428e8d512502046c116854f065a0b5c0028237046a151409193d901a242b414083f71b82005422e819b074103461bd8907117a164c415958101a20fa40fa8c62824708dc08c80270016048c6e0435d804a009c28e800b194208b419682d7000a08d42f1835d0ff218e414a840e86bb001416b85e300162ae428e822d065a) (ReplayFast.packedGroup 6 0x3fda2b1c02124c5155e0108a8a8aa70084856428580420a120cbc021032d153e0108b6c8a9b00844de454b8042324a299c02124e914a601091c68a3f0084644438980420e2228ec02116dd142e010861a8a0f008444944ff8042363227cc0210b5513de0108cbe89db00845a244e780422e82076c02101d913960108caa89c700842c244d380422b6a158c0210561133e01084d281b7008406d44c78042208a262c021103d12fe010854c8963008440d44ab804217d2253c02111e1129601087f089430084394449d80421cea240c0210cbd0fd601083f488fb00842e4446f80421cda232c021272d113e01086f8889b00843734449804219aa222c0210ca110be010862a881f0084285440d857e13c21fbc39f01790a7e8f28301053d068e15b8d7c82d3068c131415194fa05440b443f188c6080a1ded4c70e060ef41e490268053008c01443e99712324a08ac5212772172408a43238106008c01a8233138e0f245078099053a374c1f8408384560b24024803500460fa400b89c70792283c04c8067218a183c6e9808304be1bfc0a983230dda44421f8c6ff22210b2601a80230591058e01a81b900460b2426e83f1006a008c1fb913d02c6202a1fbc3c900690fc601a8023002e0fa61e4919285930f2483d41b99dea06e477782c9043a3bfa164c1b91dde118c16484dd0cba3bd40dc8eef07d20fec77985531cd63beca2086c10eba377c22e8ef687d30b240dc80ef1ddd06e674c82c9000a00d41f486f30eb206e473542c99d32097c77f82c907e2501c77743f184be3bfc5058e9885933bd42048a0b1ddd017e164805f0b810fa62898c51285239aa0ddc1bb2242446c1e38ec887cb096c98d43e1800a20621b2c11f06c90d461f088531c2e230c0e083511d8e01721f0c40710ae2d2420694be87a7005c11d43b7887a20bca9443af9a1641da1d2c3cf00690e7684080231d320f3c0028035806a451c00b91bb074a0e748c8943b21090e761d280a9006a451c00b91ad073a0fec1d7439d873a0e9405486e0874b3e448d683a527ea464201ac39d09ba00d48c887e9210900d61db91bb073a13740118efd02be00d48d6908505561494ac188ef0de610747c8439da10a0f4c1ce83b71a1646421e9c25f23760f4c231919087a7282c84243b78d86101c8d643a59a1642121cecf91210a46ec8d6839d074a008c53b8efd23360f148da43a5a87646421ced2650de61b1c01e944123490e5604081fb00fe03b21c1c3830e461e3a196c32d23c50d7e292843c804f144c013435d84ba12921a9cf5d1a160d460028f5d001a3d041a88f5d1f5e3e5c292800d1e823eb415582a5055a3dec7b68f8b087a0f3c1e18e730f063e821a8c35306a23e5a1a9cf9706a6054c1ae8e731f5a058c7bd8235194a3ebc1e18fa086bb0d4c0b08fac86a7506428980051f5d0d46072845d1f550d160c988a7272e073c05d42cd83e203243b2838484eb0494ab14175819205d413a8711059a1eb219cc02127b2517431585aa865b30c478983c31e450c8e659820f0e1a00f47ce4305802e578c2fc823a85bb162c361421d880e1b0a0e8c95d12ae12bc4aa4119a2321994acc8ba6802b117410e8017000a0464ad1865b06d6175c450801527021f64886401582321744329845d0042148c2039243088210ec00a93630b9207340e884ab0d7e326c21a4119999e087400b82dd2b5223ec0bf825d08920b140d88a4f0e72046216ec2dd04ae0014667801704ba0b140d885c5149e06f429b42dd84ae0704002845d199e087400b85df2c064adc253825d036223fca8e8e24843b118c00b821d04ba1dba169c76f043b087411782ad0546416a018c31d08c60b74af3844107f61024169802102fa05fc3ad839500c6012c07687290bae177c01892b7037a0d1463e42dd85ba0144025817e85bb0b7423182370f410b7616e82d302a6118c90290a5225a494c81742dd85a64b54af380210bbe175c6a292b708ba14942318cf3074205f4275817f0df2018c0a084ab16fa0c6c43584b916ba296c596866116ad0b4e23182d284f740bc90290a504f647f2169c2d31c8a177c64742d3863a1d6a09ace5d206104ce09981350d690b2e05f80ea856713946d842919a16000a13bce55214509b69e182b31975090ea18800284430cd40f3421786de293c26e420d8d0e28d2100c313265d07169908632821f19341a7810e8213211c05340f79f4647846919096811f00144464071894213dc859404d80f603da013c50f215100362318003a11a000c87282551f2e009c8e88cd50006439412a804d238a31941908071004e474400491d3211a3e5c93286ef0e0215e42d185a10012474c846800321ca09547cb92650de21d0437586f704a6462c013835706aa0a9c8a7803f001a08a43344071800643941298009042e474a026c00923a6423400190e504aa348c7cb400f8c961a0a006d08d054e08cc8a740098006095c87240038006474c004825d2315002600191d3211a00247cb8017229e0a9c00291d10e1a083469d40098006097c8e94003a11a1554084800d231600248a782a7000a474438686eb2472091c00186e3239d00260048304801b0424846851704b63e5c1068d5680130b4c7cb8339211a042401b851705ba453c90c86eb24720a442aa82430b2a091c0478085001e002437887410e26)) (q (ReplayFast.packedGroup 6 0x5c11d932106a1042609683f681eb10fc42940ed982217541ee40d383ae4c642174097875e455a041c01d0b564fec0c5405b9a5a18ca005c083002a002c2c08521002e046c2bd858b027e4e0421d80830cae49fc0e78c3500b6136c595850c80b7194c32b8521084e13b43b8400b8a42002c02d8ddd0bce13c46e885bb1942025cad480d3086e04f41d98083002e095c12e833f03c214340f28b2a81a7016c27880972b5214842f38ca10d4e002421f8b83084e18ca04bc05b0a42179c6508083012e002400a85a4812f016c290800b0106005c99294d909b22cac0e6825d0682450202dc005002e025c005805b0b0600243088d2d065a56a4319405b802e351495b80970d4a016c37d84c6812f04fc9fd85210b1a1574041877b04ba0cfc52780171846071c40c8d730016025c30894450051025e69682270456004c1d088fc8017005c005813f184637740e3888c8017020c00b926b0a42160c2a98c3509a64c840eb81cf03be052404b84fb0b7a034c127800b0586172cad48daf013218ca005c24f0016071400ac4630029034e00b93ef001600146a288910659025e2908083002e160c04b85528107020ca9480170106034c076801f044e51bc0c784fb04ae162c12e85c70cda146c5c140ed81a608b409f80d3003e020c00b8b85003e513c10440d381e2005c07a8611002e0024ab18c528107034c0418017023622342df93b9270210ec08a86030989034e04180170236223406993630afe138c0e7820905dd034e041801702362234a714097844a131a041c009027e005c00285bf2652131a004c00b002e09740408147027e025c00292b703ca162c12f825700ea15bc00488fb07fa128404184eb02120d0c13084590bbe171c52782d302c63322041c0970bbe002c00b825d0102095c03f81470dfe1c2c0028097256e002409f83fd0aae23ec0f2858b0ade293c01a8083222e2aac881831b03e204649c78a0f05ea2b72041c0050ade020c66440098016005c12e808100fe08ac0a3813f0b12160c04b84ab000a4adc6a2846b0d1607942c582570ade002413080d301da1bfc089870b242a293c04191a881db005c3ad84eb08620d0c0e091d5002e0b4c1628a4f0be9034e222801701a603b40e6817308b2131c3c2814b0769002612f825d001604fc002858b04ae00242318485082100260428353002e1d6c27580a70382002413b83db0bba01720a3c097001608ac5314097802e002c09f85890b06025c115851c812f06f4005807504ae04fc2c5801704ba07940ca808100fe00142c4825f028e065c47d827b012e53e213dc6a70c5e1184385839718de147c6cc4197802e065c04a41bd84ae005c12e8195012a097c21f819786a646a487c90a301160a9c02e419580160204115801704ba0794002813f0b1601d42b78147032a33f40b18323059106560058081028e01fc00b825d03ca054c002813f0b160a640928097080e100422e8197182e09ea04bc01700160494275875b0ba602040a3807f04ba04fc2c586a70b12097c12b809708f24c64673873d276a06546174097801602040a3843f2842025a0a3c00b027e162c35380050b12160c12f81470a9613e422e849d0ad60ec421f808506a6002425686b68017001409f85890b06097400b822b00160a640de82c50b7e131c14982b106724f6429484ef0f1610fc211c009286209da19cc23f002e15bc30e80948563002c12e825f027e162c2c480170526249c14c822b28ba00142c193c309fe2c7c9ec804b199226ec75942938bbe002a0dec00b0456001409f8583002e4ebc03381bd0f0a0ac20ded3af00ce002c09f85890b0602641428049047e162c00b856f0d4e11842998422801708ac002813f0b1616242c1801700164ebc03381bd0d4e0ce20dec7850961002e12f825d0362314c09f825704ba097c2c4858b0456002c0028017256e06f4266858300ea15bc52781630c3506f62c4858309564a9c19f8343098e0a4c0eb82008017005c2e28d7d01a206c40de8a4f00150ce604c8049275e34dc0338b2b06720252211c3390846187645e855f2066241a30dc23f002e15bc2a982d324ba30e44ef90331469147e209831b22062aac55695d302de4ffc17e8ad6872f0f8c0cb436b872e57521aec58b027f005c2908005088204fc30d836b0cb60d7493e845d1922147c886435d8c361104002835d10a5186e09f825f1bba20fc09d451f82fe038209fc6c30a42001400b8d450882147c12f825d027650dc2c68d73002e35144298d970e4a10c409f83ad0ace1f1a17bc04d284d03a64a580e906020bdc4af4615873a41ea308c00504750a261448d31081d17e62dd8641081d17d64928a5114ba0b3451a4123881e11f4091423186f2032411845ef8b26542a2eac1f1125d074e09381d2808b165401f40438e2e011402143e988821692010c02107d104560108114868b00841a240cf8042033a1cac0210729172e0108df281a3008406842d780420b5a130c02104c111e6010847881470084051402f804200ba2cec0210b3904c601081308a37008428d41af804206ba1d8c021076117260108bf483a700840e945b58042275a2d8c0211201045e01081168b57008447640df8042037a2c2c0210c8515f601088608af700843504579804249422b9c02127c5112e010844a8ad700849ce45678042) (q (ReplayFast.packedGroup 6 0xce64ac81f327e22d7c52e8b4d0437064c10d43238bae2dac0d3931714b90c5606b869f12b22b2c064913085ef0bdc06b427d832606c4254845f082d092e4928a5d260e295206bc0d705e609f44ab8b6301ae0bcc1258697159203242ca8145114207740f8937d2b7a151c43887c5279201d4948834714e62acc3d99358849707744ab81f116c61a7414a83850e9a1b4418a807504950c5606b82f326a2296a14ac5d715664c5c5d440d781ae2d8c4ab81dd0d3a0a5498740d781ae2d8c4ab807b13920c7445081dd0a8e07c418a40d781ae0c8c13ec27d1391035e04a833900ea03941e480d7046e0ce604a822f01de05fc0b089c88647048452d43159c02285213ec95703ba2d8c34e827d164e109414ac0c9159109f6564895716c607743f388a10bae01ec0f585950f2a074c396922b04321d2c4179311039e2acc9d58b3284971e5456441d383ba1a7409895e702af07745a58b510f6e141409d9317166104c6064827f026244c45a5413183ba1a7401c827f01922edc915874b2b764fec70d410d89ea29fa06bd43120ed025e09894be80731d842f085d10bae178c26d93810d46191c06b84370b164f2c002809704660c7c6a18229058e055c0e9825b04a600e44c888570aaa1cd4125810d0f72422413e9040812f001426d93cb01ae17442eb85e3062a01d4629822b052a4cec595809501360f2404b4315800a4e0421b80d70bae178c26d8633217e2cac7754157abc61f9490f815682eb11f472d40d38b2a03241bc80d302e90c1649689e32ac90bbe6868ded10b50bb6356833313bd0bae14c871885bb09640c580050845096600482dd0382058c002960304b20c1419642d78476082e00290a704160f24851420b800608dc10590a685a308cc020420ba1460b3c1e190950466082a167c52508050b26183827e85871bec30342b18226079214fc013003a01fc2524293886e4c920c0c419082e0f8c21f4065862a298c0a285fb0302391403280491a3101e6287807927c90a2624a86188207040c3ed427ba5f602b212cc4d90f22135a12bc06b03cd093e0fc939a8497145464a421d88920ba2063c0c701b107be4d08c46839303941e78094830b061451d4183879e42d2073c29f23ca07244f8405d8556017204fc09f1c91039604d823701dd026e02080ef01ca039c7ba825b227a095486e818322b241a42ba91550c961abc882822b218207bc04d83ff2296327411782ad0d065184a53832122a21bac45f943883df44f48ac91550c9641a48a686630d5243a411740e7808245540738253227a01040c191590c9641a401e857522ae50a4a5586f30de21bbc36387410e0202bc44d80870b464c3c1ac8355055a0a84190822f18564412073c0e720d103961ed804181de08740f7823722e6143c837809508c608bc02094a704960394176424b846e45cc37986db020e0f0c0a98ca522b908e614c9528843b03bc0b181ef22e9082e65280670096118c22e852518961d6c30082d725e507be1f880ef83de3b7477180ef043a3bb2077ce971dc607bc76e80ef27ea39a2077c0ef1d62499437986c703de3b7401d874681df094c12a8e6901de3b8c0f78edd07f6348c77040ef83de03bc76e403b807634820ecc9891f623dbc7d484431f6506ee2cd856c82630a740dd40c18b3e04ea050c0a10d1205dc0fd8131260502860bb81d9072a028406f80c10b3e0494005826309b60dba104c5190a6a14f431341e183c204ec9fd81e10276132c0c2940a80ef00cc03b87da840b096c32241e183c22bba099c59501920de40f994c106d640cc44281150f461ebc03b807925224a8c3d68555011604cc10285088267096411c8d6b02661bf20f0c1e11762259c0648baf04fe082413f8491175d082603d836a83c307845d88aef0b2a2ebc5d8896703e64aec5d987c1027507865d88baf12ce01d42208aef071a0324119854706d62ecc1e48019000507765288b3904164fec5a081e1129e08245a1824b03ba0d146698b3c8497082c9fd8b41129e082420d800b16860bac1ea80bf077d082e10589bf04122d0c2c9894f0196220445041e1a7ba0782122c3612c25082659d824b048a082435280f5167108264a789bf00f62d0c5a084910411092e4508b43129e2afc9ea89bf048b2944105c59f02422d040898245041601d40bf4245822604840fb882910b9082e4a78b41168608261b580c9157d08062278b6083c32d0c5a085d71142123c2a3868083bf199c50a40458d3a01120e3d0371f9a09147f1414182824a2a0e2c69508d62f4c12584aa80df1d6c03741bd831638ea0d7c8f30c29065e1ad8288832b005c131406b83be01aa0c7c5f70401062e14c800a82c7002447d804b002e002c2ef84d70cde516c00e80670902390c99294d90865004600881ae82af578c25b414f84aa16b20a5c03b08390526011879c828f1b4c399413f853222da037c1430b6101ae035806e825b01ec0ab411983b21612089c2350b3e07dc09082cb088208cc954961d065a00440758b91065a013c26f410986ce4b3a07ac43709ad034e1bc82cf05a2082a004c00b022604fc12b825f0b0616240048529021203d4263845129d2034c0a740f58012097c005800507a604fc084811304ae1504aef856301a6100407a41138226002a08ac3a92671044e0028009027e097c12b829906ba) (ReplayFast.packedGroup 6 0x51431b95b4821f07cc34883730dba0dd43e8810f03be1d14324860b0589030e57c8113024207dc0f9848f05b62b640a295b500ea18dc06192c127d90b6e17e937085a729243b68a46858b168408842b584f2264c22d899c82cb059424d42a38ac6338a146d5350d323b7c5e642898492159a0a7c1f904aa053c280922484a337dc9f38418812f025c456424b86220ad20d5c2b10a4a0a24231800508ba53c40bf92132552001c00581a3007206aa0d1c1a3068106ae0bf82f302a64ddc957824b035609bc15082a31c820f3c73e41ab81da06ac5ca87490e4e0944a928a6a84a303b40d583870e921c9c535854726e24de2125c28d01da092c12892b8853f14441e78e8b055a3a82144c0050a6e0a240dc8035079e0f1ca788f8f2332002c53b91b7073a348c8d0428988c605fc11a93f50a6d09f68ce91951a463e2213dc685150909a68d091b71a463e3a12cc3a503710946aae848f155e077e0ef84d08403049400340fb8012054c0fb8121022603ec8c380bf1bb23e0c100822f00ea026c83b849f078245e414c87e11bdd092e5838ab08327348c03e8fe0817702ec0c981cf26cd09160048157083108fe24882508463120c5e3420781920daa0c0c009030107761528ed283a70d6c00341d1a90a04620c4c367000d061e3628006822b0da40034077837e061c0c4811500ee0daa0dbc2a51d9d06ae0768a83150e158453f41a7862e001a0c8c05701c6081c1b8418f8bbe001a0acc4bd169d055e171844082730f341e78ec082670aac26e4131880e096208cc2c505a6001a075d4530961039e58b8b1915d206dc56c409f8856027a06dc0db121102ee0c980bb08c9036e06d8911047e03ac073892081d7036c48d891d1946175c590891e81cf036c48d80cf000e0d3c706956f269e247c241827f095e245c1a2891881b700e449080cf000e2474488834f27f6247caa394590e9609fc3e485ef05262452067c367268a09fa016c7dd03f216d4a019325075a10ea003c1dd01b6228400393fb0232054c07580db1142033c0738a5510ce04e4016873f14ad046600380db11421a94964898c81d703ac06d88a101ce001c01c80cf03a62b02075c00701b615c445040db81d6182406780e70fce036c4e1886708e60bcc59593b31389036e07580e7000e167c06d80cf000e00e408c88672b720bf410a41198a8e033c0f88b2305fa17b206dc0070b3e039c07580db14ae11cc52a40eb81ce1a7406780eb2b761d2c3e487e70a8e56f44d180cf03e204c438440eb819e039c0f8800700721f9c2a380eb0b3e08342ca93ff142a01d417982fd03562932075c007007226344f28ded0a7d039e0738a5d000e0a4c5a640e781d6228408c89cb019e01ec98080e68263128c00340db862207ec92b928f27662dcc14f80db010215f44254119800e167c52e40eb94ba4fec00340e7819e001c01c8b6b10de2d4a067c925000e4fec06781dd0a5e001c01c910f114225642a393c9126d035e24a8094819f001c2cf9547121a077445089590512140a03cc2491ad1001e0038925000e035c03c85d712ba033c98b81dd129a0d2c9a7895104360742067c00700f2175c06b80cf03220d8492481dd12a202fc2d3922101ce074423093fc81cf1f44074818f0961033e0038079129a077400385d712ba035c1a5934f2ade07444a8834512a501e60d38007126e165445080d703ba07d495d405986da047c30992b3244209ea003c00705b6069c3b680d6800f001c02c8078800f077406b81f3034e1a6c51a8a610f6e56ec4318e1b149e001c32584b928264c4c3e6877d01d5016606b81f3034e016417981a51582055c2ca92bb114101660ee80d700b21f4203cc0cf00f2039c51a4079834e0774431874b0f921d3436880d70d364efc3db93750f2a504c27e8079139d039e0ee80d70fa20e9c56789a3095e21242438ac1158e04c445040cf83ba035c0d382f301ce163c2c98595158638bc5678a3513460bec55d85fb1c86033c984834706962af43b98ac10b9206440d881190ace0f9ca9840cf81ae12bc5638ac103264c9c05f931f07c6115c067925b08d210d2073c0d7034e039c51a8a61131a00b40998165090e07fc52b938b0971039e0ac834701cd05660ee80d703e6069c34d93092ade4c443a6874b0da21f242d4860f114205643db879502ca273a0acc0d7159e268c257848715822b1c098c3451589039e17981dd01ce38bc56789a306960bec55e8abb0322492445982250961039e06b81f3034e001c06480d7034e1a6c073913113c9039e06b81a70d36039c098871881cf035c0d3869b001202fc0d8810105ee02fc0d8812905e6537c98a827d048a4d941ea83eb28e6239411e95ab044622cc0734133834e035c4228841026628d2075c3d507c6092a02cc0eb017e016436b955e81a7001495b400780da1e8c94887ab0f5e165497b8aa30d3634d40ff92a30f5a00cc6538327065208c400380d302b21834185872b1ad5069e0ee83151396035c1348b6b14ba069c986874d0f560ce20d3c347034e0644958426986460c544e580d70d3e25640f9833f068e0cac3d187a90f5e4a44915874f070e0bcc565935f0f2a02a403a855b2a021ecc4ac8acb01924afc11e826904321842195c8a1091e0caa19fc8a1091e55ba191c3151396035c191930d0e9a1eac19c85d716d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1b08a3a80b301640268a3b017e031a02cc0b100b2191c03b80bb017203140d885fb0626390c28d8289279903160268a3a817302c402c80c5000e02e4348804d127626a49c38ad2818f01340f040c5816201642ef80ba817302c402c80bb009a0c742ad8a3a80b301340588afd0bae016405c8121147502e6058804d15fa175c02c8137147502c657b804d818e02e402680b10212291405c818d018e0314026806d1365031e06280b9018e262c362853e818f031c05c859f062e07ec092882d061e039c4918a41146e122417e816e818f031402689b70b3e2922062c0c5017201343f38a490d8a2c12062c92301721b1449e40b9809a02e406289230fce2922062c0cf018e00e405c804d01aa03ec43e887f163637b4062811e81f703543f380b881ab013405c8dd701ce140c3a487d5128e125430b40cf927a02e402687e71609031e02680b902a601b405887e7128502e6003804d01ce033c07380b901aa00e4106800701f60404063893c8203039c34e830307021d2c3e484a3020217bc49f4101818e039a07dc04d1491035602680d501632c4c05880c281ab02e4003830301da039c2a381de8173001c02680e701aa167c080810307be02e4181854701f502e605c8b128207030c58a41018b3e001c02680e701762c4c063894281ab001c02680e7019f036c4db80c783e2033a036c0590185013607380c703ea040c2eb8077262e013406a806d0f5e1d3c2ef8007069e4f4498480da81ab031c02684af0206175c03b84cb06c2177c0038101128224f406a93fc820301341a780c7095e040c2eb8077262e039c34e810f2b7209fc4d893151359013608180c70bae01dc98b80e70d3a25244dc884f009a0c0417d8101000e286c56e4103818e175c09e8103095e292a081c0c70206248c0738a4302764c544218a3f19a6290209ec5d70bbe031c10693091245040e06385d700ed035605f81b108be0602063c16d028a04f40bc887910ea2c0409f89b300f6031408f8361017e00243628007069e06e4011814902ae4db2062c07b03e218b41a585050e921d343a286df0da21cc45db80d5018e06fc0e180c5065e1b14003830104e6040c0b3413f82da04fc5804179a7f605b607381450bae063c3438a45027656e42b88a3e828b250c9fd8922827b175c58a93fb1495039e0738b190bae039c58c8039162204b40038b17027a0d1c706413d81ce2c6401c8b1100b20ac45234137835a424c31b87ec825b176408480b881cf04b44da8a47026e04f41b3800727a21d243ea864706ce001c1b089b527f62c5c07388df16162dcc11487e4827b291c09b81f9025a26d432393fb162e051400393d10e921f5446f8b0b160637b405f8293243a039c91089a1027a19ea0a2ca470d8a2c0a09bcb110c8e01dc05d812d136a1a4c4a2813715b20df40878006826f04b44da8693128a04dc17d9348825b191c09680c31622167c523412d8c8e291c98b859f00ee2c42067c5470606077a065cd85000d01de061811f00ee2bf40658349031d032e03b8afd261a1d343d58a4b0186132c9eb80cf137101de0618077023e248c51d8d1f019612bc5218491131632dc2418a4080ef030c03b893b127a04b406d813f863a0692096c93d0d8a001c2c393d080ef06d403b8b030d8a001c57c810f059626d2087d4b3250a4f42065c34b261101de061811f021e347c0f086c52a9e1b14003811f1a3e21b443495d50f461cc40658313063a2b4c4d480770535032e3628007017e047c68f886d10d257543d1873103e618b40d289a900ee0a6c9fc833115a609bc11e85fb1c86090419280cb03ae073c27b8af107ce11ba087c0c30996033c087849104fd043e26580cf025a07cc08f86c5068a001c1a6813f021e4c242578491136104fe1898b72825b120c24889ae819f07dc18e8121031a01940d28007088204fa061c0cf0185047e08f8aeb025a033c5738a390b3e269c49c87e715bd04b6574811f15d624e401c8ae703e62b7c084800706062c8208fc12d0bae2bb408f8007028a269c0c68a38828b28e4096811f000e2b9c49c8adf09221c54ab780a9092d04b69fd8a38823f2b9c56f834f2ade4d3c51c8ae1095e2b941a2848315c5043e5698adf15ea0f642fe40c381762c6a05cc5d701630164524836d056102b62f1800680b3178c00380c3021e26a40588ad3147600e4004836d015a08a402c9377023e02cc05c8578821f2bec061c5e3021e26dc34f80c31c5e05b2087c039021e02b46518229074e124c2f183650fca0c7a087c849131504262f180cf818602ec57e8b19109226e4247837505e60bf456e8a4b02421d6c0a240c3928e030c003893b060607d45908944818702ec2f18948817702ec4a3893d1276030c06d89230d8a001c1a79476818702ec49e89470186001c0848922818724ec181942d1282086c49140bb81860b4c05d82cb160902ee0618b050996033c24980c3136e2bec16980bb161e12bc3e886c51bad033e06189b715f62c5c16983752ade0bcc6eb855f069620ec57540c38186033c4da8af9060e04b2067c0c303e6033c7178b20819f033c16986c503c1033e06182d31092033c06180071c5e043a061c2d303e604840618113091e1d6caea87af0e9e051416d86dd0a0a0bf43468ad1067a05e216dc145091e2b4c59f82c5831a001a0a2c12103ee) (ReplayFast.packedGroup 6 0x14e1bb801b057601dc11a8083081a014c21e80990b4a546c319409985c2332c19b846b06de231c2f8405380ee0b7c00d823500a60aec1bb80831ba216fca3186a723ce0dbc14585a50c6613541c4408380ee08d42df82bb00360c4c311888319a2311400f8ce70c6501de12d82bb04a6006c002861100a616fca3185b92a82088c1458d690b4a18cc53c925f2bc5019617383f480c3348c815402998561fac37f4023983e1a6c1b582cd03b5006e00d800700ea0184014825b00460a9c168402980c2118c1198061000a006c005800700ea010414e82ab018a00a41af8151014a3cd47f883c31a463fac4358a771fd900a6030801b000e01d402080c5005213ac1f2825308ba0aac153800b0062034c2eb95e703d237a41b7832100ee2aac032831a80ef3d1c81d807d1fc9019602680c901b21b2c91592910e964a8c98891031e8e01f481d4061805201840bb817300ca130c22640658052018400d800b0146342c56680c10171018e11b817302ee026400585d7256e019437f8063017605cc0bb844c80c704843c980df06dd0186030825b0466006c00380c500ed01861198029046e006c005800700ee0a7415580c504a6035400d800700ee031415585bf0ebe0ddc9be82170642031a014c01b000e01d411b823318a608ac0148ca50082527c153829d0556018c03080230ce614941db80a51fe20f0c7f54029846608dc00d80cf0c624ebc033850d0036001c153802880934ebc03380490c6251740038d4508aa020c2ed85cd1d5e1bfc965847f2429033e00d8007046601dc15382ab09ba096c14e8237019e03560528fe907923fc203bc07500ed033e629801b099a0c840058007054e0aac26e8253018f342c79d902300fa3f7a062c2a70265030e4ef80e9040e1d42052cbfb1bdd006e00d8125014902ee261878680bb017454a40b988820032052c2330036177c05c812b014902e600d93af045608cc15e814c814b0a6403a94311a1a039200dc2330035017616481e08043075460a81db21c60b3200dc0210096312c00d805d105a029421b9421004210241fd804b046e08ac2928275259216ac2e984a1228a093420740a58036536402ec02100960174625405f8b2a151c3a1950a80bb00842ef807500820e44686802100360e44025945d0bbe01341158039072608741af80ab00450086010805d0182006a010c01b014a02e4127801b00ba013414c85df0072078413f802100be0c1c57f40b980ba04ea055ce110e6629d49ea82d8814b013400d805d0532177c1a3805f80722ed40f0827f00420c1c5fb82cd12f1008603a802080bb006c02e882d03f64b246958daf0cda4e542d5405d8bbe314c02e801b0722029421b8299046e18ec379803900ea179468580e500be102c12a83ff17ce02ac058c2ef03a102ae2738e4280bf039402682790532017c2d78d0d0b2a0e4c0a38e1110e21cca02ec01b00ba097412d882d0b5600944438dae80bb094c12d825d068e08ac02685df0576006c1c88279046e029421b82990c761bc4397803900ea1794685841701ca0f5405893c3096a02ac02e40b192ca0e0c1bd40ab858e154c2a880ab0aed01767cf8fa700ba408a055c0ab021a0c22055c69927920b342a38932814b0a64121405f89ba23047c3401b80362a6c14c801b0882090a010d43101c9006e004807504560134052843f0036012c101909907f63614076802f00fe177c292845d0bc6174c275875b072e1a9c23e843507460084011917d04c6170c2a78d31008f384453a811d2ad50086129835b09420084637402f809610fc03a8c5328ba11fc2b9867f099e259448388bd0f16081a00dc0a5087e011c2ef805f0232006c05f80b704c203f407c9327046e00246a182990bc650c43cb90210826407a00dc1190b7e01fc040800904c613ac3ad8299046e18ec375875d0012350c21f85e50bc60604a18847d0d4e170c33b801b086a4f842258813077211d4126802f0f2e408c79d82b32031017e2ef804700fe0a6411b80a5087e096c129835b06d20aec275931904c2050435380091a860604229879718de0ef2023c299046e18ec37980a5087e177c02f81190b7e02ac02383ff08fe179423e40ab85321b14a1880e10ec5017e2ef8299046e18ec37586f7014a08ac03a836705760674a1880e501c23acc86591bf00be447a052c00905320a4402585df0162054c03f85e3034a13ac055802322fa029405b826101ba0a1c0b58e112ad6123c81640a5882a098c052801a815702c414881a501da08dc00485df0bc60a343ad84eb08ba013414c8075068e096c129835b05760d4c7e484150a62083c1ea82610de602141f3878d0d8e02ac1c180c901b21b3491587c30e9616cc5de910310e6193a058c2370522177c14c8ca5293e018c22e847b27b240b490091fb0a26518203bcd0b01c901b68be800680b30dfca2c8404809b013403689a900ee2bec05882f3009a24ec0f58af900b200e457e868f0a8e125403d86b10fae2b4c579938907460f4430b40b1809a078402680b10d8a28ea058c04d00ee2bec03689a91c5e035a03bc04d00b24fec51d406d809a0164265818480b302c4026807715f60164061812d000e0d8c08f8af900da0f5c569831116e6013457c80b1127607cc03b8afb091e53043d387d50a8e1a6ca008af280ef02c402680590bae)) (q (ReplayFast.packedGroup 6 0xf0c37980190d8e118c048844100b502462318525002e016c21f83fb084e020c35386fb0bcd020e32a865901e606ec28588130585016e75d835300763a2a014c00b0036077474640138052118c1a38229046a001c0058253009a004c09a805b03c209fc0f693c900f625da02dc00b08c6001c6c194990036484400b83fb1b0215640498069007201f49fd836f0642016c12382a502c21c1c0a58f7080fb00e4292831f0a9a0e7c27240698126005c21f841b1c961dd436486f5243202bc470401384a600a42318235078e0f3c034800700160f3c432843b08360f1c289801b04fe004c03d8a7721de12ca034c00b08c6001c432801b242238843778701037a144c026834705e60fec07b8013083603342cc932d083e07bc21f926d0efe0c7c01c874f27f6344c6138279064224a403e90608027006c9088e210dd61d74003800b037a004c1528f451b6240a2014c46308ba08d4005801b063a4aa4089852d00ca094c00d9211002e001c00580291b0654cc09a8441087e0fec20d8d811c961dd437a921909c2145c470903d0daa4822014c00700160f3c432844107f600a2032c03928ce4b22014c00b000e3af400d9211002e104c32381c7054a004a012c00b003606e415682a11cfd0066005801b1d0e0a947654013802e002c1e791371ede348c893400b8026006c014800b00321494231825f000e001412a88ef004a0ab40328e8f207240f43728fe680cb006c14f4025803614da00fc31d0355006612d800b802600a400d8463000e001400c80c5001608bc04a82ad04b1002e00c80130052002c2318007000a06c400f8035055a3d2481e8d232056030409d401f8052149400c801300ca007c6be8313283e54a44b593b1004a00a42928d7d0c3e188c28985bf0016001413192490b8605d42538068803f0194014845d0072175c00f831125b1007e2eb80290032007a032c0290a4a006400985bf0016098c0328d7d0dd2188c189941f27620cec12481c5102605d40414065803600a423180130b7e002c00c852504c606c4114845d000a00e42eb9377024e024416382df062201940fe8c65259605a414583350a860fdc04e40918052007e009801b03560c7a00cc01b0052118c908801308ba001c002825d06ee0d7c129809104764adc6f48099014602f40b2801f0446089405980eb21ae037400c82ab020e461c7c186d90de2499200cc005003203061fd9030803f024401480050026001c23183770132028c05e816508ba0d7c95b8de904a6507ca94801f016502f600d80ef05563a3a059c005000e097400d823b0f420c845c2805b06c20aac94d9182814702541559034813300a423182530026001c0488005003608ec22e92111c4202641e183cf13da498204cc6f30d8e001c00d9211012a0aac7f18d211e890246009802906be16fc22e8d710a4a118c00d87a104a609741a380050626507ca948cd127620664190801f14be16740ba83bb06c2024402d809901463c7c7978e7907e63c9a051c1610569026687f8fb500fa4832048c01b24223884375923901060f0c1e78e6f1e32320475b408380360fb41e380f723d901e68d483fb04d101a600d84b3079e0f0c61e8f1080cb006c1f68c510dd61bdc6b590d521a2348c7b4405b9e923f9c03e903c80a710249924051971609ac2ca85970aee33048fb404f8d320e1a009c2b70025010614380788027013415d82990052001400d823b0082002401c825f0382148c16e924302624dcc0098d73126a03045c2822708ba0a044f680ab198a46ca020c2bd009e0254014804102ca00a41178299008200dc402820e809f0aec2ef82bd000a006c11d804d02fe013c029805101520bbc063405180521494002801b0476098c19a833b017a14ec177805080a70864026801b02fe259445e85950f5a4a443a281d10b22178c012801f060a4fdc28282631a1a02fc0f0404f8052006c002823b0502088c02980390b6a016c0278065016e312a02dc45d003605fc026829904c6319405589ed037209f41e291b280a700a4002801b04760b94292828505ce088c141817f00a6013c2e4808300c9014e13185650ad211ac028c5e30d4d0036028839909820032014c029002e08d402d800700a6006ca8c85a50c660ab42df806901e230ac37f824b113a0b7c1898091032a0cd4924833b2a3611ac04c8365029e1a9a04ccd1d1b92055c26a81e680d3006c685901d20420f3c742405b856e00a602d809900a6028c37f801b00a6002c05180f10c2201a41318223025200a2051c0050145016e04c812b00a6001400d8611013210e402d8283044602cc2e4815d0011016e00d805a8167006c02980990872184417385e505ca0fd414280b324b1031e00d8965120e22f4064869b0ecd0266002801b0476026415e800700a6006c23089ed0f69026602980050146026400d805b0c2102f61138197003e0742051c01b000e0314077822f055a44f41e68034813300142f180530b7e006c308809905020134051888d003605fc055801b2a31028e00d83e88133089414080530036131c05e8065016e098c6328416810707f438f40538106094c00d805304b6345415c8007031608d46a1921918560c8437987590dd648e40ac88e9255601da041c00500a6006c11d846113da18ca029c25b0576014c2dc407782b223a4640905f1331) (q (ReplayFast.packedGroup 6 0xfec1f780f6807b003c00d8545001618441f7832c804b00f40218025001e006c308822d206a0f2c8104025801e006c0bf80050a4a40d40b288ef004a09fa021c03d079a010c1e7901c8087003c00d8611079e0f1c9fa90251e8a29e46919028807b00f40029030807b0f3c8164029806e003c00d80130532002c308820f0de61b1c08c825b04a60fbc5a48d2110ad00960128f48801f004c14c9431002e003c00d80291e1e08d48ef83cf23b900a600982c100260a64a18801b001e00f47858013001e006c014803d00863a1415f81b900a2002c76486631e061abc6dd8eb480a3006c1ff8f0b0cc63c0a021c00f000500f668582350086004c14c800f0a2e002c01e816100a2078c8904051879e00f6005803d0052003c8c6911f04aa439c35791d88087003c01e84dd00163fa401482551fbe1abc80f403d84b600a66858029001e006c7368e8500160144764402980c2003c00982990036010cac186eb0dee1d740148235045200f400982990036003c02188d12b05018600780130532006c02195830dd61bdc3ae8029046a08a401e86f10e823e1c0ca8f9b0c96198c1ab86051f2900f600584dd1fd23cec8108cad00c200f41e38fdf265a405c6d89019084236d2030c21f079a3f5201ec01b1619003e00980170052003c01e82c1003606e400282cf00d23cc4797851700c101a600982990016006c289806926f63b62034c51300260a64005801b04221bac91c80611daa3c7492582551d7d0186009829904221bbc380800b0036192c9228e891c3e3b3201ec01305820014014800b0026003c01e8035002e0a6416780612276483481e80e302c205aa030c037000a004c14c800b2b061bbc380806100d244e4223903880d3145c00982990016192c922902b1c3e44a2030c517000a004c14c800b226a387c81a403d80260b041e7800f0a4a144c01e93f500260a640058e1f225500f6477902c801f004c160800f007a001400d80171e6239e40058ed71d1e01460718013053248c201ec0130582002c00d800f002e00f476c80290a2606e46938e90807b004c1608013001600a4028803d0036003c14c870d0de21d0428981b91a4601840ca832118ca3a247198ecc80a300a4007801b00260a6438686ef0e02144c0dc8e770c96491473882c100a10186005801b06ae192c22e8f2480a3006c0dc8e630d0618140ca400f805208a400980170532006c01b800f041e1bcc3638051000a3ee4a2091f9015e02149038a7707f604ec0d88073022d014600982c1000a00a4007803700260a6410786ef0a2e1bcc36d805108e21b1c0d8806100d205841094069804a04ea030c517006a482c87f90351a46192c341860523e9014614c8fb505822e3c7a4400f801e004c14c94570de61b1c01b8029002e002c0308981079e3484a20910100a247da030c017079e480a007c0130582003a028c3fb1b75003e030802900260c5c00b81b104f2003c09d80130532515c37986c70dd61d743778513006e0fec03487e3042611c40468089010e05840aa8e0b03960134387805080d301a41e78fb30cc63ea2034c3cf00f1003e03085130052005c0ca83cf23fe1b8420a8c650642003c03c406180520bcc11481b100c201a41fd813a80d31374009829928ae1bac37b8037045201a403b821f1a463f5a03bc013053200dc26e8069078e515c375875d032a08f49968db1079e40a2034cf3f289a3d1a030c0130532515c26e86ef0e021bc43a086eb0dee144c01b83531fb240bc23894ab043e226c32593bf06b100a615f8012804b001481883fb00c1004e0038013004a006c00286110016006c1f78096804b001c00580050026009423180a4804b004c003800b00360094077829d0556118c73f402588c6002c009800707320f3c33e81c8802708d4003800b0036004c014825b002608d4003800b00360094014c02903720a847648ed307923b5a014c007001600a401a82a122420f2c89a4029800e002c00d9519079a0f3c150911e804b004c1148235002e00946a1801b02b2169431988e928521bac014806928763c32034c15700d21e04005801b07923b24756852b1a463c0c2308f07071e16dc6148c410932094475a4069803650ec78440299a86006c47494290dd61bdc91c86330b4a0564003802900d20f2c8668057001644843c0801b1a2a348c8e4842108c2475c6948d4118520214233849907f101a600d88e92876476a014c00b00360f3c1e6911f219635ac138825300ed0096012800700d202441e4802880d3002c00d83aa804b0094003800b079e0f2c8914025800e002c09c9498802708d4012825b046a004c012c463000e002c6878d8b079e009202dce7b1a423b0a00cd60300721494b06854c8027094c00982350036001c23180290122024c1e1801914ee016c9088e210dd60d1c22e822905e60134034807d04fe078424a848b03da0dfc3a686d10f2a25e44b894eb27dd01f601c845d002e001c005801b00fa4fec689832101320a94ac78e671daa3b342648ed08133006c73181931d2101a600d800708c600a404880930786006453b92111c421bcc363845d05e64b6c220839f054610b40348e89007639c2049c00b003606dc745405b800e08d423180130122002c00d831d06224aa4089806504a6016a048c00b0036529202dc00708c600a400d92111c42) (ReplayFast.packedGroup 6 0x82a074c2990529039e00582d680e3002c03840e3a9e2001a06fc2990bfd0376005839c81b709b400340d9801609da06bc2991889034614c80d081ab067400340cf85322762066c2990d59031e14c85ea818b0a6410a40c185321e6a05fc299071502f614c85e881730a643a840b5801612ea059c299221d02be0058a5881530a6455b40a5853203a2051c30f000d027614c89de81330a649e040978b9e001a049c00b28f9024614c84cc811b0a640d940898502001a043c287000d0216005904a81070aec003407d80163f0a03dc00b208501e6005906880ef002c83b407380163f4a035c00b214d01a60058fcc80cb002c847405b80163d9202cc00b1f75015e005905480ab002c827405380163d3a028c00b20a5013e0058f60808b002c826404380163d6a01fc00b1f8900f60058fd08077002c8544037801642d2019c00b1f8d00b60059050804b002c845402380164252010c00b2101007e0058614803b002c85240198016428a00ac28d0041004e00392ff05f20852008d5470192008c356400f8466002c0078015002612ec00893fb003900460098019002a003c1148011001612ec00ec01d017e118c0d8401d801612ec1cc81af088202e414f90a68023002c14c831f00e212ec0d781f905324b8c992866f00220a4c1cf8053036207bc3fb92bd08da00742808b36802307e421d8935002210a427981d705e1004e00587570016005400f93fb04b612ec1298463006e00041b0802d00e2003c14c8441087e0fec1fb841b016a13a4189845d283e004c0278025079e076484e83f3215500960058e951d46110c74f401f803200540078299063e08a400f825b04a60d84012402b80163f4c85c90af1ece0fcc850402580160b1c3f293d91d4a42cc8218f6120a6015c2e0803329161bf200fc00f0532005400c800b097601c4129825b03f20c7c992801f14ee04a40d0845f09ca095a00fd2e30cde096c29c831f04520d843f28c8d1cc236bc1af92fa803300640bd80148033081400ac019002a003c179804d001600b414c85d7035e443c01b827b0c960114544401580320054007801f007207f4005801b05320c7c25d807108ba4b6c68785bf05be428c220840900d6009200fc00f002a0064114801e8037002c00d401f801606bc14c84bb0a4a068c0eb854c8033002c00c801b88c612ea00cc01b0bae002c00780150032013425d829906de0bcc22e93fd006e4a6c555831b0056440a00dc019002a003c14c831f0452096c129801b06c6002c323921105321f9401693d91ec2414cac493e48037002c25d8253053208a400d401980160d1c00a800f05320bcc01c825b06de094c90883210452013400f86090d4a0c4c25d8071005a0e8c2ed845d003201ac9f78a771b6e07340e7923b196a0e6c52f8cd10bf203fc293803d0076165431485a30a1e013401f813b01ea010a027c00b1cfa0f3c7e6404380161de41e78e65194e3a4a01fc00b06f201643a4874d0e8a1c843be8111055e4d0409d839f01ea35a402a803f05aa17cc71f897a807f22bc4b187df1c7d00f60058f65194e415a01dc02d0a1e1eec2a4401f801612ec14c80390037149400d4015801612ec00f800b0976118c00a4037801642c475383cf216d00b60058eab030642ea013c0ed1556104c9e49102802b002c25d831d06be4aa4188831d0452003c14c845d04b614c4032825300164844292932b25520054323802d214e002c013904f21524f941a9402d8ba21494220843f073e0fec23e80830a0d00a600590bb0d56415a012c22118d5006e2a681d7002b4ab41b7401380163d947548fd1208a418c0c8909e801f08cc00382c10016001c179801304520c64186804d002a361412a80bf001e410c00d800b20a6099c00580391d4a3f340ad80bf06ce07845da803f009e25e417f8960801f004c00380151b0a02fc05481a9009a0c641b382f3001e110401c81e103da013c3a686d126be00b4246401b8882003a00ac007002606a46c280bf04fd004e00381a7063204ec00980150016003c20484ba802b002c4cf899d0976151c20490a6802704ec0d3800706320054131823d0026006c00590b31d4a01ec49985471261006e00780e100164e0c0268437092a0f0c9968a9c8027098c11e804d05e6004a00ac2bf000d004e06d8993277e2672007c00b18ba3a82005c029001e00dc002800f003608ec00583ef00360054007800b0036004c1f7823a8027006c3198463001e006c009800b02320d9c01d817f004a03bc2ef805c8077003c005811904a6006c00982992422083c37986c7004a12cc19683fb00b6348c744803b1d710096012811b001e006c11d800b07de009400d80158016005431940378026002c12d917c804b0094014c00f00361844116800f0016006c11d83ef0c650096231800f004a00a401b80130532002c10786f30db6001401e91872276042c81e403d801e0094014800b000a00dc0098299041e1bcc36d8d25079e041489b402982ca256a012c00f00361844116800f003605fc0128051007a010c014827f000a1024034803700260a64107814b0de501a60058fb5088e3dc2030c0050b49010e002800b2402111c897403d8a8a00a401e800f004a014400d817f04fe1024021405182ca057c04a4043873200f4007801b004a05fc005861103920f3c1e3815f04fe)))) (q (q (ReplayFast.packedGroup 5 0x7ec1f08209006202bc11b80928003013400680070316003c00b8075045608dc0408a630bae009c010800103ca007c08c80ed01d202cc06282a90b7e278417a806900e6035c91582310c961ea49ae4001801e1d6c275825b101a003412d800104a6003c3ad84eb0bae298c06980070316054c05e934d0b7e023419080d70006312c0098051006e329c02740138006149400080130f0a048c21f8023078601aa009d4210836004c1fd803b06a6329c02a40138056004c02187cb00a5004e009802d00ae01641f980448027022c3e593cf0066052c3834003815e50840018051006e0194355804e8007106c01280130842000a012c3c90052016a010c00d00c6001a00dc0050169004e04287cb0049003600b823700ea001c007804d001a006c01c81fb0b3e13ac3ad80271096004c063809901821a3c16680a88037003400b822b046e01d4003818b001e009c00d801f03ca0aa4034803d0786183c1e4803f19ee01f4867845d26ee23549578b068037003c00b8075046e009c00684eb04560134003834704b6006c01a88d5018e0264064836b2636008201ac35f25a1006e0c580af02ae0362006c017000e062c007817302e2003400d80bb0b55006e00b800d014200e4090808100fe08dc003825b269a15f43448463031602bc04f8416801b048400b817102e608ac03f823700ea001c0c5800f001a006c05d812e80370134007834704a6006a006c17105d24a246e980df051619fc00680ae8037006c010807707920392010c8d5018e026434d848f059a2a1a00dc09500f6014446a80c7013209941b54017800a006c00b40078402001a00ec0ef033e01e2005c23b07de01c2003c18f015a005c003800f003a001408c801f006a0b1403a80af07460084020808704c202dc220800a808303b40234035801e007400b875b023216fc0fd839501460a5c90b92c8802f003c0bf4007801e007408c804d0732037429280e3010201fc0b180ad286a4b3c00b80070a4a50d4204800a800f01d413180071c2255ac53a848f00bd005e3ad807f010214942df81fb28b6005c1ca80a3052e4fd46db401d831e0072010c24502750076007804d068e094c12d8189022a00840bf82370106007405780d904b609740ab402780ee1da404d401d82fe0204275875b189611740a08261014e066c1fd80270039008600781fb028620b412d825302fe1d6c275806f02fa08dc04080a7004202bc64580d88043149400bd45b07f60e82007c017046a003a00fc021006a0f2400f40138532004a008c2990021001e020800680c70a6403140c38532030a017c02f000d012614c804881d70a64176400b8016) (ReplayFast.packedGroup 4 0x40078011003600e403a8c53046e08ac01380af00ce00545f393af0162007c08c80891ba635b4055401180060004007825304ba062400980b50126018400e80171a1a004485f401787c2034c04b961f097e10840dd4013846e08ac00940158d4a327a009c0af00ea009c0c78d0d010611da008c43700b9002611d800900e1002e041800a801b08ec69680708007000c0078005047601c405a800988ba27b2001c04d0002003c03a82370456000c0048027019a28ac4b789d301924f0c9ec836a8013000c1158001046e0134007800901b20064073846301960382004c075001a009a001c00300025174115823718a60024007818f000e4ebc02480bf04c5001e03a80270232007c11c82a908aa01a401e804b079201f2001c007000604540c481d304a6096c1158001046e01d4004804d001e009c68680db002a0064006c441001a0354057400d88820fec0174007831e000e000800f009a01d411583470006001c11b8026800f274c9e1801080070d1c1158001046e314c03a804d001e009c2eb800306c2024419980eb0172029406181b503fe0b34067828f047d000e0078001046e175c03a802704a6096c1158c53001201349a68321000e17ec72193c3293e000a003c09d0172029411c81b5019244c45cf81fe8003003400780010d4a)) (q (ReplayFast.packedGroup 2 0x1c0e680bc80170044002800f00120044005800f009a000c0c78005000201d4629804b004e118c06e806d007202c46258187011202aa005c00f002200040c480050016063c00280750456527c0138d0d01060532008c0030002003c008801b00ea08dc01380af002a274c06c90bf086e0baa008c003009a) (q (ReplayFast.packedGroup 1 0x440028009001e000400180390022002c003822b000a01d4013852501a1001e00280390d4a023c0698d45001a08ac23186fb18a6517445892e327de) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32558 : (runProg 6 (evenMask 217) (s32558,get4 s32558 0) p32558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h36 h38 h40 h82 h84 h86 h88 h106 h108 h110 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3978 u14 14) u72 72),(R Z7113 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5024 u38 38),(R (R Z7824 u40 40) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1956,(R Z5825 u120 120),Z1956,Z1956⟩,⟨(R u127 Z3061 127),Z6596,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4366 u87 87),(R (R Z7243 u82 82) u108 108),(R u84 Z181 84)⟩,⟨Z1262,(R (R Z5143 u14 14) u96 96),Z1262,Z1262⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R u127 Z3258 127),Z6736,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z459,Z4718,(R Z7481 u108 108),Z459⟩,⟨Z1406,(R (R Z5477 u38 38) u87 87),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z6203 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z6839,Z3517,Z3517⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4891 u72 72) u120 120),(R Z7680 u108 108),(R Z616 u108 108)⟩,⟨(R Z1628 u24 24),(R Z5621 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u86 Z2788 86),Z6451,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3697,(R Z6978 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4066,Z7134,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),Z5047,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2004,(R Z5872 u120 120),Z2004,Z2004⟩,⟨(R u122 Z3108 122),(R Z6630 u40 40),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4413,(R Z7270 u82 82),(R u65 Z237 65)⟩,⟨Z1293,(R Z5179 u14 14),Z1293,Z1293⟩,⟨Z2303,Z6090,Z2303,Z2303⟩,⟨(R u127 Z3291 127),(R (R Z6757 u40 40) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4750 u72 72),Z7594,(R u106 Z498 106)⟩,⟨Z1447,(R Z5512 u38 38),Z1447,Z1447⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6234,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3566,(R (R Z6864 u40 40) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z703,(R Z4920 u14 14),(R Z7707 u108 108),Z703⟩,⟨(R Z1761 u100 100),(R Z5676 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2860,Z6494,Z2860,Z2860⟩,⟨Z3756,(R Z7002 u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4133 u14 14),(R Z7178 u82 82),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R (R Z5096 u14 14) u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5982,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3165 127),Z6664,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4494,Z7333,(R Z295 u72 72)⟩,⟨(R u122 Z1330 122),(R (R Z5422 u38 38) u87 87),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z6790,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4808 u72 72) u87 87),(R Z7636 u40 40),(R u79 Z539 79)⟩,⟨Z1496,(R Z5538 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z6278 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,(R Z6894 u40 40),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z734 15),(R Z4970 u38 38),Z7738,(R u15 Z734 15)⟩,⟨(R u36 Z1822 36),(R Z5739 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2952 113),(R Z6544 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,(R Z7042 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4186 u14 14),(R (R Z7222 u82 82) u108 108),(R u65 Z115 65)⟩,⟨(R u86 Z1122 86),(R Z5114 u14 14),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6007,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u63 Z3234 63),Z6704,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4618 u38 38),(R Z7429 u108 108),(R u1 Z411 1)⟩,⟨Z1371,(R (R Z5445 u38 38) u87 87),Z1371,Z1371⟩,⟨(R u49 Z2511 49),Z6163,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,Z6821,Z3437,Z3437⟩⟩,⟨⟨Z580,(R (R Z4829 u38 38) u72 72),Z7657,Z580⟩,⟨(R u86 Z1534 86),Z5579,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2733 113),Z6410,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R (R Z6912 u82 82) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z752 79),Z4989,(R Z7771 u108 108),(R u79 Z752 79)⟩,⟨Z1897,(R Z5803 u38 38),Z1897,Z1897⟩,⟨(R u122 (R u106 Z3008 106) 122),Z6571,(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,⟨Z3868,Z7074,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4002 u72 72),Z7119,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5028 u38 38),Z7840,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1963,Z5830,Z1963,Z1963⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z199 1),Z4375,(R Z7248 u82 82),(R u1 Z199 1)⟩,⟨Z1268,(R (R Z5147 u14 14) u96 96),Z1268,Z1268⟩,⟨(R u36 Z2250 36),Z6056,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3263 127),Z6740,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R (R Z4733 u14 14) u72 72),(R Z7571 u40 40),(R (R Z482 u14 14) u42 42)⟩,⟨(R Z1416 u20 20),(R Z5495 u87 87),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2538 113),(R (R Z6208 u40 40) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R Z6843 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4901 u72 72) u120 120),Z7688,(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5630,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2798 86),Z6456,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3704,Z6983,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4086 u38 38),(R Z7147 u108 108),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5051 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨Z3124,(R (R Z6636 u40 40) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z247,(R Z4426 u96 96),(R (R Z7276 u40 40) u82 82),Z247⟩,⟨Z1300,(R Z5183 u14 14),Z1300,Z1300⟩,⟨(R Z2343 u110 110),(R Z6103 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3317,(R Z6761 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4757 u14 14) u72 72) u96 96),Z7609,(R u106 Z503 106)⟩,⟨Z1456,(R Z5518 u120 120),Z1456,Z1456⟩,⟨(R u49 Z2597 49),Z6250,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R (R Z6874 u108 108) u110 110),Z3579,Z3579⟩⟩,⟨⟨Z718,(R (R Z4955 u87 87) u96 96),(R (R Z7713 u40 40) u108 108),Z718⟩,⟨Z1791,Z5704,Z1791,Z1791⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6515 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3761,(R Z7011 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4142 u14 14),(R Z7191 u82 82),(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R (R Z5100 u14 14) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2105 u42 42),Z5991,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3185,(R (R Z6676 u108 108) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4518 u38 38) u96 96),(R Z7355 u40 40),(R u15 Z308 15)⟩,⟨Z1343,(R Z5427 u87 87),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4812 u72 72) u87 87),Z7641,(R u79 Z550 79)⟩,⟨Z1501,(R Z5554 u38 38),Z1501,Z1501⟩,⟨(R Z2669 u20 20),Z6312,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3616,Z6898,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z739 15),Z4975,Z7745,(R u15 Z739 15)⟩,⟨(R u36 Z1832 36),(R Z5743 u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2958 113),(R Z6550 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R (R Z7046 u40 40) u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4325 u87 87) u96 96),(R Z7228 u82 82),(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R Z5123 u14 14),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2191,(R Z6012 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3244 63),Z6719,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4676,Z7450,(R u1 Z423 1)⟩,⟨Z1388,(R (R Z5451 u87 87) u120 120),Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R Z6182 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z6825 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z587,(R (R Z4853 u72 72) u96 96),Z7664,Z587⟩,⟨(R u86 Z1544 86),(R Z5584 u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2744 113),Z6416,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3660,(R Z6927 u108 108),Z3660,Z3660⟩⟩,⟨⟨Z758,(R Z4999 u120 120),(R (R Z7787 u108 108) u110 110),Z758⟩,⟨Z1905,(R Z5807 u38 38),Z1905,Z1905⟩,⟨Z3018,(R Z6576 u40 40),Z3018,Z3018⟩,⟨Z3879,Z7097,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4018 u72 72),(R Z7124 u110 110),(R u1 Z18 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5033 u120 120),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1972 u110 110),(R Z5857 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3092 u58 58),(R Z6612 u108 108),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z211 1),Z4392,(R Z7254 u82 82),(R u1 Z211 1)⟩,⟨Z1283,(R (R Z5161 u14 14) u38 38),Z1283,Z1283⟩,⟨(R u36 Z2260 36),Z6068,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3267 63),Z6746,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z486,(R (R Z4740 u72 72) u96 96),Z7578,Z486⟩,⟨(R u84 Z1428 84),(R (R Z5503 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2544 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,Z6848,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z647 79),(R Z4909 u14 14),Z7694,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5650 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),Z6472,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3721,Z6989,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,Z4100,(R Z7155 u40 40),Z35⟩,⟨(R u84 Z1006 84),(R Z5055 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2027,(R Z5962 u82 82),Z2027,Z2027⟩,⟨(R u63 Z3140 63),(R Z6643 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z273 u14 14) u22 22) u38 38),Z4446,(R (R (R Z7283 u82 82) u108 108) u110 110),(R (R (R Z273 u14 14) u22 22) u38 38)⟩,⟨(R Z1311 u58 58),(R Z5188 u14 14),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6112,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3323,Z6781,Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R (R Z4765 u14 14) u72 72) u120 120),(R Z7618 u108 108),Z512⟩,⟨Z1471,(R Z5523 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z6881,Z3589,Z3589⟩⟩,⟨⟨(R Z722 u110 110),(R Z4961 u87 87),Z7721,(R Z722 u110 110)⟩,⟨Z1811,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2927 49),Z6534,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3765,(R Z7022 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4155 u14 14) u38 38),(R Z7196 u82 82),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R (R Z5104 u14 14) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2112 106),Z5996,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3201,(R Z6682 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z344 79),(R Z4534 u96 96),(R Z7372 u108 108),(R u79 Z344 79)⟩,⟨Z1351,(R Z5431 u87 87),Z1351,Z1351⟩,⟨(R Z2478 u40 40),Z6148,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3397,Z6812,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4817 u38 38) u72 72),Z7646,(R u79 Z557 79)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5558 u38 38),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2700,(R Z6332 u108 108),Z2700,Z2700⟩,⟨Z3620,(R Z6904 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z744 79),Z4979,(R Z7751 u40 40),(R u79 Z744 79)⟩,⟨(R (R u36 Z1843 36) u40 40),(R (R Z5750 u96 96) u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u122 (R u106 Z2997 106) 122),(R Z6556 u110 110),(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,⟨Z3854,(R Z7050 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4346 u87 87),(R Z7232 u82 82),(R u65 Z130 65)⟩,⟨Z1236,(R (R Z5129 u14 14) u38 38),Z1236,Z1236⟩,⟨Z2203,Z6019,Z2203,Z2203⟩,⟨(R u127 Z3250 127),Z6723,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4686,Z7458,(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5456 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6191 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z6830,Z3493,Z3493⟩⟩,⟨⟨Z593,(R (R Z4870 u38 38) u72 72),(R (R Z7669 u40 40) u110 110),Z593⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨Z2755,(R Z6430 u108 108),Z2755,Z2755⟩,⟨Z3666,Z6968,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z766 15),(R Z5004 u96 96),(R (R Z7798 u40 40) u108 108),(R u15 Z766 15)⟩,⟨Z1918,(R (R Z5811 u38 38) u120 120),Z1918,Z1918⟩,⟨(R u63 Z3031 63),(R Z6583 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3885,(R Z7102 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4038 u72 72) u120 120),Z7129,(R u65 Z22 65)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨(R Z1976 u110 110),(R Z5863 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3096,Z6619,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z226 65),Z4404,(R Z7262 u82 82),(R u65 Z226 65)⟩,⟨Z1288,(R Z5166 u14 14),Z1288,Z1288⟩,⟨Z2295,(R Z6082 u108 108),Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z6753 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4746 u72 72),Z7585,(R u106 Z492 106)⟩,⟨(R u84 Z1435 84),(R (R Z5507 u87 87) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2551 49),(R Z6222 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,Z6854,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z658 79),(R Z4916 u14 14),(R Z7700 u108 108),(R u79 Z658 79)⟩,⟨Z1712,(R Z5659 u96 96),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z6476 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3745,(R Z6996 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R Z7167 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R Z5090 u14 14) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2078 u72 72) u100 100),Z5968,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 Z3154 127),(R Z6654 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4466,(R (R Z7288 u82 82) u110 110),(R u86 Z290 86)⟩,⟨Z1320,(R Z5192 u14 14),Z1320,Z1320⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3327,Z6785,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4801 u72 72) u87 87),(R Z7627 u110 110),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5533 u38 38) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2632 113),Z6270,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z728 15),(R Z4965 u87 87),(R Z7728 u110 110),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R Z5727 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6539,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3810,Z7034,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4170 u14 14),(R Z7200 u82 82),(R u1 Z92 1)⟩,⟨(R u86 Z1112 86),(R Z5110 u14 14),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2119 106),(R Z6002 u40 40),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u122 Z3216 122),(R Z6695 u110 110),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4550 u96 96),Z7420,(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,(R (R Z5440 u87 87) u120 120),Z1364,Z1364⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6156 u110 110),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3417,Z6816,Z3417,Z3417⟩⟩,⟨⟨Z573,(R (R Z4823 u72 72) u120 120),Z7650,Z573⟩,⟨(R (R Z1526 u14 14) u22 22),Z5573,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u49 Z2719 49),Z6402,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R Z6908 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),Z4985,(R (R Z7759 u108 108) u110 110),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),(R Z5791 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u122 Z3004 122),Z6562,(R u122 Z3004 122),(R u122 Z3004 122)⟩,⟨Z3862,(R Z7061 u40 40),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z152,(R Z4355 u87 87),(R Z7236 u82 82),Z152⟩,⟨Z1257,(R Z5137 u14 14),Z1257,Z1257⟩,⟨(R Z2236 u108 108),Z6030,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),Z6728,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4706,(R (R Z7469 u40 40) u108 108),(R u65 Z449 65)⟩,⟨Z1398,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1398,Z1398⟩,⟨(R u113 Z2530 113),(R Z6198 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z6834 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z612,(R (R Z4874 u38 38) u72 72),Z7675,Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6440,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3683,Z6974,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5009 u96 96) u120 120),Z7815,(R u79 Z788 79)⟩,⟨Z1923,(R (R Z5815 u38 38) u120 120),Z1923,Z1923⟩,⟨(R u127 Z3050 127),Z6591,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3931 u96 96),Z7108,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3994 u72 72),Z7115,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5025 u38 38),(R (R Z7825 u40 40) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,Z5827,Z1957,Z1957⟩,⟨(R u127 Z3062 127),(R Z6602 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4370,(R (R Z7244 u82 82) u110 110),(R (R Z189 u72 72) u100 100)⟩,⟨Z1264,(R (R Z5144 u14 14) u96 96),Z1264,Z1264⟩,⟨(R u36 Z2247 36),Z6042,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3259 127),Z6737,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z473,(R Z4722 u120 120),Z7567,Z473⟩,⟨Z1407,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z6204 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z6840,Z3521,Z3521⟩⟩,⟨⟨(R Z617 u108 108),(R Z4892 u72 72),(R Z7682 u110 110),(R Z617 u108 108)⟩,⟨Z1629,(R Z5623 u38 38),Z1629,Z1629⟩,⟨(R u86 Z2789 86),Z6452,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3699,Z6979,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4070,Z7135,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R Z5048 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2006,Z5915,Z2006,Z2006⟩,⟨(R u122 Z3110 122),(R Z6631 u40 40),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4415,(R (R (R Z7273 u40 40) u82 82) u108 108),(R u65 Z238 65)⟩,⟨Z1294,(R (R Z5180 u14 14) u120 120),Z1294,Z1294⟩,⟨Z2304,Z6092,Z2304,Z2304⟩,⟨(R u127 Z3293 127),(R Z6758 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4753 u14 14) u72 72) u87 87),(R Z7600 u108 108),(R u106 Z500 106)⟩,⟨Z1452,Z5513,Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z6242,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R Z6866 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z708,(R Z4952 u87 87),(R Z7708 u110 110),Z708⟩,⟨Z1765,(R Z5678 u38 38),Z1765,Z1765⟩,⟨Z2870,Z6495,Z2870,Z2870⟩,⟨Z3758,(R Z7004 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4134 u14 14),(R (R Z7183 u82 82) u108 108),(R u1 Z44 1)⟩,⟨(R Z1045 u22 22),(R (R Z5097 u14 14) u87 87),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z5983,Z2083,Z2083⟩,⟨(R u127 Z3166 127),Z6668,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z300,(R Z4502 u120 120),(R Z7338 u108 108),Z300⟩,⟨(R u122 Z1333 122),(R Z5423 u87 87),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6135,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,Z6791,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4809 u72 72) u87 87),(R Z7638 u108 108),(R u79 Z543 79)⟩,⟨Z1497,(R (R Z5539 u96 96) u120 120),Z1497,Z1497⟩,⟨Z2645,Z6282,Z2645,Z2645⟩,⟨Z3613,Z6895,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z735 15),Z4971,Z7739,(R u15 Z735 15)⟩,⟨(R u36 Z1826 36),(R (R Z5740 u96 96) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2953 113),Z6546,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7043 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4314 u87 87),(R Z7224 u82 82),(R u65 Z116 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5115 u14 14),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u122 (R u106 Z2182 106) 122),Z6008,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u63 Z3235 63),Z6713,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4634,Z7444,(R u1 Z414 1)⟩,⟨Z1376,(R Z5448 u87 87),Z1376,Z1376⟩,⟨(R u49 Z2512 49),Z6164,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3460,(R Z6822 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z581,(R Z4830 u72 72),Z7658,Z581⟩,⟨(R u86 Z1535 86),(R Z5581 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2738 113),Z6411,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R (R Z6913 u82 82) u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z753 79),Z4990,(R (R Z7777 u40 40) u108 108),(R u79 Z753 79)⟩,⟨Z1899,(R (R Z5804 u38 38) u120 120),Z1899,Z1899⟩,⟨(R u122 (R u106 Z3010 106) 122),Z6572,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,⟨Z3873,(R Z7077 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4006 u72 72) u96 96),Z7120,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5030,(R (R Z7843 u108 108) u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1966,Z5833,Z1966,Z1966⟩,⟨Z3079,(R Z6609 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z200 1),(R Z4378 u96 96),(R Z7249 u82 82),(R u1 Z200 1)⟩,⟨Z1273,(R (R Z5157 u14 14) u38 38),Z1273,Z1273⟩,⟨(R u36 Z2251 36),Z6062,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3264,(R Z6741 u40 40),Z3264,Z3264⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4736 u72 72) u87 87),(R Z7573 u108 108),(R Z483 u42 42)⟩,⟨(R Z1418 u20 20),(R (R Z5496 u87 87) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2540 113),(R Z6210 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z6844 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4906 u14 14) u87 87),(R Z7690 u40 40),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2799 86),Z6460,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3706,(R Z6985 u40 40),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4088 u38 38),Z7149,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5052,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u63 Z3127 63),(R (R Z6639 u40 40) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4434 u38 38),(R (R Z7278 u82 82) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1302,(R (R Z5184 u14 14) u120 120),Z1302,Z1302⟩,⟨(R Z2344 u110 110),(R Z6104 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3318,(R Z6762 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4759 u14 14) u38 38) u72 72),(R (R Z7613 u40 40) u108 108),(R u106 Z504 106)⟩,⟨Z1464,Z5519,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z6251,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3581,(R Z6875 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4957 u38 38) u87 87),(R (R Z7714 u40 40) u110 110),(R Z719 u110 110)⟩,⟨Z1808,(R (R Z5719 u38 38) u96 96),Z1808,Z1808⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6519 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3762,(R Z7016 u40 40),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4146 u14 14) u96 96),(R Z7192 u82 82),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R (R Z5101 u14 14) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2107 u42 42),Z5992,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3197,(R Z6678 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4520 u38 38) u96 96),(R Z7357 u108 108),(R u15 Z309 15)⟩,⟨Z1345,(R (R Z5428 u87 87) u120 120),Z1345,Z1345⟩,⟨Z2454,(R Z6142 u40 40),Z2454,Z2454⟩,⟨Z3392,Z6809,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z551 79),(R Z4813 u72 72),Z7643,(R u79 Z551 79)⟩,⟨Z1504,(R Z5555 u38 38),Z1504,Z1504⟩,⟨(R u84 Z2682 84),Z6318,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3617,Z6899,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z741 15),(R Z4976 u120 120),(R Z7748 u40 40),(R u15 Z741 15)⟩,⟨(R u36 Z1833 36),(R (R Z5747 u96 96) u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u122 Z2992 122),(R Z6551 u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3830,(R Z7047 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4326 u87 87) u96 96),(R Z7229 u82 82),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5125 u14 14),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2192,(R Z6014 u110 110),Z2192,Z2192⟩,⟨(R u63 Z3247 63),Z6720,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4678,Z7451,(R u1 Z426 1)⟩,⟨Z1389,(R Z5452 u87 87),Z1389,Z1389⟩,⟨(R u49 Z2521 49),(R Z6184 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3488,Z6826,Z3488,Z3488⟩⟩,⟨⟨Z588,(R (R Z4855 u72 72) u96 96),Z7665,Z588⟩,⟨Z1545,(R Z5585 u120 120),Z1545,Z1545⟩,⟨(R u113 Z2745 113),Z6418,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z6938,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),Z5000,(R Z7788 u108 108),(R u15 Z763 15)⟩,⟨Z1906,(R (R Z5808 u38 38) u120 120),Z1906,Z1906⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3880,Z7098,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u72 72),Z7125,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z5034,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1973,Z5858,Z1973,Z1973⟩,⟨(R Z3093 u58 58),(R Z6615 u110 110),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z213 1),Z4398,(R Z7255 u82 82),(R u1 Z213 1)⟩,⟨Z1285,(R (R (R Z5162 u14 14) u38 38) u120 120),Z1285,Z1285⟩,⟨Z2261,Z6070,Z2261,Z2261⟩,⟨(R u63 Z3268 63),(R Z6749 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z488,(R (R Z4742 u38 38) u72 72),(R Z7581 u40 40),Z488⟩,⟨(R u84 Z1429 84),(R Z5504 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2545 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,(R Z6849 u40 40),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4910 u14 14) u96 96),Z7695,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5652,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6473 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3732,Z6992,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4106,(R (R Z7163 u108 108) u110 110),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5056,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2028,(R Z5963 u82 82),Z2028,Z2028⟩,⟨(R u127 Z3151 127),(R Z6644 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4450,(R (R Z7284 u82 82) u108 108),(R u86 Z281 86)⟩,⟨Z1315,(R Z5189 u14 14),Z1315,Z1315⟩,⟨(R (R Z2372 u14 14) u38 38),Z6118,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨Z3324,Z6782,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4766 u14 14) u72 72),(R (R Z7623 u108 108) u110 110),(R u15 Z513 15)⟩,⟨Z1478,Z5528,Z1478,Z1478⟩,⟨(R u113 Z2622 113),Z6258,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,(R Z6884 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z723 u110 110),(R Z4962 u87 87),(R (R Z7723 u108 108) u110 110),(R Z723 u110 110)⟩,⟨(R Z1812 u100 100),(R (R Z5723 u38 38) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2929 49),Z6535,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3769,(R (R Z7027 u108 108) u110 110),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4158 u14 14),(R (R Z7197 u82 82) u108 108),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5106 u14 14) u38 38),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2113 106),Z5998,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u122 Z3208 122),(R Z6683 u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4538 u96 96),(R (R Z7378 u40 40) u108 108),(R (R Z349 u72 72) u87 87)⟩,⟨Z1355,(R (R Z5432 u87 87) u96 96),Z1355,Z1355⟩,⟨(R Z2479 u40 40),(R Z6150 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3399,(R Z6813 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z565,(R Z4820 u72 72),(R Z7647 u108 108),Z565⟩,⟨(R Z1522 u22 22),(R Z5563 u120 120),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2706 49),(R Z6335 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z6905 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z745 79),(R Z4980 u96 96),(R Z7752 u40 40),(R u79 Z745 79)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z5751 u96 96) u120 120),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u122 (R u106 Z3001 106) 122),Z6558,(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,⟨Z3858,(R Z7051 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z139,(R Z4350 u87 87),(R (R Z7233 u82 82) u108 108),Z139⟩,⟨Z1241,(R Z5134 u14 14),Z1241,Z1241⟩,⟨Z2214,Z6020,Z2214,Z2214⟩,⟨(R u127 Z3251 127),(R Z6724 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4688,(R Z7461 u40 40),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5458 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R Z6194 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z6831,Z3495,Z3495⟩⟩,⟨⟨Z602,(R (R Z4871 u38 38) u72 72),(R Z7670 u40 40),Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5599 u38 38) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2764,(R Z6432 u108 108),Z2764,Z2764⟩,⟨Z3668,Z6971,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z767 15),(R Z5006 u96 96),(R (R Z7799 u40 40) u110 110),(R u15 Z767 15)⟩,⟨Z1919,(R Z5812 u38 38),Z1919,Z1919⟩,⟨(R u63 Z3037 63),(R Z6584 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,Z7104,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u72 72),(R Z7130 u40 40),(R u65 Z23 65)⟩,⟨Z934,(R Z5044 u120 120),Z934,Z934⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R Z3097 u58 58),Z6620,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z227 65),Z4406,(R Z7263 u82 82),(R u65 Z227 65)⟩,⟨Z1289,(R Z5167 u14 14),Z1289,Z1289⟩,⟨Z2300,(R Z6084 u108 108),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z6754 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4747 u72 72),Z7588,(R u106 Z495 106)⟩,⟨Z1436,(R Z5508 u87 87),Z1436,Z1436⟩,⟨(R u113 Z2568 113),(R Z6223 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3560,(R Z6858 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z659 79),(R Z4917 u14 14),Z7702,(R u79 Z659 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5660 u96 96) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2846 127),Z6482,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,(R Z6997 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R Z7168 u110 110),(R u1 Z40 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z5091 u14 14) u87 87) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z5971,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3162 127),(R Z6656 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z291,(R Z4470 u96 96),(R Z7290 u82 82),Z291⟩,⟨(R u122 Z1321 122),(R Z5418 u87 87),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R Z6786 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7630,(R u15 Z524 15)⟩,⟨Z1491,(R Z5534 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R Z6274 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z6891,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z730 15),Z4966,Z7730,(R u15 Z730 15)⟩,⟨Z1817,(R Z5730 u96 96),Z1817,Z1817⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6540,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3811,(R Z7038 u82 82),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4174 u14 14),(R Z7215 u82 82),(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5111 u14 14),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2135,(R Z6003 u40 40),Z2135,Z2135⟩,⟨(R u122 Z3221 122),(R Z6696 u110 110),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4590 u38 38),Z7423,(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,(R Z5441 u87 87),Z1366,Z1366⟩,⟨(R (R Z2503 u108 108) u110 110),Z6158,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3418,Z6818,Z3418,Z3418⟩⟩,⟨⟨Z576,(R Z4824 u72 72),Z7652,Z576⟩,⟨(R u86 Z1531 86),Z5575,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2727 113),Z6404,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R Z6909 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),Z4986,(R Z7760 u108 108),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R Z5792 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6563,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,⟨Z3863,Z7070,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4358 u87 87) u120 120),(R Z7238 u82 82),(R u36 Z159 36)⟩,⟨Z1259,(R (R (R Z5139 u14 14) u38 38) u96 96),Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z6031,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),Z6729,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4710 u120 120),(R (R Z7470 u40 40) u110 110),(R u65 Z450 65)⟩,⟨Z1400,(R (R Z5462 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z6199 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z6835 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R Z613 u108 108),(R Z4877 u72 72),Z7676,(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6442,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3684,(R Z6975 u40 40),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z791 79),(R Z5010 u96 96),(R (R Z7818 u40 40) u108 108),(R u79 Z791 79)⟩,⟨Z1951,(R Z5816 u38 38),Z1951,Z1951⟩,⟨(R u127 Z3051 127),Z6592,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3939 u38 38),Z7109,(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3995 u72 72),Z7116,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5026 u38 38) u120 120),(R (R Z7827 u40 40) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1960,Z5828,Z1960,Z1960⟩,⟨(R u127 Z3063 127),(R Z6603 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z194,Z4371,(R Z7245 u82 82),Z194⟩,⟨Z1265,(R (R (R Z5145 u14 14) u96 96) u120 120),Z1265,Z1265⟩,⟨Z2248,Z6050,Z2248,Z2248⟩,⟨(R u127 Z3260 127),Z6738,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4726 u120 120),Z7568,(R Z480 u14 14)⟩,⟨Z1410,(R (R Z5479 u38 38) u87 87),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R (R Z6206 u40 40) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3522,(R Z6841 u40 40),Z3522,Z3522⟩⟩,⟨⟨Z618,(R Z4894 u72 72),(R Z7683 u110 110),Z618⟩,⟨(R Z1630 u24 24),(R Z5624 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2796,Z6454,Z2796,Z2796⟩,⟨Z3701,Z6980,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4074,(R Z7140 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5049,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2007,(R Z5927 u40 40),Z2007,Z2007⟩,⟨(R u122 Z3112 122),(R Z6632 u40 40),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u65 Z239 65),Z4418,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u65 Z239 65)⟩,⟨Z1296,(R Z5181 u14 14),Z1296,Z1296⟩,⟨Z2321,Z6094,Z2321,Z2321⟩,⟨(R u127 Z3296 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4754 u14 14) u72 72),Z7602,(R u106 Z501 106)⟩,⟨Z1454,Z5515,Z1454,Z1454⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6246,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3574,(R Z6870 u110 110),Z3574,Z3574⟩⟩,⟨⟨Z709,(R Z4953 u87 87),Z7709,Z709⟩,⟨(R u36 Z1770 36),(R Z5679 u38 38),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6503,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3759,Z7006,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4135 u14 14),(R Z7185 u82 82),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R (R Z5098 u14 14) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,Z5984,Z2096,Z2096⟩,⟨Z3175,(R (R Z6674 u108 108) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z302 15),Z4506,Z7343,(R u15 Z302 15)⟩,⟨(R Z1335 u82 82),(R Z5425 u87 87),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7639 u110 110),(R u79 Z544 79)⟩,⟨Z1499,(R Z5540 u96 96),Z1499,Z1499⟩,⟨Z2647,Z6310,Z2647,Z2647⟩,⟨Z3614,(R Z6896 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z736 15),Z4973,(R Z7741 u40 40),(R u15 Z736 15)⟩,⟨(R u36 Z1827 36),(R Z5741 u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2955 113),Z6547,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R Z7044 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4318 u87 87),(R Z7225 u82 82),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5116 u14 14) u96 96),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6010 u108 108),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3238 63),(R Z6714 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4638 u120 120),(R Z7446 u40 40),(R u1 Z415 1)⟩,⟨Z1381,(R Z5449 u87 87),Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z6170 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,Z6823,Z3464,Z3464⟩⟩,⟨⟨Z585,(R Z4836 u72 72),Z7661,Z585⟩,⟨Z1536,Z5582,Z1536,Z1536⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R Z6914 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z755 79),(R Z4991 u96 96),(R Z7779 u40 40),(R u79 Z755 79)⟩,⟨Z1900,(R Z5805 u38 38),Z1900,Z1900⟩,⟨(R u122 (R u106 Z3011 106) 122),(R Z6574 u40 40),(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,⟨Z3874,(R Z7078 u110 110),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4014 u38 38) u72 72),(R Z7121 u40 40),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5031,(R Z7846 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨Z3080,(R Z6610 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z201 1),(R Z4379 u96 96),(R (R Z7250 u40 40) u82 82),(R u1 Z201 1)⟩,⟨Z1280,(R (R Z5159 u14 14) u38 38),Z1280,Z1280⟩,⟨Z2252,Z6063,Z2252,Z2252⟩,⟨(R u63 Z3265 63),(R Z6743 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4737 u72 72),Z7575,(R (R Z484 u14 14) u42 42)⟩,⟨(R u84 Z1422 84),(R Z5497 u87 87),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2541,(R Z6212 u82 82),Z2541,Z2541⟩,⟨Z3540,Z6845,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z645 79),(R Z4907 u14 14),(R Z7692 u108 108),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2800 u120 120),Z6464,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3716,Z6986,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4090,(R (R Z7153 u40 40) u108 108),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5053,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2024,Z5959,Z2024,Z2024⟩,⟨(R u63 Z3128 63),(R (R Z6640 u40 40) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4436 u38 38),(R Z7280 u82 82),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1305,(R Z5185 u14 14),Z1305,Z1305⟩,⟨(R Z2345 u110 110),Z6106,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3320,Z6769,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4763 u14 14) u72 72),(R (R Z7614 u40 40) u110 110),(R u106 Z505 106)⟩,⟨Z1465,Z5520,Z1465,Z1465⟩,⟨(R u49 Z2609 49),Z6254,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3582,(R Z6876 u108 108),Z3582,Z3582⟩⟩,⟨⟨(R Z720 u110 110),(R Z4958 u87 87),(R Z7715 u40 40),(R Z720 u110 110)⟩,⟨Z1809,(R (R Z5720 u38 38) u96 96),Z1809,Z1809⟩,⟨Z2912,Z6522,Z2912,Z2912⟩,⟨Z3763,(R (R Z7017 u40 40) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4153 u14 14) u38 38),(R Z7194 u82 82),(R u65 Z66 65)⟩,⟨(R u86 Z1059 86),(R Z5102 u14 14),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2108 u42 42),Z5994,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3199 u58 58),(R Z6679 u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4522 u96 96),Z7359,(R u15 Z320 15)⟩,⟨Z1349,(R Z5429 u87 87),Z1349,Z1349⟩,⟨Z2466,(R Z6143 u40 40),Z2466,Z2466⟩,⟨Z3393,Z6810,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z555 79),(R Z4814 u72 72),Z7644,(R u79 Z555 79)⟩,⟨Z1507,(R (R Z5556 u38 38) u120 120),Z1507,Z1507⟩,⟨(R u84 Z2688 84),(R Z6323 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3618,(R Z6901 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z742 79),Z4977,(R (R Z7749 u40 40) u108 108),(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),(R Z5748 u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z6552 u108 108),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,⟨Z3831,(R (R Z7048 u82 82) u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4327 u87 87) u96 96),(R Z7230 u82 82),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5126 u14 14),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,(R Z6015 u110 110),Z2193,Z2193⟩,⟨(R u127 Z3248 127),Z6721,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4680,Z7453,(R u65 Z434 65)⟩,⟨Z1390,(R Z5453 u87 87),Z1390,Z1390⟩,⟨(R u49 Z2524 49),(R Z6186 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z6827,Z3489,Z3489⟩⟩,⟨⟨Z590,(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7667 u40 40),Z590⟩,⟨(R u86 Z1546 86),Z5586,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2750,(R Z6424 u40 40),Z2750,Z2750⟩,⟨Z3663,(R Z6964 u40 40),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z764 15),Z5001,(R Z7789 u108 108),(R u15 Z764 15)⟩,⟨Z1911,(R Z5809 u38 38),Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3881,Z7099,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u72 72),Z7126,(R u65 Z20 65)⟩,⟨(R Z888 u20 20),Z5035,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1974 u110 110),(R Z5860 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3094 u58 58),(R Z6616 u110 110),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z221 65),Z4400,(R (R Z7258 u40 40) u82 82),(R u65 Z221 65)⟩,⟨Z1286,(R (R Z5163 u14 14) u38 38),Z1286,Z1286⟩,⟨(R u36 Z2262 36),Z6078,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3269 63),(R Z6751 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4743 u72 72),(R Z7583 u108 108),(R u106 Z489 106)⟩,⟨Z1430,(R Z5505 u87 87),Z1430,Z1430⟩,⟨(R u49 Z2547 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3555,(R Z6851 u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4912 u14 14) u38 38),Z7697,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5654 u38 38) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6474 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,Z6993,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R Z7164 u108 108),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5088 u14 14) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,(R Z5964 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3152 127),(R Z6646 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z282,Z4454,(R (R Z7285 u82 82) u108 108),Z282⟩,⟨Z1317,(R (R Z5190 u14 14) u120 120),Z1317,Z1317⟩,⟨(R (R (R Z2373 u14 14) u38 38) u42 42),Z6120,(R (R (R Z2373 u14 14) u38 38) u42 42),(R (R (R Z2373 u14 14) u38 38) u42 42)⟩,⟨Z3325,Z6783,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4767 u14 14) u72 72),(R Z7624 u108 108),(R u15 Z517 15)⟩,⟨Z1479,(R Z5529 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2623 113),Z6260,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,Z6888,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4963 u87 87) u120 120),(R Z7724 u108 108),(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),(R (R Z5724 u38 38) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2930 49),Z6536,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3774,(R Z7028 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,(R Z4166 u14 14),(R (R Z7198 u82 82) u110 110),Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5107 u14 14),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2115 106),Z5999,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u122 Z3210 122),(R Z6684 u108 108),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4542 u96 96) u120 120),(R Z7390 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z5437 u87 87),Z1356,Z1356⟩,⟨Z2500,(R Z6152 u108 108),Z2500,Z2500⟩,⟨Z3412,(R Z6814 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z567,(R Z4821 u72 72),(R Z7648 u110 110),Z567⟩,⟨(R (R Z1524 u14 14) u22 22),Z5564,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u49 Z2707 49),Z6338,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R Z6906 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z746 79),(R Z4982 u38 38),(R Z7754 u108 108),(R u79 Z746 79)⟩,⟨Z1871,(R Z5752 u96 96),Z1871,Z1871⟩,⟨(R u122 Z3002 122),Z6559,(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3860,Z7058,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4353 u87 87),(R (R Z7234 u82 82) u110 110),Z141⟩,⟨Z1242,(R (R Z5135 u14 14) u120 120),Z1242,Z1242⟩,⟨Z2229,Z6022,Z2229,Z2229⟩,⟨(R u127 Z3252 127),(R Z6726 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4690,(R Z7463 u108 108),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5459 u87 87) u96 96),Z1395,Z1395⟩,⟨(R u113 Z2528 113),(R Z6195 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z6832 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z603,(R (R Z4872 u38 38) u72 72),(R Z7671 u40 40),Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),(R Z6436 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3670,Z6972,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z768 15),(R Z5007 u96 96),(R Z7809 u108 108),(R u15 Z768 15)⟩,⟨Z1920,(R Z5813 u38 38),Z1920,Z1920⟩,⟨(R u127 Z3045 127),(R Z6588 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3895 u72 72),Z7105,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u72 72),(R Z7132 u108 108),(R u65 Z24 65)⟩,⟨Z936,Z5045,Z936,Z936⟩,⟨(R Z2001 u40 40),(R Z5869 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z3099 122),Z6623,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4410 u120 120),(R (R Z7267 u82 82) u108 108),(R u65 Z232 65)⟩,⟨Z1290,(R Z5170 u14 14),Z1290,Z1290⟩,⟨Z2301,(R Z6086 u110 110),Z2301,Z2301⟩,⟨(R u63 Z3273 63),(R Z6755 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z496,(R (R Z4748 u72 72) u120 120),(R Z7590 u40 40),Z496⟩,⟨(R u84 Z1440 84),Z5509,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6224 u82 82),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3561,(R Z6859 u110 110),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4918 u14 14) u120 120),Z7703,(R u79 Z660 79)⟩,⟨(R u106 Z1755 106),(R Z5661 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2849 127),Z6483,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3747,Z6998,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4118,Z7170,(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z5093 u14 14) u38 38) u87 87),Z1023,Z1023⟩,⟨(R (R Z2080 u72 72) u120 120),Z5978,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3163 127),(R Z6659 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4478 u38 38),Z7321,(R u86 Z292 86)⟩,⟨(R u122 Z1324 122),(R Z5419 u87 87),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z6788 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4804 u38 38) u72 72) u87 87),Z7633,(R u15 Z530 15)⟩,⟨Z1494,(R Z5536 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R Z6275 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3598,Z6892,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z731 15),Z4967,(R Z7734 u40 40),(R u15 Z731 15)⟩,⟨(R u36 Z1820 36),(R Z5731 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6541 u40 40),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3813,(R Z7040 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4176 u14 14),(R Z7216 u82 82),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5112 u14 14) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6004 u40 40),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R Z3227 u110 110),Z6702,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z406,(R Z4598 u38 38),Z7424,Z406⟩,⟨Z1369,(R Z5442 u87 87),Z1369,Z1369⟩,⟨(R Z2505 u108 108),Z6159,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3420,Z6819,Z3420,Z3420⟩⟩,⟨⟨Z577,(R Z4825 u72 72),(R Z7653 u40 40),Z577⟩,⟨Z1532,Z5576,Z1532,Z1532⟩,⟨(R u113 Z2731 113),Z6406,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R (R Z6910 u40 40) u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z750 79),Z4987,(R Z7761 u108 108),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R Z5795 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u122 Z3006 122),Z6564,(R u122 Z3006 122),(R u122 Z3006 122)⟩,⟨Z3864,Z7071,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4361 u87 87),(R Z7240 u82 82),(R Z162 u20 20)⟩,⟨Z1260,(R (R Z5140 u14 14) u96 96),Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z6034 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z6731 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4714,(R Z7471 u40 40),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5463 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R Z6200 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,Z6836,Z3505,Z3505⟩⟩,⟨⟨(R Z614 u108 108),(R Z4878 u72 72),(R (R Z7678 u108 108) u110 110),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6444,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3686,Z6976,Z3686,Z3686⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5011 u96 96),(R (R Z7819 u40 40) u110 110),(R (R Z810 u72 72) u96 96)⟩,⟨Z1953,Z5823,Z1953,Z1953⟩,⟨(R u127 Z3056 127),Z6594,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3963 u120 120),Z7110,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u72 72),Z7118,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5027 u38 38),(R Z7830 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1962,(R Z5829 u120 120),Z1962,Z1962⟩,⟨Z3068,(R Z6604 u40 40),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R Z7246 u82 82),(R u1 Z195 1)⟩,⟨Z1267,(R (R Z5146 u14 14) u96 96),Z1267,Z1267⟩,⟨Z2249,Z6054,Z2249,Z2249⟩,⟨(R u127 Z3261 127),Z6739,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4730,Z7570,(R (R Z481 u14 14) u42 42)⟩,⟨Z1413,(R (R Z5480 u38 38) u87 87),Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z6842,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z630 15),(R Z4899 u72 72),Z7685,(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),Z5627,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u86 Z2797 86),Z6455,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3703,Z6982,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4078 u96 96),Z7142,(R u65 Z29 65)⟩,⟨(R Z969 u87 87),Z5050,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2009,Z5942,Z2009,Z2009⟩,⟨(R Z3122 u108 108),(R (R Z6635 u40 40) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z244,Z4422,(R (R Z7275 u40 40) u82 82),Z244⟩,⟨Z1299,(R Z5182 u14 14),Z1299,Z1299⟩,⟨(R Z2342 u110 110),(R Z6102 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6760 u82 82) u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z502,(R (R Z4756 u14 14) u72 72),(R Z7607 u108 108),Z502⟩,⟨Z1455,Z5517,Z1455,Z1455⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3575,Z6871,Z3575,Z3575⟩⟩,⟨⟨Z714,(R Z4954 u87 87),(R Z7712 u40 40),Z714⟩,⟨Z1783,(R Z5699 u120 120),Z1783,Z1783⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6514 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3760,Z7007,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4138 u14 14),(R Z7190 u82 82),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5099 u14 14) u87 87) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),Z5990,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3177,(R (R Z6675 u108 108) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z305 15),Z4510,(R Z7349 u110 110),(R u15 Z305 15)⟩,⟨Z1341,(R Z5426 u87 87),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,Z6807,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4811 u72 72) u87 87),Z7640,(R u79 Z545 79)⟩,⟨Z1500,(R Z5541 u96 96),Z1500,Z1500⟩,⟨(R u36 Z2664 36),Z6311,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,(R Z6897 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z737 15),Z4974,(R Z7743 u108 108),(R u15 Z737 15)⟩,⟨(R u36 Z1828 36),(R Z5742 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2956 113),Z6548,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R Z7045 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4322 u87 87),(R Z7227 u82 82),(R u65 Z118 65)⟩,⟨Z1142,(R (R Z5118 u14 14) u38 38),Z1142,Z1142⟩,⟨Z2189,(R Z6011 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3241 63),Z6718,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4674,(R Z7448 u108 108),(R u1 Z420 1)⟩,⟨Z1382,(R Z5450 u87 87),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z6174 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,(R Z6824 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z586,(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z7662 u108 108),Z586⟩,⟨(R u86 Z1543 86),Z5583,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2743 113),Z6414,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3658,(R Z6915 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z757 79),(R Z4993 u38 38),(R Z7782 u108 108),(R u79 Z757 79)⟩,⟨Z1901,(R Z5806 u38 38),Z1901,Z1901⟩,⟨(R u122 Z3013 122),(R Z6575 u40 40),(R u122 Z3013 122),(R u122 Z3013 122)⟩,⟨Z3875,Z7079,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4016 u38 38) u72 72),(R Z7123 u108 108),(R u1 Z14 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z5032,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1971 u110 110),Z5855,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3091,(R Z6611 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z206 1),(R Z4386 u38 38),(R (R Z7252 u82 82) u108 108),(R u1 Z206 1)⟩,⟨Z1282,(R (R Z5160 u14 14) u38 38),Z1282,Z1282⟩,⟨(R u36 Z2259 36),Z6066,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3266 63),Z6745,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z4738 u72 72),Z7576,(R (R Z485 u14 14) u42 42)⟩,⟨Z1423,(R Z5501 u87 87),Z1423,Z1423⟩,⟨(R u49 Z2542 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,Z6846,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z646 79),(R Z4908 u14 14),(R Z7693 u110 110),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5648,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z6466 u40 40),Z2806,Z2806⟩,⟨Z3719,(R Z6987 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4098,(R (R Z7154 u40 40) u110 110),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R Z5054 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2025,Z5960,Z2025,Z2025⟩,⟨(R u63 Z3137 63),(R Z6642 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z4439,(R Z7281 u82 82),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R Z1310 u58 58),(R (R Z5187 u14 14) u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨Z3321,(R Z6774 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z506,(R (R Z4764 u14 14) u72 72),(R Z7615 u40 40),Z506⟩,⟨Z1470,(R Z5521 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,(R Z6878 u110 110),Z3585,Z3585⟩⟩,⟨⟨(R Z721 u110 110),(R Z4960 u87 87),(R Z7718 u108 108),(R Z721 u110 110)⟩,⟨Z1810,(R (R Z5721 u38 38) u96 96),Z1810,Z1810⟩,⟨(R u49 Z2926 49),Z6524,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3764,(R Z7019 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u14 14) u38 38),(R (R Z7195 u40 40) u82 82),(R u65 Z68 65)⟩,⟨Z1069,(R Z5103 u14 14),Z1069,Z1069⟩,⟨(R u106 Z2110 106),Z5995,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3200 u58 58),(R Z6680 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4530 u96 96),(R Z7365 u108 108),(R u79 Z341 79)⟩,⟨Z1350,(R Z5430 u87 87),Z1350,Z1350⟩,⟨Z2467,(R Z6144 u40 40),Z2467,Z2467⟩,⟨Z3395,(R Z6811 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4815 u72 72) u96 96),(R Z7645 u40 40),(R u79 Z556 79)⟩,⟨Z1513,(R Z5557 u38 38),Z1513,Z1513⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6330 u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3619,(R Z6902 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z743 79),Z4978,(R (R Z7750 u40 40) u110 110),(R u79 Z743 79)⟩,⟨(R u36 Z1838 36),(R Z5749 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u122 Z2995 122),(R Z6555 u110 110),(R u122 Z2995 122),(R u122 Z2995 122)⟩,⟨Z3832,(R (R Z7049 u82 82) u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4334 u38 38) u87 87),(R (R Z7231 u40 40) u82 82),(R u65 Z129 65)⟩,⟨Z1235,(R (R Z5127 u14 14) u96 96),Z1235,Z1235⟩,⟨Z2197,Z6018,Z2197,Z2197⟩,⟨(R u127 Z3249 127),Z6722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4682 u120 120),(R Z7456 u108 108),(R u65 Z437 65)⟩,⟨Z1392,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z6190 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z6829,Z3491,Z3491⟩⟩,⟨⟨Z591,(R (R Z4857 u72 72) u96 96),(R (R Z7668 u40 40) u108 108),Z591⟩,⟨(R Z1549 u96 96),(R Z5587 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2753,Z6426,Z2753,Z2753⟩,⟨Z3665,(R Z6966 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5003 u38 38) u96 96),Z7794,(R u15 Z765 15)⟩,⟨Z1913,(R Z5810 u38 38),Z1913,Z1913⟩,⟨(R u63 Z3030 63),(R Z6582 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3884,(R Z7100 u40 40),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4034 u72 72),Z7128,(R u65 Z21 65)⟩,⟨(R Z889 u22 22),Z5042,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1975 u110 110),Z5862,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3095 u58 58),Z6618,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z225 65),Z4402,(R (R Z7260 u82 82) u108 108),(R u65 Z225 65)⟩,⟨Z1287,(R (R Z5164 u14 14) u38 38),Z1287,Z1287⟩,⟨(R Z2265 u42 42),Z6079,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3270 63),(R Z6752 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z491,(R Z4745 u72 72),(R Z7584 u110 110),Z491⟩,⟨(R u84 Z1434 84),(R (R Z5506 u87 87) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2548 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,Z6853,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z657 79),(R Z4915 u14 14),(R Z7698 u40 40),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5658 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2821 63),(R Z6475 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3742,(R Z6994 u40 40),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4110 u120 120),(R Z7165 u108 108),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5089 u14 14) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2058,Z5966,Z2058,Z2058⟩,⟨(R u127 Z3153 127),(R Z6647 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4458 u120 120),(R (R Z7287 u82 82) u110 110),(R u86 Z283 86)⟩,⟨(R u122 Z1318 122),(R (R Z5191 u14 14) u120 120),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z6126,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨Z3326,Z6784,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4799 u72 72) u87 87),(R Z7625 u108 108),(R u15 Z518 15)⟩,⟨Z1480,Z5530,Z1480,Z1480⟩,⟨(R u113 Z2624 113),Z6262,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3594,Z6889,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z727 15),(R Z4964 u87 87),(R Z7725 u108 108),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z5726 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2932 49),Z6538,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R Z7029 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u14 14),(R Z7199 u82 82),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5109 u14 14),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2116 106),Z6000,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u122 Z3214 122),(R Z6692 u110 110),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4546 u96 96),Z7412,(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R Z5439 u87 87),Z1361,Z1361⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6155 u110 110),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3415,Z6815,Z3415,Z3415⟩⟩,⟨⟨Z569,(R Z4822 u72 72),Z7649,Z569⟩,⟨(R (R Z1525 u14 14) u22 22),Z5565,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u49 Z2718 49),Z6342,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3637,(R Z6907 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z747 79),Z4983,Z7756,(R u79 Z747 79)⟩,⟨Z1886,(R Z5790 u38 38),Z1886,Z1886⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6560,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,⟨Z3861,Z7060,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z146,(R Z4354 u87 87),(R Z7235 u82 82),Z146⟩,⟨Z1256,(R Z5136 u14 14),Z1256,Z1256⟩,⟨Z2235,Z6023,Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R Z6727 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4694,Z7466,(R u65 Z447 65)⟩,⟨Z1397,(R (R Z5460 u87 87) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2529 113),(R Z6196 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z6833,Z3498,Z3498⟩⟩,⟨⟨Z605,(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z7673 u108 108),Z605⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6438,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3680,Z6973,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z785 79),(R Z5008 u96 96),(R Z7810 u108 108),(R u79 Z785 79)⟩,⟨Z1922,(R (R Z5814 u38 38) u120 120),Z1922,Z1922⟩,⟨(R u127 Z3049 127),Z6590,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3923,Z7107,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u87 87),(R Z7133 u110 110),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5046,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),Z5871,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3101 122),Z6624,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4411 u120 120),(R Z7269 u82 82),(R u65 Z233 65)⟩,⟨Z1291,(R Z5178 u14 14),Z1291,Z1291⟩,⟨Z2302,(R Z6087 u110 110),Z2302,Z2302⟩,⟨(R u63 Z3274 63),(R Z6756 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z497,(R Z4749 u72 72),(R Z7592 u108 108),Z497⟩,⟨(R Z1443 u96 96),(R Z5510 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2570 113),(R Z6226 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3563,Z6860,Z3563,Z3563⟩⟩,⟨⟨Z702,(R Z4919 u14 14),(R Z7705 u40 40),Z702⟩,⟨(R u106 Z1756 106),(R Z5675 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6484,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3749,Z6999,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4130 u14 14) u87 87),(R Z7176 u82 82),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5094 u14 14) u87 87),Z1038,Z1038⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5979,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3164 127),(R Z6660 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4490,Z7332,(R u86 Z293 86)⟩,⟨(R u122 Z1327 122),(R (R Z5420 u87 87) u96 96),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,(R Z6789 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4805 u72 72) u87 87),Z7634,(R u15 Z531 15)⟩,⟨Z1495,(R Z5537 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R Z6276 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z6893,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z732 15),(R Z4968 u96 96),(R Z7736 u108 108),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z5738 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6543 u40 40),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3816,(R Z7041 u82 82),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4178 u14 14) u120 120),(R (R Z7220 u40 40) u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5113 u14 14),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2171 106),Z6006,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3233 63),Z6703,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4610 u38 38) u120 120),Z7426,(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5443 u87 87) u96 96),Z1370,Z1370⟩,⟨(R u49 Z2510 49),Z6160,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,Z6820,Z3434,Z3434⟩⟩,⟨⟨Z579,(R (R Z4827 u72 72) u96 96),(R Z7655 u108 108),Z579⟩,⟨Z1533,(R Z5578 u120 120),Z1533,Z1533⟩,⟨(R u113 Z2732 113),Z6407,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z6911 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z751 79),(R Z4988 u120 120),Z7766,(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),(R Z5802 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u106 Z3007 106) 122),Z6570,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,⟨Z3866,Z7072,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4363 u87 87),(R (R Z7241 u40 40) u82 82),(R u84 Z175 84)⟩,⟨Z1261,(R (R Z5142 u14 14) u96 96),Z1261,Z1261⟩,⟨(R Z2240 u108 108),(R Z6035 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),Z6735,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,Z4716,(R Z7480 u108 108),Z455⟩,⟨Z1404,(R (R Z5476 u38 38) u87 87),Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R Z6202 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,Z6837,Z3506,Z3506⟩⟩,⟨⟨(R Z615 u108 108),(R Z4890 u72 72),(R Z7679 u108 108),(R Z615 u108 108)⟩,⟨(R Z1627 u24 24),(R Z5620 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2787,Z6450,Z2787,Z2787⟩,⟨Z3688,(R Z6977 u108 108),Z3688,Z3688⟩⟩,⟨⟨Z811,(R Z5023 u38 38),(R (R (R Z7823 u40 40) u108 108) u110 110),Z811⟩,⟨Z1954,Z5824,Z1954,Z1954⟩,⟨(R u127 Z3057 127),Z6595,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3974 u72 72),(R Z7111 u40 40),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32558 ok32558)
