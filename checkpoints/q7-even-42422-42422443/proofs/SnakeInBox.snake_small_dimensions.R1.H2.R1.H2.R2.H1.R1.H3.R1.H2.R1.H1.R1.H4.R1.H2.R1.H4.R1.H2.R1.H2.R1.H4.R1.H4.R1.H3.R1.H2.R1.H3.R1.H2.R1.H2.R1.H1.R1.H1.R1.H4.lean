import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 1044936275599753272) (lf 57349)) (node (lf 16174817455) (lf 864776895999770652) (lf 16174817455) (lf 16174817455)) (node (lf 51132995625029) (lf 138550679928886) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159669) (lf 134155384815676) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887652997286160605188) (lf 3391869) (lf 9003056058540317540434) (lf 9887652997286160605188)) (node (lf 66524279136309) (lf 1008906378532012072) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 113263120072776) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 129755190755416) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 14631329882) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 819749695819005996) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 107764958093380) (lf 2007269) (lf 2007269)) (node (lf 8658067553) (lf 1044909887320686600) (lf 8658067553) (lf 8658067553))) (node (node (lf 1867948) (lf 8265042144118633463824) (lf 1867948) (lf 1867948)) (node (lf 128106595147913) (lf 9298059828740921819182) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314407980) (lf 1098983323579875366) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244331) (lf 1062940778773020710) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3277149) (lf 1044943972181000252) (lf 872488965)) (node (lf 63225878437907) (lf 119857237147676) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 9150449853951027707962) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 1062957271447494724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 18143082815497) (lf 927848735286345744) (lf 18143082815497) (lf 18143082815497)) (node (lf 12953526453) (lf 1116998268757737512) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 8043744296414825070664) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 1099008059235991647) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1080987068958376032) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 101159096745996) (lf 17248952513) (lf 17248952513))) (node (node (lf 126456052375686) (lf 85767544438812) (lf 126456052375686) (lf 126456052375686)) (node (lf 1053962173196812426) (lf 9297978767246163886132) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 1062954526829281322) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 8560172049193664806954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 1099005860212703292) (lf 13355901063)) (node (lf 33538930286643) (lf 819749693805658152) (lf 33538930286643) (lf 33538930286643)) (node (lf 103972048137830297584173128) (lf 9150548933142830039098) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 1728659) (lf 109964249595944) (lf 1728659) (lf 1728659)) (node (lf 1126004372998078618) (lf 16643981352) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564941984) (lf 14362001492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 765686707470549000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 837748699420753936) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 138550008840236) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205353373736) (lf 6375833612) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293449) (lf 1044942872669356044) (lf 3293449) (lf 3293449))) (node (node (lf 129204361732267) (lf 9297933718055750565916) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079631) (lf 7896107282434980642868) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440961) (lf 1098976173398392882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3195253) (lf 9003056050843736145988) (lf 2885787659)) (node (lf 2007221) (lf 11677319208) (lf 2007221) (lf 2007221)) (node (lf 138003542139035) (lf 123158187999296) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 1099000918181838922) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237127) (lf 1080971125033140276) (lf 1237127) (lf 1237127)) (node (lf 68723839311917) (lf 7379481350381815316524) (lf 68723839311917) (lf 68723839311917)) (node (lf 1089999768121016514) (lf 1008919572671791182) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105583) (lf 9002839845076273135624) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 810727103401459728) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 134148203995148) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 9002812839971183280166) (lf 3522845) (lf 3522845))) (node (node (lf 15906218155) (lf 7084369465202851627036) (lf 15906218155) (lf 15906218155)) (node (lf 63228026216531) (lf 9297996782744185028662) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1062950674377728056) (lf 7852679219) (lf 7852679219)) (node (lf 3342663) (lf 1098979471933276216) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 9003002001051137835064) (lf 548869)) (node (lf 16174653585) (lf 9150449837458353291292) (lf 16174653585) (lf 16174653585)) (node (lf 64327672078421) (lf 1135007169977679926) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306044981) (lf 909834883244310596) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5301739535) (lf 3539325) (lf 1062977062656868440) (lf 5301739535)) (node (lf 35737953542185) (lf 900822184887795752) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492374438441861204) (lf 123158724870216) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255135803) (lf 134148203995224) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 16644595832) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 7084387488397454164012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 860285394489851912) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 9003056017858387312648) (lf 8658034753) (lf 8658034753))) (node (node (lf 30239724216359) (lf 123154966773776) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 131953073193006) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 105014769451050) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359023) (lf 828755793951522858) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 990907372917112892) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 138548935098396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 8043681238323460374586) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982863540) (lf 1099000917779185732) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 85766403588124) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1116998273120780468) (lf 963880277192015912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843423) (lf 8265123239698251857992) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 74770817318920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 702640709391581200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7896107278036934131756) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1062924286098661384) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 1062950674377408524) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241161) (lf 1116978477548240924) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 837768492375031860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 1099000916034355242) (lf 16175194343) (lf 16175194343)) (node (lf 3178809) (lf 1062942977796276266) (lf 3178809) (lf 3178809)))) (node (node (node (lf 22541129293831) (lf 3260781) (lf 8707755023276515573828) (lf 22541129293831)) (node (lf 1387141674337476658) (lf 11543085096) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 12691900407449987481672) (lf 9298239979323086733370) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 123158389325864) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 117653516222504) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 16643981396) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 8560054936911655288840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564827) (lf 79170474672144) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 963864884029325356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 122608700391436) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 115454627168268) (lf 3293453) (lf 3293453))) (node (node (lf 837765199746654346) (lf 6715425576528734748700) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101141137) (lf 113261777895476) (lf 15101141137) (lf 15101141137)) (node (lf 132507192107241) (lf 1004410481391730744) (lf 132507192107241) (lf 132507192107241)) (node (lf 3547567) (lf 9002902918560800620594) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 3252619) (lf 1062958370959065158) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 837768490630152232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 927847081992372288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 1004423677276291154) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 6715425585324827770924) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 1008926169741606996) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 74772696760328) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 9297978747454954586128) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964745) (lf 100067235512366) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079))) (node (node (lf 61026049810471) (lf 9150404801462079504412) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 8265006136212335362102) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 1099000916973879352) (lf 16577896691) (lf 16577896691)) (node (lf 3162443) (lf 882806687940509752) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 891820483057057852) (lf 77978150488493595035746308)) (node (lf 131953073684624) (lf 8043681221830785957916) (lf 131953073684624) (lf 131953073684624)) (node (lf 1761367) (lf 9298239977124063477814) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 107758515585092) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 3441023) (lf 9003074085033454960744) (lf 11745239183)) (node (lf 11511308765289750364200) (lf 1008908577555300392) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 139103322218653) (lf 927851480038883400) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 1099000919389798492) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 117660831105108) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 8264979109117012951084) (lf 12953526433) (lf 12953526433)) (node (lf 7986798631) (lf 882780300131205128) (lf 7986798631) (lf 7986798631)) (node (lf 17249050873) (lf 1044926379994693644) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540203047) (lf 9298275985030361579536) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 9298086850338686091310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 1004410480452206634) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522863) (lf 8707691958588081111082) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 120952453791804) (lf 4765048839)) (node (lf 102816619585683) (lf 1134992876326518812) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 12482936890) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 108864469663814) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 13087506460) (lf 1319057) (lf 1319057)) (node (lf 67624059232299) (lf 1117002666804314152) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 1044909887320064008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 7379400270195359711248) (lf 270351) (lf 270351)) (node (lf 97926681115941660810297348) (lf 9298059827641410191404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 122606686879756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 115454224334860) (lf 3293443) (lf 3293443))) (node (node (lf 10920940896786378440712) (lf 7084324429206577840156) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893197967) (lf 7379562419573154644020) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 1004410480989077554) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 828760193877082162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 8707809066472044118084) (lf 9740205138888510980100)) (node (lf 12416622771) (lf 1008900880973791272) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961290) (lf 7896107289032050409536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440393833) (lf 122609103208522) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147990675) (lf 13087637548) (lf 12147990675) (lf 12147990675)) (node (lf 68723570860085) (lf 138546787287080) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 123159932829786) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 9002812823478508863496) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 1116971880478474256) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 6376062988) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440913) (lf 129749620555788) (lf 3440913) (lf 3440913))) (node (node (lf 1053944579064422538) (lf 98966515908636) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123159128375440) (lf 131953475846196) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175177961) (lf 101160975851576) (lf 16175177961) (lf 16175177961)) (node (lf 3260741) (lf 9003056040948131495986) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624500363) (lf 3449251) (lf 1062960569982320714) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 98961684070440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1135012667535818816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 1062972121699680338) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237129) (lf 12885426211) (lf 1237129) (lf 1237129)) (node (lf 532543) (lf 98967589650476) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1117024657037197396) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 882780299661443080) (lf 2023647) (lf 2023647))) (node (node (lf 12953329809) (lf 7379562399781945344016) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 9297996778346138517550) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 1004413778718703654) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 891803990382575654) (lf 3309863) (lf 3309863))) (node (node (lf 11745452199) (lf 837755298235498524) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 900819986669961270) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 108864469516348) (lf 16577880275) (lf 16577880275)) (node (lf 3342667) (lf 9002893914660080746552) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1044942872669356092) (lf 1204363)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 7600923351756606799930) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641320629) (lf 1044942878508122180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706439) (lf 109964249595939) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297269) (lf 927847081589604392) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232520860) (lf 1008916274136907848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 1099005865245966440) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 828760191729549324) (lf 17249018097) (lf 17249018097))) (node (node (lf 100617059360903) (lf 837755296490520604) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 100067638165556) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 105014769680426) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 1044928579018129450) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 1044956066809086012) (lf 13355786375)) (node (lf 1089971177462849682) (lf 9150666010240467468316) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53332287332425) (lf 131953878499386) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 107214463729704) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 14362001448) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 123159127523406) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 747672310840082440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357748953282) (lf 119858310889516) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129453998121) (lf 122607492284428) (lf 62129453998121) (lf 62129453998121)) (node (lf 3383707) (lf 134148203708428) (lf 3383707) (lf 3383707))) (node (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 8855301945472603127860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1044940128856637490) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3326269) (lf 882803388063383602) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13490004103) (lf 3482023) (lf 1062957271447437380) (lf 13490004103)) (node (lf 16443154611) (lf 819750793317302312) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139091) (lf 113262583201856) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 1044957722653294666) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 12080021539) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977645) (lf 1080987063388209192) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 138553498501216) (lf 1990887) (lf 1990887)) (node (lf 909375) (lf 828737104132898824) (lf 909375) (lf 909375))) (node (node (lf 2214830097) (lf 8264916043329066860560) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 9150593961442522431532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 129755190755340) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 6789167522324991524902) (lf 3375389) (lf 3375389))) (node (node (lf 59926403964941) (lf 8043591149838238384156) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429357200) (lf 1008905279020630068) (lf 131956429357200) (lf 131956429357200)) (node (lf 1974505) (lf 990893079467360312) (lf 1974505) (lf 1974505)) (node (lf 3211591) (lf 101160975827000) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 1044950569250914386) (lf 24740957921293)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 9150593972437638709312) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 127556167467096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1515657) (lf 13826023502) (lf 1515657) (lf 1515657)) (node (lf 1581247) (lf 9297969755648862617644) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 891787498916200456) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 109962840309806) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 1044940128051331110) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457321) (lf 1044926379994873894) (lf 3457321) (lf 3457321))) (node (node (lf 8781505959233624260750) (lf 9297996768450533867548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 12214501430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 127556167467068) (lf 16309182643) (lf 16309182643)) (node (lf 3490127) (lf 945857082723811384) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 1062950674377670712) (lf 90117)) (node (lf 16174669969) (lf 7896071240443822080028) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 9298086854736732602422) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 891820491177246788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 3416479) (lf 9003074072938827055186) (lf 1171471)) (node (lf 35737953558569) (lf 1116992771199516712) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 13422461000) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 129749620613208) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 15033983072) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010401) (lf 8264961094718503436332) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876165) (lf 12818571352) (lf 1876165) (lf 1876165)) (node (lf 8658067521) (lf 1062924286098604040) (lf 8658067521) (lf 8658067521))) (node (node (lf 1867956) (lf 9150485859658302554128) (lf 1867956) (lf 1867956)) (node (lf 15638012101) (lf 113261375242286) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 1098969576328912934) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260715) (lf 8707908129171172032550) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1098987168514752572) (lf 4630585349)) (node (lf 92484965266054652776169490) (lf 123155772080156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 9298023806540972556346) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1062972120760156228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136902151184565) (lf 1135012667535654952) (lf 136902151184565) (lf 136902151184565)) (node (lf 778331) (lf 8265105225299742343240) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 1099008066416705644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 109962706092076) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1044940126038065160) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 882806686598234124) (lf 17248821441) (lf 17248821441))) (node (node (lf 1035927981531652230) (lf 963856087935942684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 7084387492795500675124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 1062972119015325738) (lf 7449960495) (lf 7449960495)) (node (lf 3424567) (lf 9002893906963499352106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 1099008059235991612) (lf 13356032135)) (node (lf 64325255864371) (lf 837764092583575592) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438565960) (lf 9150566947541339553850) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 327715) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 16912449576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 14630469716) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 7231889363602151653384) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826977) (lf 864770297587630096) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 927836086876094508) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803303) (lf 14965768204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 1098986069003108364) (lf 3326217) (lf 3326217))) (node (node (lf 102815948431499) (lf 6641611578635998052380) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101190289) (lf 8265042163909842763828) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723052) (lf 105015708975160) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 882803389405626418) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 9003074065242245660740) (lf 5033271307)) (node (lf 1499191) (lf 1008901980485435432) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 131954281152576) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950812216) (lf 115461539430482) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1499287) (lf 13087719478) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 783720898799976492) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 981902372551442516) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 882780298319200264) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 9297969740255699828752) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 98967723868206) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 134155384815628) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 828753594928267302) (lf 3359007) (lf 3359007))) (node (node (lf 1941677) (lf 7379517370382741323804) (lf 1941677) (lf 1941677)) (node (lf 50033618214931) (lf 7379562420672666271798) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1062972119954849848) (lf 7986896947) (lf 7986896947)) (node (lf 3375433) (lf 7305793459875714990136) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 8707908139066776682552) (lf 90119)) (node (lf 16174817425) (lf 9298023790048298139676) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610181) (lf 9150548930943806783542) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 1004413780731969604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 3359103) (lf 1099005860212703320) (lf 5301985295)) (node (lf 66524816023605) (lf 12482723880) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 131954818023496) (lf 139103322218715) (lf 139103322218715)) (node (lf 114248065300118170422165562) (lf 134155384815704) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 7379535393577343860780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 860288693024784392) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 828753594659684364) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239321546759) (lf 136349106503696) (lf 30239321546759) (lf 30239321546759)) (node (lf 1044945627757707400) (lf 136351119769646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091621) (lf 122606955495466) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440943) (lf 7231952432688632627242) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 1044950569250865212) (lf 2617319431)) (node (lf 102816619602099) (lf 9298086840443081441308) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 9150485882748046737466) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117027414004498612) (lf 909835982755938374) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956873) (lf 107212853018652) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 981894675969933352) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 9150566955237920948296) (lf 1827035) (lf 1827035)) (node (lf 68727329366077) (lf 882780298318807048) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832345243) (lf 6641530507245635469328) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1062972116733624328) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 1098979471933243404) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999369) (lf 1134992876326158364) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339913230) (lf 8264979113515059462196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 860288695843356722) (lf 16175194319) (lf 16175194319)) (node (lf 3309881) (lf 9003074050948594499626) (lf 3309881) (lf 3309881)))) (node (node (node (lf 22541129293829) (lf 3309933) (lf 909834882774548548) (lf 22541129293829)) (node (lf 11363716799950966136882) (lf 927836086473162792) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 131954482479144) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 123151745450024) (lf 35738222026781) (lf 35738222026781)) (node (lf 942147) (lf 16912449620) (lf 942147) (lf 942147)) (node (lf 1139548161054703836) (lf 801715504489578504) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826971) (lf 963849490866176016) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1008900880974118956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 122608834625548) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326221) (lf 1098993765584617484) (lf 3326221) (lf 3326221))) (node (node (lf 1053944579064430763) (lf 6862999529118679597084) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174882961) (lf 12080283700) (lf 16174882961) (lf 16174882961)) (node (lf 16175194345) (lf 891817741928415288) (lf 16175194345) (lf 16175194345)) (node (lf 3178821) (lf 9002920932959310135346) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624270987) (lf 3375481) (lf 8707908146763358076998) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 864790088797028392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9298086860234290741312) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 1044950569250971730) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 107214866645050) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 6862999537914772619308) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1117012562409111636) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 1044909887320457224) (lf 2056415) (lf 2056415))) (node (node (lf 1319057) (lf 7084387473004291375120) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 9297978763947629002798) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 105014501015590) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 8707691956389057855526) (lf 3162407) (lf 3162407))) (node (node (lf 11142328850567594852390) (lf 7084387479601361141788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 9150449851752004452406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 107764957872188) (lf 16846332147) (lf 16846332147)) (node (lf 3244363) (lf 8117450199120411656248) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 945863679390810172) (lf 1138823)) (node (lf 1080969475363537040) (lf 8265042150715703230492) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 48934106587207) (lf 9298276005921082507318) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 122608700555332) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242388008) (lf 1135009369000722472) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138553499295962) (lf 8265069196502723313736) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980598971) (lf 1062977068226936936) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 123158389325908) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 9150422824656682041388) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 891817738707189768) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 828755793682972684) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628003266567) (lf 774704900767809564) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328513094792527882) (lf 1008901980485746734) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080994218402152620) (lf 891817740988891178) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162419) (lf 882798990016872490) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 127550328864828) (lf 9597689991)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348809) (lf 117660227125306) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 108858027212870) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 107212853379100) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 1135017065582231592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695256) (lf 9298276015816687157320) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672658288700) (lf 6272640657369000624136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 85771570872336) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 113261241024556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738601) (lf 105014769303564) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 5906071564) (lf 3318163) (lf 3318163))) (node (node (lf 1333122668064743432) (lf 7379472334386467536924) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16040714439) (lf 105565196386356) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 891817741525762098) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 8560118010396182773810) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 9002956971651933814852) (lf 79791760605864921497911300)) (node (lf 12416622771) (lf 1080958476085461032) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 8265042170506912530496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295513) (lf 1004423676739420234) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1482909) (lf 13087653934) (lf 1482909) (lf 1482909)) (node (lf 33539064438813) (lf 1008923970718318632) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 131956025983066) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 828737102253850632) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 1134986279256391696) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 9150548925446248644652) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 14965997580) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457297) (lf 134148203937804) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 7600869292068403839004) (lf 1417261) (lf 1417261)) (node (lf 131955221397648) (lf 136351522422836) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177961) (lf 105015709204536) (lf 16175177961) (lf 16175177961)) (node (lf 3293509) (lf 9003074055346641010738) (lf 3293509) (lf 3293509)))) (node (node (node (lf 909820593553129611) (lf 3473785) (lf 1098989367538155594) (lf 909820593553129611)) (node (lf 9076653869361651925158) (lf 1080962874132037672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1515671) (lf 12885450816) (lf 1515671) (lf 1515671)) (node (lf 516155) (lf 810742496564248620) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1135043453861691476) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 8560172030501967134728) (lf 2023615) (lf 2023615))) (node (node (lf 15101075617) (lf 105562780467216) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745161) (lf 105564793733166) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 122606687289382) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 945847186716327974) (lf 3326247) (lf 3326247))) (node (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 8265042165009354391606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 122609103093820) (lf 16577880243) (lf 16577880243)) (node (lf 3359055) (lf 891813887195267128) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1062957271447273532) (lf 1597579)) (node (lf 32439284441139) (lf 113260167282716) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 864793388674187322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 1044942872669577284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892968591) (lf 107212047712272) (lf 13892968591) (lf 13892968591)) (node (lf 12953526455) (lf 105558753935400) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 1080973869248577608) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 1099005860212703327) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1117010368419266646) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 864785692092792876) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 105012487979016) (lf 15638257831) (lf 15638257831)) (node (lf 17249018081) (lf 97860561813516) (lf 17249018081) (lf 17249018081))) (node (node (lf 100067236438150) (lf 864776894657396764) (lf 100067236438150) (lf 100067236438150)) (node (lf 1053962173398212802) (lf 819754093865517108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 122606955724842) (lf 7584211051) (lf 7584211051)) (node (lf 3375413) (lf 1098971775351881770) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 1062970465587003452) (lf 11208351879)) (node (lf 1089973376486105234) (lf 9298239962830412316700) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526963769429) (lf 136351925076026) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237139) (lf 107214597963816) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 14630469672) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 131955220676686) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245805) (lf 8707610875103090622472) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 774698303698042896) (lf 1319067) (lf 1319067)) (node (lf 15302435010) (lf 123156845821996) (lf 15302435010) (lf 15302435010)) (node (lf 66527500509225) (lf 105015708942348) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178761) (lf 891820483057057804) (lf 3178761) (lf 3178761))) (node (node (lf 90068884532266470469812234) (lf 8043555121041219354652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101190345) (lf 9298023803242437673012) (lf 15101190345) (lf 15101190345)) (node (lf 1974385) (lf 1062972119552196658) (lf 1974385) (lf 1974385)) (node (lf 3350935) (lf 891810587452342322) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490069641) (lf 3506545) (lf 1098986069003272260) (lf 13490069641)) (node (lf 1515701) (lf 837765192095219752) (lf 1515701) (lf 1515701)) (node (lf 121510733439131) (lf 12885590080) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528305946681) (lf 1062960569982378058) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838659603) (lf 12080144436) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 1117015860944044072) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 136355548954736) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 8117396129536604045320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 95667175669776) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 129749620613132) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8560054953404329705510) (lf 3391773) (lf 3391773))) (node (node (lf 59927477723149) (lf 8264952078723155656732) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 1135006070466052148) (lf 1728595) (lf 1728595)) (node (lf 2105585) (lf 1004423675531460664) (lf 2105585) (lf 2105585)) (node (lf 3227975) (lf 990893079265771576) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887652990688889487364) (lf 3219847) (lf 1062964968028831826) (lf 9887652990688889487364)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 9298167925027583557696) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410180968632) (lf 127550328922200) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165808402568) (lf 688163) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564859) (lf 6863008545114027376684) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 2105473) (lf 8560181037701221892104) (lf 2105473) (lf 2105473))) (node (node (lf 15369412781) (lf 109960827043856) (lf 15369412781) (lf 15369412781)) (node (lf 110514274869385) (lf 7600959373956556062766) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 1044957720237375526) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506473) (lf 882796792335859750) (lf 3506473) (lf 3506473))) (node (node (lf 12953444525) (lf 7379562406379015110684) (lf 12953444525) (lf 12953444525)) (node (lf 51133264076883) (lf 123157516910646) (lf 51133264076883) (lf 51133264076883)) (node (lf 9224480056519836713138) (lf 127558314950716) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539279) (lf 8117513249515194957880) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 1098979471933505592) (lf 155653)) (node (lf 12953428113) (lf 8265006121918684200988) (lf 12953428113) (lf 12953428113)) (node (lf 64327135158341) (lf 1008906378532257846) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 891820484734795844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973575) (lf 3441021) (lf 1044956066809086040) (lf 1140973575)) (node (lf 66524816023607) (lf 1135007169977434152) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 117661166649416) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 129757338239064) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 16107724912) (lf 3959644179) (lf 3959644179)) (node (lf 70922862567481) (lf 9150404810258172526636) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892455) (lf 105012487356424) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 1098953083654438920) (lf 8658034801) (lf 8658034801))) (node (node (lf 15302295724) (lf 9664364560) (lf 15302295724) (lf 15302295724)) (node (lf 13490495625) (lf 11677630510) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314358828) (lf 1099000915765919782) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309867) (lf 9003056034351061729318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 111056580591676) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 131951865233436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 109963645616186) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982863588) (lf 1098986074036666436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 1008913528579162128) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622837) (lf 13422362664) (lf 16711622837) (lf 16711622837)) (node (lf 778327) (lf 9150548940839411433544) (lf 778327) (lf 778327)) (node (lf 68727732084797) (lf 747672307484426248) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164982626875817996) (lf 1135030264486920288) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630403) (lf 7600959372857044434988) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 101160975794188) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174537) (lf 1008892084880736284) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 7379535397975390371892) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1098983323848310826) (lf 7449731119) (lf 7449731119)) (node (lf 3473719) (lf 8560181056392919564330) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 891820484265033796) (lf 7305658333200028598407)) (node (lf 64325524299827) (lf 864785690750451752) (lf 64325524299827) (lf 64325524299827)) (node (lf 12691900403601495457864) (lf 9298140900131284402234) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577880247) (lf 1098987168514957382) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 113262784528424) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1008919572671741992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 15033172052) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 7305676339897124077576) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 900799095143464976) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 9150512896649229615148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 107764957872140) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178765) (lf 108857557303308) (lf 3178765) (lf 3178765))) (node (node (lf 129205167038635) (lf 95667980976156) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174932113) (lf 8855337974269622157364) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 882810542673657912) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506497) (lf 8560172053591711318066) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3309941) (lf 909835982286176326) (lf 2885902347)) (node (lf 31339772796967) (lf 1116988373152940072) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 136352327729216) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445145505848) (lf 115455096979538) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1761431) (lf 963877534855512118) (lf 1761431) (lf 1761431)) (node (lf 33538661785629) (lf 8264925065921484406828) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 1008923970718318676) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 891787497708158984) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 7084369458605781860368) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 9297969756748374245422) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 860280998456541222) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 7231952430489609371686) (lf 3440927) (lf 3440927))) (node (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 105565330604086) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332403) (lf 1098983324787834936) (lf 8255332403) (lf 8255332403)) (node (lf 3424585) (lf 7453367412465659838520) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 9003056044246666379320) (lf 155655)) (node (lf 105564794618000) (lf 109961632350236) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327672045637) (lf 9150593966940080570422) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 945863680263340100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 3383707) (lf 1099008059235991640) (lf 9731956875)) (node (lf 66524279119913) (lf 102260219002920) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 136352864600136) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 1044956066809110620) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 102266124582956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 105012487749640) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 91263491948556) (lf 8657969217) (lf 8657969217))) (node (node (lf 56628540153895) (lf 138548129792016) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 882810541734133802) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457327) (lf 828755795830571050) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 1062964968028782652) (lf 4764803079)) (node (lf 133602945179827) (lf 1008892084881096732) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348821) (lf 9298059835337991585850) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 1004413780866187334) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187983) (lf 10469269532) (lf 1187983) (lf 1187983)) (node (lf 33539064487979) (lf 1008916274136809512) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 8855446071655795523656) (lf 1827031) (lf 1827031)) (node (lf 68727329235005) (lf 891787497707765768) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832378013) (lf 6862891436130552741904) (lf 14832378013) (lf 14832378013)) (node (lf 11953940565910847266882) (lf 8855337969871575646252) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129454243881) (lf 1098983321566609416) (lf 62129454243881) (lf 62129454243881)) (node (lf 3252619) (lf 107756703416332) (lf 3252619) (lf 3252619))) (node (node (lf 1333096278779019272) (lf 6641602571436743295004) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13893198023) (lf 8855274923874838855732) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 882810542271004722) (lf 16175194287) (lf 16175194287)) (node (lf 3326265) (lf 828760191998033970) (lf 3326265) (lf 3326265)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 945863679793578052) (lf 40134926016521)) (node (lf 11363716799950966136882) (lf 94563637493800) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278219) (lf 109964048269376) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 111063492919370) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286291) (lf 138546786926627) (lf 1286291) (lf 1286291)) (node (lf 68723839311931) (lf 131948912214056) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 123159664394326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 7231925392399170682888) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1237135) (lf 981863889644093456) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 1116987273641623596) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 122609640030220) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375377) (lf 120952453791756) (lf 3375377) (lf 3375377))) (node (node (lf 1053937981860438154) (lf 7084360458003596869660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16175079569) (lf 119858847760436) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 909832140437930040) (lf 16175194345) (lf 16175194345)) (node (lf 3195205) (lf 9002956961756329164850) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476885643) (lf 3408249) (lf 945866978328461386) (lf 11476885643)) (node (lf 101717107957927) (lf 900818886352863272) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 963875879145603136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 1044957723190165586) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899516968988) (lf 7084360466799689891884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315693637) (lf 1135026961187029076) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 1098953083654209544) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 102264245534736) (lf 1581217) (lf 1581217)) (node (lf 57730333745221) (lf 7084387489496965791790) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 882796792805621798) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 9002839861568947552294) (lf 3211559) (lf 3211559))) (node (node (lf 11142328850567594852366) (lf 7379535384781250838556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 9298023804341949300790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 107758515421244) (lf 16443662547) (lf 16443662547)) (node (lf 3260747) (lf 8560172056890246201400) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 107758045659196) (lf 1204359)) (node (lf 131954281660560) (lf 8855337961075482624028) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587159) (lf 7379562422871689527354) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434676543674628493180980) (lf 990899676537126980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719541) (lf 900825483422728232) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160135155868) (lf 963880277192114248) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846315739) (lf 1062977062656868447) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 136352529055828) (lf 14698111123) (lf 14698111123)) (node (lf 17248559265) (lf 9297996777246626889772) (lf 17248559265) (lf 17248559265)) (node (lf 16040927463) (lf 909801897895477256) (lf 16040927463) (lf 16040927463)) (node (lf 17249050849) (lf 93464394285068) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 7084369478396991160372) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399415980) (lf 1004413778987139114) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3227955) (lf 93464394432554) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 129749620555836) (lf 10134560903)) (node (lf 837769598330101906) (lf 9150593952646429409308) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 66526963769431) (lf 119859250413626) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 122608834773062) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 963877533110681628) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550600218) (lf 13825065000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517664) (lf 13825114190) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672121417788) (lf 6567788562548890320904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 8264843985735028801552) (lf 221199) (lf 221199)) (node (lf 13423386818) (lf 11543412780) (lf 13423386818) (lf 13423386818)) (node (lf 66528037642313) (lf 122606955347980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326211) (lf 127550328635404) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 864790090139303988) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 105015306551346) (lf 16040911023) (lf 16040911023)) (node (lf 3506491) (lf 8707691962986127622194) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 990899676335767620) (lf 9740205152082650513412)) (node (lf 1482931) (lf 1116987273641295912) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357895706) (lf 9150485886046581620800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 1044946177043005514) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12080873618) (lf 927848737299611694) (lf 12080873618) (lf 12080873618)) (node (lf 68723570860077) (lf 1117010363385823272) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 138553095848026) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 7231952413996934955016) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 6641602564839673528336) (lf 1826959) (lf 1826959)) (node (lf 8486466157489772093634) (lf 9298122878036193493036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465800) (lf 122610311200780) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490065) (lf 1098999263142838284) (lf 3490065) (lf 3490065))) (node (node (lf 33538124898317) (lf 810733700471226396) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429406352) (lf 138550545711156) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 101161445818424) (lf 1974509) (lf 1974509)) (node (lf 3342661) (lf 882806686598266936) (lf 3342661) (lf 3342661)))) (node (node (node (lf 15944059559947) (lf 3506553) (lf 9003056054142271029322) (lf 15944059559947)) (node (lf 9076653869361651925142) (lf 1135006070465789992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 9150548936441364922432) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 120952655151192) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319049) (lf 13087801408) (lf 1319049) (lf 1319049)) (node (lf 516151) (lf 7896017206044386557996) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 8707745983091911983112) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 12101532526851584983048) (lf 864786791604420654) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727060930667) (lf 990883183862710310) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375401) (lf 91265371176998) (lf 3375401) (lf 3375401))) (node (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 9150485880549023481910) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 12818513980) (lf 16846315731) (lf 16846315731)) (node (lf 3440975) (lf 8560181064089500958776) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1098986069003108412) (lf 1597587)) (node (lf 30240126951443) (lf 10469670940) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 8265006138411358617658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 1044957722250641476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136902151184567) (lf 963875879145439272) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553499295900) (lf 1117002666804412488) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846119099) (lf 1099005867393450088) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 74773166751752) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 97862440861708) (lf 17249018049) (lf 17249018049))) (node (node (lf 126456052433063) (lf 900805692213231644) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982089117834) (lf 7896026217641687826484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 1004423674591936554) (lf 7584211047) (lf 7584211047)) (node (lf 3391797) (lf 7305793452179133595690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 1098999263142838332) (lf 13355835527)) (node (lf 1089973376620322962) (lf 9298275991627431346204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526426865737) (lf 138550948364346) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 109955994943523) (lf 1269907) (lf 1269907)) (node (lf 855786745484361882) (lf 15033172008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17248821469) (lf 136353267253326) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245789) (lf 9002758780282980319240) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 810727101253877776) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 122607894986764) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211529) (lf 945863679390810124) (lf 3211529) (lf 3211529))) (node (node (lf 102816082665643) (lf 8264916049926136627228) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174932169) (lf 109963242962996) (lf 16174932169) (lf 16174932169)) (node (lf 62129856946281) (lf 1098983324385181746) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375425) (lf 990889780730888242) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576454) (lf 3539313) (lf 9003002007648207601732) (lf 109960827576454)) (node (lf 16443187381) (lf 864786790262095912) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 117660629778496) (lf 138003542139083) (lf 138003542139083)) (node (lf 66527500640313) (lf 1062972121162809418) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 13087703092) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 1135030259721961512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 138554572243056) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 8560117987306438590472) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 9150368766067990708240) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 9150666019036560490540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 129757338238988) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 6789203551122010554406) (lf 3473693) (lf 3473693))) (node (node (lf 1417387) (lf 8855247889082935050268) (lf 1417387) (lf 1417387)) (node (lf 50033618231379) (lf 7084387493895012302902) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 1044940129259290680) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 1044936275599523896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652997286160605194) (lf 3309947) (lf 1098993765584666706) (lf 9887652997286160605194)) (node (lf 35737953558581) (lf 12214255656) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 9298239982621621616704) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 127558314950744) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1597524) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 7084369473998944649260) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 9298276029010826690656) (lf 1941733) (lf 1941733)) (node (lf 8658067577) (lf 8707754990291166740488) (lf 8658067577) (lf 8658067577))) (node (node (lf 1474732) (lf 900799095949033488) (lf 1474732) (lf 1474732)) (node (lf 15638012103) (lf 900815588623450158) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 1062954526560845862) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522857) (lf 9002956955159259398182) (lf 3522857) (lf 3522857))) (node (node (lf 11745468561) (lf 105563585773596) (lf 11745468561) (lf 11745468561)) (node (lf 48933972369477) (lf 131953610063926) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 129755190755388) (lf 2007157) (lf 2007157)) (node (lf 3162451) (lf 9002956965054864048184) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 8560280143281303289912) (lf 286725)) (node (lf 16174817453) (lf 8855301932278463594524) (lf 16174817453) (lf 16174817453)) (node (lf 51133264076869) (lf 1116992771199762486) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306045013) (lf 1004411581708681284) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3154255887) (lf 3506557) (lf 1098999263142838360) (lf 3154255887)) (node (lf 66524279136297) (lf 864793387331960872) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 119860189937736) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332411) (lf 134153237332056) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107127827) (lf 16643981347) (lf 6107127827) (lf 6107127827)) (node (lf 11806208975238779568160) (lf 9297978762848117375020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 860280996443275272) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 8707908112678497615880) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 123156980039726) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 860288695306485802) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 9002812842170206535722) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3408225) (lf 115454627168316) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 136349911810076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 900822185693216826) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 1098986069003329604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 85764591607836) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711688377) (lf 109956800512040) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 9298122893429356281928) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 828737101985054728) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164998020239958042) (lf 1117024662070427760) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 900814489111822380) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1062954524547579912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 1044936275599491084) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999399) (lf 1080949679992406044) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 102266661453876) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 1098971775352168490) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 1044928579018358826) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3244397) (lf 8560181070686570725444) (lf 1122313)) (node (lf 64325524332597) (lf 900814488306286632) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900407449987498056) (lf 9298167921729048674362) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 117660831105064) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 1117005965339246632) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 16107044948) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 765686709349597192) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 9664004112) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 9298086849239174463532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 107758515421196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 1044943972181000204) (lf 3244301) (lf 3244301))) (node (node (lf 102816082649227) (lf 7600842270470639566876) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079625) (lf 9298059832039456702516) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200706664) (lf 882806688410271800) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522881) (lf 9002893911361545863218) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 3342709) (lf 1044943972181147718) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 819754091852234792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 138551351017536) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 122609640079442) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810925) (lf 9150368781461153497132) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 1117010363385823316) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 945830694041911304) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 9150404794865009737744) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745223) (lf 6863008546213539004462) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 828753596807315494) (lf 3473695) (lf 3473695))) (node (node (lf 25841409253391) (lf 7896026204447548293148) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 864791189650931766) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1098979471933562936) (lf 7718199347) (lf 7718199347)) (node (lf 3490121) (lf 7748515317645549535288) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 9003074058645175894072) (lf 155659)) (node (lf 131954281660588) (lf 900805693018800156) (lf 131954281660588) (lf 131954281660588)) (node (lf 12544308438262711230546) (lf 9298167919530025418806) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 112434676557187077582389332) (lf 1004418178778546244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 3408255) (lf 9003056064037875679324) (lf 9731956871)) (node (lf 66524816023593) (lf 981886979388424232) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 138551887888456) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 1044957723861254236) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 837764094328520748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927719) (lf 882810539452432392) (lf 7449927719) (lf 7449927719)) (node (lf 8657838145) (lf 91265370996748) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724199943) (lf 9150666003643397701648) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 8265069182209072152622) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590573) (lf 882798991828877354) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506479) (lf 8560118005998136262698) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 1098993765584617532) (lf 4764917767)) (node (lf 133603213615283) (lf 1116978477548601372) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603593) (lf 113262180548666) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135043461982748852) (lf 945864779774967878) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1187977) (lf 10469531676) (lf 1187977) (lf 1187977)) (node (lf 67624059232307) (lf 1080973869248479272) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 68726792364093) (lf 74772696367112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120957017759898) (lf 7084252365015470014480) (lf 120957017759898) (lf 120957017759898)) (node (lf 11953940559313576148996) (lf 9150485875051465343020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500754985) (lf 1098953083654496264) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 108856349261836) (lf 3285391) (lf 3285391))) (node (node (lf 1333122667058085896) (lf 6715389547731715719196) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16040714443) (lf 9297996781644673400884) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 882803389875388466) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 7231952437086679138354) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 8117513256112264724548) (lf 9740061023700435124228)) (node (lf 1387172460931514421) (lf 963864884028997672) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 67626206978123) (lf 900825484228100160) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 111057050468426) (lf 2039929) (lf 2039929))) (node (node (lf 1482899) (lf 138546787147816) (lf 1482899) (lf 1482899)) (node (lf 33539064504349) (lf 136347495596072) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 136353804124246) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 8560090965708674318344) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 1008885487810969616) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 1135001672419541036) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621465828) (lf 12818513932) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 127550328864780) (lf 3408145) (lf 3408145))) (node (node (lf 1053944578930204810) (lf 7379508363183486566428) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131956429406408) (lf 123157382692916) (lf 131956429406408) (lf 131956429406408)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511)) (node (lf 3227973) (lf 1098976173398622258) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3424633) (lf 1044946171204403274) (lf 13624369291)) (node (lf 100617327796375) (lf 12080021544) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1116998268757901376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 1062964968028889170) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1117015860944044116) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 7305793433487435923464) (lf 2023663) (lf 2023663))) (node (node (lf 1843361) (lf 9297996761853464100880) (lf 1843361) (lf 1843361)) (node (lf 48933166948361) (lf 102266258800686) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 1004410480183771174) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 882796790993616934) (lf 3227943) (lf 3227943))) (node (node (lf 11142328850567594819598) (lf 102265050841116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 109963377180726) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 122608700391484) (lf 16443662515) (lf 16443662515)) (node (lf 3293515) (lf 8707746009480191049784) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 990899676335603772) (lf 1597575)) (node (lf 131954281644176) (lf 9150485866255372320796) (lf 131954281644176) (lf 131954281644176)) (node (lf 103367511432038939215151174) (lf 105565599039546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 1004423676336767044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 12416639157) (lf 12885426216) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232520860) (lf 981894675970031688) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315707) (lf 1062977070374420584) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 7379562415175108132908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 1004413776705437704) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 1098971775351734284) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120682653817520134) (lf 819740897712603164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 7379517383576880857140) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399366828) (lf 1004418177033715754) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277107) (lf 990885382684377130) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 134148203937852) (lf 11208302727)) (node (lf 1089973376620331187) (lf 9298167905236374257692) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 66526426882121) (lf 123157785346106) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896951) (lf 990900776048754758) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 3422773267) (lf 3422773267)) (node (lf 138001260109995) (lf 688168) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 119860592590926) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852565098911132447113276) (lf 747672308961034248) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 8855139796094808195088) (lf 188431) (lf 188431)) (node (lf 125357748953282) (lf 117659287601196) (lf 125357748953282) (lf 125357748953282)) (node (lf 66528037642281) (lf 105015306240012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 129749620326412) (lf 3350935) (lf 3350935))) (node (node (lf 90068884532267570048622626) (lf 774704903452196892) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714383) (lf 8265006135112823734324) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415)) (node (lf 3522875) (lf 9002839868166017318962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 1044942872669519940) (lf 9731907719)) (node (lf 16443154611) (lf 1135001672419213352) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439179) (lf 9298059838636526469184) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077785) (lf 1044946171204460618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1135024762163740712) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 136354475212896) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 7305739390291907379208) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 94567664025616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 9298140892434703007788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621449416) (lf 127558314950668) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522833) (lf 1099008059235991564) (lf 3522833) (lf 3522833))) (node (node (lf 59927477723179) (lf 7896017197248293535772) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069697294480) (lf 9298086853637220974644) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952553) (lf 122607895248952) (lf 17248952553) (lf 17248952553)) (node (lf 3162439) (lf 891813885987225656) (lf 3162439) (lf 3162439)))) (node (node (node (lf 15944059559941) (lf 3539321) (lf 990907372917162066) (lf 15944059559941)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 8855446067257749012544) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933496) (lf 122610311200856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1515681) (lf 109964249694280) (lf 1515681) (lf 1515681)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 9298276025712291807322) (lf 1908965) (lf 1908965)) (node (lf 1958079) (lf 9002893888271801679880) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 9150449830861283524624) (lf 352291) (lf 352291)) (node (lf 12101532535098123534344) (lf 9150449847353957941294) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930661) (lf 1004423674323501094) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424553) (lf 990883183661121574) (lf 3424553) (lf 3424553))) (node (node (lf 16040452239) (lf 9150422815860589019164) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 9298059833138968330294) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 6376063036) (lf 16846315699) (lf 16846315699)) (node (lf 3457359) (lf 909828285704781880) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 106662426919046) (lf 3490139) (lf 108857557303356) (lf 106662426919046)) (node (lf 63225610002451) (lf 117658213859356) (lf 63225610002451) (lf 63225610002451)) (node (lf 135804116164807) (lf 8855301948771138011194) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 1062957277017636932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1008911876090232872) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1135017065582329928) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 1099008064269221996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 1008926176385433690) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 9150449846254446313516) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 122604674023432) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 1098976173398310924) (lf 17248952545) (lf 17248952545))) (node (node (lf 126455515504774) (lf 10469310492) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053955576127045770) (lf 8043600170231632674868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 882798991359115306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 1062977062656868412) (lf 11208417415)) (node (lf 1482805) (lf 810742494416699432) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 1135009369000935482) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 1044957722384859206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1466515) (lf 109955995164712) (lf 1466515) (lf 1466515)) (node (lf 1126004372998078634) (lf 16107044904) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304993) (lf 138552290541646) (lf 15101304993) (lf 15101304993)) (node (lf 139105067180253) (lf 6789167505832317108232) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 819734300642836496) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 136350985551916) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 12818284556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227913) (lf 107758045659148) (lf 3227913) (lf 3227913))) (node (node (lf 96218878664843) (lf 9150359765465805717532) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893181585) (lf 900818887158333492) (lf 13893181585) (lf 13893181585)) (node (lf 70926084186217) (lf 1098976173398679602) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408193) (lf 1044932977064640562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3178869) (lf 8707908145663846449220) (lf 1138699)) (node (lf 16443187381) (lf 900815587817930792) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 119859653066816) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943320) (lf 1098989367538212938) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237139) (lf 1008913530995081268) (lf 1237139) (lf 1237139)) (node (lf 35738221912093) (lf 1117024657037197352) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 138555109113976) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 8707691939896383438856) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 98965710602256) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 134153237331980) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 8560090982201348735014) (lf 3490077) (lf 3490077))) (node (node (lf 15906218155) (lf 9297969746852769595420) (lf 15906218155) (lf 15906218155)) (node (lf 47834460741651) (lf 102266795671606) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 1062954527768805432) (lf 7852679251) (lf 7852679251)) (node (lf 3293511) (lf 1062950674377441336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9003002015344788996178) (lf 9887652997285959254020)) (node (lf 31339772813353) (lf 100061195714600) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 129749620555839) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378259) (lf 14362894422) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 7379517379178834346028) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 9298276037806919712880) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 990866690986934280) (lf 8658067569) (lf 8658067569))) (node (node (lf 15302295724) (lf 7896107262643771342864) (lf 15302295724) (lf 15302295724)) (node (lf 13490512009) (lf 8265042160611307880494) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144620) (lf 1062972118746890278) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162411) (lf 1044926379995103270) (lf 3162411) (lf 3162411))) (node (node (lf 16174669997) (lf 7600923335263932383260) (lf 16174669997) (lf 16174669997)) (node (lf 64327403610195) (lf 136351656640566) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306159701) (lf 134148203995196) (lf 66528306159701) (lf 66528306159701)) (node (lf 3227987) (lf 990893079266000952) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p29088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16840c481ee8fd312840b1872f09721f5e3e2873d905e20b239cc2f505061cbe0b1830e826f0bd40c485a103de04dc135472d81c605b414d80fa8e571a2408482b28e4f0bec34d867b8b4e1be233bc4ab05f61a7437c457d8bf2032c11c4541899a448c2c145078a2600c41a444c782d603ea225c87b0e790cd619a90fe87d700b402a43358a820cd476c8fb10fae3fdc18f84fd2006140c7f4855b06e2138c19787cb0e4e1f3c396884710661404802857d07d614dc29588c30e7244821f5c3351db23ec43eb8ff7063e13f480185031fd2156c1b884e3065e1f2c39387e9098e017c1c983a5072a112c00c80130ffa14a4280852d200a135426984cf191a0e2c1ae83eb09c60cd476c8fb10fae3fdc18f85031fd20dc427e90030ab60cbc3e587270fd2017c1ca844b0032140480284d509a643ca263c3351db2140c7f483711f621f5c7fb831f09c613f4801832f0f9e1cb442387cb0e4e20cc2ad85290a0214b480284d5098e06a47b3850721ea15f429b8907191a44841c5911f0086007a32ac6930df114b633d86df0ced141e19a8ed9098e140c7f483711f621f5c7fb831f09c613f4801832f0f9e1cb4423855b0a02401429690f50af9131e19a8ed90a063fa41b88fb10fae3fdc18f84e309fa400c19787d10e5e218c3e7872d108e1f34395883f0ab614048028dd11baa141c2a090df098e14ac308823f0ca9437e19a85031db23ec43eb8ff709fa400c7f483710a02401418f84e3065e1f34395883f11861f2c3938833224214fc39cc5ff156d195627183351db23ec43eb8ff7063e140c7f4837109fa400c86f817c8a8313f4801850121ea4012283c4e30a7a15042be85090a0e195435486a30db6222c39c882509662afc55283c715793ec601190fa8faf3ec426a84d10fae0c747f983ad073d43c638986c28faf1f5c87d50df83a6077488a855d1f191f5e28090051f620cd476c837121be1f2c39387d709aa134488750df89c613542688331081a101488683a09f630cd476c84e30a063fa41b890df220e1f3c39688471e4a01c47c691090a0240142ae8fb089971aa42c14335a22e132c19a8fe88997132c79250ef83ae3f627d8c4e321ed132e28090051f62132c2649117220a13f48018025223243e27d8d107222e017c27185031fd20c6c88290df0f961f3c393872d10663ec43a38ff700e23e3479281770aba00940ec807b099a027c28590f106fe3fca86fc31b22020cba7d8c55b222e140c7f4831b00be004c280900509c61fa41c983a51f623fcc1b190ef1fb21aac2c181db1e493ec626a84cf06fe0d621f5c3f70822140c7f4831b09a6375c7fc866b080a0fac05c90df1f6143be18d805f0032138c26a84d3108a211c393872d0fd21f3c1ca832d089610148774335870a0cd2892c4cd2247211443c8832a2430c7c2ad84cca23f177c2f08ff901963ec288dc55b0afd445e88b8501200a138c28184fd1fd2400c18d911b03a607740578f251f1a3f6402e80250aba1aac1af9114a23b15740ec857ea237445c26a801f019e05f288bd1170a0644047f451179e4a140c7f484fd200600e47f983630a160c7401384e3065e1f2c39387d7068e0e9488b911983b63f6288bc4fd2006140480284d509a243e42ad839f1fed43e627184fd21f2400a88ac32f0b06444e3e7911190d2211a87dc5031fd11dfe87d877ea20b0d7c882510f873e0e941d68ff30a1600b41a3510d9ffe115c7fc510b8c9603bc13a510983b2441e27e9002a20b43fc00983711db2440e057805ca203009479250ff89ee400287ec7e921f721e43e550f1802613dc80085031fd243ec1b890f0a1f713f4801855d0a063fa418d8501200a43e619787cf0e5a211c87bc58321eb1aac7ec50f38bbe43ba878c05d1db143be1fb8ff8866b006c19a50ed80260172875c0f501e2055a335c64b01de10a2333c6670cd61be2874c4f702fd439619390e48b0b00fc0d045818b0a130c2c050e781ee03cc0ab50e58ade01c41cf4773800e00143b940bb817a02ec0ab50e3895e16dc1dc46cd86460cd2365c6cb0dba1b32870c25921491dce2f082268e6f1cdc3b947df90461f7a86fc255047142f685e877ea1bb1b6c2e2888b21b7223442850d990f21fa286bc7270fad43563eb88791079434e43c877e89f7006406a433b89f60cea868c0e502ad1eb639b87ac90031cbc40050cf8a160d1a866c5032185432e395883ea19317442a847978e5e1e5a3ecc72b0fb1431e12d817ca18b13dc0c0433986460ce2861c323067543062c190bf8fd242f643c88448edb21ec3b6433789ea0c8c1c18336a1770c8c27f833aa17317642a847ef817e0352399c7330fdd42de38286628ed721e43b547958f2a42d64348780a167143429f50b181820352857c82b215b21643a9459781d203b400f45958b2e13442ca40e781d6039c00f40df81c2037c00f50ab810e029a550c04303410c36178830c84a7094c317c0bf047118a631784d30c512a0e550828b04fa0a245414aa1a1522fac13f8aa0a1530a041468a78a14f429c1fd84071fcd429e7f484011ff1429605f85ef0471428e09e8145025d42860b280e301f5427e08681110741427627386590c1d426e095812d02ad426609f8147025d425e1b1837106da3be284ac6e50dba070c1614901865240bc47e890107ba23fa849c1630615) (ReplayFast.packedGroup 6 0xea2228c4a308a11f1e3e487c68f6f1f243db47918f921e423bec7c90ef91d5e3e48756827320bc09c475f905e1d7a3fcc82f0ff11f9e417881e8eab20bc3aa47bb905e1f9a008c7bb00211ee63dd87b88e971eec3a547438f761d0a3ccc7bb0f311cc641187308e93208c3a4485790b2215a3fbc8590fed1e3642c878c8ef321643bc480590e220123cfc8710f3d203e438880e8fcb21c43f248639106220240dc88310351ec644187b08f3b220c3ce4837911a20da39ac88d0e69206644688189017223440547f3911a1fca3d7c88d0f5d1e8644687a0909f213c4314821909e208240bc84f102d1fae43487ea8e8f21a43a3481590f62052419c87910651c9643c87248db7224c36d488b912e1b6a43ec88f0db520ee44a86da9073224436d483791161b6a345c87d0d15133641b84cc906b20d42664833906613323b4c83b09991d9e41c84cc82731da409c47658ece04e23b1c76502711cd63b1813880231cd400847318e620042394c72900211c963928010a38b0eb41d142b385e60aca15ac2f30569114e2518452882f129420b441b894a106a20cc4a508311076252841c8757129c1d54391863e0e421cac31f07290fb619083ec896f128425b44b3894212ca25ac4a109690cee191833aa34f058c8d3519585f6465218bc2f9062d45ce2549172a27312b489c516385f6458a8b7c32922dd470e1509152a1ff149487f51c182c2448a397c70f0e5d44ce2b0913287f317e41fc472b85e61caa283c31d0a0d07e617f81f8877312bc1dc4469895611a21d1c32707450e76193839c87370c9c1cd427385fa09ca13bc2fd04ed09e617e827887e30ca41f842c585f60b1215fc2fb057d0af617d82bc87e70ca41f9435b864a0d6a215c4ad085510a6256842884e30bf4138427585fa09d21aec32506b90d66192835886ab0c941aa4357864a0d5a1cfc327073d0e8619383a087ef0ca41fb4425895a1092213c4ad084d130625484c088e312ac238446d895611b2235c4ab08d511be255846ea13f0c9c84f51af864a46ba8d4c29f235145ae194916aa2431404890466b895a19aa885c2fd221546fe55081a10a360e2a3bbc8710eed204641788108f4721c43d151bd837a0af28ddc19d2373133c0c151b78c260cc48dac7d310c946ce0b780fa8b17161c2c584e0a36300dc021838aa35f010c292835c8127025c049801e86630c6c19851ad89aa06028d5c4db002e067a8d4c2fd0c82038c13a51a789421c3c25b5095822e42521fac32907e94696241916686a303941a851a3a2da46862678180a33f056c165919d8202049a8cdc4f10aa546660ae8831024e1d863e48760a2cf058c8b3519782121a241ee8452a32b1a4c15f44bb894212ea8c9c43b08622b4a8c8c2fd01c609c28c7c15d090612843838781231b197c8c5c82910df21c443751898942057424184b6a30f146c2a7518589fa078c0c051838a0606028c0c6df0dce1b0a1fac5f907e92c4e5898a0913ee0b244df517f8e2616343624351895a191c1a8842aa2fb12b4550916d0c8e10aa1fac0cb07e945ee2418cd6988331d41658c40a2f30e2c1d6835ca2cf128438784b70fae0c32589d167163e0b2c589517789b6005c0d05175895205bc38a84c085830bec160517382de13028b8c55d00c213340dc883b0f0f1eec3c3516f81820fda8b6c037034145ae25584ad07e1147e291851f0df145a60de82be844f05e4113516785a60b7c6105165865203041fa51638d260b028b0cc65144e0b2c61d515f8aba05dc0eb85408cf71c4c33d43178e2e0c5a8aec32907e9456e285802d0a7e456602a884390861d064118740a1371bcc378909aa2af038c13b51558a3606728a9c2f902da0c5a86dc08705ea168438587fd0b8a1e2686d8788a2a3021c0f742c385f60b0a8a7c2fb0d260b0a8a6c10f025d452e2b78071039d452624883d8a28f1bf430286b2a28b13a429f45b18b6a16c42704445882611128a1c17700c206ea8a0c38b07660d7289fc97b141a01e45915045a27e415c1b59044a25f0764897513f86e20d94833513d8dce1b7433c513b8dfe1aca89cc0e5085144de0129130a26b0bec2f585ef057d44ce0bb8067037544c62768332a25f13b42ae831b02ee018401281bb0efe0cca3e9c8230fa544b609d814501f5189e28181828baf140431345cd8bae173437c469f89ae136434f4aa18a4a2a823c0c43b096d1dbe17c872302e60c5a3a9c7170d9118de0b0870b0942168417b808705562094415888d10b21d8c3c4888b0ea6215c89581ef014a029c2e185c5036a143401580610042157427281bb0f0a1e0441188690e6220dc3b78011099a065c06c863702721b6c07e867d058544ae2d082f7010e07b2894c8811106214a893c7030615448e250870b097144861308182836f05dc2f082ad044a1e540db511f89d61aac2c1511991861c4437c5117864a12bc256835c8cdf19a433786f8a21f019c0dc479390f21e4a886c25b03050fe606583f884d30bd4134510980460cbc028910788961f32397c2f10e5d4416011832ea2030c9401e809b06b943fe1368aa0a1f71ef487cc88d0f1143de25084b9024a43d6413875b91061d6a879c16d21bf039407d4fb18c6a04da6eac70b0942167c1d585c51ba3436c3f948c38d1e1a34270484785f20c5a41fc135014920b62d085c48ffb)) (q (ReplayFast.packedGroup 6 0x34c5894d7d84b64b4a6b3c2fb05fe48826b2d2d30dda0bec37282fd05f2098412d82551b0235a46b38d6b230a07746be86c51aca1aac1568be115260a0c6114baf85962eba971c06100fd4b86156855d2285272e4e689cb059a277a1a4c36b0a1600b41a4514586c6142c8a252df8a320d6a96ed2d505510e1e1c384f4a5b7178430944f589ea0ce296cc5d904294b5e2f6916ea5a744849698d8105fa0be40c184f71af24b545e982a90cb235a296ac6e50de619c2969c6e505fa1bcc17c92d51ace44846c082431ad2443496982a8a5ab0bec17e928aa5a713dc33852d189a6060a967c2fd05fe4b3601b819aa59716842e1487185ba21c2964c2f30d0a20da963d2c717620b345d252c785a20b7460a52c5859a037431c821b04fa09a443887a10f7948060af9200a5871f1c445523b8bee48ea960c63504360a0413346b58d0a1ad295fc16f01ca130436f842aa57b18cc21b865ea47b022c91e52bb82361a74236408f8e3619d2046c08d011e007a086c10d0216015c00f51e7a3ce0c3a95cc1010d0a0aca95bc64904f105a60b484c0a56b1c3c959525f82c2497a959c16109754ac631c80dd04d54abe3d187b2a55b121456852ab8b3e170a3aec8570eb94aa631a826a96af2d5c805865b21212d5e32b865d201d26ee4dd8b5708f227024ddc477090a26ea8e9c53723a54a9e3198662a54b03240628156a5470e1436652a18712155294fc68308f644ea94ec2fb021e055a94dc10f05854a1606e9284a53309540c247b18f621efa8f2c16323c947e634491f8a52f043c8b15251820611f40934557906e49422aac555099e155a911c5a1010e1d643ae90f9215a215c911483f82b21d543af883ea483056438584832481489e9139295a15e0292949c1bd05854a460ae9226a51f1a0c35a4637a44a18da3dac7b5024d1fde3fb882aa51b09c4322823a8e57086c395528b817e08d2944c0ef08554a1e072842a88d70ca4193846aa50b18e413451518dfe05642bd807922a1486690c87f498871a143418c42a50747f409447b58ebe1ed2940c0e5222949fe08184528e670eac1d4850b0e660e5293ec33d06ed49ee08282b2a4f301ec93bc74b0fa949d686587cca4e71a6c0e282c2806b00d400f52718eb604a2937c4d109ba18aa936c4d1039949ae0b2812ea4d3206c4135267a3ce1cba932c29b0edd498e186812924c31d7c3e2525f8112029292ec037003d496e0de914e856b040415a52598216043400f42b585ae0ad292bc111025d49562f69164a4a714e402685c1226202a2928c8510b85493e29c804d2391493619e8529008e0e2a925c33d075548d62d08087104a20ac87c90ad10ae44ac91a80a4a4931b7c37386c8a48f01fc922c58324871d2c4265241a44a470291fc6430df148f62d283a8a47717cc37c52398b4a07b291bc167229948d60ec85c2a4671f1439e84ba8e671ccc3b35231804a01fa917c69109161b228f8c2e323e148b63f28376a40b0b5c902522b810e0292914c6ef03f1489e2428701097148964158857215a209487c80870b42488e416887b0352029a905c2e324150ad634282b4a443159c0e550d1895a434290fc8630f7d48763f38452a437033400f5219901e107290bc16322f1485685784baa42743e43a65211838215c2907c0e704ed483604583aa8b8f12142e3520b82b612148bc52098d3a11c207fc0ff024d171e0ae80792382171c4158135215a0292903c63901ba1072902c101090a4662901c0e304e947862cf91e0a4030c348f380a4a3ff20643ac51fd8ec222228dec129237a02928fdc04d221d47e60848454a3ef146c8fac037033d47ce8f3830ca3e31c0c18651ef822211ba8f6c04d014d47ae292835aa1eb040c23f868308a9171e0ae90f48b83171c36885c0a3d3056c386830ca3cf1d543e251e58e1e0c3287ad1c121ea04a28f1c73d0f1d45e63879178a3c302241d451df90ae17128eec33f0755476e3e3885ca3b30cfc1bb51d7806a01728eac1030d060f7422951d38b3e17128e8c4b9239f1cf442d51cd8b4a07ba8b6c51b22d9472e3be885ca393029c8e3d1310b8946f6856875ca36f20043e85197829a03ea8c7d1c1215e029a8bcc30d0f8a1cf425c51718fa61d9a3b4c7870ed145a627b8182806b00cc01a8156a2b71cc43b3483f907e04a28abc1391075454605285c322631d5c42e512789de46da88ac34d0855443e04480a6a2131edc4185105819617e411d50f7802a035231bc2fb0c6d433e1939178a12705dc8b84fb18636445244bc2fd22ad22561b5915a9127057487b41b7848a06da448c31b2211223e1438fb0911b10ec8c747818e0e1e02265c4eb09951fa617887e891070bec8de48818946465a33dc68f0cf521ee17b915090f30bfc8b4487185e2449a434c31b2261216618d9104905f15848874823863a433a39cc70f0e71088e0bc8222861f0bc418741ed85ee07b20ddc177037506e60bb81b8903f057c85544b9894212e21a1c31d06850d2618e834884d70bd4135419782ea065a0cac175032907be17b81ee87270c7c1c9426785ea099a0f5c2f703d508a60bc8228844b05e411247c985e2424a185c2f106150c261788308860f0bc4183432f86360cba196c31b06590cce18d8332868b0c741a24347863a0d1a1a5c31d06950fa619083e888ab128c22a43a9894e) (ReplayFast.packedGroup 6 0x100c22686a919d913fe9a98e7d09fe4d5420993671c7d0dee25684af06f50f7e6ab8e971466396425583df0d823a3c6bd8e1d267e39b4226840119850dee01c837b06ad35ee27c90c28d831b049b443df946639640318e971d3a37ec74793411cda0f7c19d8e1d080a46e401284ef066608fc3e58d7b1cf946e69a08e6d0bbe28cc72c8063095212ac27e833b1c3a0094277840506661f543e8874b109e18543508497023e4d6c0e9807e87bf4d04736935507be0f8c25484ab19d21b8c3788e7d0ce210d46754d7b895e12b49aa84131c7e46bc6bd81751466396418f8725004e46e488b4dfb94663a749a08e6d08063964375932a9a1307646844a33895a12ac5198e6d095e37ec1d1801907e537ee5198e6d09ba45aa519cd570286052c9b8812f0aca3a5c9b88e8f26e64d542558a331bf54dde268818294671abc0918a3107ba28ca9bac29b108d4dce2b2935d26e315949b486eb0dc6448436252478d423a5c08f9246a6df12ac25780710ade0e8a9b6c5ef04754dae3508496a6d312a42558492a6cf0de419c5365895612bc1cd84d121854d8e8da8332a6c312b425583f8a6bf12b425584af06aa0d5c26b801307454d7637586e30d9148e60459238a6b7034c0c2535982ba4d2c25c53578886205640a87cca6ab12a42568ccd095a330473e86e3095a1bc421d9341199e39b433883fd217638729a9d33f1cd94d46386859f02be4d3e8ef830ea69b1c2c8e0934ba39e17129a4c1db1bf54d1e3868308a3bf477c3e15345a43e1aca9a1c4a9095a4d0c21b843f087a33929a1c35f095a12bc73e8d1f06e20dac7098e3506aa133c19c4841909e21029a0c4ad09564cf299fc5ed22d54cf606083f287f30ca41fc533b89fa060a2b2c4ab095e15941cd533980720d5a248c715092205a299bc69d02360b0a99ac4ef10be21943c987d30ee60cc26c3c4ed1b0d47ae02191ea8f03128424086030f02462c33153338e3219e232ac7130ca949d693a853ca6630db4274865d034e14fa997c51906b14cae1ed847326554cb63488468a65711a42268cc28acf159c2c953298ade0e8297dc55b264a4bec031807aa64f124c24e811108e14bee97d857ea64b018c2ad8392a64715740ec9142a62b09b40d053138d261b12987c50b06d614fa986c26d04714c1e0728426a60b0d8419753038dce1b7c97cc6230d894bde26884cf075a0d64967c013073d4306031855b21820e4a8adc1c3022e0af20c6c45722dd062e0ba818b031a456a931c15b24c54a2e0078228a2ab1f1c43b4c45988a311c23c89f89743068c0ba86ed0dca0bf417f85fd0d561b145b2854103222e8272ac7090cc621dc3e3830e9c771c241874b1585c62c525efc9e517ca0b2c5ef4dcd8e6e1f526e5c2d71835370e17d82fd04aa4a2a6dec55d0afd36ae26c84d30aa5361e19991130afd359610485509a2710143094d0f8cb2184a684c55d099534161b1832e912b15742ad8d9f261639523a4d2e10f0a1d249714769855a36320d1cd6522aa068a10fc0230662441c02941a3a60a359417f82fd033a133c44a81a3221a37120d1c8951c76087c0d187691a09208e3ef87668ed305e497c92cf1a260c6c17d82ff05fa067426b819b00260744282802703a634246e58d87224237946e185e1055a1da46e6839f074a208c3ec88350aba078c6ef4d0985fe0bf40ce84cf22191da62b087692265341617f82fd033a133c9898895221a36aa44ace3b043e068c96792f905fa0bfc687819b033a46ec98980270026135c6828db31a12008c0d588950cb209846de4d0585f60bfc0e88d131a0a06ac7014e258356008c9834e0380464c32682c1d31a0e341401281e31a4e3434970877f8efe0cba687c21f259e343c0d592f91c06068c17e82ff2376389444a80211a89389632c82611c4938ee17e82ff1c75344e1b183711a25087e17e82ff043e38ee9818180843f087c0f18e92843f068c70c92f71b3e4be471d92cf1a460d94016802305fa0bfc0cd819d2626004c26b85051b72087c72a839f074a0d1c86b930ea5ef077417d82fd05fe072c97b81c883474c8c70c84ef09da3a6474993150346359c6cf531585fa0bfc12e91ba83474c8c70c84ef1d324be471d92cf1a460d946ee8261034636e498a8df8a64713a427391211c494c561209314a643135c2c8531f86e2216298ec0b90e494c6e17d82fd017e08f298cc283180d4c5e08f849ca62b0bec156838b17494b7617e82f925b94c4e17d82fd05fe066c00a823d09b206720d1c2fb05fa0bfc11b823509b200540d1531180c201ea987c7cb065d087e2ae831b02f20bec17e8067065e1f2c41987250442087c5ef530da60e0cba985c2fb05fe4c262b7807103a14c1e3ea874300a94c166b282fd05fe430c981c4cf03394c062ae8832a5ff15841c952fd8fb21ca297dc3a5013e16ec1e952f985fa0bfc29280430345455617e82ff22a94bde26b8013034549869308126a5eb034c24a52f3875a4392978c41319cd4bbe2858342a5db0db419752eb80720d6a974c0670ac20e52973c06300fd4b9616582e3187d4b4e17d82fd019617e411e52218aca16426b3c1df1acd36063c8888a9afb14040c04d798d562d7a6b5c1cb1ad313440c04d65a5a609846b58d811aca35f46b492d30dca1bcc9728d790ce6196491052e59aca4312910c2fb05f2))) (q (q (ReplayFast.packedGroup 6 0x3a2c20291370f9620cc286850b1b090dee30786ab1b15087e9b2800509ca4dbc10f837b1b3a364418d93411b2e100489b87d1109e0f842ef83a287c34dbc8908da887471aa4307437ba6ca00149a08ce306f64484714437b800a4d949a08ce307c215740ec84e5063600941bd83a30bba133473984010bce44bc6e082ab017e095411d44cd8a0209849ae862c87c30014286850b224220021d1c025063615740ec8177099a20cc2a087470f964b8c243913686f705dc00284ab095e0f84748850104c24d7431685dd09ba13341d1874700320dea671c55d02ee1394671831b0bae0f8473484050bbe45c489b4ce38aba07640bb84e51c1e1b046718e16843f4d9410f4ce386421aa42ef8540843f4dbc002821f0cae366c7098e770baf0c6c2068d09222644da10fd36f000a087c6cd8e131d16076401282610bae0d7c1b1935f1c69175e2ae864f09ca3ec418f86a10bba175a10fc0050cba087c7488ddb0ab31404886421f800a4dbc890821e863f15740bb84e506360cbc3e587cf10664444295857e843f13947148da9004a0db40ec855d1f621abc70040d1800a03442738ce281a3001400393411ce24dbc6d180d1063e12ac257839b0ab213449b28e23004a087c3e58331080a338e8908ea2843f0c840bb821f1066074c2f392991b750dee971811f01a90c7e25684af0a1a142c6bb421f8642434c41991430bce177c1558dbb07da3a8a068c35f26be390c1b38e8480131f543a59310800f087c8c28ced000e001469584e526824334004912119c60c7c3e88e4b1a3e398442780d10bbe10146e7909d0d5637ca18fc21f230a33b4695855b00c64d048668009000e001427284a90956338c3ea87cf0e96444403f8583023e4daa004c00509ca1bac37186f11c161b04707831f224238a42ef8009218e372433986590d8a35e46f7400983ba37bc0048d9082ab143401581a90329034619090c7224207747308df31b2a177c004c6ab22bd001e0128021000e382c0688d16800f0094695855b0012001c00284e5268243343608e0f224238a42ef85410d5637ba068c50306464d0437a86eb02aa1b8c254814b0de212ac1bd91210306460c12a81dd0d8a17ec0398571092e1384068925d0a4d34ae6b98d2b004a189c7114d2b9bc634ac6bf8e5d1ae6018c18f8de90f961f543a58dfb01aa047c03f4dfb816602fc39281791b7537a66b993412242060c31384e319c6388a6f1cd73000a054437181430de237a401b80f9108e19e47428de304ee2a0c32e8bd29bd3001407c8de3268239c4742865d015e01741af838506fe388c72184e925da0ff43e88817088935fe25684af005a00ac6bbce43235e35fa6b9c2610dd61b8c25484ab0d8a034c24b4d7186e23892676c1d3230a087c37586e3095212ac6be8cec99c700149768ce299d7058c387830f0fae469a671ce131d16399c20283328fff49dc19743e78a064d9a1f1c72507ce20ca1c7ca1708f232ba10fc38f07c6087c6b88ce326821b8c37884ab0ce21ffc6b9844d07f633aa6b9ce73081233223ffc4ab1d16399c20187fe99c70f8c1c7821f1ae24d0425484ad095635cc7458e7307f6338a6b9c0050dd6195c7338403265535c60028e611ae635c432b8e509ae71b8c37886709ae339849a08e4b0806001472893411c9635c464e837306ce345c1bd8e2c9ae312b41bc92f11c59347e25684af0a1a142c6b891af1c5933a604481611467485405346c1895a12bc286850b1ade46bc703421f87c60e3c00286e30de219c410f8e0b1c52384c32b84090d8211349a08e0e8d8312ac675421f8de20e3c371867107c6001425484af09d2009451983330f961f543e790d90e861d2c8888ce90d82196432b8dd71ae603e468f81a9005635dc9a1821e9aef347c012835f00a935ce00284ad095e35cc8d78d771ca20094274825b02fa46140e992fb1d09087e1e8809f043d361625684af1ae646bc71a4ce9800a3a2c5198e610de21b8c33886c10cba37a4674916b09a644326bbc0f9071533a674584a9095a12ac7398ce3889a33a421a8ce2946710342038e8a900312b42578d85235e391a360c6c11cc23a2c2039341095639cc3ffc44d19d51b0637586e3095212ac2068ceb19de11dc3638cf289ff02fc11d43e3871e4d047348e91000a1b8c37886711cee0ffc32b8cc887c312b4257850d0a1635dc8d78e38871f42ec3ff86c11c2e009400284e9267e39a4031831f095a12ac25788011982330c65a88fb06660f841f1838f0f961c944198027068213fa400d33f1cd20ff473b46c18ffe1bac4008a331bf61b026abc4a9095611f46ab4dfba67e101c7334d5789063342519c4012655200699f86eb0952050c0a584ab1c1e11349958cd1090604bc51047ffa67e392c7298e0b08021b062548143029612ac6618cc508f204bc50e44ff8a0a445c71c43ed8bde02fc12c823a87bf4b8c93b8868801f462c3324005946639641ef855b09fe38743608e8f268239b422684010ffe448474e85df07da003c002839521fa21a23ffc55b0ffe20043f587d1072a000c43446c19aae12ac254849509260f7c27f8e1d09da28cc72c855b0ae6018c0129349248d13fe1ef85730dd61b8c25484ab09fe33b43604d7b8dd61b8c25484ab19db1b1424946c1a68239b427f8e9d07be15cc5198e590dd61b8c2558e8f0d86) (ReplayFast.packedGroup 6 0x86c942528395b610cc56a48018dc21bbc9438801098131b662a842f18dd314663a8c51087a31b2400c51d100149de067801ea4eb08ac8b1925d828a09d2923c3711d5d48b6302860313a948ae32c9086a433040c09c516b8d0611fc081916aa42b11dc5e651fd8af62f528f8c2db24a147560c492b0a3871fe43e251b98a2a15428ccc15b05b60c2a116c297045945e626c84dd0b7145ae093915fa3fa451a8a1c27504e603ac0cf4e73890e39ca89bc6e90dc21b1288bd2c90d0a0b5c43f86b290fb206c43e51078a2a153a3dacd3d05ae04043da45638ac6164a356c5b30d59429611782c093630ba44d8509da50e361469a425d84ba1b1284bc429084a03b41ac509381c60a7c263422d845a480a084c6890212114a835d06b16b210cc5a9506b887e10dc5a85049a09210dc2178b4ca0932d2421e8b52a08b14d429d8a5290030d541ac8015100204ac06a4fb182220fda751c6030d653a760ae892e9d2f182c3028ad09d1f12045a04e35885638d42124e8b9966327c3058bc69d0b337c3058bd49c73022c06e8e389cfb1a0c0818e738d6647f40934e718c1a2f4a3acd2c90eb138e619f86391c7139b617189bc9ccf1c1c25d4e618032005404e4e5d8456442a72cc0ef04f1394e24184b49ca3037420d4e4b8dc21bbc3384e47a33212e2721c70715bd38fe3808481096d38e690c83aa8f93121417187c89c6b03a41fb47298456458a225c44b0e5121b6431886c9c5b1c2c25d44b38e1612ca583c7a304d526be4d782e3160d373e8228dce9c53434c8a14e258d4620da1a5c5130695388e08d811307ed387607782769c273c1c82f836520d5383e95283f69c17040c941928e9c0f381c7818efd06c23bd2703ce0720920da482c4e0786ca0dbc8344e018dd21b8497c4dfb87b6103a6f9d10504f1020638380809bdf15ec64742c582360b126f4c043033d378e8aa86648f0318d43c04dcf9e02425c7784dcd81c6131a283c7710fbe141a6d4c1631b5137263d192b08feb48b43fa47e390161f8a527ca4b148e0cfc5274dc182c602026ddc33f083920be869882e9b630dac1b890488f93469c3eb87c89b531c3c91987c89b4719648464d9d95e62d3c3028b4c810310fc007c00f097501f631a866480070204001807c9b2f008c6cb4d9b870200e49974d9780a6441c42c4d95a31612ea6c8c60d0c162d7a003c02306e200ac0aa800700a5362e2f091269b0b00e41ac4d7fa4ea0cba6bdcd1f1b9a05526bcc19f1aef004c0e6474983b61d226b9c1d9212535be2768fb09a1f139c6874d63804a4c123c0c6fd0f0133de2058cf6973b14545ce460f82c2183a32ac2fb0ca9357628693309aa700941994d4d83ae4b826a5c15f2455171e17585c69a9305848bc4d4388fa47523fec2f70ff9345e0ec8d168de3096c3784d3d85ae4ae269cc15b23e134d60b790de9a630c6c89b482f82ee20ba3e4c70f0f9134ae38b91c29a3f13a498f4d1780c215740dc4cf789de0dbc1984ced81760352671c64b25111e0621d8780988b18d41344c43837a4cda3fbc4b90fee0eaa5cfc04106ad2e762b184f109c1276e28e835890031bdc37784ad01da10ac3f4c03d02ad1bc6890910d09ee4b72375d23b04750c7e21a831e8dc70b1c16589da8d83086c12646ad8b5e1382307c087252a47022b2c70f0fd114262bd86ff0b851336044859f075513260b987230981127e037845f07410f8638886708747059c423437b8b3e4d3218fc707254d09b65648435159505fe280825d02fd05461368239002a4c52068c50104ae060a003c76b0e7500160688007000a46146bd40058ab200140a886e30de234f418f82771a620dec3398d630cb20dec6b193411a9a0e8c60382651a7209545e982471a850e8e1ff8d5286f74d046a684ad095609848528d431a7209041328b9f173a0f745cd431f9a7a001437184ad0de212bc8d78d4b224219cc8908d630cb24d046a684ad219a35242028ce70826354a10fc17709ca4c02068c6eb0dc6034436480d1000e087c6aa8d5d0d5e350a10fc0071aaa1b8c378821f1afa431c33980050952050c0a584ab1ac634f4097865919fa33dc23c8a3c843f1bac2548143029612ac0ee8d55058634d40978d43188a0ab469c81e1817e0954968823a81a3001c27e80d103c20602068cd552676052c37582c3000a1b8c378826104aa096c33986c71a6a350c6b18d391a7a1ab415686591895001e0038565000a0344272800726de12ac2579365043e4d041d183e1063e36443608e0f02ee07642ae8321106a424c3ec81e5073a0e6c00984d7222e381c1b384130a0e067c6b7431f800a001c0689365043e0f841d1934126de0c7c1bd83fd1b2d0dee9b791211b521394012836d065e1f44427936f0cae0dea18fc00501a21394012800726ca087c1d1836d065e1f3c88887d50e961f2c869831b07c211cc371849f0de212ac0bb806103b21574890831f264601ec7d892e30afe20cc33882f30556310c08082d702b216f42df8509024e1d8444543e187464d04272936f099217741f0802506da0cbc3e590d3099a177c2f391211b8236a405f825526460aac11d44cd89ca00949b78d9703b23ec4350936887474d041d18e670bbe448474543e1a6821bac0a58e0f0bbe179c7148db105860fb21d1ce1326de366c18d934109ca05dc2ae8e672242)) (q (ReplayFast.packedGroup 6 0x4f7614b8e1ca7b70a942aa53d9853e225a9ebc4730ac9479e2a5933284d3479c053421d843a09a29e8c54527a14f5638592b2a7a70e641dc53d18a92230a361c7110d851e2629b8705010e20b43c487fca79f18fc15392871a6a0dfc9d853cd8e0a4acc414882b10de215c32f93cb8dae17129e4c42100820d6a9e3c63f08550fbe1f78470a12f1684043924e9c6b133c26990971c6a0fdc00a8358a78b182c3018bc6a7872c5c1478b2e959b2b345534c7d86aa31f49e0c5210df142069639080a77f1c6c26053bd819a0bfc049925902ad29ce29a8a72a45348a413c536b8b424daa9ddc2d105ba306a9c5c15f0619420662b82c7185941d62d081ef0f124daa226d075211e1134840536b8e0a4daa91ec5a5247a4e2c0f74d81894e0bdc2d28d8103dd4ee68f380a4a76f14d433251f3a3e602a29dac4c9042d4ece3b78216a76300e402e4acd959e14d45664de39bc60c3a705c15905d601e4705456d8ada0e6a9d7c2a107454dbe382936e9be703bc671866b1bd237ca9d6c16d062d4eae30f86ca930f1a444c353a78dce1af41f052338e12058c397843f24654e462a3854311854e2e3fc878e870314641c08550a6b31c2c9ac4c6b859a266260cca89133a0b2c54a49ff93fe306416b8c6a98f7266c55182d7150d28ee1668a3a946f28dc63d52f18a721702970cacf085e2b526b1c4ed1ac531de3828c76a41b1a3497051418b4a483267bc02319ed08b6322822c9c3b192c70e4de98a4a37a25d0c4eb17410f8e19083e297eb4bc48a045158dd21b8428a85c917ea1b12652d3a7271632bc2168ca4a71f31446068283051e10e460353878b6e16ac1074f839f064e3c9c38c64a71f0a0c1478bfea70f0a1c5f24bf58c464e4258dcb1b17ea0a1c1478be2a5074a0c9c34bf597ea0a0c62a49db8766276a2e4c5c9271d12de38384b6a753444c196400980120cba9c5d3a708764e2a9d3cc99193a10d464a4b019602062457153a583621ddc3e053a1a742267a9d1cc6318720b2c51253a195160b2c54b537996324de44da51db869a338a8e8cc5b05be2872700c4fd030105c62e7817094ff0a1453f4a8f820604045474be997d23036141828f181928b65168a13087a28d261bc2cb186d170e38591d10b8505c637486e102e20984362417183c605c258dca9515620a1453d425d96364da20b8d1db04ba05c48d68e00a73f145427b8550a73b2c5c2b28b2aa7372a542b28aac9d673b240d38eb29d4b3ac40d38ea4a733291452a828514813e0e5608a97050a29f2700ce01041d3aee7c18f07034e3aea7c1c1ab034a3e0a003cedf1ed63fbc003900aa20f13dc883425d8dd21b8412e53979da64cae7b181a91fb92c769958b1ca5f34bec97c4be998f20a1c5f45367953e2a041428adaa5ff3ab41b18eb099e314ec29c8cf0a3b713f42b14b1ba3b64d9a033c06725fd2c3e58d89b705962c3a0b8c171062d4e56147828715f9362e0118d8aa24f008c89340078352001a9c9c5df0c294e4630f8552a71f14549c6c4f10aa14e2e2188ca2a7130a3c6265283a50610dc21f8ad2a70f2ac48c98aa6a70b3d9c80081a91db14e0e5588aa708762ab29c0c53b0a72336a9bfc4e509da415a841c6e10dde4d52828c0df01f517e62fc905920c60ffc82845f98bf20ff420590828bf34234202907a819717e406552458aba0764030924500f52c7658e8a0496172c2c4fd8b1705a630528f4c6e90dc21b228efc70d23be47a258ecc1d05a62c729bec47919852c2e9be82df05962c2a9bec9b3059227b29bdc43b143930a6081810118514de616582df16194dce1698c168deb1bdc37a9371a54a0fca9b7ce2d0a6a4d2a9b5c5350b894da6386830ea6cf1c342e144b38966473e8e785c0a6cb48cc397535f86ca3d1a9aec1630e1e12ec3eb91e4a6574cac4f982c913794d6e30f8672a6ab187c33a532b85be0b2c58852f1864a0c8c1c54a37946e0b3417189f2946f311c1658a36a21306f494d4e018dd21b843628e010c3616c215ad29122120ad26cacd95059a0b8c4fb4d95947a0b2c6254c458dde4caa360c79f0d8125e638384351b2a0c7a4b5c92d12f115a61b28f3e829b05140a6807301bd0ebe2b483af073515ae37b86f50ad60744978806902ad0ace6228133056524be1688c16806300c40cb492d925a24bc16b896aa6a70b3c1688a0aa3df12348f74b8f8112021c5c7516b85d245aa496c2cd05c624b2953d155254d4d260b184baa687163c27046b190c61ac2007c7070c6610d400740cb81960fda99fc48b0d854976115925d05810d2e018834aa66305840404dc18e123702997d32f05ba0b8c495532f92720b6c4b1532b87664a1a98fcf4506d63d3a98acff320020d8c7f45311859e3052982c1c300e54bc603692f0a6031c241854c7b940a307416b8c7a983f0b344f74bb9859a27b2503c51d06b927764ee8bb9183e0b3c5034c778e0e1c2463b52fba5f60db41b98ee2a5f740641b78eeaa5f340cc80a83711dd14bc62b581d0a5db11e42418c9698fb14741aa45b9899e16e23cecc7d140e0b5c60f424984921e743df52e18c3645fa95cc2c705b60b744fc4c6d85162fd2628cc5118da10dc2188c4ea283450428e838a8b7313442dc529985b60b7451e4bad85b60b1c4fb49dda53227741658baca5330b6c16389f4a51f0b6c16e8a3aa513) (ReplayFast.packedGroup 6 0x2e526fac1611ccd374e0718584801b1784121800c9b6b192c72c421b85a2086c39592af2509359e0158d6687cb00b419090d70e4a0f941a44d9983ba431a6b8c4f72219359e0d280549a9f0eb45cf4d1ba7e20fda2a6c4d909a6153222ec45d0ad9340e2ec8554982717641e94beda5ee0ce21d4c08902b60bc4253936926a21f1490c83a88b0719049ec43a98f86215c3e287f90eaa1c340af92ab0b3e022427283a9014a156c03c80750b0642fc6b84ba18906159257dc15f05be01e48f949cba7be222611591a88d5318cc21b93b68d470ba430286b88a23075c2c190bd2265143e38e88888a0b134426e862c872b4bec6e742ef93964ae49a989ea820f0bbc083862701690bbe1778db5020e02d498d84d321850bbe08380b50346053c37681530dca05040a482fd0de60be46fa826104b63a1c6e9867504ca0cec74086c50d56304c5f6828f1509041e0838e812676353c0838e811ace36646fa81d51b8636d415681a3029e0bec0a9814102920bf412d8dd304ca078c57d4107820e4484743419386e2365a083cd4f020e10147318df50d564b4c6da84ed03b6064c726930b1b321dac85e8d4c8327041c2028e631bea076c01286ab0ae64b4c6da81930bc213b418d81a302ea053c0a0855b21822e842a08d6f074a096c282851306be38c46c280fa832709146fa410789da0c6c17d82ff032636649848e4d0ab6353c0128d3100c61f2c3ea87d121b2213c1ca9325074a068c0ba8d0305de370c6da85e11066144c28685110a1e38c473c8d9b1a3600ac00880b9020e164430986150dfa1a8c354921d1075164627b823f0305064e2c881931cc5383e26e83f68b23353c9698db5225e0ab46fa41939b8636d42f080b9032634c46a741938aba13b418d81a302ea1f2c86988331a9e018468b8193004a1c92256c4ad247d108e2698590826307cc0cf40a988460d72051c0a3026202a26f5c7050f821f0c4378857279619920a2c1450581115625c926908a937160d281a90cc936b634b90a49b1b133c26c862c9aef06740cd84d71aed35168e791c09a03410c0ec8f9a85670b441594bdd81364fc47074b6d8312021c2d0887b2426029a5b3c2951c3929de30f852c94b7190433c4a598b421e5e385934b27a91e0e22c83f08ed34fbc7388e848bcb23d400f45e38a6e06c2182c0b928150c0e27684e909de4242120d381158214d455f422587fa102c7a5422389b613542a741e999c637a470e41e785160b74302824c816f190413a40b59b8636b452c8d0103460bec17782fd05f21bc46e282651a8a296c0f181dd0ed237ac70f8d8d17ba09046a68303060a07a40f387830f2e088c11280b7016a17942f1915694b70be46e18dad03461bc46e2826505f60bf45b38a7714f2296c5204a598de2296252dc2c91bd529660d182fd05fe371452d8dc31b5a09943b48a5916cf068c0d390c51c311da60ee87691bd5296e6e282fb05fa0bfc17c8b6716da0a0c52d4e39875a366a70bc2d7182d376e676812b21d535562d28e388f67187ca0c476b8aba160a113ca1d199612146624197865a46d4687400d8a1a09940d3853f107a1dac3c98197001a089a3cdc00522d2433470b87b3047e3554130825b1d22376c277879b1aa61f4442786130cb639da3d9c7b304c23a423d9c4050f6536de93c88588f674d04734479b8bc2177c6db93611cd10ace140821b0d0a1814159879b04950ace3d087af05651b0636087b28faf4f543eb9368a4a311f493f51ff88fa49448ff8880a83b0a9c423481b8c7e1092406c81b101916d617f85b50df1046608c941ca6031acc90f9300a85713e42c8542984f61dbaa12c11b24120fd4a1254278236509634e82c091130a9c8a9430d91121f1c18654238c7e4452a10d1550cc121b6436865ea83f13cc312541d822a007aa0dd41b081610241ff8e1508ae3832a0dce11080a103473284571ce9506638882a50ce9505e73d840b1c3550560a38470a413046c90454138d2a1a6427043e989de0fa2a08c40d1ce9503e012839121fa0cbaa06c7190c7e19c28dbd0d725de38ca1c8c4a709460e42244c4a3094212221f4c405066246dc25184a50bbe0fa2434c4a3094a10142ef940d10d112263548488a81b46dc1f452ef894e1294977439180c60e42082c0c1003d0196869806503760414392540b8bce089aa04c45b07ee0fcc321928680af015c2634d718ab60e52029c02100a5140e0158d70830b140c0c254078c9e180c314908aa80b1c6c8b9523d811648f2a01c183099e47d2a00c03700b91ab630b861d0d594ffe17e86410df14ff63869096a65301c499453f780864fda9fdc5470a8613827cecf9d1f420dac76153f99e7e3d141b18f4ea7ef14941ac53f58c8e10aa9f9c4d709a2154a745ce8b1ce22efc3028c9c9ce3180c73853f18bea17c437c53ef99962f2c3028cc8a7db146c0d045eb90da451a2f4c5eb0bd21be2953c15f0e124a9c187412982b20bac03c8128a7d7140431651ed82be0b8418651cd82be47b26ebc08b2399374e6eb8dd302ad4fa62d2818910f54d963879364a7cf05bc38a910b0cd6130424580caa7cb1d6c3df8306a6cb058c9b253438c7a18ec27043a38b124d0a151c71d05460e8a2c5c7190b1618ec30b867284d3057c13453e38af6402a9f0cff9200a10147f453df8c8246a414f83ed011d)))) (q (q (q (ReplayFast.packedGroup 6 0x44848394067864a0c9c00b9065032e009426a84db113e13bc0338d31066241c41af8363219241ba033c4ef002e227c194832720da177c26a87d1109e44347fb82471a1e4e4c309906f0d56193c83885d10445005e8c28016805f02e415682290f2a44ca00bc01709de13b4890908c802f005c44c855b032e018c0128139008e13541978d6f0f961f543e790d90e9644441c9807b00fe446c0c186ff02b2022405390ad10561f0c9ea8d3900360a84287876f119247249a04017832e018c012832520d2228c19780670f961f541d3874b00f601fc0ac809f21b23a0c73f832920f60c94834819700c604e40238017235a01741c490890a16077405390351f521d3409081770ac24ba439a802f07c5019e0cb8025065e1f2c86c80671f5207748d648c1a1fa4c9245dd0590d56405245cc4ef09d64162452c10f0579065e0cb81391e9e0e24452419789aa060c11f8323064a0ca429488bb09d24fe47a488b91e4a23048908e85032e3d4a460c5df0bce3d4c12b8f1c91770c8c79f48aba03e0d8c81948a58272005c26a84db00ba359446848a386be135426d832520d20d8c85c90888aa7135419184db0c9e19642a9905691330d7c09c80af0272005c02e482fa4d22eba26fc4df09aa18b21f2c38920ad087e1c48550827304e426a832309b60c9410f90b91b9d0516115827304e21b9c0a243199e1e076c7ba421f914a4d8409c84d509b6087c8bb831921720f944608f7f034a22aa1f2c8c1035606a445c8f66863304e446083e51d723c040d388b91db1087e09c88c1114a087c18c83e51e0213a40d38eb9235646140f281f11d5e3c0c76380250efe345a1f2c13909aa136c85c4319a6c20a5c76c421f827222949b080231182226418c8325065246148d681d303ba228c41788ab11723fe47f98f2520063e3428580611a3e1f2c1f2821e9173135488648ab9cc623da417c323064e06ac0d28fa720de42247bf937f10b246ac3e581e5105d22969b08139002e0c8c26d8ef1118222947f481ab034a415c7bd91ad11460682452c8c109aa0c8c26d8297054a45dc2a98f7b0352415a451c4d509b615442a981ff2356160a450c4ed10b1227e19183270652412c202906c913b13b40ec857f2226216244dc6e70dba19d242ec71126a904e61928323071617644528139003605cc391941d044504e646988a507920eec1928323071614a42ec93bd11a24abc42e827b236644b406b80e3113a226c0af890d0e1a0bc418083270652085446288c71176167c044827d0c72171445c90dd10b6034c33e813911564a4c2388a8e913b038c14188e290bb22941dd890d255e234c38682f106020f241928323071614a42ec93bd11a2088c10a88cb11aa2284451889d0b3e18e42e290dd10aa217433e87a30f8e4a149a38219055e21e444f48d5a6a223e2469c32506460e2c2ec89049197038c14f91b2914b0c94191838b0bb2235419283230716176445289210e1e4d2441887c70e5e09ec8f2822311961ce414488e911c2190490190a10f6608ac4fa48a5864a0c8c1c585290bb24ef446888d3114a0efc10281fd121e006c11191ab1192235c045870d105a214487c87fd0b06239a452c32506460e2c2ec88a50e1a249c46fc50f0035229646988a511ea0c04452832506460e2c2ec85290446085446492d3121e4d44144828311be239c12a91a891eb0c94191838b0a5223d400d88d70b42021c46485c510a243e43fe872d11cd234e19283230716176438588d32692235600d850f0445234e385832506460e2c29485d9277a234441588570b8a16842cf88d3077e07f446a48d387aa4b4c46953bd864a0c8c1c581d3218900c62898030a76f1b9c3625383810e4e060b080a4a52b058494a84b8a6df1c148e4c0890b3e14dc8e445c382c2170a9b0c4d503054d2e0b6829b062d24361928329094a129c983890ca6834a44491532d85421dba98dc57b0d694c4e09d8846924f4c4c491870b124d4c4e382870712414c160b3831687af0e2c1eb48f5a60a23d2985c32706524cb2982c1fb235948169029290a5ef4bdc243848512254bde4598481116d39ce3068e7288d7123423545e5887e4dba00dc01d002e006c2f252d38b6e0c94193809b077141de83b9055080a421a957c32506524c1a945c3291c9949fe38f816888d704442355239a4be484c91c50e38136438a05bc22b016d49e60b2929ca4d30b8c1774baf85de4ae45d7523f890e288a90ed383243a2b6c21e8acaa43b10fc21c8acea4331a441fb44638df2118c68d4d85878236128f9c277239f148432592ea8feb1fd48a04f6983123da28dac29b1c3942fe08b93049c8f057423c8e469893262c4c2843b131128ee38886788f3b1e744faca3b13ea0b8c6244a3b859628ea85ec0e91c6142962f683f6a0871bbc37086788c2f185c30e84e09b47368c8444f9b82ca4ef27a5c2e918452b5621d842d15a93a4638b93129d0f3f9c1ff8ff09d0b08947a484051ea53a0628082610c5939e6290863f06b939de698802524f1398e12d82611cc5126622b84989cd3318421d8c5a9ccf318421a8c5c9cc74004205900c9aff00944a1c4e90a1a35fa3a2c943050a24fa261c2ad251606ea0dcc02500c201ec3a2874b21a61f540dc84c3065d3966882910a9c9b0394718c63f0851387e0de81f89c33180c8064b95850e) (ReplayFast.packedGroup 6 0x8ea257c5b7095e0bfc5ee48d58c1a121c35945b38dde1b842d985af0c3219d2310cbb913f50a5631c8e50827b0a5446a925d04ea1b7409e46198c421864270485f9bd2338a30ac5e109d61aac2ae861510be434c3c984c2874f0d240d583a6884b109407484269e7b15f49044f1da42a2f3a787c079244d3bc631f86749d0f1c2c2e24e85810e391a094c75b025139fe1b08f469cfb13cc31647e980821fa2739c5490a8a1382705c47f1c151cae08d869d25760fd4160456f80f248020e6c0710ade073228fc51f0a360012360c6c10e55026604c801e9cc7066491443a385be485a0e2c3a3038a4c0c27048f98d0a23e222ac10302ba1152723c161231d10962128ce30c8608e2411c13f0066437a1a3c823068d36ee34886c49acb1bbc37086729a7b10b49ae45078a0e00c210fc51b043d344e28e93c0901b203426a4017802e3e6a30bc0170c2d0e8e00b83a2820b005c0824c45802e504a08cc01702312fb600b9258975f005c9e84b9d802e4e422c5c0170b152a3e00b934293eb005c90746ad802e1ab24bac01727f5249e00b9050829b005c0a64925802e49da491c0171739043600b810c811b005c0464921802e486a2d8c0170b6100d600b8034923f005c88c48c3802e230a073c01701cd037e00b80de8b2f005c2cb401f802e007a270c01709c1247629a92bc9237123426447f5867e1fd2448c4ed112101ee0a4807a91bb0b5446e46b9851e1ae2458c40911610ca631a8328905f0c0441746a98e0a1aa23ebc1630fad24660af93fc843b036410e491781124732400c16f100124562198d54816f0a6405b47838e1e4d22054c52101510fbe2fa878280af038402b4115822a0fba489c37917d9024e00b809292234e3c6524801988a2002487c2c726a524360ad91f09217057c3a690ad21f21f0c43d86d1061d24262878bd2920b1c549174903a3ca43ec0f749018f8a0c1a47fc0e304f123f63ad8827252123e60808e7291ef059c92b48f583fe0f52477c5370b8923b607293c691d71c2c2cf91c724bd23a621d8e3e91cf1c0c8f64269811209a2472c15f26d1238e147853710f9203640688808d8f1a4436348e18f8e34e246fc721108d237637f931a91af1c2413448c98c7e4a1c10582a7276243ca35cc53711911ade35c86cf0d6d235637386df26260b02469c33f0fe6202c1d586d71b75179e2f392b491a3178499a86129193058c2cf887c918f07c4107426da32609b2462ccb1142611fc65443098e064d1418448bb8e1e09a245cc2dd145122de2428564916b005c34b869b27f522ce0118d6e9163102c1ff904e87f7102420383fb20a5228e16b8bba913f05740ad815912e9226644c82dd05b628c244ccbdb05c6275243ec70d269d213e75b8f7106ca3dba198c4ef0661212615393048f930dac7f147b19dae0d8c76e479986ca0dc47fa44d58c7213523cac71126b504f609e88468d63207c909887a8c230dc47d245e7a15e207a2e8c60b05164a9a2b0c48119d5154e38986930baa1b1206dc0db0897112c02a44db8c6621f444044d587ba39421d3d0d5261d0ca629d82872661006e1429232802f006c00b4327851e1f22192c2d723390c8e15e82bf0276091e36e8846803b1ac4413401ba55e0c9426a9405064e006c123892480370c9c19284d5280a244c1d388b70036007419183292616247c1ee847d209e102c06a861f20fd091e19284d5280a0c9c48983a7116e006c19492f70aa6091c1fe902889ab006c47e843112110f9613f91d4864f136c00dc911074e22d4192832706520f9448c84c902de130400d93bf0df61b7438a815b123611a448e891705c6121c3018e7c87cb0e9c45a832506460ca424183e5209e102c890907e87cb0e9c45a8483064a0c8c1fe83ff224241721d3c0d326c10e4e743840b07fa3ff2192c3a7064a0f94957839287cb10b421a89148727244421d891a864b13540c1850f0036193c1d384b108e6034c12a91a907ca10b4459832507250f969458911118e22d4472828317410f8e29b90dc874f240c47e83e308220f941f1843112120e9c20583fd26c215841fe840b0652098481785531215158619482a50c3e272c7fe917704aa238c7be82651f990e9e1f1850f0036047c123855305b60b2c1d385d1230a15822e8c61f11b90e9e1938329074d1586388801d01aa1b1437387b28aa70b8c46f44df867e4502235d02f07fa40721c9c46b0725136e21688fc88d710d448943e587ca124445843e592160f9448488b10a1e006c47e84db01a611ac26f88dd05ba240226dc60d01a623721f2c43111f90f8e95788fe874f23bc904849a844b089479e83ff1e850e4e48a89130a1e485c00d4325823e0c9c1948393122a143c00d82cb064a23aa1c9c11f064e0ca421689230a1e006c16588ed064b482424a43058206391a123c323064a0ca4809822988264042111d2612715065e0ad8103024d04e634187030d6504863d88d3c817301e4931407b82961be2033ce851e7d00be27785e1060a1e644338d12802f005c0e991ac802f0ca41918017209a0c9c82584d5235a060c11f806704ae40547e185e7005e07747cf406789aa060c11f8323002e416c8c2801706464054194904d0bbe0c9c825813909aa416445c88bb0ab6447c424884f221a18447f485530cb20f9200bc327002e4094193801700ce)) (q (ReplayFast.packedGroup 6 0x14b2162ca9504fa29ea15dcaa9154e10b45564251957a4d7454b40b187960f140e982030bb2082c2e785db058a05f40e980b1015a02bc12882bb03a6431c89082550302133c8a186e726060afc9878ec519190aee6b590c7028a06042678d7884a3074c8c18d6901de192c15d861127ee09dc1288db485770aec6b54d6983a6460c6b49330858b074c2ed85cf041617641e683cb078a36b486382c49ad346841aa42c583a602c405782c4922324440ed81d51f2124467ef81d91f111846323861103b236c2326c4951b761272162d18301f6437c0a78b9f029a06040be8d69058a133c26980d30c9a1be43488911066a373c58d4911a506329489989111f3935a66b4839a858b095415f82c50ad943be7c690ef200536b60e980b1041602b40578203079a0f2c0be825b1b594cc63238db103b60e5298fc22725fd36b60e9817d1ad60bec0e99183225a437c89080bb01a606046d6915d1f060cd4652839323a23e726bcc4d11af10aee17e80ef0c96055c15d86f8972b36d49fb8ce28fd31fa45e9828f17294c6e6448c8f141a121498ccc89242e31324fcc2c905c227e2611c2df05d60b4c611530fa61e315c16a8c14a6271c4c362530f85c20b24616530b811a412a173c2d905ca0b9c50552ff998a159462d46458c8a09d297bc64524054636383918d256539ce20f86f88d371a6c34b8e72a5eb21bc40e4f458e0a199267dc7070dfa33ea2b4ceaf0ad23d12974c6ef0dc219d2969c51927e94aee37392baa57b2a3c33852bb8ae21912162c69d05894ad638e906e9cb3396433552af800a0d6a952c01901392b561368ad4a53b00fc0cd528b8c8a1be2323c64725fe0dc49af528589b2457293ccf0320b20dc484452778e22414a15ac99f056a2a2a934c29724053cee28f81a08c8f3cec7a0836b1d5510962be8424895b12b432384e0a4c712144e84e7f9cfe3cec1b38f409cff0db473f525da63e3aba92cc3bd235d19660e3801e874f19641d3525782da33b26d1cb571b45493e8329247a05e4572679cf250cae3c9a517ccef19e612145174a35947a120451a523d9a260d62322c6490c8a1382237c11908dd3ab61b983671d5948ee5f1828118a948567698fd506ca3f5a7ceced31faa0dbc7ec4efd80d20272762d2151d8a410432d90329d8b196432e90369c27384c80c83672021384e1b0836d204136c67098db11dea0d8c77e46119f3a48ec3088ec4a4770d8c1b28ec8a45f32649768a0ea44f2a3c339522180f227ea90dcf4f248e3cfa90acfe11fba195c7ec400d8cb2139c0065213a41e1b9c3ca51c7a38e3cd2907c61f23e31c4436251ed8dce1b7433951c9a3da47244fd51ed85c20b7c50c51e58caa19dc24951d782ca43428eaca8f123d47362f484e0a3930bac62b51c78cb23ce227cd3330a5a13e454751ad97da055a20cc0bf003d105e4148825101e206420b84190da604cc22951ab80de055a039c073003d165e2cb8426a33b205c22051938de61b9433a504f80de01ac8284467a09e08e203dc46700f514462ae8510a31f4e9418751779216245a57acaf515dd45b617d88b50df10c9e57c89ad15da2bdc1938a3ea0d741ac5978b29086a2caa508c48508ee284208bc1170227044c00f5133946e2c2c21f8b128c7719d431d823895eb2bdc2198af4a03f3ba41b2901e89e313c491050878c9e39c421d8481210d242e14181891215446e164935ca2330bf40718156a1d7033c049409182d602440ab4699872e1a64a0a83b8827b08ac09e50e78e2a122c26049db883e116422d86f9000a276a751c4871d451ade30184870d6d1a9637e86d30d4a198286ac09303f143260f881cca1670eb48d7403f807e00ec0ab508d847e189a83dc4e7216501b60368156a0e702242cf924ea0e32c8c6f7cdef191541be31f867894cf0dfc21547e99506299c5e9828514d5001600287e89a2700146894463800a118a68dc0051a3541b60029278802f001400b45b5800a16d26edc0051bb541a600293708dd700143755065800a4fc22f4c0050bd131f60028c7ca0af00148eb5053800a4ffa676c00519d9414600290ea8b9b00142e64655800a1952827c0052475412e002929ca05f00149524035800a00d233dc0050cf519be002866e923f001448f4667800a199a393c0050e4d40a600290e68177001405d46f9800a1be20abc00502ad2b5656a8ace891f0444247926a9d471bf4751490d82b60b6c9f2890c908300143f483588a7f139c30988410a7d4096131916c99cf17649504c73831248f23cdc28f18e5153e32b8413199d12ae26c84d30aa112a62198ce68287134c2a74005800a050c3cd84a909564bd27fec28f1b293fe626c862a800b45a40024ad595aa2b6a1efc1d907bd3fde277826511a13f3628d85509f87135c8fa438f871e32aa7d2c5350a7226a2310c62114313e6e14793189efb140c68f4ce5886e3392481c08b0b4a240a7bdc1870b05355e10383d487c718cc38283e282970a344cf41439aae11cc0a1814b025d3dbe7b7848108ea33527a9cf5319b2334423f8a229ea73d4c514847714413dbe665847719853d4e23c848519a93c7678e8bd49aaf12ac6ab8f499e92120c9be4f49944211d450e4f438b3e43726abc4a9144612a46ab8cc49ca310ec8c44bdd853e19042c186790a3647d40cf90a121ed2ee613b8279052e) (ReplayFast.packedGroup 6 0x1a8a5a1c2cf23fd2c9e0649408964b192c6f94b1f96e62a5c0c48be4963b3194633860318b52c563ca8b1e962715745a243f9a66e0fe2588cf9b17ce0a1c6374b0f852e225a584ce6918c90ad615a8abc9607319c24289fc9603039c13a4aff95fe2c0414589af15812c0654b828d18c92bfe53789af17652bde26b8013033d2bd637e930095d748ec13e8c6c95cf0a2c8544ae586d23f8a53fcacf14fe2a6a570c0c702ad08be11782be856b0ad45614a9d886a331254ccce519dd29e64ce8ab305c62a524f0ca09050e278252eca7914b927ce5a990388dc727cc3718bb7059e3072371c6e305b62eaa4f9ca050dc627ca53ccc7b05c60b2c5494a5d935631ac4cd4a4d8d9636ec24a49c18dfa181433048a391462e8a487c90f1e9526fe1658c2c8cdb2e74336917e937b2e7498949bb96ee06245f54915953a2a6453c891514b926c625889b0937312c465284a9887210fc25449b7939e2ec41718bc6936740bc68d49b19206089a4d6c9e305c62f8a481c481090628a200ec701003a12e2364c8ed01ca366c07d45618c7e28ea256c33521864c52208c4ad0df10f3657c89ad15d90f2e52689b1164102466e9816b007e02440cf43c58e261b22193c25502f9082e14689af163d0826037839c816300fc0cf4051841201440588a4882e309ec9b24051879a0142086c15b061d014602882090162082c58c40ab85ae2c22028c0ab00a202c41048327021a26bc0b89365168505c6055810d135e0c9c0b58051041202c4481936501c62bdc163935b162104361e58327021a02ac028820b041202c40b880d3078a2cac58e89bd16b219540ad828f0e1214ec3188de2878b0c9c055820b041202c4057936504f61042193c0ab041202c41e58203a6c2080c595843d16b1080e21c843b165d0436055805104160824058810d0ac22c3c52683270162082458080510f2a0a3c0b1830f0f7a43e43e2873d19d6080c57383c5052e27022b0c0ab00a2082405880d30ac226be144828f17a504360558051041202c40868b0f0f2a10fc1e58ae28f2b26fc1718b5e84630b2c58a410d80a202c410480d307960432055c5d90162082402880ab046226bc5a183cb13661c641018bdd0f2926ce4dc8b1313720b6c4db8439136526e65a68aee935f0a942c540ab8e3205ac06980ab12060a7c8d486410ce603342e78b0326d9240e10480b116761e569b2828905062ba2055c0b10412014438c80ab01a60f140b5820321260f2c3ca827b0512437c57a4795935e2d34163879515ca2d2c5888903085e043c9aa8b508f2b10e439790fb0f2926be5958ae115fe2c943978189271108c638c80510162082410583cb04622b8c4dc89ae935b0b8c4d649af937609ec14186790c8226ba4ddcb0f02c61c3c2b08ceb0e5e0a943e286790e7a18fc4dd49b9816208240288b0f0e3210cc4dc863f0cf20a945aa423182d62c9c069856105120a0c57c8ae9059a46a40718aeb04624c2a2b0c56116b62d3c7478cea8ac30b7457b856115e52c9e069810d96aa2c9a055c16b015604325aacb4d05ba2d6c21c8b4e969b2bdc21c8af2964f2cc416e8aee960b1a4c9894b03a3ca4532573c0510416080c10480b113760f144e08e5d1605270657389c10f292b9e5738b0503122c9a5a1caf716270b6c4de458b8b16484a587ce6d16b52c0e5878b131383394447489c0937326e41718b5496031c243818b5e95c72cc417189b2949b0b7416d89c0937711cc4dd872b161e462471f89c092070bf40d1818916051e565718b431602375a028c051041202c41e68a510796291c52680b104160824028935d148901462ec80af12062d34058820904160144208cdcd23e501461048b4d015e460c10582030162027c7698fdd1faa06a401183711ec637a47eb802d00a21cec86b834908220f2c1e687949207176438c820b0406082405883cb015e460c1e683c50b9e4dc4481817d1ad2414a9b8d2fb271d3ade5a98eeb034a3de25a9c1ab034e3ada5a6c209218d2d265a48b4d16b210c45a84b4da6e210b45a94b49969a2d245a54327864e2f4a9c7cb3b26ba2c62481cb1715c22bfc595890316494e2687d8dd6a0d7437c8354a4d887229328f9d395163e0a0c5824b4589da4ea42bf4b299bd247ca593cae71bae2d123cacb1716562ca469e8b268b17162c31e8794a6fb192c32a451f830e06740d1851ea6e310ec5a4c43516914d865938b4d087e2d2a9afc68306114d6e056904aa6ab02b48eb52ad9a264aba42fc85f1b693d967b281a91da9426e8ea919a97db2acc5568485133904be5f6812e9b034ab44d049cd85ce273417089de85930b2416f89ee8117022c6c0410d821a04bc07c80f1213619e29a9c485141d4d3e0c48dd6a69308ac9345345890612044d54f499e923344662847d14454d0e4cf934189062ada99ac47919114a0e86f9282a5db180c55340b18baa02c2505caa514162de2481c18912052a0e17d81568fd32a0c3f449a99352265c142899a918b231450892ed14314c3e020926d81ca0d728a1c01324da0602899c1d91f31224601688909e273c4c0eb8f209f23133c26c86249b63102c6c54a0b83122fba4fcc0bb003d27ae61189f913d60b545054dad991a4e245524d79979e33ac5d94d6b952a4d945564d69853247b412b91a88163074c0be80b1054a17640588611a242))) (q (q (ReplayFast.packedGroup 6 0x2914520801b148d237e0b688de96af039467193f503412c2e55e8ab9085a2ada564cac915a610bc5654ac9886610e456449f38282053c07d49eb956229ec3a2c28114d904fe09f91968b0b1d144a842d585aa43142b145678a324aba182c70b06090b562b382d5225a161410689f303e2460c0be8d7d04aa034c15e8e0103022c2c901910b260647ac4f58203066a373c9e149eb93d64be47628ca51856315488d8cae961706042c282d5161647cc1018334961705f42c289f31c0208340f8856705aa3b1c3b88910945b26bc62a828d176127ce2b382d5225a3c540be825501a646441018771272e3f5c8e4916316151dc658d8b11087210f46068c788cb33f5c5ab458582da1cb407d86592342161232cd0f302da159c16a912d1e2a41ac8c1817d04aa034c6958ca51372211c97d8a2d0dba0b4c17582c1188d159e68182d5a18a0b542b1cd7d0a590b562b1902f225a0b5402b84c70122038c26790c3237d0b5616a8563218a085c8c1817d04aa3c622b1d0c523060e2c0c084cf0ace0b542b182168acf015c26383bf24d9158e862817d05aa08348758e0104aa464406780d3047e460c1c58d7d1e2a0d7c2e781cb03f2158c8f98b49272e0d4c32c93788ac73e0c5ab420b935e082c57642d582da1cb407d80e105aa431478a9183237d0b5628790f3169205b407d80e121e61cb41af912d218a460c0be8d7d04aa0e2c8df823f01a634ac7008181108e133c26986dd261e433c8b28471058212741df81cb16ae31247a4807913e628a416a89ee84ef38741aa8b9f0a4209da281c5670ac607e218cd37f06323c447578f2906e2140a0c9ced92002400c7f48f6700564dfc0c9415582aa49e43b8415582aa3c4475783711e510106139804104e11dc68448f0320b23e04274850282ab4dfc78883191d5e05543b887d310b23ca679f81db20293abe75781db1dd1140e28188589e233d3c0ed90329af73b648008fe91af63d9a763cf1503923b1c87781ab1e523c4278aceb927093c0637090d49d733c0478a8eb89d4b16dc7524f299e9e07647d34f19a1523c62780c1a7034a3c0278ac1ab034a3dfa6bfced920023fa41b88ed91ece40047928fe9035235fa788d08903563c0a785cf0b1e223ea40ea90349e23076c0ec8f949e173c547a881d71e653b1e7818eaf03b23b1a752c09b03f12bde4c080791425072e7858ea50356069478841c983e235dc106813d03962bdc0e44f19a4b20e2a789cf651fd935de0f88d769d7f004c08e803e9d4f13a4276900a9b633e3c75f81a91eb1362e7938f2b1d4e3c8c78c86571b612d5e5ab908103b63f842058fd496af362c0ed8b569e173c9c75381a91e1524464888f131e51403e0a381f89f6b0474002485d90ba1c4430f93b69f5b085c87d820c9b173f547f08ed31d8a362c7d64b5796ae3b7c7f78fb5201d43ee05681f8a1530e2c8858aa0a1271f4432b919ca103403c2058fee9f6b449c2f08fb4a0fb4aac6e884cc9c1715ec37f8e0a99e733cc7955067a35e0e2a76bc36f06c23b5a817c2f905fe08320cec57b0b8103b60f4819b1bd2067407693f49faf3f5c1b9836f23063fb27ebcedd23060db476a471d8e3a3f5a7fac5190aa13f5e38c82169f4b030c11d4f9b8bb2085a7a5c5d90a59312e16782e9189539b61e483c7042d37ce0078c5c99f329743ce8df30a6e2cba63bd369061e31dc67c492f925e319a610c2c705ba30f2597cb2f18420b5c63f420f9cda315c17489fa841b0834028820e9d1f187c5dc920e9b97323c62682e31419338661e8c67059628a2518cce11462372c6384e6d85ba0b6c50c4b2d965a0d6a72ecab305c62672627cc990aca313a728d2c721022f1a71fcc4f193e0b8c5074df394ba1e7429b8d9499c34b945184b93959630145c98c7319c137362f185370ef221cc7a249c78b42167c4e34c7b98b6332c16e8bca917322e45d989d105c62f525d5c40b07fe404a45cc8b918ce0ba44fe48b985b622e2597cd9514112cb634f8d12940f4e1c5034ae1823211c2541c6ef2575030e0618ae08b5316a42934a5b8e36296a339c6f30dca19ca527ca47149e29548229066895b31ec25644dd948e2cbc29b8b2c873713741cd407b80f626ca063c0c701862a0c11b4a7397a629cc5368537178929ce29d8a72848309045d54db7a74e18b26cdc7110ce536168b481830a0214b26b4c45707e51416282942a99f7414c79d4bbb85d60b7c5dd4ce5899e4c8263dcc7b1fda0d847fa4c7b86ce0db47f14c6d8e22489a58bca8f10b92b8e5718b1698d71c6c3384c2d85fa4a2a60ec64923e9305626b84d10aa12fae241848114312f8e355924497731b9c36e8670828713640a14401880241f25dbc2e3182928c64f88a31059a28024d3cfa5147214ec4d34bab954a323429b8c8a9747289429b8a2696ef332455b8537198d108e26e842296b345845aad3a30a6e4e825a9c71922d90fae1b483ea8adf0b7c2b7445588f211525a8c0e317711856122861491f30b4447c45d18862174246ac2e911a924761e38d848d331a3490c43cba3fa2bc2173c2e707951a56382891c87bf00941ef422f8d2e08ba2d7c70519f502a62d786988083010405441158d2a04525a6c45709a20e8400c84d307ed088e0ac82229697008c6db489d8aba2272032c17700c92d1638291d281730b7c05c46a38dfa) (ReplayFast.packedGroup 6 0x31945738bb280db01a40364b4396862f4a5aed0eb03f12d0e5cb828517612ce67b78cc495c70d541ab84d7259d1f2690d87c91d620db475547c986de0dcc7a047b1a3922b8a3ccc7c90f321ec24dbc79b1db226dc7f44b2f8762055a572c38d21c52b2691089709537509c2494a57933e01e44a34a539e12069c75e4a2d9a1a34b43558d26936f0d947f9420f841e26da3e4cfed0f923b524f9c55d1b0d2316889832e8e533acc0d581a51eb5164e7968f9303b2406a2b6d29b266e15b228fc70719d1131e51689f30bb2014400381ff040e03b46f4851f098e164c6e78b1b0d7e038c850912d019e08b407d915d02de1ca40bd825522424bdc1e884d70152230c24a88c514a63bfa394ca95133a2a9c55691a51cba1ca460c4a53835642122c9c4c70bb227cc00381ff0a3e081c5168187034644b409f8a530b25131e4f9800703fe37a42ec85bb095a295c0ee84c694af17644f9800703fe37a4256851f01da28b40c381a3225a04fc6528a5382de446494e451f8e32410c89e90530a3d28b64f985d9000e0e2c0ff8de8937326e48008ed906e23fa24f9c5d90c22001c10385d90b7627cc1e38a2d1a6a44b409f816f0782446407d8b1b173e373c6288a4f14fe10f49704a4f96220a0c147842f181528b66bf89b9145a2ac45538d3508622aa24f9c9f3000e081c521cf8315fe09548c849f3800e081c2ec85bb1afe44b409f89f3145a2b548eb8a429497268454d8acb26821592521cab7157a2a5c5d0899e945b001c6bf89b91e2628b420581dd224236c40e59081113a3b82516c1d31e2a26e40ee8f131b623a9c19687cf222236f4503cedf1ed606a480549b993723fb41b98ed493730db41b78edc9187230c8bf4993943a316c1658c3092770e4c9f043f1a0ca0fc247ed037202a101481342bb95920aea193ca31146e10ec193479b9dae2b9476a4771a03e405235fca2d152a29b41458ab08b2748743b881e9194a26e46288593051e10bc67745938f3633d2263cfe91db2400c792889d1f190c9e6ca8b2e800f0c9c36680068037005475f4007a18a158c263813f225a006c0b79119000e164c32cd1f32731164e32c84c7042e006c0b780fb1a6a1afc86280070786164a3acc53916b91afe00d83c92766196686285630036001c86283c702de04fc896911901f60f0469a8b9f0ede196458d90491b9d196600d8007218a0f1c0b780fb078234d42c9cb9f095a2c8a281c957166e26d459c8b3515e22c340ac8b42800f43142b18006898f1dbc00d432780361dbc7364319943a01e44c242d5928a01e44ce4091955e15ec5594007a25a27cc00d816f027e055c07091190ede083418c80070b2a1c5426086bf1e7613f4281400780361dbc18c8217027e05bc89689f302ae39b469a83c3173e0b5488c800716361b34998400780361dbc18c82171cda0b54003849101210c6600d876f1cda1b3400d85d5225a27cc0b7813f02ae1dbc7368d3507822e7c2dd82d522320c649988b1a8633006c3b7820d122212b40f8817d064e35f46bf823f0cb2362a16ac01b1cda340a003c01b0ede083402885950792079404f891103e2460c6bd80071fae41c213bd3f704ed024600d876f041a079448881f1230635ec7eb8241189a283416f8fdc80370b54106801b09fa0c64028801b13e604fc89685030b26135c048431985aa085c2ea801a85ab006c46f816d062e165200dcc49218a158c00d415586e63bba00dc01b218a27cc16a912d02aa0c643ac8217270e131c0b58fad01c6024455084cf077e4a0c47e8339188d1d660aa801b218a0b54896816d108e0c5c36e82c30eb24a0c47e8a551326291c52b8a43208a0b5c81948fd85aa30323acc155225a05b442386dd05860c5c879831905aa0efc3ac893b14a2264c52b8a4302c2231e24288fd06491d6656a8f0a8633055400d90c505aa0c6410b8057098e05ac072875918564a0c6068a4e8eb346bc5038fac8633006c16a912d02da1cb4423831701f61bec36e82c3063230348628c2a8633294452a8a531496264c5208a57148612842cf815d0c6a12143ac832483274c3c1c54155803627cc09f912d02aa064c10b938700ae131c0b583bf01ca05f40c08925099e01c495783b8832705b442386dd062e06d416a912d064e0b0415a41558036431416a8c790632085c463820d013e131c0b581e501ca2e7c9418a4f230605540c943198036431416a816d0e5a43cc07d92831aee2e7c52791831afa06046e7833515620c646d14c798036431463c82171856131a63cd0c502da03ec615d18303020e2c267930e8037312486285631c02006c16a8a49181b4874785401b981a431409f82d5225a380446f820d03e2006c2c1852d21c24ccc31f863d227a06d42d582c122960ee41ad801518f1006e70088df041a07c40f2801b064e464200dc2d5003616ec86282d5230648746154e01877a30368628563181931e606a885d056930366068c4981a605f2606d0c5027e0b5446f820d0b5a30340fc918302fa095478c921d27ee3c2c623cdcf148d303646f820d03ca16ec86282d503e230348c1817d04aa464490e801b185705546bf4c0d8bb6237c10681f10b5a16ec86289f305aa460c0be825503020e2c0679191181a2b547c18d7e981b06d41a9801f038e303437c91391a361a4415a4c0da6060ad200dca5114aa)) (q (ReplayFast.packedGroup 6 0x36d495b835c909f213c55c43cd94020f3416d89ec95034be46414a6384b6298a525ca4b19922e4c1a79365086a3302531c16b015a33b250ad18b1e89283e5189167180927a62aa82fd05f21bcc53f8ddc84a30944696914f2741213e6468b79048231346458a0d0b420a3c76b402f989627a44279215034a0994773802f1dc522c64588bbc934f269c4ce8a170a6e2852182cc991936283c1828c9693d33ee476583651f751bce5668cf10de526967388d9115f100367ed8fbd1eee40f4006903893432a344d045af94c62a045488adb15ba2b644d285a10c6a16bc30189e895fb0a2413f8afc9d7f133c7fc4d4f9a9e0532712c29b112e1b7c4234deb860637ac83084eb20bd37ae27284e720c518566f5836d06de3b247838f090c2a3b3a6f5cebf06e63b0c77b43cda62227ea173c2e7079935ae52382e5133935565ea9263179d27368b48183099e064a1e6c9cd079932b654f9217152d1d665568cad195d137676684dd208a1d62104c45f04112ae65528ab91b9d224698c8a0d266a321a136cac104da09421cac3951121245648a8d6a912340fc80c8eeb11224082541ca8324d119168c88fc30c892b4e32e922a947b438c9948ea48f2b1e5417082df14792a7e4d28a63153e389456c4ac58a6a37aa48acac526ca2452562ca6315a62a046aa8ac4995b14ec29b8cac9dbf40cc77481a91ee9306e60d82529daf056c43e4ecd94aa41145234ab9958210dc55c4ec79fb633e48034e258b42477a610c5bd1c4924be610892e92bb259c763895c987b1c0425d42d385a60bac61e4ec78312254275fcebf20313b0e77a8ecd1dc618547614ebfa0c23f147d0861520bd10966718424977713a419649cd9776273267ac603254d119e67a84669d7b0a8410b4eb380f228f251ac0d3093916560f1859493d3121c88b498d946a27a456e4617890a26322dac617151e16d2089c2bd22b6044a757cbcf179612045ea4eab828e4a4a27cc5d309f13a767ec8fff136228da2b6d0e50ad918560eb8614987712c461d4e738e3641ba31bc70b0c6d17262e4909a87c712941f14e5d82b246f21a3c31d068d234627788d09c471a84a034be997d24d9a70ec2f924ad0ae615c8c5a9c2710fc8c64c798b361674419462f8c8645ba11ac0bf0c5e31e411a4e018b2a34ac10b4db185924de26d1c1e3042d1b1e38a848b0d8d362e03c8af09b0f0d348714d8181320f526bfcbd517660b345d34d7b80b2007a6bcc5b707a9348e0b08e9c92df0e2c1dd835c92d740247ff8657200d259604982148327064c07d4939851e0a1c4b2492d92d624b44b782cb127133fe88091af03f1333621d84311999335623e8cd499fb04bc84c804488273dc42098f728b2f03042cb48ab9c2622ac80a456b8ad60ee20b3c167025d33d617d82348de7326c29b8c9c87ef1c541fb86f29897407481183651dd908de79e8236983708d42fb82c2976f1f1c4724a35a68a2b2a4fbcc4b147a0b444fb4a2f945e28d4241848719f9198e383866297572834641847d190d11ae5d5846a976343dc67692a501a911668328458974b1c6c95e4a9d99922a746604a01974a2ec416589ce93ff0b1c4cc49c7976a306c1678a00937f0ed41c544fd89fa4432310c621137e2edc15582d70c41243e2cf85a113fe271c1718b90914732cc1748a16905f0eec83342ef91460bbc417890e914720bc45182ee98d3168441d4c3b8b5e1c043858cfe8133025404c4be7976627f41678c1693db0b1c4f643f987f24412458c8b1189923fe47f82a8972f10f42178cf496eb02d4083836f06da348a597cb970f1229b224fc49f165d1bce3798428822b045411a48b185b62832096c12d0256055a184c2dd061111668b784591ce622c22facc3b144e0b5c66f434f96ea2f9c6398c6880e70d3c1da83ad00e5101e20385f498f317dc94d42b998c211d462f427982ae0ae47d240e781ce09e2638cea5042930fe86a8214916341948b243fb87f622c24dfc9bf18ad100e63a821488034eec63882c7187d0fee1fd8401081a100a200c3fb0802416a565cd811595101e63c84070812407263cd037081a40525f0ce4d0cd60aa2208c0e508521b7c2084bd9976a15945ec42bfa66e032c15f48b1a0ee22c482e83fd20fd17d6818903d0816405a15fc2bf057a17d47114b718a6e1702568c537105908be11782bd0b62403a208c6e70dde104254cca9919492a3656882d715192a4e5b88a9303122f82379c6e70dde1bcc20840c7818e08e254cc4a9153131d67528aa121c5100e201904c98df2e144c28bf91992331c3c48ab6986f372c98d420b841631d2603c22b26921b9c15f4a6998c230dc51148c5918a15fa27fc4cf09ae136427f92f693c329a44ca82cb14d50a061408c79051609f4603428198f22f9c1408c6e935327844d44a7f962229fa164c2c926e627f24f4c487134927864f0828f050627a26bbcb2d002600547da4d2d952e2af4561899f156e0b8c8d24d0d931201e45114af782c23c3a564cac9242e2bda677c9b1247e336216ac2d5148d131e2ea84c687a301441e84ceb841a173c0fc4c7997a62ed41428b9a98eb291452a828b147d302e605827d18e9210600281571082025400f4c4795e22cfc4ab8b371632174459a4c2b989a320c4bd8c8d190a17445de4c0d88e635e25a1c48319d52bae5758b4295cf) (ReplayFast.packedGroup 6 0x15461178ed115963edc1918f6106f20df42a88fc68b5f08bc56580068aa33df47e84323845e3b4478f91851fa62b2c0218322870308bc7688f1f230a3f4c5658027005a00ac7e48f6106472a84292910b06ba0e948f5835f21660de47e58fc711822282149c35f06ca154428c8fc8845f02bc1c08fd11e3e46147e98fc103b60a4c5658fb701e23f3c296865d045e085c52a876f034e2d247b0910b22f908be1c08fd115963edc7e7865d0a5a03c40698fc10526011c8c28fd31e3e36fc0bd81dd1f0e08bc3b7832303f64eb432292cd145e3d840d3895d134216bc56f8e8514c908be27281db042a079468b90d3108a1dac3508cf9045e00dc08943819e3e46147e98fc103b60a4c86284f707023f241c38fc709da00947e78d6315ab1f3c4ddc07f064f07747c34293a30a3f4c78f829303b63f02149cacb11be0a4c27b8acb0a5a0a4c0bd820d1f8201448c28acb1f6e19648c8920301a650040f88a811f9e39b46038326852717645658181040e16ec8c28fd31e3e3f4427281dd03fe3e1c88e8845109a434c3d693230a5a3f04565823f1f6e034c078864513523f3c96682cb0cba3d844dd8292959b43342634acba30a03e4768825b1596189c7e3836f1f9d2b2e12d8acb1fa635c47e884e501f23b4401188590f9e431c7e081d303ba3c7c03f8f869597189c7e34ac5a19a3f1a55cc45726511d1e1af836327623f2203fc061216a1d1c888932300fe0b5c3b54a9f953e3c2477b836d1e092a7e54f836f06e2422a54fd06106e6416a535ca9f05d20b8c5354a9f932a0b744cd4a9b807e4fb254cc68f24212a3e276861495031b7c9db4a6380060f62527c1dd187d292e5d7920e946f3afc28091cc94134b8c921876a844b25d45dc4067844a019a4fac099141227d2518c0030421283e8ae83fa94131bbc8e783b89407058485549e981e2005a0a8c4d3099e05424f3c0af276126361bf83d887a3130438f83d2879f0f441e749038006085a469cac511c9213e0b6872126e91ffe8e581b08f3b022488788d30e991e663cc870b1c851e6656c870515b51e565d791f0837715740dd4615804a1ffc9184121824234e228bcb7318b21fd462e44fd8aaa163c2a885170e221be435d867489eb074c00344a9a14e3fac7fd83fd1ffd0f264c68aca878742bc05143bf97a610bc6054395953232942548b96839307240be4193802a0172055c36f015505ae2ea81e31d7902ae1b08efa81032aac553847d1339016e899903e80af1b5c040404f8f2a31fc1758a08805f02ac5904003a242015c028800300b603e408391930aaa27a41e186cd0169000e01780d322d200bc069805703460bf417c92dd25aa1fa46858ddd0352015c0d18d0b005600bc08f809f1a7640bc01081d3009e1cfc3a3800280af00bc069916900ad02b65e78eaf011b485c5d94057815e015c366912100ae05ac0c9808d01f6437c00381dd1a9d023602b802f019a02b4069816b01e602340ab8111218e443427e820509a61b2c8b783fb18f62a020c9c02f01a6015c0b58051015a064c850912d21be14b400381fd040a4a743f4879909ea24ec96891648327015c01780cd02d603cc0468157022203cc017816b19fa41b40698051013e431c88684fd03c207740fe820509a61b2c0c9916f07f61bcc1ca8e510c2a373a1a9d2971535064e0f091a923750236046812c80af213c017816b077e034c1a9852d2176064c1c584cf09b2148402b4353a19a03cc427802f079205ac1c580ad02ae04b4088812f06a64cf4863802f02220a9c13d81e322421e72427d0cd005e034c1df816b139a43341e4838b218e00bc06680f301a609ec0b581e303fa37a4056820520da055c09682a902222c9499e879d0c524db492488fe8f3b0fec36586f196724bfa2d9c6d30cc113d65538c9d17e20a1c5538b7d0de63da45f8449584e23074901402f815e00ba1e1c40b05fa0be46f28e9906da2c6a017c16b005e053c1a7c6f101f500be057802e860b1a4c128c7150d8900be531802f000d015e2968a3b0c5900be0b58a6321be44b409f805104a20f0c2558c150ace1554923879d005e44840bd8a8f011d00be102805100ae04fc0b580fb01c64fb40fe89270aaa13d429483cf0b660ee41cc8495047e193c12a9121230a456c42e83fb14620c14017834e878709445318903078605ac86f80fb173e0814071805103fa1b34890852d1572279c628884f149e1e6a4f3cdcf109d243e55484311561240e12886cd14c605ac3ce820504a2014407d80e321be04fc12a9121230a0774493915b029a14b41e783991e92125483486cb07f629fc763479d82d6298c09f8cec869f32b49a18a9e84a30efc1e4835f14c6015c09f816b01f6074c07190df225a01448668ced04aa448449391bf040a461402f915b03fa07740a6838d159a14a4525885d093a09445858a0f0f3a0d3c1138b931462485a3cec407146e1e74481842d121e4d644f382831405283e24e931f080e28dc4818565085a3172128c49d1d3a094456a834f044e0a0c5074ad580a2027c2038a370f3a240c25990551e9a3bfc2768b4a94970e3489090cd0286491c7c18a4a959b03ec07190df225a04fc0c9852d09b2491c52589a914fe2fa45668ad5087610b46208eb6959b3ae41284a4b9276292a548cd6b14d92a3695f8b27260d28066db867093db))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13549f3890518ba317c12e847d1102167c40e8c5910de0eec34a8c4c89ab4e8c2fe816b02460b2c0018973059245845ac855087b70f6c0b5812305960b248b08bdf0702338432289930c36188c28a93a11f0610441e38905189a317c21e853b08fa203462e80e5019e40049f983f6882305ac09182cb09f90f6e0b5812305960b248b08bdf0c6a0e0467086451326188c2fe85151b624e8c1ed8c4d16b21c14179888d18c224141dd8c5f18b2128c3448f4287b71c1431a800312e60bcc29a8e13087a318432f890510ea21cc4378c5f10221f9c42b84a30d1211f492884d523f24dac41c83db18ba0e345b9859915320bfc20841238c8a0e04670812322c215cc152885c8ae736c41c08ce10c8a048c8b082a50b1e162458b43eb83c60f8a091cc17000625b409193a30e1a0e046708db10ae630940f183eb17be18d414288e50f8221bc2c693510cc230bc2fe83bb0d964f5c534458d82462d521f5c64f02462d6460b83eb0ae6309460b800312da048c9d1816b02b64d4461783bb23b629a40078c328ae7305c001896d02461d1c9d144db8e120a3c6f14123982e0e0467086451b62163426d91610e12000c4b6816b02b607fc9d08b6f051e0c3c04387c511ae1d540268d4b184a048c1e3876c89b70a942e4858a84bb0bcc23e825c87c7187c3ca921282d705ac178c0031265097634484a309b505ae4fe866d274605ac8b08743144619941c08ce104ba241451084a313de1a242b98bdf05e2191414b93e7143e0f8c9d045738e1a0bc414286352586239212ec9fd0cda4e8c0b591610e86288c332815f0ae609741f5c28f274105ae04f8645070233846d883eb0b1e16240b58b1687d727f404f87cd0702338432293a107d621723e6c38119c2191430f8db10faa4eac54087cd24251f56388861f0b1e16240b592268cdb27f4322838119c236c42c6866d144e187c8f893ab0b922a048f687cd88e631ac13d876d8aca29a2336cdb113fa057c322870903fe27149d08087051e235c187804d0f8a1ef4506873d21f20ef41e38a1b14d24fa49598dd7086a2f7c0c393dd143d172630f89bc87d727f40af809f0a5209ec322838119c205ac1f593a326a221f450d85c914d20f6452587428b9316844e289fd0cca0eec2e48a2687d7027c322816b13fa057c294827b070233846d8866d22c21c2418787c10f8a0a5c437873d13ca18d433085fd07d61b2c5348473097117261c08ce10c8a36c430f82ff054a1ecc42e852d0c7a163c2c485c88ccb167c50d86650776283421e89928e8f193c2dd93a116b20a3c47287458f821ddc02681b28ccb193c36b870d0b764e845ac828f0cca45544724743a2c216ec0b1838119c236c49d08b59051e1ae400792330aca286c50f8a0d08e6078c92492808c8b2f9c32289ef058e2742322c2cb05b62e9a27ec2c905624582164c4fd059229a227ec38119c227f460b82cf1766187c28a82510c8a2e7427e464593fa305c1678bb307023a3c670451583c636c227ecdb1070233844fe8c17059e2ecc30f851509fa313228ac1e30f2913f61c08ce113fa305c1678bb30c3e36c41af8515054a21748c984fc85930e0467089fd09621c4460b82cf1766187c6d881e314990ac64fe8c1714d236c416482b1274118c604385ae856301444b98707059e2ecc0ae81ff16e6021c2d78c4d077a31642d282b1024612e4412882b21f242b443d80a7030e2c7c0d281a927ba37ca2d7c707087e013451942b18b4a021c38382f30942029491c874d215a0ac43f9882b0db645046fa8631067a4a1c73342c9800616bc2fe864f16b24e8c53488f111e60e046708db1059225cc0f186cb08e64d346a2859b0b3a13ac2a085ff132516be3278b592746000c4b9855194d239a49e6410998b202249d1859f070233843488c5f0dda1ba436e867d0dce1c144fe8159182e040436584731326042431a863317be317467184590cd5042625182f322ae20ec06b87e7021222041ed842918b9138e001897287d709ec1e383c1141a286c026808911ae289c3368e8e87030e0460f89fc87030b8c70b436ba27a410c67d432783fe282a149c047000d01761c2805c845f038c3224031845e05f478f8fc105263b44018809f045e45a47e881d32676189c0c18fd31f8e138c0128747064d06e6197807f0f9d00c611782931da245a47e881d315963edc01881a70c4e3d847e39403006e07740f291031f0e0d7c0dc4031845e0a4c76891691fa2189c0c18fc709c600941b59103006200e43e68d051f910dae11786271f8e009499d8fd30306138c0e98fc106be0c9e56a832e8063432c3b6822f0c4e3f1c8b48fd115963edc881803700723d847e4836300621d148a2432381660352149c1dd1f0e00840e98fc103c63f4c1918fc709da01fc3e78d1f065e3f4427b85d905250c8e313822f958a2b2c7db822f1da20c8c0d58fd1230a3f4c78f836b06be13b442c87cf00423f040ed807f064e4312191d1851fa63c7c1b5835f09da08bc76888590faa1d0c1918fc900420fac7e7436b86463f241c0822f1da246147e98acb1f6e15447e884e503560dac3668e031f8d15464ae84f706463f2478f822f1da200848c28fd309da0d9442c87cf03023f040e989ba864716bc1178ed115963edc1918f610aa223047e88f7d12bb1b347e348c182f61544450c5192171) (ReplayFast.packedGroup 6 0x37f406186731bbe069c3f480d314b9030e12d92dc813f074c04f8d9f112a3a646fc911f108a434c6a68dc31b71027e01281d305fe0be404f8d891b4a1aac05782150b76160442587d3065e0d7c1b193b11b25027e057855d03461434012831b02ea0bec17e82ff05f208542dd857f018604ec42285dd06be0d8c869819327622032029c0b5004a1f3418186e50dda1b140e98053013e041c6838a2d0aba2dd46b74107804a074c17d82f9020e367c44a8e991bf21aac5048d6f023e17da083c0250346061c37b815305f219bc2dd866c813f0c0c37286ed0d8a074c0d182fb05f23a4c6938dfd1b420dc40d4806114ba047c30a40538606074c0d1809f0faa0e047498e9f0352014c0834381804a068c1c08d9f1d322f8c6fc438183520e0240ec0030cd9203611e8df11a9a36ca3eac0251a0e349c51684ed24891f3617f82f900064b623b6c55d02750436386810c8487090c96d43f9884a0fe23a3c25b21d11a5612d862680a700ac1b9865700a6210c34a4743800619a236dc1d703b63c5a34dc4f711411a560d4907a896f10d425b468984c62a82343c6cd203119be1b881a9128519b610a81f90cd3077410b466580064ec459390568c8b056c71d410b82161194707909e8c7702bc31bc35f276222aa2fbca5d009a24b2261c6ab09d615743b5884521a61e4c2614511855a1442261c5e1098517ce583878a8bbf43e43d0888e8b9b2bc41748b4083df16840f745b38e0a23ba190c6cf0b6505263898a4c80f7052403d42bb86420aea2e4c16d1c4909e637682788adb000c9e741318e2a15b202ec0af00b900ee01d81308b6b02549e9458d82c6000c691457d82c218da2b9c72f18ed04ee27688c480f704ec03d42798bee09e2228c68308ee11422b8c92f1afd09de13b8ce28adb1a4499f45518d062bd228bc2f50dfa18d436d451582ca04ba27ec7050dfe32ca26aca6b154629d416d89aa88fb1c442da8c6c8853323c23b8c8686b310a4213852106b1105e0fd89b48823029c8988e8687ef0fdc383870918a50fde657870f18a9089e677822687eb0fd4386870319b90fd663186ff18cd0f6e89e90430ae107260ee81c887030dc42748d9700162d2a1a4c66f000d08de1c489e6822b15f411b920902290b2e01692fd06910b263b783d8857705e498e4273a35e09ca075c0eb04e108e611c82bc85631c6433a42af800608520e8d23703f60742137cceb042d0886343822124f508e617d813b028e043c6764235884a0fd210dc00307a502366658cc318622fe410d8cc080d302345e7403f83a6240a01ac03f006a03cc066810f20da024c034929705821a5c7408bb88427323c62682dd177901c615d891480d30a7c153800304a643842f986710e32085201fc03501e641b40668093054e0bec0018669042a22d42e64035821e0bec01f80352132414201ac03501a642840e3403582ca0bec08780cd006a01a40e19051000d00d601a8926807f00fc03841c7821e08d415e403f819a043c17d81650006160c8509119007e024c04c8efd23ee44f494d40718a1e034c066810f02ca000c15882af0132412c06f8071114a456c0e3821280e30bec8708239046a4ba426c84d30be601c413742af821e0ac417d856d055e438411c823525d2136426985f304df247c13742b18e320ac416090e10c750ac645a913c855f043c160913d0d360f4a137c57d21c208e415b85f3011e4c9a133c5df068d030e2ae91251b79007e061826f2356007a12ec5d9035f13dc7e641239ba22d12084c8df0421022e21683dd08ea105c8d3407d87023384322816b02460bcc16582c922c21454084827b052e4e845ef863500fa3164253808b27462d64382859f168a437442a868910de317c7a289051cd1022e0b581230596000c4b9807d18b21914084829717be4e8413d8159059245846d881ff0c6a000c4b98b73163e375c3c5878f0f461d5413382af01161c1c63083c723f6313203ec07d02d6048c16582c922c20f04158407d8c8a05ac09182cb02120a5c5ef93a104f614540018973059245841c08ce127462d6438281af16e60bfc04d85b709fa3134194804d18c21c540b78905132626cc62f843d08fa203403e8c5d10ea4c1c3dd927c835f000c3c48972821314540b581230596000c4b98159059245841c08ce104ba1b2c23983db27461c149d08b59021206bc5b985a1212e4d342088c4c821305ac09182cb05920f6c5ac800322c24e8c28a838119c209743658473021225ca0d7c16b02460b2c16483db16b2000c9d185150702338412e86cb08e625cc8b081af021331641bd8c61021209420d7c16b02460b2c9d0800312e61914164838119c2145412e8a8107b62d646d883f722c2056489b93a303ba2d748c386cb08e606bc26a804d189a13f60b5812305960b248b083bb0561135676e8f8304aa49a20d7c187000625cc023940126de06bc62c877b0e7a4704208c3bb18c10fde322817b1b610f6e6d881ff02d6048c165838119c2097428a931308220f1c626800312e64e8402682c922c214ec4c9843d0d1e1c4c6dd8db10c8a483454083c10a2e38d406780e507ed097628a816b02460b2c164838119c217f44c983db04ba104416583c727ce24146288c5d18be0f7423e8881103a2014207425d87b60e0467089930bfa14540b5812305960b248b093a30e0a)) (q (ReplayFast.packedGroup 6 0xbec1188301092205946c6876d045315c417c414189220c2c01a8231060205041528e51190a08cc17d8165091a4cf4066812b01e61ab409680930df2282c2094141990a0c2c24880350e360c2417d8165091a4cf41188301023e000c09f80fb01a61b3407084c71ca2037c40683d300be050426b83fd0451135e81690130ace3cc2185c30905f608c4180848d08e6124400180d31d161afc1858431194e25fc5e08ca102be0b742a8430b97a632ac4c18cb305ba057c381830b243e04e2184c231091a11cc2488c9f192a325c34184d7193e0c0406986bf1d160c245df44d78462000c4be815f0922327c01a8233184e2fc496280d3177d0bee17d82310602000c06980cd02561b3426b850501e604b40498c2b0922059401a82331ca21be45058f748a0b08c4180849102ca047c001813f2142249c02f8505006a131c72883d3202a3ccc0a090350acf37bc54745059d1618a428244d78256034c17d8231060212440b286ad0eda159c85084cf09ae36345d28e8b0a0b2bac80242fb89220594069812b0d9a0bec3b68567099e135c6c68ba509e31da454f42fb8d9a034c24880031b9e13c409f85d907a60bec672814123350bee36682fb046213c40b28927214215a41808e0703b6034c24880030ae200d40e381c3188d13c63668dcf019a000c079812d0132304a118c16509221234282864301a61b3427886090e624284626823105f62b9c01a85708e6303ec0708927027e12f418c880d217e001a278c48d0e6213c43564731819a000c079812d01321b34282864307a617646e78c4c8a0b1414321c6430edd1ab60b280f3019a04ac09680990d1700141ab4643800603cc066812d01320f4c317c207218d10be278842e8a0b1234282842f0845141624684910a0a314438d8035101a038401e812c8a0b1234278c0e502ca04b4066812b007a026441c835909b245ba217c0e5084e18bc215442398b631342178c5c8283141421181410a5a13c41dc4609891a059407290df01a6033436d882301320d648b784d90c8642722afc0e514ce437a227c4910c5108b635684dc843b1f043bb804d0a7206ca0e2c61f0f66217444d917f0c7a4e320c5c22d180e07149a440638c6a0bd429b816109421c142cf88eb168a4dbc1bd90dd0042215442d80490f4621bc3fc821d0cc227048f086090c02018c227855f03161cc4960868a829f057c0a7481b81ca05bc1d683b1151a055a231c46305b20b845ed4463969e0b74579408d811a2f2a074c63f0b6e44541a690e301d2118c40d4467985a119a446c5d507a6077c6388207059119962ea8e0080a7014c332401f80a6007a42cc053209d01b6029806c9097014c51b436b80a60daa421c053153502c602980b088b3014c22c412d80a604b2420c0531761127e029849e87e3014c1f8483b80a635da41cc053108120360298b2c8acf014c2b3401b80a6006a3eac05313651f3602992ac8ee3014c4fc476d80a64aba3b0c05324791d1e0298f3a8df3014c94e46f780a6276a376c05323a9001602980048dd7014c689446380a6118a372c0531a351b6e0298dda8d6b014c834467b80a61baa2f4c0530bd119ce0298c7c8ccf014c82b465180a633b2316c05321a1171e02990508a3f014c33d450980a6199a05dc0530175137602986f882af014c0ab44819266289c50d851f144511de029924e84b3014c726863f00f6475a083cdab283d024612c87ee803b1d645598aaf156218b4001894502c2041c5448481224620ac33988570122142436a92ed0039041e2e38759000625140b0862d15622acc61d810711d22a9a083cab1155e1d644138863020e137423b88dc820f209c431882521f21cf4342894502c22abc250810708ee44ec00e82d10b7a29b496486330c6a2aa453d8b67030e07ec43d8a5e88ef11cc23b88f71555041e3428aaf0ca2041c0fd8a5e8b8f000c4a2862d15622abc5598759187612844d38bed0b8e4a44412882710c619cc54482f30d0a0b5c35a86b30ca23082339ca47117e22f40fd857d14bd18b654a8ab30eb2482c4d3862d2736034c35f462d956612062408aa68bdf05f42f2c25b108d13ce279829f0c82179451d44f38db646a431685ef09e518b628786728bcb143c2f244f38c5a13cc287829f0c82000c99982168db7143c320829f12061c648d4934907da19d2339c641053e000c1588216846746a414f86410e36272c9ef867514b608cc73e423182de0d7c19a8ed901f634d486180e11fd20dc41b2900125be3fca017c231005d19be5878f828693014c1a445e580063e6a02bc5e50a6a015a331c15902b6138a2fbc61b0c4613822bfc05300da27e22b5c05302ca46b226dcac314fa2a2c1598a6e87032c0c630434fa1ca4cda197c0250ed90c661d68ae286074c242b542ff83b6447a17ec0532051054612d815103050bee3b882f985f20da41b08ee285f340441b78ee4855b13b419741d58e8e001a0d1c003227d054e36d8fab03aa3d5a0a7c53b09b505064918d6482770c6459a410785ee31a2061c761101102d62d68d7880a702d43668052816b014c1c2814f02820d3a04fc6350cc5014e02981e3205d014e817912100a6370c37286ed0d8a068c17d82fd05fe077469f8d371ab2357c69986ab055a2a4a029c1dd0f9a02d418186e50dda1b140d182fb05fa0be4029809f1d26) (ReplayFast.packedGroup 6 0x7540e984a7094a0d141a182d10016131468a8d1d0c2a35bc265840b023e1a84690830307761262008c00109d607540e9835f094e128c25284a10022386c01282fb00620ab4a078e3d0f961f3c72b90d722220d0c26284cb1d1a505c22b8363060500461af80010022009401882ad04f246dc3e5401180020d7c25284a1002234441bf8e051c224bbc32b83928023008400084eb03aa0d7c25384a50086381418e92ef0a160e9c01687e11b8e1e1c0ee825b1bda363c6a681770aba01849918daf068e004415585dd016608ea021c00106be075418484a7094a12847088657008614b4223881321b24c9470483ad158d010e32b83090042010c6b6802b22b241ea021d0ff0a4a010c5508daf033e098c0f281b703ba363a0dbc1d30aba06dc6f64309804213ac0e981a9035635b46e381dd04b637b46c781770aba01841848e0521fe37a45508daf03ca098c0db4309894a0c74977850b05961f7c3b380b30bba17849868dae83ab0d9c8c281d5230638820eac36706be000425384a5070e0e440ea8383070a38f473d8d25005a0d143ed87eb264a395c18483ff0812430c7358b4d1d19075670d838903a90e461bc837d1c350e1e1b3835f0002129c25284a1070e195c1db837906120ffc2048e0d1c2a0e6c704932507221fb21cdc3ad28360e6c0c643b780020d9c1db90cd1c090ede1c3865706be129425092ef07271f741c8c817088d0e1e8c18e1086cf0bec1af800109de503c25384a309420c2420581d91c9e115c65b836387763342185c2d11a510c26250830307763312181c4a7196900c617d835f000213bca078025230a129c251837d06120cc401887d11d2a395c4108489075a0c0c74643098002129c251840b03b2393c22b83ad196d00c600084ef281e00948c284a709460cc401887d11d06393c4108489075a39d4181c457196d0bee1af8001004a0fa48c28e6f055a1f2c86b82fb1c5e0df473582791cc90bee1af92ef05a239ac1c48d1885f3102c6a84279881600c211ec4a50942195c1b68441102a2eea0ecc40b282100c625284a1006101761c890fd1aa500c61b690930661000600091851d410006018800100ba397c4898e271ac2009415687cf09da4bcc6d381d900fe37fa0cac03906fe440a02ec03100ba389c276940f1ac101761f38000806300041af869b1d360d7c0188d2f06e20172018c35f13ce0006722800106be00c474d836300b900c6722800106be00c4697836500bb1b347134031870e09e4713400185f234bc17d90d70f9600041c38302802b0094156400185f234bc17d90d70612360c3e58e9b0002069c6f386950605000617c8d2f05f6435c41e83091b06144c74d84e500ba00540ba80010fc21cdc3c387d9063a12940ca85070a7a079413185bb146207746ff8d611b4e35342ae9323006220d415585dd0479017617c8d2f05f6435c3e5805c86130be469782fb21ae1f2c01b805d80ba0c0e7138e891ac63582000c2f91a5e0bec86b87cb0002009c02e82ad1c4d0bee25384a5068a4bbc0138e9b0712440a17ccd61094e1294016834521ae1f2c01082ad219a389a168c4a7094a00b41b2834484f30e2468184a51c8a23b464283611d1109d6373827904e90b363f9881907561b542294281a2724a1c0b7871b0dee5012119c5f310f508c602c892084270f2c5e8416988022ed45d482cd17b5050635a83f1076e0f4c2d686f51cc20fca04ac5711fc1019e47291c30999017e04a81650426017c069862700ce1b7c38d83bb097a273415480cd030645a428a914d09a646c45a84067a19a02541dd821302ca2734079816900be000c04a83c7025a03344b2405f842605040e98003012a0f1c248859506be059408f87230992246c28781fb265a1dbc93283bb025643340ee844f030645a413d80f30b72033460d81c71bd60e2c0ab86e5000a027402f823100ce17e411987690c2a2b2c7d18ef700421d22119c7690c2a4072118c2310ed22f2c6618bf90d8230c2118cc3117960b446654213812a01644f482128453057c9dc4213878e000c07c81558ede08520a0c003012a0f1c9da80cd021604b40498003012a0f1c108410b81e603c400340dfa1c60c0a04ac10b012a00cc88140958216025410980e102590256366810b02ca000c26084c924fe50141e886df0dc2050404a8039006e4afc06f889701a61fa42548154812b042c0b2800307a20254109c0f10ad502560198095124105566608c8318b633246638985086e234a0a0c0f902171b340a094050922042c069862909e20504a02927f0aa9042e0b2814109821b7400183d102160eb48f794050992124406986bf191e31341098c870ed2320c23d935e815702ac6e7410b8282059400183d109821b8406680990772428c07d8157213e134488640df819a02641dc8165267a042c2da80df02ad0506246842f028102ae0aa836d015505060b2848d267a0bec0a082290d9a00d411883010922034c31482332142249c14081c71f3a0e4c0e1846284670334069814104521b3401a8491000603cc096809907a6176431484f082ab05541b483671de505560aa90468453050417d82310602124406986cd04661ab4114423384661b34069814105f608c4180848d0922059407d90a101c212f4406879b05f20a06140843d077d0be68b4852c84671b3409580d30282))) (q (q (ReplayFast.packedGroup 6 0x25d496985470b4e147c393838309ba05ac0b78c4514463d4c90b427793fa09dc513863f1c9a087438c91e7078e09ec51180c10aca173c4d8869909b909de4fe839104ed067e4cf805906a20ebc513839b078e288c10089c5033e18bc8da89e5050e06249bd8f66873701641cd837f16ad0e6e51283af144e267c02391b513ca0e6c14389c50bbe06243ba85e2873705b41d18a25075e289c4cf80031266011c14383a70736391c51143af82da039415394230d924ad21d3ca25133e011c1dd856d1436289c5d18b4510aa1ddc0d943a3800624cc02c8083011218b450d8119069a28f21cdca2702da267c001893300b2011c23984c9144605841c98a2517464dbc50d834d23b62d5c4f290db138a026c8718ea50c5a0464994439382da081c39085ee84ef1c24001893302be0c3c3e2873d045a288c9bd92b2845b000c499822d07820f1c50d8a0d04ee066c026899e84ef09ec142827713c908b61168391851e267a116c22d1a6a011c51280031266066c1c88a1a845b2894001893304f608b41c8c3bb141a234c1c3c43d143908b60018933144a09ec47287c310ae286c5a2899e843b000c4998a250c7e23b419e81d902de0e444e283870b42021c50d83d307260eaa0ecc8ed067a000c49980e514460e6c50d9423141a076413d821c83b3288c001893303b220c43e388e5000624cc476833d0736286c31f80e50e1a0c049c5807d07461c44349822d1de10e8e180870d271601f445c80b713ca0a0c4cf41d981ca000c49988ed067a288c1cd8a1b28460764506439b82be1c34044859f099a41f46ea87f70ff614a43e388e5271609ec357856114510e46476833d0c7e000c4998a2502de0e4450d83d3099a0e4e2af87fb04f62eda1c8c71b02de39341dd802d095d0e1e1dd8a0d144a000c49989c51232267a123ca250776091c5064385837a085a123c00312660876472821d133d08be0729423141a0f0451181d98f0610e450e419b82be0224134910f11ae1b443a68a270fe6492c476412f94460f1c5064109953a3334667842d19ad03b60fd91a2802f00dc0978017070a07cc01b812f002e0e1407c80ed0211005e01b80f101a6005ca01412f806e05b409780f901e200dc1c381d9092a066a0ecc0f9070e07ec0b688470dbe480c8d14109806e03e401d81f3099e1364291819b045e45940ec88590212091c1c3c2550fdd091e069923709fd04260b683170006091c06984ff021242544234247892e091c57043859c3a171c695811909350e0e00190df227200e4876810486db2bbc5e3857b17890da61e18df486cf2a041f04363854a0f6c30c43558c821764999434b86960dbc1b68f068697417c1b98ef4868f3ab47a383691d610d1607a857e868724cc30b8988866305bc88c430b800624f2167c9e10616266c1678a8686170b6c4ff4309a15e4f52181c3b306a90bfe0028e7885f703cc00b40018002145a17cc00122ad0b4600085568557000486e428180024b2213ec0010ec509e60008764847b000439a423b8002222a105c001106d076620c8b0083ab082c0ea84f315fa291413e8a4083ab28fc576820b050613cc57441b7913e2b241d18c5712e24a4457b8827026a49c20c6ccb11302284c6298b2b0e0602e62b78135017105de0bb8cb11426121c64c417797d64d4c64f405d86b20d5a021ce51114a083a018c3bb196900b631f82808023017c87b400b80be1942000d121219a002c6a38001001646146ad8d410d56128c25080111986332c4828cc48023002c17c80008017000400884eb006200b4012886900ba002c72484a1031a3312005c031005a000400884eb00ba002c02181771906393c275805d06de0d8468a89e71c55010e01284eb06661f444108489102e1f2c86b84a5094239d411e8e8d1ae2010c6ec8d210cb60dbc22041778946115c6614043846e02bca008e37008635d2059c0af280100b601680b3006205da059c031016638240c6c4a7094a330440d8cb482ef128466240b38062000400884a7264a1fb4410848900161b3470a84a30942330c662848b19961aac6f640318016000401880b303b21b3470a40b38022002c00080b302ee1b3406081b71c1206341cd8d690be24a1a0dbc4a70ab64c9486c884505fe37b20bbc40b018205dc012832b09d6129c0db84bd03aa43047278457075e1b920eac6ab1bed06de27584a709461284668941b1c9e4c943f8874b21824b9c350931682ef076c6fb40b38d9a02cc012840b10d23992059ce1107fe3832021c4a7094a0d2a018c0010016102420686cd1c2100468c280111c4200b600586cc8023002c8c2800109de0094741840b04f2017474a8e5b005a0044720402d8002102c25284a106c24d5c1984011894e38e41d68d2906de3242005d18500160044710802500623904741835f230a0004205827906623a543e5838921ae0c2a008d185000212941bc8383070a390474a8d2909ce0e9c34a8de080174334000835f094e1294008838906fa002c7088d111c0a00b41a287e10fba1f6c3c388170fd64c94704804307fe1024a0d8e0d1c2a032c55c8daf1b1e35346f64043894a1284221400b80220df400084eb06be128c250802505f60ab4a0787d11042002c7198e2b08160c0c24483bb1c6e115c668400b86be009415687cf22221f2c86b800109d6503c17d80110712) (ReplayFast.packedGroup 6 0x1bbc94d867a82d7374c8d9402380460cd40c040238372008c76c822d071205aa116d1852006008c76c81951e4a08cc7f484ad045906e60118ed9254617640dc8f24845b13b401282ad045a1f3c0e9823483733fa4012900109d2074c0118ed9230a06540ee9003095a3e340dc8fd884670cd4861422d83ba3e3209bc19301a9008e02384f5004608cc8014023808e001c79280210046400402381dd045a0cdc7c68fd9026e3fa2011d0cd1fd20a4c0e98233200613940118d1f0f9e07747928f8d046b01fc7ec423383c60a4a116c22d045f0d7c366422d86be3b647f484c7066a0d941b88ff31fea400210fc3af119101761da805c819303247d8404f809e2c5210ed209083e19da0cfc5851272067a0ecc01b0341032e671866b0dee032c42f84af172906b60b08410833f25444bb828312cd05ae05784f722063f342aa91b90066143c336414b815e13dc2ec90c50712087c8dc92a10326143c527413789da06e2097d10b06ba148413940ef81de366c1cd8a8081df174c4de40b7a2421b2a031d17b1991015e097805713fa052c511806326c9015e0778051029604bc4cf80b70c9e05ac29d8a0d00ae04da0cec18925621e943bc81ac80af02dc4cf816b0a6614bc29d80ef04022714028814b144604bc499806300ae287c31988ad009206a442789e501ba4ac411987a70f4216942d1881110d60a549038267063d05ae07780511266052c5118161016e018c02b800f143d052e09780ef00a224cc4cf80b700ae287c31983c7141a14ec026814f13fa08044e2814b0fea286a0a5c3c101dd04be0778057143e02dc21b8435025d03be02b8a1f016e03bc05b864f133e2e8c512806300ae287c3198f4510ea21dc439873d0f8e215c0a589fd000624cc1e18a23070e0eec5a28a1a8297018c47282f081df10c450e406381de289403189fd00ae287c05b864f000624cc4cf828d174627446958a29046a288c21a8a59033a0e9a077c06313fa09ec46f4063872202da02bc05713fa0e8c05b8063141a03bc5118057246627f2077c0b700ae08b44fe405785e2018c05b814b00c6283405b80ef1446058402b83bf144903be0b9816b13ca192c0778063016e0a6c943838721be0804594416b80c6283405b8003126605ac0cf89fd133e080429d8329009a0a1c4e28a2303120f040d88a1b0eea43e49f4419f80c6283405b822d050a48cc511416b80c602dc31a8a0d144a0e1c29a89fd045a0a146e08a2280c7018c13b4137877a1202031c393026e288c0018933016e22b44578a25033e05b44cf872d21be279413d82a113a2018c50d834d21624c1a09bc277026e2794077864b14ce1cb209bc0b704ee0f1c51287050776286c327863501ca067c4cf91b317462d1414382a110aa274450e886f0c16198205bc21d045e289400184b1144e267c12389fd03b2287c16c80b713ca18e414187390f821ef43d190f9256204dc0c389c50cd23a9205bca27045e289410e84b1048e27f40ec8a1f133e038c1d2828913a202dc0b58d3d14390e96513822f144a0874258824713fa076450f800312660e943eb42d98006087411784b107a9091e2878a26845f289c287821d13fa08bc0b8822f048e286c2d589fd043a289c9b2935d00fa0b645a9899f0c820a0c4f242d9843a27f4117935d144e0f6c4da82e105b228a42c589d087b70f6c506822f13fa0144499821d03fe267c4e2804d0bcd0f6e12383bd14350e6e2c384f8845f091c50d89fd045e0e6c1de8a0c8737087451384330736287a117c247143627f410e8a2704f61cbc3e2873d077a2834219822f143d091e0288933043a27f4513899f048e283413b8a1f07b60e949b243db84f60a0c8f3864113c90e962168a1c848f0224387804d19d222ec21983a3143d08765138a230337066c28789fc8337066c4cf821d14360f6c123421d8336087450f8a250e1a000c499815f133e0e942cf83d307962794141936910fa09a43e081a91b910f2e14f88cb0712296a0cdc99f000624cc1e383c1141a286c02683cb138a08044fe89170e9a42b43f987c303360f6e141828913ca272c4e8419b800624cc0af8089061e066c36891dd143d0f2e1e08a1b078e28344cf800312660f2c4fe856d040e287c27984df13ca1fec3c893e8879716940018933009a45dc3588f7b13c90f0e21a93d4876f0864a1342358a1e289c2dd83870776286c2cf932d13a2267c5d1828d168a215442b823510de1a94932800113c908d62dd87230a1e289c1c383bb22e611cc50d932d13a2181442d88530ff2218c26691e122760cf41c686850d0627bc5109427046a48220ceca2514464f54415883110ae1f1c0ce88e713fa143c5d1899e870f052c5068a2500060e1c49989c5010e4dac83a8855030e21bc3548a1f236a27943c4899e8297052c5064387941a0e1c0a5c14b2852288a1c3ca0d144a14d432783b7141a289429a800312660a6c4f2899f0c6a01341c388770efa06ca1c3c535070e3d121dbca2503f615540be89b5000634ac33293e31451052e0018933077e28941db814b13a10efe0b08201133e18c44e243b79a5628a43838003126610fc959882b10ae14d4416819d074f105c4e243a384f60c0413b8a0d0736289c11682850516288c4f289d1087e192c9a4816b26b90e6e180827701ca18fc4768e4d043a1c6433a93330bda)) (q (ReplayFast.packedGroup 6 0xc4c2815f038638ec3de90f90f8a1d5455b83bd196a497c9f48b85007a07fc09d40d3812a000c4c281c3156e034c6638cc51992000c4c2815f1c761f143fc87550e7a1c241de8cb524be4acc084803d19c604ec19e81ff22822e12069ccc519921ae43eb8cb523b6042204ac30100062adc0698095053e19041e5858323ce085401e92ff03ea3d24113869124ed025655b80d30602000c4c28bf905321a843888095198a1cbc3e087c50f461cf40908229077a331c10b82152382078c75280e908e64eac0de8cc117964a246184229956e034c5fc82990d420254662872f0f7a43e43e287550006261465a925f27d22e1401e88f5027502560698003130a057c47d83c70776066c6638cb50e1a4da40449351075209a43e2822901b2037402587f900ea025214ccbf9156e034c001898502be332c381830f0f821f143d187f905320f1c1dd8cc7196a4d44266826903520cf41604299998a0adc665412197f2061c17840d385120a0c5e58bf9111213cc32092691862078c14c82191996034c090805685e32a84160d2b111da330215bd20b04cf00f402b41b7854a0fac003418d8f6205dc0c6939d036e15944fd405da1ee194406a80c100b908c61538d0282a708c40a98f3884a74bac896876c8463054c68041d180be015a0e3c55f048d04a6242812883872adc1478cc8837331541718a1682cf11ac47e4165863e158a0a6c03d026f000c09b412d86e24b32095c1010d0a0be2092c52d158102fe05f810f807a0352066c80108b103260d581a904d5031e1b0805681870a3c29b88e3061e1b5ca1040b1822249aa04cd12d027e0cc204ac2cb0999024e0618124811b017c630407183e637a2022c0190b2d010e0ff83d8807b034c0c184cf22424cec00180c703c245a462480cd00be00f43658a810256010c17e83e1013200ec6ab88fe80874484069933b007a060c269848f22de2a0406381e122d2017c9828d9b24061fa489c8109004500f662481dd01a6060c26984cf2242031c0f091690c4e033402f8165000600f428791a90a5a09ec07c8045028e024c04c9099007608542398719281a19c48b282ff01560e2c0218071189e11ac76f404581a645a4890803d0a5a03cc13d80c703c246a40c184d30c4e0bf4096811101920fec726808c807b31240ee80d30306134c89080c703c245a431380cd02ca00f407c80f1008a02c48b280950db615ac1fd8059006e05a413383bf15d60e9a04ac0f903c2024c1b880948163011401e80f901a6031c72c80958fd203e489087690129011601e80f101f2059442382730dbe1b7402c82310ad6059c0358a6701a6060c269805f22ca4c9a01ecc4903ba034c0c184cf22d20594058803d01f6437c1d18272807b034c62480b103f61cb48dd82070006033402f80f3007a36042b5403d81a645a431380cd00be000c0228099007a0f5a022c01301e6034c0c184d309a244848b4862705fa04b4022811101920fec8e2876916ee113466140b19892077406381e1019a034c0588093021e03cc1548e6305f5043e62481dd01a6060c2679121018e07848b4862700be059407d90df01c2053408790cf06b502c60698627000608542638c4903ba034c0c184d3099e448406381e122d2189c066805f02ca09ec1548b2522ca043c058812b02220fec37840b181e602c417e8099000a27b2087c0ab07163a2c02183ae818f3124069805f0006043c06381b905fa070c99d9099042a077417893370925070e066810f0372031c624927301a6017c14d8207038e070c12982b706a60742129c29b05fa0264160825309a645e418984668373031c0dc43db80060f52063cc49021e033406981650126442444191190d2e031a0dccc49021e033406981650306077411c84cf038e06e40588896877f4a3444b43af872a40da1d3c6291d16010c7f043a5848a130a1d1c0e1029a433486740ed9e7203b4799439b8b5a43521b2c1610b5d066e02f819a805f308c017407b828e01ea062c0c506c90c0e28e8302872313dc8c3431d8c4e2732165c31d059501fe0eb807e870f0c042b94373868e49721b8c0e309290d96210928527910d866c5895e82532bdc94881350252209a0c5c18b24e9045e08b912c831719240c540c38186103a142c057050a33546654335a1ca509218fc389000d0c363828ad085330a641f142f1a2422c1216cc66f15fd0ab619b90bb0a5908261d683cf0412117425f84bd000a1d82149ce7f27f10a462438222850b121c23f8cc284fb2164492427784162092131d185122104e6381830d027108de342915f064908d64d28d9c815f02bc4c640ed9e6a08fc790825501da3c6c75485e106e608d478682370816433479642379e6a06ac1b985fd238e343c29f88670a161eb47978689052103b607692a31e5903b679082611e72196c12a8f1b04ee08fc277840b0486218486580ed1e1a35747fb8f3506c208dc79740ed8816196c11f80b306be23445678263162203b49664277847e3c84327825504c209dc78d8f390a5a3cb42f084ef0816184c43287d319ee3aa411b8f2f06c23fdc46890251e1909de13083370a5909ce001876f11be0f62133c0030d9a18da132c8a317a5091e0728383085508d60d2865b04ca0a443d487ab0f261d043b98d668467203c13e411780b2045a116c58d113e28120dcc6df0dce) (ReplayFast.packedGroup 6 0x954087429189de13ac80c833b207d09d6951863a824b3b14092426f955a2a545f68a79242d080e0ff8370839f335c13a8988833f080c011418d82c2499c88740518166074c02888df031a440c0c0817d002600cc2688145039e09ba0c6d2a311be17640c681d300a200f46be852d1b5a4ec40cf89a900f20a4a13acb8f11ad0636131803d03a603ac2ea805121da06046be910309a2450c0e78201160a06340e991830bb212b402893b084b3176430840eb81d60f1c3b780b322423d2c52140eba54609d42ec84ad01d607fc02883c707821dbc0238259191a25ec626870911ae09a40438b7a84b34a8c13a84ad00a20f1c1e0876f008e296c4bd8c81189a2de450585a50d6103ae6be8f4b19ce01441e38f4b02fa017c87692a30ede09d412c8dad052603ac32c89a900f2067a075c925006e09540754275878e05bc1e0891d267214841c14259895a068c6798c8c849b255c591804d149108a6937884a84230a9c3b7408180be1c24180899d042219f411486910d2630a40408c19044508a64ce8301156629e469c921f1d4508461808211045229b432782971b5a008a114c05f133a057c0b787090516182c8cc890d1caa1efc55586d310c6439c46a8ab28423017c4ce815f02de1c243278301121e192c123827b052e38ec53688010f82182c16d84dd0f3e093438a821904222e5442f80fd01360bf2113c297278a057c13d8e3b0f821e7c5e182dd049d087e3428ea28423267454a8a7905222aca104c48b0e5508162058448837f1a541564019803243540df821683fb0e540114009804a00220fac603253d07a6241800e83bf0d7c10480aa83a31ffc2e241c582ce003a047c6412242023a0e1c11f0645070622d8156832712b40a589b6823b03d442c83b10ee1024607c8003220600dc0a68d2b042e22340a68003220600dc6958091042e064c89b8a4e8123000c9d8814d01ea064c8818037007a0244695821703821af410a8879023a122c1ec41c18c3e1554311861b1a56000c10a85b121aa077c0e092490a4e17da08ec1930cce43b408e413985c604e20d6c5a1010e06b20d9c71f22e5056e0af815b126d067650780c107f502560fe80948337441447f413ba44a29c2094c2a50c3e29dc841889b038a052c1a4412194ee0e240db4109886636a2074c0e52845034e36786d50b8902d6494894f090a254a052d1c1105642b40b0910f03560dea04ac095113647c204ac095271a146c9d6888d042d02569d68217042a16242c78c6d0d7611f2021c095008621246d140958086452405b40438e22175402185d9224219c2021d121150100c61c28ea4801f2adc0078c83014a01444c2804d006209ec04a8c5b0ede33140218201170a280c856882b0e9a43e40b080870b5e332410f84f319822fe4219818925661b4443d40a5801e298c018827b012a1dbc62d4031812a316c021800f19062adc0018985009a00c4317829b054e2fe46648b77065206cc662877b00be1d5409d80a28063003c001809518b60b2455b800f1906000c4c2804d012a316c02182010ede2e14662808702c216bc664821f09e600c204ac095156e003c6418043000626140268b35014a3324384923315f6074466240a5812a010c180820d0006085c2d68ab7001e320c4c2804d166a1c740528cc50e1e4d9445d8afb0866020c02b8259198102964c2815f06022cd402f9405033604ec8e88473107e240204ac043156e070c14184f317f1010e04a8c5b001e000c4c280a5198a010c55b800f190601345c285e7010e207c21988bb1216330413d81e917f102960018985012a316c0078c83156e02940e1815f199238ec29d8744814b025462d8003130a057c55b800f1906013405280b5198e08541e985390b6e026c0698bf90506463c0c3866c81a71c6c0b780e313960a7c13a9052816b2adc0078c83009a025462d83c10bb207fc65a8b8504d245dc13d8a5b17f1029638d8003130a025462d800f19062adc3868703198e332c1e085d90baa07fc65a8e8f170a2f748bb8bf8812b003c6418ab7040a081c0fd8985198e2e14026803d00ae056484b8b6d0dfe2fe49a58cca806333040ce8bf8801f000c4c2803118b60254662800f1992034c66580a5166a03a45e582a3016902966628701040e07ec05240e9847e00c462d800f19920a9c6c240d38062316c0078cc9054e4eb2007c095198a00c462d8003130a003c66580d303f62cd4094826681a7003c6658095198a1c1c0188c5b00060294390820701a64ebc0be40d3966a332c6628985016b04a402b40a5970a000c4c28cc502c22adc6639225007a4a4402b400f8c9e00c462d8003001e081c9d681fb053631ba007c03118b605b4001800f042218bc18b400f956e00c462d8d2b17960a3438b864f0006261404a8cc502c205b410080b516ee0f54007809b198218b41a6930721c611943ea40958062316c0018985156e0f1c02f8cc700ae0eec0ac8cb50112167c2878cc90b66025442d8b850eaa07ec09d80a4812b000c4c2805f00ae05643c4936f17f2011c14d80988063000c4c280950386034c1e38cc716ee4d4401840d381a602540e1830125fe00f411340d3998a02546648003130a057c0e18e3b0f8a1cf43848301156e034c66382170d72030c3eb91c103c632d42fe810908e6460494040d381a62fe466280951992)))) (q (q (q (ReplayFast.packedGroup 6 0x39e426784d914021baa194c7e306ed089629b81af8f2e38b436b8a148243462c04f40ef802605bc493409586522cea021c3af008606bc07781210a1e240c04a82ae835f0a94021c043075e46141d4836680870ebc38881af00860e8a0d7c3af230a47c4347868d00861b1c287916f17720894157821b1c9a06bc752932921c643dc96f43af8c3a187c0c142d78afa12e2163c9c7058e0b6c4f8421f85ae087a1d4d1850f290e9e2ea90f0874b46143a9408f853e023a19dc33b120508de16b823687474614526438fa30a193211cc1e104710c6e04d82ae86130134102422d86124e020e4c31b0b1a0724116438592d62b4c847865b21090a2e02b8b3f00f20a2a09ac893026a4a521c1c0c121790dee3028875110e0d86190914686ab06fc1c54353851a14dc2d986d7138107f64b78005071507260af81fc81c7038c0984003800607220bcc00302f1073e00181ce849b000c1264019800600620adc00302b500c60018030816b000c05a40438006010a1a6c003108108b6001822c8693000c730415580060552063c003018d050600181408687000c1e8433b8006293a199c00306850cc600184028657000c52b42d580060b52194c0031a190c8e0018502863f000c876431b8006227a18bc003130d0c4e001866685ff000c997409d8006027217dc00312c10be6001896285e3000c4a542c98006251a161c003127d0b060018928857b000c4aa42bb8006256215bc00312810ac6001895a8547000c4a24299800625ea149c00312910a4600189888517000c4c542758006260a138c00312bd090e001892a844f000c4a94217800625a210ac003132107f60018934833f000c498414d8006263a09bc00312ad02ce001894c80a7016c0d58204806705340cf80f904e603d400180b304c209540bd9103006604dc336821503921bbc37485b10bf6014c1e883d8826f052c0cf81dd01f203ac059800301e2095413893b10d9a098409b82730a5a3e0c07c827301ea00f407884ad03fa05dc21382bf00a618847ed419f81f209cc00180f1016635f4862852d02fa085c12a805101d609c432c819e826f03e41398003026e075c10b4137807a04dc059800304c205ec9d88091118617542ec8a810b51043e060810e840b08148668ee2840b3ba4007840b22423bb20f0c255017d07260ee8c70804b0c6c8b88014801314a414c852906564be400a87d1102e1f2c86984e5000e44840e98ec5004a06a40d58fe100463d8c0e4840b040a3e242eb889d07be002468b91c10b7e057491240258a523b1400381d306564be400a87d1102e1f2c869802509ca3b4c7748eed1d6e072420582051d82175c4f980091d0a345a0ebcd7d000e03ac01e85d50291070e144828b158105462ea8693078904c631782a881c70e4c626800312f6054438f80e3053e070c0eb81310e1232320ebc16f019645d20e1c15101c609ec001829f02de1c7c0d980cb02f10546071829f02a2000c4c08caf0386075c65841c381c60a7c0a8829717863264389815103c2000c4c08caf01c609ec509830107ee17444868ca31952192c34884dd0b56070c64941e182a2017c64441d7844e3262071c15119120f0407183cf02de03ac07d415183ae00f40a841d783c2159423981d706021754121803d052e47a438984b10caa13741e686911121090e0f0856508e6075c2ea924882a307849b2856508e6075c2ea924906aa11cc38984b10baa47a426e869102a20e3a0f0c30104f60d546d641d7807a075c25883011b5a05dc2b241d7860212c41378c8f241602c40eb82891422273c90b88890c41075e058827b191e482c258803d03c219040eb41e1860209bc14189e283af1c6433c82b10a8e150c2e58c450a1102c6258856508e602c42148564816302c40bb41c3860236b4044815f061e2ab4509856f1656070c0ff8b7e83871ef487c87c50ff245049f4833d19c62fca098c05f19060c046d68c8d190a057c18787c50fce175421892a70bfa04c45828bab184a22046434179991e32344bd8c85190610c467a4151887648ba092c2c3057a095c8f6406583ae0e9202dc0491fba03e403292f900923f7412d805b0143074c0be405b9dd601247ee8f3500b601840f0405b80ca406479a80491fba461481f80150f96016c7bc802b02ea096c01284ed063618540e1872480b701247ee8125230a40fc79a8065203213b418d81511f7e05e40e48f9900b601842ae82431dd6448482085e120664be467b840b1166227400486150f9644bc3538c7901420c943ae85c48487012407c8fdc824b019480c80491fba461481f8f35024a41042eb81e19b323e62092c0490ab23f72032c0490d2a3f72024c27b224204940f0835f2242410414882751dd63cd40109185207e3adc0e48f9900b601842ae90cd20320c6c2eb8015113a002430a8d6f0f96028402486a721a6019409392231a2d0786343827b04ea461481f82a31d6e3cd40e4805b000e3e64030912120820a447758021052640ac15f81e104863efa149c021080a39dc050804905250a8e13d8299a2420492149c4051a621f3c88887cb0522074c0ee8f9900c234241ef912f0ed60aec3da4275a242410495190191e6a009413d82910bfa40cc762824308163efc19982930fa240ac40b819504ea1114810424384f617f48198ec508164d8c12142938182) (ReplayFast.packedGroup 6 0x86c705909701ba2c645b98031037a061c01f87750361024e0418c4d152e16ec271804d004a017c02b8663005a31746328633086e4dbc6e68c5901b60aba046c025005a082408d8083189a2a5c29c85bb004a017c02b866302de138c1fa88b920e6425c62c8b73013600c488c884300b5020e01283bb005a31740468c650c66020c58e8a97004a0f1c631853707ea003c218865f10e6215c5a28c58811b020c6338025011e2f9417a84e307763164044802d18ba037402f80570cc60f1c631859f0c720fd40958c17280a126c19a9336810700b462e80250126003a03fc6fd0d0611fc359888510fe21bc10585bd0cc101469398618805b01fc016802502de014438f80cb03650146016807f0c9600940b78247052e2ecc6268a97011e319429d827b19c60cf489c84e3009a014402b866311e223cc631870526de425c62c8b730106061c2f181d10ef61de43bb86d70b3616743dd875510e6215433089c106ea028c97884ef0c0201e42a040838062066a03fc02d004a138c1dd8ce318b20cf403f8c65078e318c54b8123099901fe016808f0049014601284b1011900fe0818be505ea138c40c823d21ea02241c68c7518b100b654b8025001e00b402f816f007e014438d940511da393415280e50dee0702028ca97001e00b401f918504f600945f282f518ca10f431a8c4d078e0eec63181f718b214dc5a2859f22422154428820b10de19f41908251163900fe0128d35008e052c7398c65087a00fc626402d952e2f94012805f00a22ecc13f802305525014072802d03810146012816f00a2319431f82a5038d014654b8287008b096c011403f804a017c02b866309c60f1c1dd8c6326de3162012c4e3230a31840b08025007e3194022800f1cd2020c414886f00a2317401e807f17ca3e0c3c0809f18ce17f40a4407f852e09548854051807e319406c8025077a3164007804500a20a5c06b405198c2036401283bd18b2138c01f8c650e0e39a46748a97010620a443786331b8a1e8c5f28f832561011601f8aff1766318463284e302c2003c734860b010625e44148c5d100a00f4011805717c2120c6fd403f804a00fc0ff8045218e001a022c0d9004a0ef462c84e318c20584023837f221e23b48568c5d1056043c041403f804a03642a583bd18b2138c630816116e600fc6eb878f0eaa1fe48879141008e0cf4866838a807f061c2c18b1e804b0f6c01e80d9007e31940748c5d18c2138c631870b02c201fc25d88290f4601445b98025054a0a7c5d98be501ba06b2012c05700a22dcc0db90e3071a00fc63285b718c2138c06c8c630e16058403f84bb1056215c413875b008a0d7c47888f3055a001c1aa85290a9215143cb85c101a6166c2ce845518be0e5c37684e118ce0e042ee83250aee04d460b80251ae606f47cf41b781b200fc63280e918ba31842718c630e16058403f84bb1052203c19e920717ca07848d4403f8c9e01fc63184e318c2003c54b8537279a00fc58e407f96120f6c06c807f18c106b654b863904fe4a241358c1701b7061c01840d994c6313427180db0086319c6308161007a015c948882b215a2a5c02680a3014e021c06c8b7281b731842718c4d18ca10fc54b804d06ca0da4531808716e6099c06cc4e300f207fc58c408389c631840b08e2d187a12d46318c6708e644841d386910571014663185a109c6021c630870b02c223c4479808314c60d7c01e805109724a549a685c3104a48d491284e521f21ebc895887b0a1a02be01580608107318c2718c611d0a00f4028407f81d206b2036c0d9089501862ae806100420154225873b0e7e434c419807f044206ea028c05703d23182022c04709c631840b080f501f20114631870b0106298c6bd8a9701b621646748e2d18b248945b980af21c5011607880f5008e138c630816100a231740db8059077a316454b8a6706fe443c3258427008a2d5c3a68be5020a43e49a7806d07362dca0dbc0f9189a0964632843f032a008c6718f8280a303e463084e3036e313402882591632319454b81ff06ca021c5b941b7807a015c02384e318c205841de8c59221e42b4415800f085a394a06dc0f5008e2a5c63084e318c6298c04180db035b3174087c42d001d020e01e80570176020c00784831c8d036e0a58c6301e203d40238c61230a0d446bd806d10b2036c6328e4d0a5a0d8c08740db89c6058429b936f035a31646c38b7281af318438390cd09c610ec6748047098d00fe2718df51056215c54b86a111e223cc63185370b662dc49e6859b0b3a181c2ff803f0a81024e27183bb18b2022402f805702de439c62f810322ea11cc1e38c6306be198c47888f307ba035c5d980e518ca10c4319860b0126103c03b807510062024403880b059a1d5c42b841b0682443c5a280da81af138c1dd8c590112017c02b816f21ce317c08183c718c6198c06b82a5052e319454b8be5168a0bd406e885704f1035e1dd8c59078e318c02f80570cc6138c06b8047071229dc54b936f18c9035e0b790e718be0f7427183bb18b2022402f80570206198c0db8099236631945f280d708620bd41198294836f06dc07241f798c60fd4382804318c90706021849a81cb1c6c1e3816f280a0abc1b388ed01ca393431f837d08b2030433881f7038242921b3d4051b0a004407c9169037e1c6c1dd838b12de)) (q (ReplayFast.packedGroup 6 0x8c1c48fed1afa3fc42968657007a0a2a041d2a3002300448668ed48023448477080110045020659d8b41240a2c3201fc1fb1719002e1748473047e45ac11b8039006e334c0058c38806f1bf429b80370dae1b542f586608073136c0058aba806f1bf42e2885510a621bc4318360805313343fd87f30f2221445a28b3f17fe07ec3fe8b8a804b00a401592a88023102c007400b822a509a002c00b230a00dc02f800500720044150829727b61b3412f824100b601f401283051b950096055821b15420202008c0110072001402f803702de086c3668025076a1942008c00b0072001402f816f19160a64646801105362a945f7821b0f122de404d865080232ef46468c8b00be015c13d816f003604343e087c310de215c01f801108e645d46478353154900fe02b801b021a1f043cf8bbd191a04040818c25190e439c64783b703cd00e6002800b01e605bc153821b007203f418d81568073017c02b800b054e198c00d940508e60a94002827b00860fd445c9261061d004600d805719160a64458870d0445001600580f30e3e06cc00282a500224f1c0668e308023002c00282a5011e06cc239805f00ae18bc331801b04f6004414c8c8517de22c418387c10f8a1e8c41f92b1064e068a008c00b000a0a940d986cd08e6017c02b862f0cc6006c0b783c104f600dc02188b9060e1f143af812701fa1a2c01c4005801606cc36684730c5e006c1e0871f00be015c13d803700220a5c12f85d90126009497c8083000a00fc03e4093853232345f78c81154a1c24322826901721ef412690f903fe4d3c5bc4083804a4be40ef85cf00fa087401fc5530935004600581b30d9a0f0438f80f3006e038c012803f100211640088358807f00dc00586cd01c600941e0801106ad009668180aa801705bc01b813f004a002a016c3af0a59009636680371a6a05bc02f813f01f644b404c8927004a50140d9917522e60d0c26486dd0dc200fc011808308da0a1476d8feb06de00b2041c6b5018a16d201fca7f163600fc055876d018a3e441fd403f8a9a041c0ce4025806e1b342638024807317640554025806e05bc4938261004a026489686cd1a6a017c25e8039010634ac873933d007e02ac58d80919276003a01fc7cd0d26003c03e803e8107086c01b816f124e017c69a849b01060c0c8f5816f006e249c3b78019055d020e1cc90e302a900e601b816f124e09842aa80259a6a05bc02f871b004a14b497485d9043616d4094849a806f05bc18980f901d603c40b7805f017a00e48b9821b0106024401b408180620aba01bd103006e0c7c4f381470101020e07c876e8103126c08d845f01be27d41984039828e03e436f86e10e2a1c8c38d8039032a4a1c1dc811d006e1b3401682d9032500e6075821a805b003c00d81790532323458d828f0101001604183bb000a0d6c26c84cf005a1c6c0b790e70672003c7c884bd0339001601686dd0df6017c02b866302de006c0098039000a249c07e811b04f601f418787c50ebe049c239831908d21b3492a808d880e003a041c02d0e3e086c1bf808302de004c493825b0021020e0418379005a1c6c0b790e706ba13640078f910339020e25e802d80be05bc8739173001e00b4041808d06f2027c3758f910d3a0fbc049409f82de45cc016808306f20df41bf800f00be07f41ae845b225a046c008825f012701f40b3408d82de45cc041837d06fe06fc04686eb03fa0d7489682a5002102360df816f21ce44f42308bb9054a36340fe40838ce61184345402d87820eec016403f8d9a059a016c3b3076a47ac40e402584a6146429086788037138c012802d18ba2a5c02f816f00ae198c0418c4d009a00fc60b82f30146024c38d8043011e319c5f2868501ba18e400d800f08461e7462c83c118c60fd429c9097055623e45b985991766026c23b808d067a0ca420e408da1c616d4054849f01c2249200dc0250126023c0418c4d09c6010c38d80a308e600fc02f80570cc605bc54b802d18be20ec0468c590782318c1fa909716e6438c9948ea50036076434f8746812700b462e8083189a319421b8a970a7600940b7809f0e2a439c007809318bd028e012940522ea027e007802d18ba020c6268c65086e18cc54b853b007e305c012805f00ae319c58e86fd10da087a01fc083189a009402f8057152e00b462e803f18be027c63380a3280a319429d8633086e1bf40078b1d1a864bd432f40a3807e027c012805f0935027e01f8c5f152e020c626802502de00b462e871500863194628800f0a76024e1ee81411a0641e201fc02d004a082401f8c6301063134012805f00ae198c54b84e307ea425c5b98c43120500fe08d869d007e138c54b8083189a0134012805f00ae198c0b7802d18ba1c7c3e684230782316419f879d1df20374075829717c900fe5d9803f18c6138c54b8083189a0134012805f00ae198c0b7802d18ba06cc1e0847318b2022419f910f0e9a1d3c3f9886307561b4436a808d18be439c00788d518cd02360418c4d005a317419f84e301122a5c026802500be015c331910f0e9a1fcc1d586d90ea21f9408182cd047a037420a8be523b2023c29d8c64807f024c046803f18bd024e5d98a97004a2bfc13f808f17c900fe0418c4d152e14e42dd84e3009a009402f80570cc600b462e80930086023c63383f517ca) (ReplayFast.packedGroup 6 0x9f40f0811301f203d401e835f0ede07ec9d6850f0bca04b436e8a35001b11bc7a9814b070a17d4006406b85de143c035412f83a60252051cc8f0af6048a012c025014504ae0f2809a8253048c559812b025e09ec14d82a717ee32cc27e86350a6e3a2c330812910d6177c5c0412982462acc09782a7196614dc118812b178e04a4658805f143207ec02d82e5166104be094876f196104ae094932d196104a6258806e815f02bc0f74127854614dc13a4023a75a0252005c0230015048e0118c8a8007008c00140198046006208ec02302b500c601180308237008c55f411780462cf208ac02306d9043e0118212803b008c00e410d80460e42084c0230e85041e011881c8207008c19d410180461e6207ec0230eb103ee01189a681e3008c37940ed80460cc2075c023070d03a60118a7281cf008c25540e580464a3a071c02302850386011939e81bf008c88340dd8046277206cc023029903460118bfc819b008c51c40cb80462e22062c02319b502c60118bd08153008c65d40a18046337204fc0231821026e01182ae812b008c481408196be3acc10a406f8046298a035c9f717a5018e01183da80a3140489a86250086140402882572329014689a862a809f0ec41a4404983e6039a011c02304b6008c07c80230d2a09ec2ed8049078e0e4c00d804f007a003c02b8ba1179e0b6c1c78406809f176c2e7804e8093008c317802304f6006c02883c10092038c6448043016101262ec80510b9e008c34a92f900460124098803d005d01261e08049004600f414f88b900fa4df41ca4051800a0f3a027c5e90452010c9f540498092008c02782a50c5e01440358abd00c600cc01e8c89005e0c22031c04f00d6014402180230c5e006c1528bcf053e2fec1de8cb901122af40af827b19b21c0c16e887124021ef487c93e9170e07fc01e809480a3008c317801b04f64d94148404f804618bc00d804f0e1e1c240248cd6809f012401e805103fe008c317801b04f6072418787bd21f2013c14b9365004618bc00d8291157a335c5c38bfb0c6a4fa40a78cb9077a3222027c0230c5e006c13d81c9061e1ef487c805100c601ac14881ff170e021c55e80230c5e006c2ec827b01f202a4026804f077a32e46eb81871dbd01ae011862f02e2006a031c057004618bc00d827b00fa22e416d8c0d02a101468638022809f4d746444049878e0012017c043117100b62e682eb05ca2f52011cacd007a03ac1c981c900660e2403585db005e006c02b80230cf214b4016913d0c7a17f402c804908de3d4c027921700fa22e408b8050809f336409c8cd0804700f402b8393003600bc0ff8033077a03ac0238023009e073c2b288b70666063465f404f80460e4c00d802f03fe00cc1bf803d01d63e0c57f8ce306e208ac03e826d051e031466b40238726006c01781ff00660ef41bf803d01d6011c027847302a201f40118f8319c6018c147826c80470e4c01e802f008e03ac019837f077a07fc027847302a201f435080570036074c1af83890baa16ec0e7802309063a9c19687cf222216047ef404f8036013c2b281ce809f006c7c18aff19c6062c03e826d242e026a024c02d093900be1c9820d009e07c41c98033077a0e2401e80eb008e006c02b802f00de0b7c79080cd1afa3b14145402f836a033401e8057072600cc1c480eb1f062bfc0a281d7005e020415a804901b2069c786404f872600cc1de803d01d6011c0b28057013e3e0c57f81d7009e301c040409f84c601ba031c06300ad026e1478cd680d7433403583bd01960344152862f014201ac1de80dd1646034406e806b077a02841e083ad007a026c476827b0066006c04f80df02122cda06fc04316b5027e4da86a12416027c528804d0575037634a806b077a1764103803d01a2010c1d683c1006602ac61b40d18bb201ac1de8033075a1b3412d80ab01c501be59d801b026e0634599406b81a2096c037806b01b901be068825b00de03769bb839e80df034403782fc81a303441ce88591599034686684c701ba439499b82070142011c019803d06be0344011807d0baa16ec7c48f21065e3f7a068c0dd040e439499b85d90c22176c95180df01c203441018f8281c300cc1af803d01d6439405085d51b763b14517849d0baa16ec2038f97202e2c4c81d40df807a01f206ed183098e05f40c084d1073e004c13e40a18142036c0e980cd8bb2158a050c0cd0726036c050804f84c6074c2ea81d70bb235f401e815301b23c2c076865b009d036e0e990c6819b033487283bd25e6176406d803303a600f40d186950155036e0198acc81af00cc0e980d681b3074c195828b051e006a066d0e503a603341de803301af09ec00340cda1ca0ef401983c125e6074c0e68201003603342b28c890bb20dca066c01b21ca0ef401981d322964ca434e83c125e617640668aa5157a0d1c9b240cd88e617542ec90c90396460c12d817f0c8e038c361803d02ed032e01984c6818b36545179216817310ec00740a999ae235c14840a3810a029a04fc2e70409026e02182e6813304bc5504093847e0b1a041ca3107260832011c0830022448404981dd1f163f54019802306fe3f8c1c48fed1fe214b432b809917a609147d7842507f2153c7f34099806646147f78ff10d560e247f6805909ca09f40f08fe50a223eba049c0331e46))) (q (q (ReplayFast.packedGroup 6 0xe8499b805705a6014c1028e030b2500b6264847305360844028827b005e0eec0058ac1158600a608d829b004629f455a80890b3e45441598a490536008c08d8a7d0c6a0bd430282e904f607ec5458a61005201fc55d834f007100a638286a322524b2a005c4c908e6008c014802d0046132423980290016008c01a8051197e30045a2878910b62e3441f807903f62d02005c4c908e600a40ac805101a202840548605011200dc03c811703f6032c639838d001500de31a883f1cba1e9c1bd8133019100b6028802305d2028401182e505d200dc5a28851005a30042ef803e806f300c5a3878903f62e42014c21100a200a41748cde805308440288cdf04220314025815904221bfc65e8bff120e02242cf9151167e07ec5c592230ffa00a407f878b0f1e43e43d1883f10a20f9403a82cb0b8900be26484730422014413d8023005e048c09482e9154a323401ac605006d00be023823104220144011804d158218a474b86cd153d008e007802300a22f54011803b077600d4058802f176608445e9827100ae2f240ac80890b3e454457881fb14de2d8c9b78789008e1cb45cc403b804600bc5d9876f00b2008c0178bb3042200ec7388051230a02c43148bd304e20a6c68180e9165e42445b081fb0229016601d8023005e2ecc1088bd3087a02c429a8d031c4500ee01a8023005e2ecc1088bd301621c141388051191e277c0ac8059212e2d940fd80c7021e494a017c0b100d22f4c386803b004600d41808271011e06fc1dd802f17322f2402b8a6f0b3e0a0c8ef8067249a09a2034c0b1007609c40af802300a201a41dd8bd70b3e238c53a40698e1200d4138815f00d248b4061899480d300ec138802305c634e43e287bf0f861fe44318857001e236446d84871d4607d435b83bb107e2f2436a867f0d02034c2bb807501121cca02cc02300a229d201dc005004500d602f802380760bec011809b007602c402c850f17a600d49d6829b17361e245384035806a00ec5ed4059804600ec5c24035804600ec5c2803d00d2021c05885a1179e05843858995212e00d44e7878f10b621ec3fe85b30b8a06a40d389c917a60a7402c4069979e0584058803b0e1604ec9484035979e1cf49488034804701a4011403580762752011c035010a008a01acbb300462f3c0b08bd3006a02c45e7847300761c2c8c286cb0bfa030c53840359d5e008e01d80b1179e470441887c700d22ecc4728023135e29c2011cbcf00d22ecc6a48023007601ac01a889880f7448444d406b807605a2011c023007629c40fd803b17662f6402189ae80d307ec011c03b00462bca01dc0b100462f3c048803b057a470441887c700d22ecc0ea88e480d3008c01d8a3f179e0af40b080b10a1e2f4c21d8537279a01ec0358234807700f4034809d17662f3c04880b10486352403e89c302c6448c41887c711ca02b402189df104a206401d81bd18860afc4ec8e4d132a275c052808b07ba274c19e8ae508a102b64d78994813b01f4034803d03f6270a048c473230a02dc757407d979e01f42398475025602441d2869117990246757807c810b010c757407d80d201f401e824280fb02c45e7870b02c24704912803d132901a60348bd30a1e2ecc0348bd3179e120c08f807d005e352203ec06917a601f402182f880fb2ecc5e7815d0162120c89188e1106101a65e7843b00d22ecc5a180690c9e2bfa034c06900d62f3c21d815d016209c403e81ae80f702c40118bcf057a089451f4069823e2f3c241807b117201a203dc023023e2f3c241864f093a01ec0ae80b1224620ac42b81fb010a29d41868b64810b193c3149087179d01ee31480c7046a3d52011c0b1007a09c4011809100862f4c03d857903a62f3c06380b903a60da4116818521d2021479f8f4f0a6e380a011c271179e02440218bd3087e14d40e98161035e09ec0114091a3fa01ee03d84730122355493581111e3902468c2807b08e602da03ec53714dd01ee5e7807b238220ac42b807d17aa010c5e98b7114dd01ee03e8bcf05f2010c5e9807b179e01f417c804317a612cc29b830a80fb2f3c2bd8271012202748e0882b10ae01f4537409d8d423aba048c6a117660b84056407d96e2242203dc43b05f501ae13d93ac80b300340084051a2ea124402c848b00ae03e4890827b230a11cc035829f0e5a006c3318051060a1f1403e875f032e467c61a406b808645d400283bb224201648c2806b091612fc38a849104b613ec87b82a91d2201ec5409139064607ec04e865080b34484866918522ea1dbc38a848b00f6124402c406ba30a45d4245871500d601ee8b792d70d1a1b12035c1d3092243346be90c70ede01660e2830500f900ce006803280a338ec9b480c4809f0774028400da242003200bc0cd00f20362006c00d218e005c3b78094802f003404a808300b2005c0be816d019e43ac08585e5068a3c0201dc64f008601aa006c1dd01ea00f402c81e1022601ec27d81830ca2133c268803b001a013c752839e809f194402780d4801b078407c9191007a035405e805909f604146c280f525460d7c048876f275a211c36e800d08e2126a048c7e9012101ee02c812d013643ac2e3811903c2044c01e92a3230a03b4046849b150244dc38a807b00fa0712046c07d011903b602c812d04fa46140f0817b150603b4031412d80b2) (ReplayFast.packedGroup 6 0x2600481e3000a1842004c1e3001100060f28000808b08fc0f2804680770794022400b8076002a011c00b21d6008a02bc1250045006600c800a80ab08fc26a4049847e0c72020cc07004500c611f89ea805b49a4011402b83ca1be2010c23f05fd007e6958022802f0954011400d9e4200847908f8900b63f7c7ea8d1709ca1dfa004d0cd00660e2c002912d027e077401e80090036026c0099121004609540678883002e01cc02f8041020e26a45f48a7f226e120c90b801b1ffa2972004c01f00460014006803d219a0774890800901aa08e4060893b01250026790805b1fbe00247ea401fa19a0774002800d013643ac896838b019e01cc03180179a6a03bc4178bf5020d004e0e1801a800b00cc017803d000a000c0374005800a000c00f805102520844091823f0536004c016826505d226d40cf899d13c607ec3c4800a800b00f4001801f047e03cc07b8005045e017405540058006007c11f827b000a005c07b801f047e13ec001802b22420784328809b05522a04024402b847e083c13d8e8b049e1e7c00d87c10055005e021801b041e00ac3e0879f191e05dc627860d049d000e019803d00060c4400f823f00d1000e030809b012a1a5400181090716448488684cf002e392c02b90d4802f448434a838b0212025403080030136006c00f823f04f60aa400b80f300a9005e13d801f00c2026c0188051002e006c11f8473226e1594371869300b1005e00f823f002e0c44034c17d03f601a200bc0950136018400f80f30d2a000c890910d02120e2c26780171c96040c02bc38319fd005e04d801b047e09ec154801700ab015401582190491005e04a809b047e09ec01880510d9649248f485fd11fe015c00b83ec8063006c11f82dd05b64a6407282ff2572135429b803126a228aa02bc27b0036072407587c10f3e08fc924925b11fe086412580dd175a015c16740618d2a007c11f838b00e203dc328405fa362026202bc70501850156914809713d900d6071804b01cd005e0a3801680570c1c9a3811c805300bc6d6402583f6002a000c03d03a600a41af800b023600d455e870b00ae009416089ab1152229c4cb81610a1e2b04000899907920b5a000c63502c21684043870b05ee1a14140800105560b4411d874d0f1a14c429587b72706017c0534025805200d402b8abd0016143c56082c9007a00940ae811b0b42074c1af808700c2121494888c70b86183c74288250aea01dc015805521f21cec71481ec80c3046c043817502ba1c2c2d0835f05ee233c54286350322063c0358825105643e43d7820b215a215c0f680d32706029c965853100c101ae08d83c9238100960ae811b0b420d7c035808710f61e2c3c790f90f461cf43aa885127aa4a449c180a71d0e197432988cf119a2a1403a807704d60094036406b82361c2c2d082f7044e02d4161863500d6209487c8281041607ac15b8683036a4cdc059405782362af4385800b0b4200f40b682f7053601e4287813d108e2b0436f8b0f030e37a4943805702ba01ec11380b5056e0bc425b86850c6609da03dc11b0b4221ec3c7873d25220f0c56b40578236168402b40798536011a02bc2c1134621ec8f183c2806b00a455e93ad053609ec014804302022b0438b800b0236168401e918505ee015c16082c302ba18d401a806b10522094437820b0cfa1b1414985fd087642da01ac47308f200d2035d1230235015e6958023275a0a6c13d8043158200f402b405f815e44aa02bc11b001e4d0c53e843b0c1604848e040298e4645cc1dd847300be015c1088051265a2b0456182c900521dba034c695069a26fc328406794a606ac0d28f84808f1cb405f83708017026c2878a6101360ac401e805702b2002c5c38b8b170a032c29b82b1087606bc9e6828d0c06008c6958b8c80170ac401e805702b2032c04d8a6104222e2c0178b7907762e0c9b780470e5a4cb45b4802304fe002a025c50f0096026a02cc09b012a3aac00b404b8712001c0fd807b009621e402c912122d2010c19b803d146a023202cc389000e44840ee916925d215140b58b5c8097152412a8182808b027c604821716d64904607403f80224cac01f81a9201a402c7d980651f1d00fe7b58f5d1eb201947b6403b81c2077412e81f8805b048c02d820501f600b4093403984c2008a017c35f000a00ba01ac317074900be1af806e803f096c0114017812a387c04d4013802e004c019864f1a06074c8c1801e8027004c01c80a2802700d4009802f230a074c01d8a9105aa3cda01dc0170c9e017c90e402f825e0a840174013802e193c68181230a6e004a01bc2a10045004e0099185004e036c8054035802e193c6818123230a074c01a8037154a14dc863900a807301440374037802e193c0978d03230a004c01385c913d500d606b8044805f09cc097402780663aea00fd1850f924be40ed834b24f1005e0e980950a1e074c04a80db007a2b04681801303a64eb4019801f0396005c2bd8080803f46140098ebb140d004e00981d3012a05cc39185ee8027074c04a8013154200cc39640138026074c03190e30105004e0e98d7d03a643140e9817d04b602548a981d3012a05f412d90c9230a24440c084d1099e00f48c18deb010607cc36f83150026066400f92028027074c04a8717230600cc8c290c91542068499880270026)) (q (ReplayFast.packedGroup 4 0x36095801b001600bc0008d030066000c01e8009002207740f18c8f0d9a003431082e3037238fc02780fb1c31002e0198003007a002400881dd03c60004021850f02560054647801300461b34005800d0c4244b402b40158a1e006c0218033000600f40048011002a42342c892f900aa013401040158a1e04ac00480330006000401186cd001626e2009d08d0066004400d812b05ba1644006400f9a2e1e143e980150d9a3fb2004c0330006000401e8009211a164400b802f00264eb4012876f008a003c018828d1145005e021850f00360a2402a92f904de023c16240098006000400482730051003e029801d00b500260178033000600f40ee80010a1e010c00d812b0046002c007800904dd003e647828300a626b40208620801305bc38d8927208603bc1b58018800746146b88004800300041c4912100120004001876f007a4eb40b690df006a0cdc24e819d001d0026000859100060004025810d01be041c0958022800735c4000c03300060004004816d027e02ec896908d03ba0124039838a800300e400480030ede0c040f181d302da007c0128001108e1b7c015889703ba005c01f805300ce009c39486ab09d601943b5884d0f720bb401d81891ebe06ac75a402b80120094001816d108e1b7c00b802d225a00aa001c1e30005) (q (ReplayFast.packedGroup 1 0xcc000800680070254000c001000609cc000800b005e340c001803d001207740f1801b02560034028800f01f603f45d080f0801f402c793800f1f1d) (ReplayFast.packedGroup 0 0x230a000c00085910009000e00180370003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29088 : (runProg 6 (evenMask 217) (s29088,get4 s29088 0) p29088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h70 h74 h76 h82 h84 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R Z7679 u108 108),(R u1 Z3 1)⟩,⟨(R u88 Z1217 88),(R Z5141 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2141,(R (R Z5624 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2969,(R Z6532 u94 94),Z2969,Z2969⟩⟩,⟨⟨(R Z273 u38 38),Z3874,Z7841,(R Z273 u38 38)⟩,⟨Z1398,(R Z5243 u84 84),Z1398,Z1398⟩,⟨Z2360,(R (R Z5753 u38 38) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3126 63),(R Z6682 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4604 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5345 u106 106),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5915,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3267 63),(R Z6875 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),Z4864,(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨Z1854,Z5472,Z1854,Z1854⟩,⟨(R Z2777 u38 38),Z6290,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3521,(R Z7390 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R Z7702 u94 94),(R u1 Z36 1)⟩,⟨Z1254,(R (R Z5160 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨Z3006,Z6563,Z3006,Z3006⟩⟩,⟨⟨Z364,Z4020,Z364,Z364⟩,⟨(R u76 Z1432 76),(R Z5266 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5774,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,Z6711,Z3177,Z3177⟩⟩,⟨⟨Z679,Z4712,Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5372,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5066 u84 84) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1922 u102 102),Z5520,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6342,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,Z7450,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R Z7731 u94 94),(R u65 Z129 65)⟩,⟨Z1289,(R Z5195 u84 84),Z1289,Z1289⟩,⟨Z2263,Z5696,Z2263,Z2263⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4216 u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1496 u94 94),(R (R (R Z5283 u38 38) u84 84) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2503 u108 108),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3220,(R Z6782 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),(R Z4772 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R (R Z5389 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2673,(R (R Z6059 u70 70) u94 94),Z2673,Z2673⟩,⟨Z3357,(R Z6998 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z1053,Z5087,Z1053,Z1053⟩,⟨(R u104 Z2064 104),Z5545,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3616,(R Z7587 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,Z7767,(R u1 Z200 1)⟩,⟨(R u82 (R u74 Z1334 74) 82),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u82 (R u74 Z1334 74) 82),(R u82 (R u74 Z1334 74) 82)⟩,⟨Z2331,(R (R Z5721 u38 38) u102 102),Z2331,Z2331⟩,⟨Z3093,Z6628,Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4412,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1515,Z5317,Z1515,Z1515⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5819 u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3250 127),Z6828,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4819 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1820,Z5421,Z1820,Z1820⟩,⟨(R u49 Z2719 49),(R Z6099 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7331,Z3458,Z3458⟩⟩,⟨⟨(R u82 Z1109 82),Z5116,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2095,Z5597,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6487,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3651,(R Z7642 u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7684,(R u1 Z7 1)⟩,⟨(R u88 Z1224 88),Z5146,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2148,(R Z5637 u106 106),Z2148,Z2148⟩,⟨Z2980,Z6539,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7846 u108 108),(R u15 Z309 15)⟩,⟨Z1405,(R Z5248 u84 84),Z1405,Z1405⟩,⟨(R Z2369 u38 38),(R (R Z5757 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3140 63),(R Z6687 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4616 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5352,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),Z5978,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),Z6882,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z922,(R (R Z4872 u38 38) u102 102),Z922,Z922⟩,⟨(R u104 Z1863 104),(R (R Z5478 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2788,(R Z6306 u94 94),Z2788,Z2788⟩,⟨Z3536,(R Z7423 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R Z7719 u94 94),(R u1 Z90 1)⟩,⟨Z1260,(R (R Z5164 u38 38) u102 102),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z5667,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3014 u106 106),Z6568,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4123 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1442 u84 84),(R Z5271 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5779,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,(R (R Z6720 u70 70) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z695,(R Z4751 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5376,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6023,Z2647,Z2647⟩,⟨Z3319,(R Z6980 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z980,(R Z5071 u84 84),Z980,Z980⟩,⟨(R Z2001 u40 40),(R Z5525 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),Z6348,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3581,(R Z7481 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z147,Z3814,Z7739,Z147⟩,⟨(R (R Z1309 u10 10) u18 18),(R (R (R Z5199 u38 38) u84 84) u102 102),(R (R Z1309 u10 10) u18 18),(R (R Z1309 u10 10) u18 18)⟩,⟨(R Z2268 u12 12),Z5706,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4240 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R (R Z5292 u84 84) u106 106),Z1502,Z1502⟩,⟨(R u49 Z2518 49),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),Z6790,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4777 u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z5397 u106 106),Z1789,Z1789⟩,⟨Z2687,(R Z6064 u70 70),Z2687,Z2687⟩,⟨Z3378,(R (R Z7022 u70 70) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z1070 u81 81),Z5102,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2074 104),(R (R Z5551 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2886,Z6456,Z2886,Z2886⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3854,(R Z7789 u108 108),(R u65 Z232 65)⟩,⟨Z1364,(R Z5223 u84 84),Z1364,Z1364⟩,⟨Z2342,(R Z5725 u106 106),Z2342,Z2342⟩,⟨Z3106,Z6660,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z5327,Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z5843 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4837,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1827,(R (R Z5434 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,Z7340,Z3465,Z3465⟩⟩,⟨⟨Z1142,Z5125,Z1142,Z1142⟩,⟨Z2104,Z5604,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6492,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3661,(R Z7647 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7688 u94 94),(R u1 Z18 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5152,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2189,Z5651,Z2189,Z2189⟩,⟨Z2987,(R Z6551 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),Z3883,Z7852,(R u79 Z334 79)⟩,⟨(R Z1418 u12 12),(R Z5254 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2390,(R Z5761 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3153 127),Z6700,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),Z5359,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2609 49),Z5991,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3291 127),(R Z6929 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z935,Z4903,Z935,Z935⟩,⟨(R Z1893 u38 38),Z5487,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2800 u102 102),Z6312,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3543,Z7432,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z7723 u94 94) u108 108),(R u1 Z104 1)⟩,⟨Z1273,(R Z5177 u106 106),Z1273,Z1273⟩,⟨Z2245,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2245,Z2245⟩,⟨Z3018,(R Z6582 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4156 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1456,(R Z5275 u84 84),Z1456,Z1456⟩,⟨Z2454,Z5785,Z2454,Z2454⟩,⟨Z3198,(R Z6728 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4758,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨Z2658,(R Z6040 u70 70),Z2658,Z2658⟩,⟨Z3325,(R (R Z6986 u70 70) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z995 u24 24),Z5077,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2007 104),Z5532,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),Z6412,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,(R Z7573 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3826,Z7757,(R Z163 u12 12)⟩,⟨(R u82 Z1316 82),(R Z5204 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2316,Z5711,Z2316,Z2316⟩,⟨Z3073,(R Z6612 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4280 u38 38) u102 102),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1507,(R (R Z5297 u84 84) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),Z6817,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4782 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨(R Z2696 u84 84),(R (R Z6083 u70 70) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3394,(R (R Z7029 u70 70) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z1075 u81 81),(R (R Z5106 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5556 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6473 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3637,Z7631,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3861,(R Z7810 u108 108),(R u65 Z239 65)⟩,⟨Z1388,(R (R Z5228 u84 84) u106 106),Z1388,Z1388⟩,⟨Z2347,(R Z5737 u106 106),Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z6668,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4517 u38 38) u102 102),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5331 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5850 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),(R Z6843 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4849,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨Z2750,Z6264,Z2750,Z2750⟩,⟨Z3505,(R Z7344 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u88 Z1156 88),(R Z5131 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z5610 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6498 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3670,Z7651,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7694 u94 94),(R u65 Z28 65)⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨Z2211,Z5655,Z2211,Z2211⟩,⟨Z2995,Z6558,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z344 79),Z3934,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1424,(R Z5260 u84 84),Z1424,Z1424⟩,⟨(R Z2398 u102 102),(R Z5770 u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3164 127),Z6706,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R Z5364 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R Z6959 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z960,(R Z5061 u84 84),Z960,Z960⟩,⟨Z1912,(R (R Z5512 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2806,(R Z6330 u108 108),Z2806,Z2806⟩,⟨Z3561,(R Z7441 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7727 u94 94),(R u65 Z118 65)⟩,⟨(R Z1285 u81 81),Z5190,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2253,(R (R Z5677 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4200 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1492,Z1492⟩,⟨(R Z2478 u40 40),(R (R Z5792 u38 38) u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3203,(R Z6774 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5385 u38 38) u102 102),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2666,(R Z6052 u70 70),Z2666,Z2666⟩,⟨Z3341,(R (R Z6991 u70 70) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z1046,Z5082,Z1046,Z1046⟩,⟨Z2029,Z5539,Z2029,Z2029⟩,⟨Z2855,Z6438,Z2855,Z2855⟩,⟨Z3604,(R Z7578 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3830,(R Z7761 u108 108),(R u76 Z176 76)⟩,⟨(R u74 Z1324 74),(R Z5209 u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2327,(R (R Z5717 u38 38) u102 102),Z2327,Z2327⟩,⟨Z3086,Z6620,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4385 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1511,(R Z5307 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2531 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3245 63),(R Z6824 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4795,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z5413,Z1814,Z1814⟩,⟨Z2700,(R Z6094 u70 70),Z2700,Z2700⟩,⟨Z3451,Z7295,Z3451,Z3451⟩⟩,⟨⟨Z1086,Z5110,Z1086,Z1086⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5568 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6479,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3644,(R (R Z7638 u94 94) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z261,Z3866,(R Z7834 u108 108),Z261⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨Z2352,Z5748,Z2352,Z2352⟩,⟨(R Z3122 u108 108),(R Z6678 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z4592 u38 38) u102 102),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5339,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),(R Z6851 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4858,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R (R Z5464 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2766,Z6282,Z2766,Z2766⟩,⟨Z3512,(R Z7350 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z2135,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6522 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3686,(R Z7673 u108 108),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R Z7680 u108 108),(R u1 Z4 1)⟩,⟨(R u88 Z1218 88),Z5142,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,Z5631,Z2142,Z2142⟩,⟨Z2977,Z6534,Z2977,Z2977⟩⟩,⟨⟨Z300,Z3875,Z7842,Z300⟩,⟨Z1399,(R Z5245 u84 84),Z1399,Z1399⟩,⟨Z2361,(R (R (R Z5754 u38 38) u102 102) u106 106),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R Z6683 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4608 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1618,Z5348,Z1618,Z1618⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5935 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3268 63),(R Z6876 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84),Z4866,(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84)⟩,⟨(R u104 Z1856 104),(R (R Z5473 u38 38) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2778 u38 38),Z6291,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3522,Z7395,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7704 u94 94),(R u1 Z39 1)⟩,⟨Z1256,(R (R Z5161 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2235,Z5662,Z2235,Z2235⟩,⟨Z3009,Z6564,Z3009,Z3009⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1433,(R Z5267 u84 84),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩,⟨⟨Z691,Z4716,Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5373 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6018,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),(R Z6972 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z969 u81 81),(R Z5067 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1923,Z5521,Z1923,Z1923⟩,⟨(R u63 Z2821 63),Z6344,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3575,Z7452,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7732 u94 94),(R u65 Z130 65)⟩,⟨Z1292,(R Z5196 u84 84),Z1292,Z1292⟩,⟨(R Z2264 u12 12),Z5700,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4217 u38 38) u84 84) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u94 94),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2510 49),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z6783,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z746 79),(R Z4773 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z5390 u106 106),Z1786,Z1786⟩,⟨Z2678,(R (R Z6060 u70 70) u94 94),Z2678,Z2678⟩,⟨Z3359,(R Z7000 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z1057,Z5088,Z1057,Z1057⟩,⟨(R u104 Z2065 104),Z5547,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6450 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3617,(R Z7592 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,Z7768,(R u1 Z201 1)⟩,⟨Z1341,(R Z5218 u84 84),Z1341,Z1341⟩,⟨Z2338,(R (R Z5722 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3094,(R Z6654 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4436 u38 38) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,(R Z5320 u106 106),Z1516,Z1516⟩,⟨Z2541,(R Z5838 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3251 127),(R Z6829 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4825,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,(R (R Z5422 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z6100 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R Z7332 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u88 (R u82 Z1115 82) 88),Z5117,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z2096,Z5598,Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6488,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3652,Z7643,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7685,(R u1 Z8 1)⟩,⟨(R u88 Z1228 88),Z5147,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2150,Z5641,Z2150,Z2150⟩,⟨Z2981,Z6540,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7847 u108 108),(R u15 Z320 15)⟩,⟨Z1407,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1407,Z1407⟩,⟨Z2377,(R (R Z5758 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3149,(R Z6688 u108 108),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4620 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5353,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z5982,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6920 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z925,(R (R Z4874 u38 38) u102 102),Z925,Z925⟩,⟨(R Z1868 u108 108),(R (R Z5479 u38 38) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2790,(R Z6308 u94 94),Z2790,Z2790⟩,⟨Z3539,Z7424,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R Z7720 u94 94),(R u1 Z91 1)⟩,⟨Z1262,Z5171,Z1262,Z1262⟩,⟨(R Z2240 u108 108),Z5670,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3015 u106 106),Z6571,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4124 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z5272 u84 84),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5781,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3195,(R Z6721 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z704 74),Z4754,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1712,Z5378,Z1712,Z1712⟩,⟨Z2652,Z6024,Z2652,Z2652⟩,⟨Z3320,(R Z6981 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z990,(R Z5072 u84 84),Z990,Z990⟩,⟨(R Z2002 u40 40),Z5528,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z6402,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3586,Z7488,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z153,Z3816,(R Z7743 u108 108),Z153⟩,⟨(R Z1310 u18 18),(R Z5200 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4244 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5294 u84 84) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2521 49),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3228 u94 94),(R Z6807 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4778 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z5399 u106 106),Z1791,Z1791⟩,⟨Z2690,(R Z6068 u70 70),Z2690,Z2690⟩,⟨Z3380,(R Z7026 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R Z1071 u81 81),Z5103,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2075 104),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2891 104),Z6458,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3632,Z7611,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3858,Z7794,(R u65 Z233 65)⟩,⟨Z1366,(R Z5224 u84 84),Z1366,Z1366⟩,⟨Z2343,Z5731,Z2343,Z2343⟩,⟨Z3108,Z6663,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),(R Z4488 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,Z5328,Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R Z5845 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R Z6836 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4838,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z6250 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z7341,Z3498,Z3498⟩⟩,⟨⟨(R Z1151 u24 24),Z5127,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z5606,Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R Z6494 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3665,Z7648,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R Z7691 u94 94),(R u65 Z24 65)⟩,⟨(R u88 Z1232 88),Z5153,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2191,Z5652,Z2191,Z2191⟩,⟨Z2989,(R Z6552 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1420 u12 12),(R Z5257 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5764,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),Z6702,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4660 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),Z5361,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z5994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),(R Z6934 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z936,(R Z5057 u84 84),Z936,Z936⟩,⟨(R Z1894 u38 38),(R Z5490 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2802 u102 102),Z6314,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3553,(R Z7434 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R (R Z7724 u94 94) u108 108),(R u65 Z115 65)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2247,(R (R Z5674 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u63 Z3024 63),(R Z6583 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),Z406,Z406⟩,⟨Z1470,(R Z5276 u84 84),Z1470,Z1470⟩,⟨(R Z2475 u40 40),Z5788,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3200,Z6764,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4759 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1737 u38 38),(R (R Z5382 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2662,(R Z6042 u70 70),Z2662,Z2662⟩,⟨Z3326,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z5078,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z2009 104),(R (R Z5533 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),Z6414,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,Z7575,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3827,Z7758,Z164⟩,⟨(R u74 Z1317 74),(R Z5205 u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2318,Z5713,Z2318,Z2318⟩,⟨Z3079,Z6616,Z3079,Z3079⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z4336 u38 38) u102 102),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1508,(R Z5299 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2527 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z6818 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4783 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,Z5406,Z1800,Z1800⟩,⟨(R Z2697 u84 84),(R (R Z6084 u70 70) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3395,(R (R Z7030 u70 70) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z1076,Z5107,Z1076,Z1076⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5557 u38 38) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2898 88),(R Z6474 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3639,Z7632,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3862,(R Z7811 u108 108),(R Z244 u70 70)⟩,⟨Z1389,(R Z5232 u84 84),Z1389,Z1389⟩,⟨Z2348,Z5739,Z2348,Z2348⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z4519 u38 38) u102 102),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5333 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5852 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z6845,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4850 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1838,(R (R Z5455 u38 38) u102 102),Z1838,Z1838⟩,⟨Z2753,(R Z6276 u108 108),Z2753,Z2753⟩,⟨Z3506,(R Z7347 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u88 Z1161 88),Z5134,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z5613,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6504 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3680,(R Z7655 u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7695 u94 94),(R u65 Z30 65)⟩,⟨Z1236,(R (R Z5157 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2212,(R Z5656 u106 106),Z2212,Z2212⟩,⟨Z2998,Z6559,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1426 76),(R (R Z5261 u84 84) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5771 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3165 127),Z6707,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4688,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6010 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3296 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5062 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1918 u102 102),(R Z5514 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6332 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3563,(R Z7443 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R Z7728 u94 94),(R u65 Z126 65)⟩,⟨(R Z1286 u81 81),Z5191,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2254,(R (R Z5678 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4204 u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1493,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1493,Z1493⟩,⟨(R Z2479 u40 40),(R (R Z5793 u38 38) u102 102),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R Z4768 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R Z5386 u38 38) u102 102),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨Z2667,(R Z6054 u70 70),Z2667,Z2667⟩,⟨Z3351,(R Z6992 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z1048,Z5083,Z1048,Z1048⟩,⟨(R u104 Z2061 104),Z5541,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2859,Z6444,Z2859,Z2859⟩,⟨Z3613,(R Z7579 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3831,(R Z7762 u108 108),(R u76 Z185 76)⟩,⟨(R u82 (R u74 Z1328 74) 82),(R Z5210 u84 84),(R u82 (R u74 Z1328 74) 82),(R u82 (R u74 Z1328 74) 82)⟩,⟨Z2328,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2328,Z2328⟩,⟨Z3087,Z6623,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4387 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,(R Z5308 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6825,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4804 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5414,Z1815,Z1815⟩,⟨(R u49 Z2706 49),(R Z6095 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7304,Z3452,Z3452⟩⟩,⟨⟨Z1096,Z5111,Z1096,Z1096⟩,⟨Z2083,(R Z5571 u106 106),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6480,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3645,(R Z7639 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3868,(R Z7835 u108 108),(R Z270 u38 38)⟩,⟨Z1394,(R Z5237 u84 84),Z1394,Z1394⟩,⟨Z2354,Z5749,Z2354,Z2354⟩,⟨(R Z3123 u108 108),(R Z6679 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z4593 u38 38) u102 102) u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5340,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z5870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3264,Z6853,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4859 u38 38) u102 102),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1848,Z5465,Z1848,Z1848⟩,⟨Z2768,Z6284,Z2768,Z2768⟩,⟨Z3514,(R Z7357 u108 108),Z3514,Z3514⟩⟩,⟨⟨(R u88 Z1210 88),Z5138,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2137,(R (R Z5621 u38 38) u102 102),Z2137,Z2137⟩,⟨Z2961,(R Z6524 u94 94),Z2961,Z2961⟩,⟨Z3688,Z7674,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7681 u108 108),(R u1 Z5 1)⟩,⟨(R u88 Z1222 88),Z5144,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2144,(R Z5634 u106 106),Z2144,Z2144⟩,⟨Z2978,Z6535,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z305 15),Z3876,(R Z7843 u108 108),(R u15 Z305 15)⟩,⟨Z1401,(R Z5246 u84 84),Z1401,Z1401⟩,⟨Z2364,(R (R Z5755 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R Z6684 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4612 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1619,Z5350,Z1619,Z1619⟩,⟨Z2594,(R Z5954 u70 70),Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R Z6877 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨(R u104 Z1857 104),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2779 u38 38),Z6292,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3524,Z7396,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7707 u94 94) u108 108),(R u1 Z42 1)⟩,⟨Z1257,(R (R Z5162 u38 38) u102 102),Z1257,Z1257⟩,⟨(R Z2236 u108 108),(R (R Z5663 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3012 u106 106),Z6566,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4036,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1436 76),(R (R (R Z5268 u38 38) u84 84) u102 102),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5777,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3184,(R Z6715 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R Z693 u10 10),Z4720,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5374,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,(R (R Z6977 u70 70) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z978,(R Z5069 u84 84),Z978,Z978⟩,⟨Z1977,Z5522,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6346,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3577,Z7458,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R Z7736 u108 108),Z139⟩,⟨Z1295,(R Z5197 u84 84),Z1295,Z1295⟩,⟨(R Z2266 u12 12),Z5701,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3057 127),Z6599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4224 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z5288 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3225 u94 94),Z6784,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4774 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨Z2681,(R Z6062 u70 70),Z2681,Z2681⟩,⟨Z3372,(R (R Z7004 u70 70) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z1058,(R (R Z5093 u38 38) u102 102),Z1058,Z1058⟩,⟨(R u104 Z2066 104),Z5548,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6454,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3618,Z7594,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3848,(R Z7771 u108 108),(R u1 Z211 1)⟩,⟨Z1343,(R Z5220 u84 84),Z1343,Z1343⟩,⟨Z2339,(R (R Z5723 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3096,(R Z6655 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4448,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1517,Z5323,Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R Z5839 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R Z6830 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4827,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,Z5430,Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6234,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7333,Z3463,Z3463⟩⟩,⟨⟨Z1129,(R (R Z5118 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2099,(R (R Z5599 u38 38) u102 102),Z2099,Z2099⟩,⟨(R u49 Z2930 49),Z6490,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3654,Z7644,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7686,(R u1 Z9 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5148 u38 38) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2153,Z5648,Z2153,Z2153⟩,⟨Z2984,Z6547,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R Z7848 u108 108),(R u79 Z328 79)⟩,⟨Z1409,(R (R Z5251 u84 84) u106 106),Z1409,Z1409⟩,⟨Z2378,(R (R Z5759 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u127 Z3151 127),Z6691,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R (R Z5354 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R Z5986 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z926,(R (R Z4875 u38 38) u102 102),Z926,Z926⟩,⟨Z1871,(R (R Z5480 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2794,Z6310,Z2794,Z2794⟩,⟨Z3540,(R Z7429 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7721 u94 94),(R u1 Z92 1)⟩,⟨Z1265,(R Z5174 u106 106),Z1265,Z1265⟩,⟨Z2243,Z5671,Z2243,Z2243⟩,⟨(R Z3016 u106 106),Z6572,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4153 u38 38) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1452,(R Z5273 u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5783,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3196,(R Z6722 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z710 74),Z4756,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1733 u38 38),Z5379,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2654,Z6026,Z2654,Z2654⟩,⟨Z3322,(R (R Z6982 u70 70) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5074,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2004 104),Z5529,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z6410,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3587,(R Z7567 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z160,Z3817,(R Z7754 u108 108),Z160⟩,⟨(R Z1311 u10 10),(R (R Z5201 u84 84) u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2300,(R (R Z5708 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3068,(R Z6610 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z4249 u84 84),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1504,(R (R Z5295 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),Z6808,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4779 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z5401 u106 106),Z1796,Z1796⟩,⟨Z2694,(R Z6080 u70 70),Z2694,Z2694⟩,⟨Z3392,(R (R Z7027 u70 70) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z1072 u81 81),Z5104,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2076 104),(R (R Z5554 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2892 88),Z6462,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3633,Z7622,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3859,(R Z7803 u108 108),(R u65 Z237 65)⟩,⟨Z1369,(R Z5225 u84 84),Z1369,Z1369⟩,⟨Z2344,(R Z5732 u106 106),Z2344,Z2344⟩,⟨Z3112,Z6664,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1526,Z5329,Z1526,Z1526⟩,⟨(R u49 Z2547 49),(R Z5846 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R Z6838 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4840 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1832,Z5443,Z1832,Z1832⟩,⟨(R u113 Z2743 113),Z6255,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,Z7342,Z3500,Z3500⟩⟩,⟨⟨(R Z1153 u24 24),Z5128,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z5607,Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6495 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3666,Z7649,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R (R Z7692 u94 94) u108 108),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5154,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2193,Z5653,Z2193,Z2193⟩,⟨Z2990,Z6555,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1421,(R Z5258 u84 84),Z1421,Z1421⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5768 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3162 127),Z6703,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4668 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1652 88),Z5362,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2621 113),Z5999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3293 127),(R (R Z6941 u70 70) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z940,(R Z5059 u84 84),Z940,Z940⟩,⟨(R Z1896 u38 38),Z5510,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2803 u102 102),Z6320,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3557,(R (R Z7439 u94 94) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R (R Z7725 u94 94) u108 108),(R u65 Z116 65)⟩,⟨(R Z1282 u81 81),Z5188,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2248,(R (R Z5675 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u63 Z3025 63),(R Z6584 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4168,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1471,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1471,Z1471⟩,⟨(R Z2476 u40 40),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3201,Z6766,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4764,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z5383 u38 38) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2664,(R Z6044 u70 70),Z2664,Z2664⟩,⟨Z3327,(R (R Z6989 u70 70) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1023,(R (R Z5079 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R Z5535 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R Z6430 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3595,Z7576,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3828,(R Z7759 u108 108),(R Z165 u12 12)⟩,⟨(R u82 (R u74 Z1322 74) 82),(R Z5206 u84 84),(R u82 (R u74 Z1322 74) 82),(R u82 (R u74 Z1322 74) 82)⟩,⟨Z2319,Z5715,Z2319,Z2319⟩,⟨Z3082,Z6618,Z3082,Z3082⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z4340,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1509,(R Z5301 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2528 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z6819,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4785,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1812,Z5407,Z1812,Z1812⟩,⟨(R Z2698 u84 84),(R Z6088 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3397,(R Z7033 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z1084,(R Z5108 u106 106),Z1084,Z1084⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5558 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6475 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3641,(R Z7633 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z249,Z3863,Z7816,Z249⟩,⟨Z1390,(R Z5234 u84 84),Z1390,Z1390⟩,⟨Z2349,Z5741,Z2349,Z2349⟩,⟨(R Z3120 u108 108),(R Z6675 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4520 u38 38) u102 102),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5334,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z5858,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z6846,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4855,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1841 u40 40),(R Z5457 u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2755,Z6279,Z2755,Z2755⟩,⟨Z3508,(R (R Z7348 u94 94) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u88 Z1162 88),Z5135,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z5615,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3683,Z7657,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7696 u94 94),(R u65 Z32 65)⟩,⟨Z1238,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1238,Z1238⟩,⟨Z2214,Z5659,Z2214,Z2214⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩,⟨⟨Z349,Z4000,Z349,Z349⟩,⟨Z1427,(R Z5262 u84 84),Z1427,Z1427⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5772 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3166 127),Z6708,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5369,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6011 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R (R Z6966 u70 70) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5063 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1919 u102 102),Z5515,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),Z6336,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3564,Z7444,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7729 u94 94),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),Z5192,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2256,(R (R Z5679 u38 38) u102 102),Z2256,Z2256⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4213 u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1494 u94 94),(R (R (R Z5281 u38 38) u84 84) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u104 Z2494 104),(R (R Z5794 u38 38) u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3209,Z6778,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),(R Z4770 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5387 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2670,(R Z6056 u70 70),Z2670,Z2670⟩,⟨Z3352,(R Z6995 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1051,Z5084,Z1051,Z1051⟩,⟨(R u104 Z2062 104),(R (R Z5542 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2860,Z6446,Z2860,Z2860⟩,⟨Z3614,(R Z7584 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3832,Z7765,(R (R Z190 u66 66) u84 84)⟩,⟨(R u82 Z1329 82),(R Z5211 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2329,(R (R Z5719 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3091,Z6624,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4388 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R Z5309 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z6826,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4811,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6096 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7320,Z3455,Z3455⟩⟩,⟨⟨(R u88 (R u82 Z1103 82) 88),Z5112,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2084,Z5587,Z2084,Z2084⟩,⟨Z2912,Z6482,Z2912,Z2912⟩,⟨Z3647,(R Z7640 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3871,(R Z7836 u108 108),(R Z271 u38 38)⟩,⟨Z1395,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1395,Z1395⟩,⟨Z2355,Z5751,Z2355,Z2355⟩,⟨Z3124,(R Z6680 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z618,(R (R (R Z4596 u38 38) u102 102) u106 106),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5341,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5871,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3265 63),Z6854,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84),(R Z4861 u106 106),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84)⟩,⟨(R u104 Z1850 104),(R Z5466 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2774 u38 38),Z6286,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3515,Z7387,Z3515,Z3515⟩⟩,⟨⟨(R u88 Z1211 88),(R (R Z5139 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2138,(R (R Z5622 u38 38) u102 102),Z2138,Z2138⟩,⟨Z2965,(R Z6526 u94 94),Z2965,Z2965⟩,⟨Z3697,Z7677,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7682,(R u1 Z6 1)⟩,⟨(R u88 Z1223 88),Z5145,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2147,(R Z5636 u106 106),Z2147,Z2147⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R Z7845 u108 108),(R u15 Z308 15)⟩,⟨Z1403,(R Z5247 u84 84),Z1403,Z1403⟩,⟨Z2367,(R (R Z5756 u38 38) u102 102),Z2367,Z2367⟩,⟨(R u63 Z3137 63),(R Z6686 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4613 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1627 u24 24),Z5351,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),Z5970,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),Z6881,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,(R (R Z4871 u38 38) u102 102),Z917,Z917⟩,⟨Z1860,(R (R Z5477 u38 38) u102 102),Z1860,Z1860⟩,⟨Z2781,Z6302,Z2781,Z2781⟩,⟨Z3525,Z7422,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7718 u94 94) u108 108),Z88⟩,⟨Z1259,(R (R Z5163 u38 38) u102 102),Z1259,Z1259⟩,⟨(R Z2237 u108 108),(R Z5665 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3013,Z6567,Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4121 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1439 76),(R (R Z5270 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5778,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,(R Z6719 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R Z694 u10 10),Z4724,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6022,Z2645,Z2645⟩,⟨Z3318,(R Z6979 u70 70),Z3318,Z3318⟩⟩,⟨⟨Z979,(R Z5070 u84 84),Z979,Z979⟩,⟨Z1990,(R (R Z5523 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6347,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R Z7480 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7738,Z141⟩,⟨Z1301,(R Z5198 u84 84),Z1301,Z1301⟩,⟨(R Z2267 u12 12),Z5704,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4232 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R Z5290 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),(R Z6788 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5396,Z1788,Z1788⟩,⟨Z2684,(R Z6063 u70 70),Z2684,Z2684⟩,⟨Z3375,(R Z7006 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1063,Z5094,Z1063,Z1063⟩,⟨(R u104 Z2073 104),Z5550,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6455,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3619,Z7596,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R Z7788 u108 108),(R u1 Z213 1)⟩,⟨Z1363,(R Z5222 u84 84),Z1363,Z1363⟩,⟨Z2340,(R (R Z5724 u38 38) u102 102),Z2340,Z2340⟩,⟨Z3099,(R Z6656 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4456,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1518,Z5325,Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R Z5841 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z6833 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4836,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1826,Z5431,Z1826,Z1826⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R Z7338 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1141,Z5121,Z1141,Z1141⟩,⟨Z2102,(R Z5601 u106 106),Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6491,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3658,Z7646,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7687,(R u1 Z12 1)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5150 u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2159 u10 10),Z5649,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z3882,Z7850,(R u79 Z331 79)⟩,⟨Z1412,(R Z5253 u84 84),Z1412,Z1412⟩,⟨Z2384,(R (R Z5760 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z6692,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5356 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2607 49),Z5990,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3274 63),(R (R Z6927 u70 70) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z934,Z4901,Z934,Z934⟩,⟨Z1885,Z5484,Z1885,Z1885⟩,⟨Z2797,Z6311,Z2797,Z2797⟩,⟨Z3542,Z7431,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7722 u94 94),(R u1 Z103 1)⟩,⟨Z1268,(R Z5176 u106 106),Z1268,Z1268⟩,⟨Z2244,(R (R Z5672 u38 38) u102 102),Z2244,Z2244⟩,⟨(R Z3017 u106 106),Z6579,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4155 u38 38) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1454,(R Z5274 u84 84),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5784,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3197,(R (R Z6726 u70 70) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4757,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1735 u38 38),Z5380,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2656,Z6027,Z2656,Z2656⟩,⟨Z3324,(R (R Z6983 u70 70) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R (R Z993 u18 18) u24 24),Z5075,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 Z2006 104),Z5531,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),Z6411,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,Z7568,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,Z7755,(R Z162 u12 12)⟩,⟨(R (R Z1314 u10 10) u18 18),(R Z5202 u84 84),(R (R Z1314 u10 10) u18 18),(R (R Z1314 u10 10) u18 18)⟩,⟨Z2303,(R Z5710 u106 106),Z2303,Z2303⟩,⟨Z3071,(R Z6611 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z4251 u84 84),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1506,(R (R Z5296 u84 84) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),Z6815,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4780 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R Z5402 u106 106),Z1798,Z1798⟩,⟨(R Z2695 u84 84),(R (R Z6082 u70 70) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3393,(R (R Z7028 u70 70) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z1074 u81 81),Z5105,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5555 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6464,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3635,(R Z7626 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3860,(R Z7809 u108 108),(R u65 Z238 65)⟩,⟨Z1381,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1381,Z1381⟩,⟨Z2345,(R Z5736 u106 106),Z2345,Z2345⟩,⟨Z3115,Z6667,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z5330,Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R Z5848 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),Z6839,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4848,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1833,(R (R Z5445 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2745 113),Z6256,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R Z7343 u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5129 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,(R (R Z5608 u38 38) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6496 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3668,Z7650,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R Z7693 u94 94),(R u65 Z27 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5155,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2210,(R (R Z5654 u38 38) u102 102),Z2210,Z2210⟩,⟨Z2992,Z6556,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1423 76),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2397 u106 106),(R Z5769 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3163 127),Z6704,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4676,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u94 94),Z5363,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),Z6000,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R Z6945 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z941,(R Z5060 u84 84),Z941,Z941⟩,⟨Z1911,Z5511,Z1911,Z1911⟩,⟨(R Z2805 u102 102),Z6328,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3559,(R Z7440 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R (R Z7726 u94 94) u108 108),(R u65 Z117 65)⟩,⟨(R Z1283 u81 81),Z5189,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2250,(R (R Z5676 u38 38) u102 102),Z2250,Z2250⟩,⟨(R u63 Z3031 63),Z6587,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4176,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1491,(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),Z1491,Z1491⟩,⟨Z2477,(R (R Z5791 u38 38) u102 102),Z2477,Z2477⟩,⟨Z3202,(R Z6768 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),Z4765,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z5384 u38 38) u102 102),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2665,(R Z6050 u70 70),Z2665,Z2665⟩,⟨Z3328,(R (R Z6990 u70 70) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1045,(R Z5081 u106 106),Z1045,Z1045⟩,⟨(R u104 Z2013 104),Z5538,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R Z7760 u108 108),(R u76 Z172 76)⟩,⟨(R u82 Z1323 82),(R Z5207 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2326,Z5716,Z2326,Z2326⟩,⟨Z3085,Z6619,Z3085,Z3085⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨Z1510,(R Z5302 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z6820,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4790 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨(R Z2699 u84 84),(R Z6092 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3399,(R Z7036 u70 70),Z3399,Z3399⟩⟩,⟨⟨Z1085,Z5109,Z1085,Z1085⟩,⟨(R u104 Z2081 104),Z5565,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2903 88),(R Z6476 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3642,(R Z7634 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z258,Z3864,(R Z7833 u108 108),Z258⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨Z2351,Z5747,Z2351,Z2351⟩,⟨(R Z3121 u108 108),(R Z6676 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4564 u106 106),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5336,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5868,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3261 127),Z6847,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4857,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1843 u40 40),Z5462,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2764,Z6280,Z2764,Z2764⟩,⟨Z3510,(R Z7349 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u88 Z1165 88),Z5136,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),Z5616,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3684,(R Z7662 u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3739,(R (R Z7700 u94 94) u108 108),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1251,(R (R Z5159 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2229,Z5660,Z2229,Z2229⟩,⟨Z3004,Z6562,Z3004,Z3004⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨(R u76 Z1430 76),(R Z5264 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z5773 u106 106),Z2401,Z2401⟩,⟨Z3175,Z6710,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5371,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6012 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R Z6970 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5064 u38 38) u84 84) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1920 u102 102),Z5516,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,(R Z7448 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7730 u94 94),(R u65 Z128 65)⟩,⟨Z1288,(R Z5194 u84 84),Z1288,Z1288⟩,⟨Z2259,(R Z5692 u106 106),Z2259,Z2259⟩,⟨(R u127 Z3050 127),Z6592,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4215 u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1495 u94 94),(R (R (R Z5282 u38 38) u84 84) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2495 104),(R (R Z5795 u38 38) u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3211,Z6781,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),(R Z4771 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R (R Z5388 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2671,(R (R Z6058 u70 70) u94 94),Z2671,Z2671⟩,⟨Z3353,(R (R Z6996 u70 70) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z1052,Z5086,Z1052,Z1052⟩,⟨(R u104 Z2063 104),(R Z5544 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2870,Z6447,Z2870,Z2870⟩,⟨Z3615,(R Z7585 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3842,Z7766,Z194⟩,⟨(R u74 Z1330 74),(R Z5212 u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2330,(R (R Z5720 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3092,Z6627,Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4408,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1514,(R Z5310 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),Z6827,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4817 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u49 Z2717 49),(R Z6098 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,Z7329,Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1106 88),Z5114,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2087,(R (R Z5589 u38 38) u102 102),Z2087,Z2087⟩,⟨(R u49 Z2920 49),Z6486,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3649,(R Z7641 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3873,Z7839,(R Z272 u38 38)⟩,⟨Z1396,(R (R Z5240 u84 84) u106 106),Z1396,Z1396⟩,⟨Z2358,Z5752,Z2358,Z2358⟩,⟨(R u63 Z3125 63),(R Z6681 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4600 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5342,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z5872,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R Z6874 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z4862,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R u104 Z1851 104),Z5469,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2776 u38 38),Z6288,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3517,(R Z7389 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u88 Z1212 88),Z5140,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2139,(R (R Z5623 u38 38) u102 102),Z2139,Z2139⟩,⟨Z2968,(R Z6531 u94 94),Z2968,Z2968⟩,⟨Z3701,(R Z7678 u108 108),Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29088 ok29088)
