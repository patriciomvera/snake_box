import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s12573 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723839311901) (lf 3309875) (lf 1098993770618060882)) (node (lf 5570453523) (lf 1761367) (lf 1135012668878323776) (lf 7748461254658811691028)) (node (lf 10551816850932691550222) (lf 16040960235) (lf 1116992771199516712) (lf 1099008064067895356)) (node (lf 1071961176664260774) (lf 16712130745) (lf 105012487651336) (lf 1071961176664260774))) (node (node (lf 11208302727) (lf 96718788228421268288241696) (lf 3408225) (lf 8560036922513145774088)) (node (lf 10537312403) (lf 121510733373595) (lf 7084369463003828371480) (lf 1044926379994775590)) (node (lf 532513) (lf 16040911055) (lf 16643981352) (lf 532513)) (node (lf 1548467) (lf 9298289549712696230074) (lf 134153237528692) (lf 1548467))) (node (node (lf 1138699) (lf 1035945575865442498) (lf 3219847) (lf 1099008060578234376)) (node (lf 10330428900450345598984) (lf 1925351) (lf 837755296490520604) (lf 891813885987192880)) (node (lf 127005875364007) (lf 16443662547) (lf 9150449851752004452406) (lf 127005875364007)) (node (lf 9076653869361651826838) (lf 2023663) (lf 860290894329774122) (lf 9076653869361651826838))) (node (node (lf 11745239183) (lf 133604958691475) (lf 1179688) (lf 14765605004)) (node (lf 12550627475) (lf 15638257831) (lf 1080969474154692636) (lf 1062958375656538162)) (node (lf 57728185999369) (lf 16980549845) (lf 13825998912) (lf 57728185999369)) (node (lf 12953526425) (lf 3187075) (lf 860290895269298232) (lf 12953526425)))) (node (node (node (lf 1204363) (lf 12953559197) (lf 3506497) (lf 134156257845364)) (node (lf 12013756563) (lf 16711868629) (lf 16644178040) (lf 1062952876085051412)) (node (lf 1564833) (lf 16040943787) (lf 981886979388424232) (lf 134156258082932)) (node (lf 167129056133160) (lf 16712016057) (lf 129755190984712) (lf 167129056133160))) (node (node (lf 11208417415) (lf 1153027620231151800) (lf 3178857) (lf 828737101985349640)) (node (lf 10268893331) (lf 121510733455517) (lf 9297978751853001097240) (lf 8560118003799113007142)) (node (lf 10805780625) (lf 141303419347177) (lf 136355548954664) (lf 10805780625)) (node (lf 1515669) (lf 9445872513900345131196) (lf 860288693830090772) (lf 1515669))) (node (node (lf 13624254603) (lf 1053962173398212802) (lf 3359103) (lf 828753600296976422)) (node (lf 12416393367) (lf 133056612319426) (lf 1116978477548240924) (lf 129754720567344)) (node (lf 126455515504774) (lf 16846315731) (lf 136351656640566) (lf 126455515504774)) (node (lf 35737953558553) (lf 9445859000902036996286) (lf 1098983323848310826) (lf 35737953558553))) (node (node (lf 13892706439) (lf 8929188018558074372242) (lf 136349106503720) (lf 747678905225494548)) (node (lf 14698373275) (lf 16577781927) (lf 138548935098396) (lf 1099008063396806706)) (node (lf 15772016811) (lf 16712130791) (lf 138551351017536) (lf 15772016811)) (node (lf 1116998273120780440) (lf 3211529) (lf 120959098355768) (lf 1116998273120780440)))) (node (node (node (lf 172037) (lf 532543) (lf 3260741) (lf 6124985639985762959368)) (node (lf 15944596496403) (lf 14363033752) (lf 864774695634141208) (lf 1098999265290518548)) (node (lf 1237135) (lf 16980517101) (lf 12885426216) (lf 1237135)) (node (lf 12550856883) (lf 16980599019) (lf 12818939952) (lf 12550856883))) (node (node (lf 1188963496369373188) (lf 1630403) (lf 3178869) (lf 1062947377721524232)) (node (lf 12282159251) (lf 138553297944732) (lf 1080969473886257176) (lf 1099008062591500326)) (node (lf 319523) (lf 140753663541480) (lf 105564793733166) (lf 319523)) (node (lf 2007189) (lf 14093889000144529899582) (lf 945860935041040404) (lf 2007189))) (node (node (lf 13624500363) (lf 113813078204559) (lf 1966275) (lf 15838838832)) (node (lf 10805780617) (lf 1892455) (lf 9297942725255005323292) (lf 15839346736)) (node (lf 26940786663433) (lf 68727597867093) (lf 7822284280641524072506) (lf 26940786663433)) (node (lf 66524279136281) (lf 1056833) (lf 14765514800) (lf 66524279136281))) (node (node (lf 720655664502898824) (lf 5704933397) (lf 954858788178526254) (lf 1062942980480253972)) (node (lf 86322065875085) (lf 1621353597059760168) (lf 819750793317302312) (lf 129755929575480)) (node (lf 1941675) (lf 16577880247) (lf 1117024661869101120) (lf 1941675)) (node (lf 138001260109979) (lf 3326229) (lf 120959098388540) (lf 138001260109979)))) (node (node (node (lf 4764803079) (lf 1564855) (lf 3293511) (lf 6567788562548890320904)) (node (lf 10182981046450943836164) (lf 1794139) (lf 1116976278524985368) (lf 828753594659766310)) (node (lf 1318945) (lf 16175194319) (lf 1135012667535654952) (lf 1318945)) (node (lf 16308920467) (lf 16846315707) (lf 14966931596) (lf 16308920467))) (node (node (lf 83572548509830) (lf 179227241013254) (lf 3375481) (lf 1062952875279745032)) (node (lf 14429905047) (lf 1827023) (lf 136349643374616) (lf 1099008062859935786)) (node (lf 30239724216359) (lf 7852679219) (lf 7084387493895012302902) (lf 30239724216359)) (node (lf 101717107957911) (lf 2105535) (lf 129755191230502) (lf 101717107957911))) (node (node (lf 10537279629) (lf 8781650092016033906830) (lf 10470162460) (lf 120958628233272)) (node (lf 6107144219) (lf 6912794663) (lf 1080966175619760156) (lf 134155183489072)) (node (lf 57727112241161) (lf 16980549875) (lf 138550948364346) (lf 57727112241161)) (node (lf 66524279021593) (lf 17249018097) (lf 891817741525762098) (lf 66524279021593))) (node (node (lf 87970662154376) (lf 16443416787) (lf 12886081600) (lf 1044916484390125588)) (node (lf 121506572181645) (lf 136355549880550) (lf 864791188308672552) (lf 1062977067757142072)) (node (lf 1941645) (lf 2039929) (lf 16913121404) (lf 1941645)) (node (lf 9224227824150619963546) (lf 3522847) (lf 1044943978019749958) (lf 9224227824150619963546))))) (node (node (node (node (lf 9518673074317735018500) (lf 12953559227) (lf 3326259) (lf 134155184103540)) (node (lf 10134659219) (lf 14430134471) (lf 1687696) (lf 990893083023835156)) (node (lf 1319067) (lf 16846266603) (lf 1135007169977434152) (lf 134156257935476)) (node (lf 1071961176664260750) (lf 16712114409) (lf 860285394489851912) (lf 1071961176664260750))) (node (node (lf 13355786375) (lf 96718788228421268288176160) (lf 3440993) (lf 9002758780282980319240)) (node (lf 10537345173) (lf 120410684874907) (lf 100065759117336) (lf 129753512542246)) (node (lf 10805813401) (lf 16040911023) (lf 16912449576) (lf 10805813401)) (node (lf 1466517) (lf 2072701) (lf 860280997248581652) (lf 1466517))) (node (node (lf 2885804043) (lf 963883583311200390) (lf 3391869) (lf 81373256089620)) (node (lf 84122774184073) (lf 1990887) (lf 864776894657396764) (lf 111063022895152)) (node (lf 127005875298439) (lf 16443662515) (lf 9298023804341949300790) (lf 127005875298439)) (node (lf 9076653868811560468630) (lf 2023615) (lf 120959098241066) (lf 9076653868811560468630))) (node (node (lf 13892722831) (lf 133605092909203) (lf 13825605672) (lf 15839346828)) (node (lf 14698111123) (lf 16040911047) (lf 9150449837458353291292) (lf 1062964972726403122)) (node (lf 32438747488267) (lf 1135043461982863572) (lf 116561118134336) (lf 32438747488267)) (node (lf 16711688377) (lf 3285391) (lf 891817741928415288) (lf 16711688377)))) (node (node (node (lf 106662426919046) (lf 16980123837) (lf 3547567) (lf 666609719791747080)) (node (lf 14161240211) (lf 16711868569) (lf 16912613500) (lf 129755929280532)) (node (lf 1269911) (lf 16846250187) (lf 131953878057000) (lf 1099008067020685416)) (node (lf 32439284424723) (lf 9445854497302812360888) (lf 1098983321566609416) (lf 32439284424723))) (node (node (lf 13356032135) (lf 9445602264933595545760) (lf 3309929) (lf 846751500763267080)) (node (lf 10268893319) (lf 138553297944788) (lf 7084387477402337886232) (lf 990895283255083046)) (node (lf 12953329817) (lf 1153054011731837160) (lf 1135043453861691432) (lf 12953329817)) (node (lf 2007225) (lf 9445872513900345000124) (lf 860290892853379092) (lf 2007225))) (node (node (lf 11476787339) (lf 981897982089117834) (lf 3383707) (lf 101164465455152)) (node (lf 88520954912905) (lf 7852597349) (lf 1134992876326158364) (lf 1098979471933243440)) (node (lf 126456052375686) (lf 16846315699) (lf 954876382914707510) (lf 126456052375686)) (node (lf 66524816023607) (lf 8658067577) (lf 105015306240048) (lf 66524816023607))) (node (node (lf 13892968591) (lf 8929206032956583854226) (lf 138548129792040) (lf 7748380189865518874644)) (node (lf 8043618171440365453450) (lf 15503777959) (lf 9298113862040845713436) (lf 909830491170373688)) (node (lf 12550758539) (lf 16712130775) (lf 1080980471687053376) (lf 12550758539)) (node (lf 1531963) (lf 3293449) (lf 1044940129259290680) (lf 1531963)))) (node (node (node (lf 1105927) (lf 516151) (lf 3293509) (lf 666607514862911496)) (node (lf 46731190542357) (lf 136353804877976) (lf 10200875032) (lf 1062977065341222932)) (node (lf 1564823) (lf 138554573168874) (lf 954868679756480552) (lf 1564823)) (node (lf 12282388627) (lf 16980599003) (lf 105015306977330) (lf 12282388627))) (node (node (lf 1188972292462395396) (lf 1663171) (lf 3277173) (lf 6936804508817045258248)) (node (lf 14429642899) (lf 138553297895580) (lf 9150449835259330035736) (lf 1062947380003225642)) (node (lf 352291) (lf 140753663525096) (lf 116559910174766) (lf 352291)) (node (lf 1098981675520901268) (lf 2105595) (lf 120959098060820) (lf 1098981675520901268))) (node (node (lf 86321394720907) (lf 999912930287337614) (lf 10201727000) (lf 129754318602290)) (node (lf 12416393353) (lf 7047274567) (lf 7084369465202851627036) (lf 120960372588592)) (node (lf 57727649128487) (lf 13724918087124272316500) (lf 1080969476167958586) (lf 57727649128487)) (node (lf 35737953443865) (lf 17249050873) (lf 15839256624) (lf 35737953443865))) (node (node (lf 79724123619464) (lf 64327135158293) (lf 131953073455150) (lf 828743699055116308)) (node (lf 121506572230797) (lf 13282196222757368004648) (lf 864786790262095912) (lf 9002956965054864048184)) (node (lf 15906201741) (lf 16577781975) (lf 1135039060378615872) (lf 15906201741)) (node (lf 7010609527555859234970) (lf 3424537) (lf 1044940129527726140) (lf 7010609527555859234970)))) (node (node (node (lf 4765048839) (lf 1564847) (lf 3342663) (lf 6789149491433807593480)) (node (lf 10182981046451145187332) (lf 121510733439179) (lf 1134990677302902808) (lf 846767993437683750)) (node (lf 4362346525) (lf 16175194287) (lf 1687592) (lf 4362346525)) (node (lf 133602945163411) (lf 16846250203) (lf 127556167762024) (lf 133602945163411))) (node (node (lf 9664798854) (lf 1468229559387742214) (lf 3449251) (lf 990907375869902856)) (node (lf 1253401) (lf 23623368736) (lf 9150539907251877609496) (lf 828760191729549360)) (node (lf 56628540203047) (lf 7718199347) (lf 9150422830154240180278) (lf 56628540203047)) (node (lf 7010591510958326464662) (lf 2056439) (lf 105014769352746) (lf 7010591510958326464662))) (node (node (lf 85771571798154) (lf 12470512453668838203410) (lf 100065222246440) (lf 129754721255480)) (node (lf 10537361555) (lf 16040927463) (lf 9150422815860589019164) (lf 1099005860212703280)) (node (lf 31339370061833) (lf 16443662549) (lf 9298113878533520130106) (lf 31339370061833)) (node (lf 12416639129) (lf 17249018049) (lf 1044940128856637490) (lf 12416639129))) (node (node (lf 1204243) (lf 16443482325) (lf 113262583742528) (lf 129752304582676)) (node (lf 6936696433977169445004) (lf 16108036326) (lf 12214255656) (lf 990900782289698876)) (node (lf 129754989936780) (lf 66528306077753) (lf 16107864148) (lf 129754989936780)) (node (lf 35738222026781) (lf 3227943) (lf 1098987173548294214) (lf 35738222026781))))) (node (node (node (node (lf 1138823) (lf 1548475) (lf 3350935) (lf 129757942898792)) (node (lf 12013723795) (lf 14430036119) (lf 14228258900) (lf 9002839851673342902292)) (node (lf 1319063) (lf 15906726091) (lf 864793387331960872) (lf 1098999269451268178)) (node (lf 1071961176664227982) (lf 17249018089) (lf 860288693024784392) (lf 1071961176664227982))) (node (node (lf 11208351879) (lf 96718788228421268019740704) (lf 3490145) (lf 1062942979674947592)) (node (lf 14295441557) (lf 9224371956933029609626) (lf 7822239225953552613400) (lf 1098969576328527910)) (node (lf 10805813393) (lf 16040714415) (lf 131955623100456) (lf 10805813393)) (node (lf 2007219) (lf 68727732084797) (lf 105013292957716) (lf 2007219))) (node (node (lf 9597722763) (lf 1035941177349128326) (lf 3416479) (lf 1044916486806503444)) (node (lf 10268893333) (lf 1990891) (lf 10469310492) (lf 945857082320945200)) (node (lf 100067236438150) (lf 16577880275) (lf 13825916982) (lf 100067236438150)) (node (lf 1515577) (lf 1958111) (lf 1044940128319766570) (lf 1515577))) (node (node (lf 11745222795) (lf 8929206034056162730178) (lf 116557896908840) (lf 15839494284)) (node (lf 12550627467) (lf 16040911015) (lf 13825703964) (lf 129757137485874)) (node (lf 12550791339) (lf 8121147447) (lf 16107700288) (lf 12550791339)) (node (lf 16711622809) (lf 3326211) (lf 111063493705784) (lf 16711622809)))) (node (node (node (lf 1409359877) (lf 1548445) (lf 3178821) (lf 828739306377379848)) (node (lf 14161436819) (lf 16711852185) (lf 131955623592020) (lf 990907376675209236)) (node (lf 1269903) (lf 15772246187) (lf 1116994970222805032) (lf 1269903)) (node (lf 11289920813158002606098) (lf 8389615675) (lf 105014501670950) (lf 11289920813158002606098))) (node (node (lf 7305658333200028598407) (lf 1153027620231151776) (lf 3342697) (lf 1044909887320358920)) (node (lf 12282175639) (lf 121510666338460) (lf 105563317338136) (lf 8560136018197622521894)) (node (lf 12953329809) (lf 132507124990184) (lf 1080966176827719726) (lf 12953329809)) (node (lf 1548437) (lf 9335178535360133824700) (lf 891817739512496148) (lf 1548437))) (node (node (lf 11476885643) (lf 1053955576127045770) (lf 1597584) (lf 13557137456)) (node (lf 10805780629) (lf 860261) (lf 6862972507520915324956) (lf 120958896013360)) (node (lf 1035927981531652230) (lf 16309182643) (lf 9150539923744552026166) (lf 1035927981531652230)) (node (lf 31339772715033) (lf 1056893) (lf 105015708942384) (lf 31339772715033))) (node (node (lf 79724190736521) (lf 1744981) (lf 837765197866680366) (lf 1062940781456965652)) (node (lf 1286173) (lf 9076870068535266164902) (lf 1135039057962696732) (lf 8560136028093227171896)) (node (lf 1053944579064422538) (lf 16712130743) (lf 9150539929242110165056) (lf 1053944579064422538)) (node (lf 33539064487979) (lf 3326217) (lf 129755191377976) (lf 33539064487979)))) (node (node (node (lf 1006706695) (lf 1581247) (lf 3342661) (lf 1062930885046861832)) (node (lf 10182981046451145187346) (lf 16644751512) (lf 954846689523728408) (lf 9003056024455457079316)) (node (lf 1564815) (lf 16175194347) (lf 131954280759336) (lf 1564815)) (node (lf 16308953267) (lf 16980598971) (lf 105015709630520) (lf 16308953267))) (node (node (lf 9740061028098481635332) (lf 1728707) (lf 3309941) (lf 8560117987306438590472)) (node (lf 12282159239) (lf 1827035) (lf 9298023787849274884120) (lf 990895283523518506)) (node (lf 417827) (lf 1990771) (lf 16107552814) (lf 417827)) (node (lf 31339772796967) (lf 2105591) (lf 1044940126843371540) (lf 31339772796967))) (node (node (lf 9731940491) (lf 1071978770998050958) (lf 837755302262030364) (lf 1098976175009464370)) (node (lf 6789122479188201341064) (lf 7449927751) (lf 102265050841116) (lf 1044950569250865200)) (node (lf 31338833174537) (lf 13724936101522781798484) (lf 9150449853951027707962) (lf 31338833174537)) (node (lf 66524816023593) (lf 17249050865) (lf 860288695843356722) (lf 66524816023593))) (node (node (lf 87970662170764) (lf 7852433429) (lf 864793392700719162) (lf 945837291111579668)) (node (lf 88521223348365) (lf 136905372803303) (lf 11677319208) (lf 129757137535032)) (node (lf 1548429) (lf 16577781943) (lf 9298276011418640646208) (lf 1548429)) (node (lf 9224227824150620029098) (lf 3391773) (lf 129755191410748) (lf 9224227824150620029098)))) (node (node (node (lf 9597689991) (lf 1581121) (lf 3162451) (lf 6936723444023752441864)) (node (lf 86321931657363) (lf 121510733439131) (lf 1080959578281459736) (lf 945847186716229670)) (node (lf 270365) (lf 16040943823) (lf 14227767336) (lf 270365)) (node (lf 1089973376620322962) (lf 16846250171) (lf 15839256716) (lf 1089973376620322962))) (node (node (lf 10201669766) (lf 118211393151111) (lf 3539321) (lf 1044956068956667912)) (node (lf 18143619751945) (lf 942181) (lf 1117024659184746520) (lf 1044932977064558640)) (node (lf 88859811084653856798556166) (lf 16577896691) (lf 105565330604086) (lf 88859811084653856798556166)) (node (lf 9076653869361651925158) (lf 2056431) (lf 860285396771553322) (lf 9076653869361651925158))) (node (node (lf 9731956875) (lf 120410953392339) (lf 102264245534760) (lf 1098979473544347704)) (node (lf 10537361547) (lf 16577798375) (lf 105563585773596) (lf 134156257230896)) (node (lf 57728186064937) (lf 16980582645) (lf 1135039059975962682) (lf 57728186064937)) (node (lf 16711622839) (lf 17248952513) (lf 129754317971506) (lf 16711622839))) (node (node (lf 3422724115) (lf 14832803989) (lf 954868683783176256) (lf 1098959680723877908)) (node (lf 8117414155484147122316) (lf 16644907238) (lf 954863182198259752) (lf 129757137567804)) (node (lf 26941189349415) (lf 13872528070710259417144) (lf 105012756807688) (lf 26941189349415)) (node (lf 68723839311931) (lf 3244337) (lf 15839518922) (lf 68723839311931))))) (node (node (node (node (lf 1204359) (lf 1581245) (lf 3408193) (lf 1099005865245966440)) (node (lf 14161207443) (lf 9076798001593970114710) (lf 1966224) (lf 990895282047123476)) (node (lf 1319055) (lf 16040943819) (lf 12482723880) (lf 9003056058540317540434)) (node (lf 35737416622121) (lf 17249018041) (lf 1044940126038065160) (lf 35737416622121))) (node (node (lf 13355835527) (lf 869299194305118368) (lf 3514795) (lf 801715503818473480)) (node (lf 3691192343) (lf 9224371956382669815962) (lf 9150404799263056248856) (lf 6936804525309719674918)) (node (lf 12953329821) (lf 132507192107241) (lf 1117009263874179112) (lf 12953329821)) (node (lf 1548473) (lf 1711438235534573628) (lf 860285395295158292) (lf 1548473))) (node (node (lf 10403029131) (lf 1035945575395639430) (lf 3539325) (lf 129752305336340)) (node (lf 10268893321) (lf 1990851) (lf 131951864643612) (lf 1044936275599491120)) (node (lf 126456052433063) (lf 16577880243) (lf 116560447045686) (lf 126456052433063)) (node (lf 35737953558569) (lf 1958079) (lf 129755191263274) (lf 35737953558569))) (node (node (lf 11745222791) (lf 8043744303020015894674) (lf 16107307048) (lf 134156257427572)) (node (lf 14698111115) (lf 16577781959) (lf 16107405340) (lf 1062977067354488882)) (node (lf 11745452171) (lf 16712130803) (lf 136352327729216) (lf 11745452171)) (node (lf 136902151184537) (lf 3178761) (lf 945860937456959544) (lf 136902151184537)))) (node (node (node (lf 73733) (lf 2072765) (lf 3195205) (lf 129751768432648)) (node (lf 7748434236364146507923) (lf 16644751572) (lf 819738698689347608) (lf 8560235087493820203028)) (node (lf 1564827) (lf 16175177963) (lf 1135009369000722472) (lf 1564827)) (node (lf 11289920815357025861650) (lf 16980599027) (lf 105014770106410) (lf 11289920815357025861650))) (node (node (lf 1122313) (lf 1153027620231119008) (lf 3285391) (lf 1098953083654111240)) (node (lf 14429659287) (lf 1135028616763703452) (lf 7822284261949826400280) (lf 9002956955159259398182)) (node (lf 864779649611399312) (lf 140753663541484) (lf 9297996778346138517550) (lf 864779649611399312)) (node (lf 2007229) (lf 9445872510601273245884) (lf 111063493410836) (lf 2007229))) (node (node (lf 13624369291) (lf 1053962173196812426) (lf 1687747) (lf 14765097008)) (node (lf 10268876937) (lf 958565) (lf 1080959578549895196) (lf 1044938474622779440)) (node (lf 31339370061863) (lf 9224480056519836713138) (lf 105565599039546) (lf 31339370061863)) (node (lf 66524279136297) (lf 8658067521) (lf 105015977410608) (lf 66524279136297))) (node (node (lf 88520417976457) (lf 7852433491) (lf 11678122030) (lf 9002758786880050085908)) (node (lf 1279055281669775386) (lf 1908841) (lf 9298275991627431346204) (lf 1062952878500970552)) (node (lf 1400973) (lf 16577880279) (lf 9298113881832055013440) (lf 1400973)) (node (lf 102816351084699) (lf 3293461) (lf 1098983324787834936) (lf 102816351084699)))) (node (node (node (lf 2617319431) (lf 1564859) (lf 3162439) (lf 747672308155727880)) (node (lf 10182981044251920580612) (lf 16644735128) (lf 131951596208152) (lf 801731996492890150)) (node (lf 8191210140627507527822) (lf 16175194343) (lf 1116998268757737512) (lf 8191210140627507527822)) (node (lf 16308986035) (lf 16846315739) (lf 105015978065980) (lf 16308986035))) (node (node (lf 84122371432583) (lf 178127595274244) (lf 3252619) (lf 990895281241817096)) (node (lf 14429642887) (lf 1827031) (lf 13825671192) (lf 1062952877561446442)) (node (lf 1368103) (lf 7852679251) (lf 1080980470479093806) (lf 1368103)) (node (lf 101717107957927) (lf 2105583) (lf 1098983322371915796) (lf 101717107957927))) (node (node (lf 10537246859) (lf 1071978770998018190) (lf 864776900026302492) (lf 111063023583288)) (node (lf 3959660571) (lf 7986798663) (lf 7822257242551085383708) (lf 1098993765584617520)) (node (lf 57728185999399) (lf 16712114419) (lf 16107651130) (lf 57728185999399)) (node (lf 66524816023577) (lf 17249050817) (lf 860290894866645042) (lf 66524816023577))) (node (node (lf 87970662170760) (lf 14832804051) (lf 12483428410) (lf 120956211560468)) (node (lf 121506840682637) (lf 136355549880550) (lf 837769590141796392) (lf 1098999267706437688)) (node (lf 1941693) (lf 16577650871) (lf 1966286) (lf 1941693)) (node (lf 9224227824150620029082) (lf 3522845) (lf 1098983325056270396) (lf 9224227824150620029082)))) (node (node (node (lf 10134560903) (lf 35738222010417) (lf 3318163) (lf 990883186613731336)) (node (lf 10268876947) (lf 138003542139083) (lf 6863008534118911098904) (lf 120957419520038)) (node (lf 270361) (lf 16040943791) (lf 1966120) (lf 270361)) (node (lf 1515699) (lf 16846119099) (lf 15839518860) (lf 1515699))) (node (node (lf 10201727113) (lf 127008023044231) (lf 3187075) (lf 1098999264485212168)) (node (lf 31337759285257) (lf 942183) (lf 819740897712603164) (lf 846777889042399280)) (node (lf 100617059360903) (lf 16846332147) (lf 7822284278442500816950) (lf 100617059360903)) (node (lf 9076653869361651925142) (lf 2056383) (lf 860288695306485802) (lf 9076653869361651925142))) (node (node (lf 9731956871) (lf 120410819158163) (lf 105562780467240) (lf 129754989690940)) (node (lf 12550643867) (lf 15638257863) (lf 7822284264148849655836) (lf 1062952878098317362)) (node (lf 57727649128457) (lf 16712114389) (lf 9298276008120105762874) (lf 57727649128457)) (node (lf 136901614297241) (lf 3162371) (lf 1098983324385181746) (lf 136901614297241))) (node (node (lf 5570207763) (lf 1098999269653364884) (lf 131954281414720) (lf 1062947378526830612)) (node (lf 8117414157133615890572) (lf 16644964585) (lf 131953609588776) (lf 1062977068025577532)) (node (lf 855780147877691534) (lf 16712130793) (lf 860268901815189512) (lf 855780147877691534)) (node (lf 68723570860061) (lf 3162419) (lf 134153976143988) (lf 68723570860061))))))
set_option maxRecDepth 524288 in
private def p12573 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d561f087128e630b0c0ce414d8432086c175802b029916e6002805a8b1b008c123443186820d8a1f7c08d069a06721a9c58d02f216e204bc33900fa0d4c0c6840100f20fbc2188731012d0d4e0e681cf012e1d541a947a5830e13323d1c1ed031d0b4e169801904751e8610c821b0f3f00840a2426384c60a1a1a3c34b068d0e9e1c683a68f0b002c3a887848f3b0ed41e0832a8f3704ac11340dd80ba017c00540db81ba036c3ccc03700151e461ba81c2811704b4030808b0f220eba08fc12d023d03be0ff80ee8f2f081c3bf47938156002c0c981be8f230edc3c8408b82de022a1fac3f50575047e103822681ff02e414340c1823e0302045c0ff0f2601841db8185004204b4103822703c200f2043c08b010e045a3cac25d05291e4e0968791840e08b23c7c0050079103e105840e81bf037c0fc478d864a01ac12b478b80ce04fc0c24787864a1e1a3c4c75103091e1e035818487ef038c08b40ef81ae0e341fb80ee8f0b059c1d7470d80d61c32210c42105751e0e08680768f03017403a4447877a111a3bfc3dd07fd103e096840e8efb0dbc1e44347868e0f22093c1270ef70f74116477982ca0ecc1db81f9021a111a38ac2b70e2910761ee8330880f0e9c20e84068eef02740054775822203523b9c0ab03811dc61cf82a68edf0154005476d825201c23b5c0ad037d1da602f80768ecf0184223c165075d0fde1d383f7088d1d9605681c08ec700840a4476185c205223afc31900c60cc422582568e930bac123474780c20eba1fac3f501dd1d0e03087328e7f112401d473386360eba386c325075d1266170874688970b7c17e442585760e9c210c41d0841102620484250e99112600e801f022d1116095822e88870c6412b4441859e1d5a21fc31b0301066e10c819a886f086439f432384360c8a219c2b50e9110be00787328817086c3a1422589221262108c011088104f61088224826304c409e418f826a063a202c2110e19088610882208203102c0804003880a000a1f6c40507d9100e2028402883b111422143b188960ec21fec42f08650fe621b83fc87bf10fc1ef43e5887e10721d8c449076104061fc810080070f9400143df87be000a3a6c1210e9908ae10a822a8e5708cc395472784661c9a394c2330e511c6e10d871a8e1f085c38741818436060212cc2b904b1092e119824a849308cc12442538572094a12bc2b904ad06f610c81bc838308640e041c38432070a132c23504c907d610b81f483e7085c0f94267846a099a123c231048d0a1e15b8286837708640dd41bf843206fa122c231048909061188240848708c4121424d84660932127c233049d09ae11a826a845308541144227842a089a153c2b5054d0a9615a82a48e9f077c3a7472184321c8221dc077004a05221f9c43b07e5060e0a2814b05ca060a01cc17f00ce018401c475d802208da04cc4a701311d6e18d832a8eb304a403b475786a608dc21ac413086919ae03e866e8a2f19ac28b475587de10d23a9c2e905c20e2a3a8c06700ca002a3a7c21906da02b40df474d87a20aea215c74d0856124c0e484fa8857074c215474d895a14f40e6851084d308d4134466b84de09d4335474b8436018438d474981ce017408b43f788160fda111c12104451c1609480d48daf0b8417e44f9862e0c5416444a1843202b40dd4491894213e424881cb091d13e60eb81d109f112860ec81cf03aa1282357c2e105f119f634882710e0919be0088097094f18fc11b4269869a09a224cc4a7093115061ea83110751145e33782710d5d140633e82710dad09a6046826884470f4415d8427044507de10b81f68967040c08580d4894f129c0e981c90a01129e28b81cd0a8112662538499038e12ca3a3c02102951d1617482e507911d0e0b281f4831b04d40c643d782460352115c3d70455128e11a82688857128c0e384ac85e70b4c00c82f3083f00d421583eb883e0faa3a0c0cf00791cfe0e080ad016a00f239ec23105be091239dc2e1028d07e610b81f88e73049402c8074830b086c0c24737842a049c1134735859a0bca191c181063f0c8c18f82c88e670b3411b4413883e104a1f7c41f07dd1cc60ec83528c7f10541f8c40507e118ee31d826f0c7d1cbe16082c307411c4617587108e5b018403a440f87ae08b21ffc12d0459020e02c8057010600940054079887e0ffa039c079020e01ca1f4c3e9081d066e00580ab033606fa395c04904950fd6210844507e90e3e1c8838f05911ca6024824c845f08541174255857201ac12a47278092093a213c409084b109c2124725842e0e7418a83c881ff0184096807081fb03f408180fe888309d403e809880370b6400d823a87d311041f4472386360cba1f1c3e308660d52390c377017206fa38fc329064e0f22139c27300fe026238ec319065d1c6e18d8184870b0dfc1c283c88e3308cc38c43338052052a196c32d076e0cca38cc30d00a20932387c39d03e909561928254875f086c0c140f585720c9412c408381e203d402b811701061c3a1d6c3ad07660eba387c05b001603c407a870e8e2f02b40ed80d488330ae412a4417883e10621f0c3e1082d1c5605781168e270b4c11c417f843605fa05bc0b3016e002a055c0b50162002a054c0ab0152002a116c21504591c46015814a84470844111470f8052045a386c1210441) (ReplayFast.packedGroup 6 0x124e288852103ae124a285c50b0a29056631486c702b21a621a6c3bd076e069c2c7422b869a01ca105c12d041608aa2ecc68504de1a022e4c2e50291171e13a82710de5171613a85008b430cdc1aa455f86ba0bf2277c36109dd0d361de83b702f2083c1d4835d06c206ac0d8834c8aa7076c05687048a17142c0fd84c689df0d7414b431d863a1c9c152445188a20c7a220c01104ea11021a6c297025213ba046c34d011913be2d080d489b709bc346448184de19d2060c0a7018111d61db83c108af0d741c5425f81c6097a22ac45503fa080426d445589de07ec2af430988aa1202025c3c7078a0c240b685530096045a22ac45508ae07fc23a445583fa080422a431386020c4a2dbc20503f115ce2b9800a858f0ef416384f8811b023413545b581460f5a2d9c20d014203ea2c5c08d01fd15ce1e383c5010a162a2a9c04d05c513560fe84d484bf097c15342a580c6094a12fc2a504be0aca171c30902d90906171824080e30414038434f8ae613840ff8552858f083c1ac854084c30ef41e082c7069e098400545b1860e0932023c047008a045a013c027048916ae05485ab001516be08187828b4704142d145ad85b60bea2d5c09f01a910860ed84208b4f06fc0de80b50291168e08880748b4302bc147459d85b60bda1fbc32107ed166e0cb81f68b1f06ac1d44235846a0d341644421832a1daa1d3c421074d097614a829704ba03fa21dc763087502e605c81c2824f0824093437d83c211121b2c201080907461b281d106f9162e04481168b131e5414b4587817207022c1c48f00560c941fd457f852e0a5413b82868afb076425844ff89fe18d40a9861a89ff057c0a886a889e7125c28a81c909fd124600f8286891f00ac0a444278042007c0e14071822201c2202c74d084e1012117c12d045d10e6011873c886701840bf442d820604340384125824a03ea0c7c33900fa063a0c6c07d0319066e163819a86df0b343ae426386de098a202c3d1080910a603184428837040c0868074882f0a6c127440985b60b741e4440387820ef41a784f887f70b8c12243f9824a017c08b42b98572018c08b43f7863a0b221f6c04f0542093a15ac12908661e6415a83f682570f6c095418d86720632098c17d026104f609083d1081204f21f4c02100790f9e15a82b90e550ec607683b087c70f8c20843b187460ac2179c33900fa08dc2068415082201e41f882f2860b0ad415c8249860a09221bdc0230485079e1cf80e903f104ae09581e7045d0d4e015874886770c14126430d858205220c4c30d049d03fe1bb80fe82d705ac07281f2826304c40c483f907f50bce1fe818f042207fc1aa42d1876210e41be42bd817e123a10fc2bd0b3a067c2f681a10bea05bc2e385d302c7087c01a814f043608540b142bd82f20af40cf8594857b06840b8858f006a086c10a85970b22053c0be821f09e508e6004805a831707fc29c416382fa13ca01ac3530432086c39d8034829b0b140b6408187d208da019c00f046e0fa4019403586a6058c1f582bd0f42053410c821b028a051c3988013000a001c16082c3006a16142c181a9035615fc2c5801100fa09d41f380bb0cdd00d610d8219028e0b040a280050586001c009816307d60af40a6800f031600d404083e704720cec16885e70b2a17941bd872685a3086c10c8147058206ac30085a10bfe1c9c14d86028473085c10d8219028e0b040a2800502da0b44009814d05e608dc20683e100f208e40d581a70b6e17242fb807d0f4508e611c85e285e7086c10c8147028a0b0c003826d05e616a413885e90bce09ac14d85e485e709b410d8219028e05141618007035616dc13882f287cf020410c821506720f9c0f483790eae09b413a826f0b6616c4135829b0b5d0f9e2f185a904ea08dc3aa840c8103085c10d816d035206c40d685e30b7e17bc2f0833903da179412787130836100c0c780810bce0dee14d85e8806b003c0a6821b0432051400980bb06f6178c389841b07da00d40af85cc86f702ec0a6821b0432051c0a28007000a004c0d481ab034e0dec2d6866b0bf50dee10b82c1043605b4168837b0b4616ac2db81ed06720f9c04085b10b5e093c14d85b287cf063c200841704710dee05d82c300fa19bc136827104ea0bce301860104d60a6c2ff418b801e053410d8219028e051416880130e62058c15e85d90baa06a40d585a70bbe09d411b840d07c208e20b1c3eb057a1e840a683b904320f0c10d8215038a05140a387310026001416082d102c617642c1800f02c2062c17980bb017e08942c385a6831707140898109043208541bd84910b36177a0b1c217043605b40e281130212086410a857d001e05842c48163006a0f9c1f6842d0e6a0dec24880d503621d542fd416382c2003c09a81c5042e0ee410c83c30436085405d80bf03a20724112873509e614141c58429031606c41ef81630b45162610c84fa8afb15f40bc85888b3706c406a458783620e2a1f5c60502f2166a15ec2cd059e181c30281ab057a05c42e242bd859a0b3c303814d0bf21e842c3800f057a17ac2c38113042e042410c8215034a06bc0d885db0be616d406a81ed017e01f4255849f031e071c20083eb0f5515360e3854c8cd709d433547ab803200d2398c2170432086c0a28147000e1cc23d4c2d104711e9e186805102d9)) (q (ReplayFast.packedGroup 6 0xbea335c2cf0cd513a60ea84548003004400044d589aa13a22a6c1d50a991376002803a89ab135426e440583fa1012369c35705910b1e1ea8311058e0cba356c123096603ea12ac26304aa0baa016c2e105be00b400546a9873a0e5c075439387260ea21dbc3c1076e0e2a23ec2e105f508c6118847c845708c411542458462091234ac2310f110e5e11883968c0708c430140e38462038a2fcc2310bf1157e118855e813708c404d436784620d9a346c2310ee5176e11885da831308c40c44573846215ca163c231058d16ae11885aa87ef08c41fb42b584620ad2201c23108051a16118879881b708c406d468184621e1206ec23101b919de11887928ceb08c43bb431f84620c7a27cc2310edd0fee11884f8864708c419140838462020a1c7c231071d02ae11880aa815308c405440b7846202da005c23100150b2611882c8874f0ef4198411d823a0e9a1fac11d07e908f60ee83fa80d301a411e463584621d421d3c3cd074d0c7618e85f283370dc40cd461b80c61062116c0b90529040e0f98103045a07d2302c2310252181401b87990ede1e02302c23100e61d6402f876e88a308c4228409780220b3c04b42d980c601da098c01905b2054409845f786d20bb22f5c31908e70f641c48330873b08c41cc839d0bb5119e23984668b930b3c11b445787a6115a2c1c36d0381113e39b839f00b51136105832e854b0c44195423383f617da118c44d046208cc152844e8abb07541b241bd86da06f2225c2070c0d0f6e1ed83fe87eb0f341fa422987b608a220ec3db040e160a116c3b3045903d603580f487f70644302424585860bd430141db8bf60eba095c12b0046139403081db0f0e0fec0c241db8436008c01e84e500c20d4c094871504620bac388870d048a076c026879286d70774302412b804604ac01d430388960cc2095c023025600f2173c3650989091617383770b1904ae09584bb0a6904ae094836b065a04ac031817900e904ae1b5812b060610742b0412b848a0c0c095836b0661091610e85348257087429a80d304c60dac26c83b5086e008c094807500c6091416084af0256195c10e852089b305e4196436b8256112a1a7c2e706d61632095c02302560f64181833105be17ac2c6412b804614d4095803c86070c642e4430186020c0c1e4434d869e0d3426c82010ab90d360fd834c8ad71e1c2d88719030114de0d3817a8977078425d447f8a6e15aa23ec3d90bf111c6238818708f9097e12f82b088e711cc0c3847e8977081c3cd420984121cda257c06300ba0932253c4bb095d0cce1da83c106610c3605683328003129c00040b986ee02e2125c24f04960c3215bc30b053e093a125c0510e1a092a0efc36d03bd08f618c823d04ad084e15b877c82030b0c17e40a78426029c08044bb840e186c25d83db0b05186e1bc82968c0f0f74114459b8732166a2ecc3dd045d171e0a3873b066103fe2e385d8811b023407f45ff830e17fa2bec2cd059e1c2a2b8c1d50af912f625e81d30ae10bde16082f68c0b0db40df460389f20caa300c38305f917fe0e381390d310cde13f829084b70cdc12d45fb84c601ac17545f989f20cc22fbc11d07e911462288738880f0f641ea8362873f04b411340e781ce095a153c0e9073e07da128c10d04a20a9a110c4070441039e088828681c7039c071800a873703a43b84397872e0e6c16445f5863210622f9c06304ad105e027824e84cb0a0c13b829b082e0b1413245ef804600f22f5c28b0079179e010803a8bcb08641b683c883130c3c164405180a20622175c02b05d5176e17a82c885d70bac122434985820bf21a2c349068a0f22032c33b0e3201941d745b385c2052a19fc38908950cf619f833d0791163e1ec872286cf0da41b382c883bf077c3b2458787b608ba2c1c1e304510d4e1a98185064a09022afc00b0ea200840c2450187820702013c2c3004d13be36c82750ced13b601d801d0046095a272c0230075130636a82710cf111d636982710ced1146083810d00b216cc06e43ad86ba083c1d643c5877a0ecc197409b85ea0e3a04ac3d90661000604d800101290eae0fe84c086b3130c28c81ff0a090d360fe84ec85b7053c0ae86ac845702a415a420b8456083c16d83c5065a0edc1de83a906b20d3423a83ab0416031c2288521076e0ef4107858f0751114636484510a690f161d5822b06220d3410782db08ea00dc094820b077a0f04063817102f2106c28083c503f20704094807500c6018429084e488430dc4210448f86ee161a131c2eb091d02ce059826289cb14d427286be8757083c1d582db877a0edc16d83f90abe0ea21d5c20f069a08ac23a83bd076e0f042778297052a0eac13b803d0923008c24845218a4215262a481cf03aa14f2172c2e50b0515262a481c70acd0fe619385ac869b0fe41a6440f800e00f21fcc311081d0f161e383c5024a0fe43a0440f881e0d32272c56509ca07ec2ab45c980460fea207c22b01a607140cf81a7007a05c4115802100be0ef40fa84330e72103a29ac51f0a6a061c2b2440f881e178c28f85db0ac9171638382710d29140639685c88903171424085008a6f061c29b45e3827a15922a0c20f0a81177e0e584fc8a13067c0e140d981b2035c28445db830e101426781fb0a59051e17281468b1f0f040d281be8a43144429081cb09f5) (q (ReplayFast.packedGroup 6 0x174115830f0e8a168c3798072845701740db81b9061e1d1428440d9811213e2060c5270bbe144a059c09b00d3083c398405d87e60174034831701660bf202ec29f04be098406085d900ba016405984bf044a015419783b90c0a001c3a0806d0456039406c82d907e900b601682fc84c303042ec80b30a91097e02e8069053e02cc02c80c1078a0d2417e82df04c210a4302872904be1bd2130c06901660bf416f805d0d5201540608295016e15fc37a41e58112045a059c05d07b202cc3a1831b02e60cba0ccc03502aa053c2c040b387b20a7c38e851b00ba01541ec829f0e3a0cbc18a81e505c601a417a80c10bb20fec36980b302520d92059c0770872017c06e85ab0166066413041e585c60f6414f805d00d2015406085d900de01b4197838303ca00dc21543658ac2074c25b434f806a17340a8858486571afc31981510d4d0b8e1ec829f0e3a01a402e82f500aa016406085d9078a0cbc18a85b102ea05bc164822106ca1baa14fc17900bb01cc034829f00ba0d2417e82df0852126a02ec069053e12643a5834f00b907260e4849480bb0f640bd870508360cbc1fd859b00ba0b8a14fc0c10bb20a7c2908069069e0c3c1938329053e1c1406085d90bb60e0c1a381b3019e10aa14fc06906520c3c060829f0ebe0cac32b429f80d2030414f8656869f0d3c06085d908a2148224dc32b0cc511460bb866302ee0f6438e832f062a0caa226c1d3038e12921a7c1770182196a195c4af0656093214fc2f50e0a0c3c257829f0e3e10a428c834f0b310a7e19d84af0655092614f824880d3136403443a7898a148c100851080d301a41d3832c87170f641c543a782e20e9c20d85b687cf138c0e784d2879f1bb435f815f0c6501a626c806906590eae3c7840f007a0a5422484910b1203aa034c06900e50b6e14a821307760f9a0acc4ff02b101a60b8874302ee113406085d908a21484034413d85b61a6c0ab86ce80d30c3c3cf844d01821764382841b00d21c54257865680d300f414a80690a3604f40a94359879e0eaa0a9c6a70d7e054c376429182520a443b642d986b20b620e5c50509ee072c2864425884a12d2234c469093511361ec80c10847105c198405d80ba159a1f9c31108990f3e0c3820103f614ba1d5c187099a07f4268435986b208040fd850e85b3132c1d584c28443065c0fa411b8236088215dc1710eb508861e7822083cb0f1c264414589aa080409cc1fb0ab1030616380c082631b5c3a541218a2214c409c853c81830aec0f280c107e6048409482d906921ca402c81a70efe07143ac85af0e72181421c8061028a05e40b7819f078a07cc12f813106cb146c09ec5790ac207f41b287a502790fce090807282631b3437d86370d5604c435a42bb865a048425c41e583ca0302090c0d3018303043cb81e8818317ac06087970ac10306060838909b503062f581c5005e0f4409082bb08460fcc25b80c10a8914663c78397049d10e639e84390ed113f60ca83fa879304dc01a83d90b8e0e9c19982310b3e0e2c1a185a68427084c1e440db81b6067226dc32d097305e403944ad810e09aa027c4db009e1a12072c21701c9105e18a83170e2507660ec84ad03aa12e2072c03d01ca1c520f8c1f101120672071c0e3082d109628c81cd0a850f361e684248393144c0e484fc899315cc005808708050b961b382e487eb140c1fa84bf899212fc0e584c28a1314240e0403382c200ca2b3c04d0e2a1e3a0ecc1d903a6159a3a6c24d0cc51d2610c82c90e8a0d1c2d3432b8e3e1e3a122c3d9048a1e74195838b062a1b4a295c3930565140e2818519039614aa3a0c1290b5511361ea844c8e5f0d1c2ed472b8e8a1daa1f3c72f0b120a1a0e1c74503850dce36b87908523017c02e85aa81b7085c1e483e706e5014e036806f01b6014c3a0426184c20a4213fc3ef04fd1c5e1a284a2874f0ecc1d34145846a05121cdc10707361c5a37bc025029519f6002872a85cf1444173852288d30724281435188d60d4423441f783ee09d433e437387320b22109c21306e60b22341c68304ea1bda3a2c37506e20b223a0c0a9022d1cfe1c0838707911ce6084811500ed1cde24782948247048c07d423f847e0a52216c0c5019a045a092c42d02491cd638c866288af1cc41dd84568e630d741e983a88e57001c2af472587760ecc1c5412d81ee03cc08b4075825a01d238fc12900e91c5606380d1022d1c4e36983b68e0f1aa40e047058212045403a46a9876a0f04197469188060cba1bec3dd06f911be2378479030e118233ac76503be0b7417e439d800e001417a86a885cb085c1ce83c881e308541ee840881cb0394070c0e10015032e18c85ac8187030c065804705ca016c0788448816302c4047463f820e1dd226dc219015a045a1cdc09f0c690c162f984ec85cb011c33a805a846b00a4012811684230b3c3ae41f984ea084431f85c883b70b940ed826283ef136c34840e981d207e40fb8719046a0e6a180c30506010e161828384808f0c140234345860a0d1219ec305067917f6182873e8bcb0c142f24409860a10221a3c305068d021e182808688930c14224459f860a1d12041c30501051666182871e87cf0c1439243c9860a0f2208bc117060b0c142fe81790b310c1618283e70b3d1bce1f481c086df0f84206836e8db300843b046d58586) (ReplayFast.packedGroup 6 0x148204bc0970321008e011811d02e210fc0bb831101ce036401581cb014a06c43258117016a0d4432e41cb8b2a0ca4193863f0242062416f8409059208020c5c20d0315047632d802381ce03640bc817502de0b1c10483c5087e082c11181f900460b6425f8503023a072a011c02303e307c40ad814f0c39088e05180a8841716dc0fa81a3096507e607380d9005607e410582d90ddd082e1958359061107e60fc869884131d941b882dd03121aa2100c6590492195a0e7c511074e11bc111418b81461ab2011c02309d2073c1f3818b0a8502a602b80a907ad073613480fe825f1ca437840e781ce04bc0dec3d9084506160c281d3039a14e20c2c4ab038e127a05fc687017e18da097c0e7025e0f640de81950bb60fec0c2832e812f056c04b419186d605540c841f18d360554315412f83e2039c1ec8201064e05e4163830f05ca10ac325802b022e04bc235420385060902100c0e700560f6438e8482839307dc0e441f9807e1afa0f8c41d01cd025e0a786110c32025c31141918c5e189c04b861281cf112c0738737044905960ac814580561182073c0e7027700ac325811708c1039e0bc80e6825f117c202845c822f18340a8864881cf0cb432d86a9078a112c0158297052a0d2437a86f104ee0fb4393872905520c6438e812f01ce0ee41428251022d04861a3833d0365017613e82b2802f0564015846f09ea13ec31486990d8e04ec02e800f002e107c178411b808e016a085c38f0a8102e618d826281430284041409981da000203ac31b0d29008e22a802280df10941b9826a8063003c018405d859a1be201fc1450241008e011855503fe15d201cc03905b615bc0ff8550807b080408d403985b608040fd855a80471154271401f821607c200dc03f0056006c10a821b0a6a006c03a81790ba5006e03a803f00de00ac1f4801b035a06a4113801f02de00e200fc075007a007c01f801b03520fa40d181bb00de06b4113817900460894364401b80ba00fc03a801b00560fa40ba816f07b600e601c853480bb01d41f4803f00de00f4224801b02ea0f6c0bc801f0f1e008c0d583810da2082c12783ed0546124419b40238b0610ac364401b803600fc03a806f041200fc00d807500b201bc14a8023075601d4101816f033e040a011c3b506ee07e200dc01b007e01d402c802b00de0fa429a834b01320f041d5401b80ea00f4011803f00560bfc0ec805907d20a5414b805d050209b436386990d8219cc1b7801a80bb0a5403a803d004600fc03783e90f1e07a412e80b90322017204cc16500710046008809883cb125c24e81870961021604281e48307060c2194209842a0e7c117820904060ed41d5420b860e0c2c39f41e386f61634190861a830b08641b6830080eb08ac03a803f03c60cec3c7840f07d203740c285870a6906162af85ad0309078e0f1822b007e01d419d811f0a69078e1f480750f1e00fc0458279086608940b8865a80eb1e3c03a81a7033e0fa429b82a70cc501d619d803f045601d40f1820b069501d6207803f01ba01d41f4819f045a07a20fcc1e903f20ffa19dc03f0f1e1934328833b045617bc10585f286e7074c0e384a8854f15ac153429d86e61b6c33c80970d7909ae234842483df0a74135414d83de05340ce414182d20502171c36d0ced06162af82e30309075e1ba849703ae14521bac57109790dce0ab836b8d2e19a404b86a486cb0b0417d434f88fe14921a5c78f081e157c29a42a780a20a9c3d3426184c213820e4c1c9089a14fc0e684a680e301c428e43138d9609d433942ed8402153a171c357076d09c6171827102ae1302138c66904e21a72171c67304e21b12105c20b06250b6e26b84eb03fa137a164c3f704ad061618f818484f3103c05583e90a02157a0ebc1d70a5107660ec849284c71e2c3404261898e061c26741838f4200843cf8061030505060a082c884bf1d14346422b805600fa110c68d040f0dc41ba81890f3907e610381e883e3041407d41c1802207e204bc275012d06660cc834e83730e6411041b7869607c20c9c279086105260c483fb05d904c62a6853f039e15b206cc3dd088902d6238846480e314cc2b185ff0a8d017601e840f01d61122015c05d016a0db4015807100aa07740a14071816a017406c802b00e20daa06cc05d016a0db4015874f026102d605a817901b20cb20a1c0ab037d036605a80550056017405580d88263109c01e40b580e604c405a830f00ba00ac069872a816b04c402e80b500561e74069876a826302d4015805d0f1e00f41f480ab084e1e443ce8371031102d6015805d016a01c406cc37305f902d62d1802b00ba04c436c879105f900b60d0817a805700ac1ec814300ba13f4197402b805a10a402e8143065a1aa406c80b504c61c340b3802b0ced02d616f81c1091e02d412340d9836e06e4284402d829201740c980dd00aa02ac0a1819f01b200b411540d980aa02ac10c80d90e0d08ae0a1832c8293050c0d0873502f50016002814882e70ad43ac4143828608ac02e8219061e08fc12f81730e86015405587450792070211fc3d9064e1cba0a1c05d04c2097c02e805501560c3c3a283110432064c0ca819109f206241fd8143047e0ca416f82da847f08fc176429f864e0ca4170874881b301bc036802101b2045a12fc05d04be09860c9860484bf)))) (q (q (ReplayFast.packedGroup 6 0x18c0768071024e1ccc073846f012d007e0d3819f035606a4017803d02f205c404f830f00e203f400f8125024e01940ed81c300ce11cc0f4812302ca120a033c4030632080a032c02f024a01c4098403d813e00ac0d3817102f2067c0e2804f00ca032422c848b08ee0e3401e84790ef604641e640658206019403380c30c99032622c847703fe122a028c1530b9100fe06481a901ce014430a803f0d26069c344819f0cfe05bc33d867102be07b434580650a0d03260d4864700a301440bc80e7007e06a4322860b0c86057c23040c782be141a01fc1a9007e039c30a838905fe1b5c336802b0cf60544230403f83520cfc1c481a7033e05e404f82fd02020d2436b8643009e05c421f80c303c2040c078877b052a0e840828589007d03161aa8435085d022610e80c2809b022402640658e1e0192061c46f005614d205bc319015b00ac24140638016018a050c67d007500a600d800b005211ba04ec01b001600a408b846e8053006c00585e700a601d42434025826e00d42dc8025005204b2047c111037e1bda041c0b7007d0116022848680cf027403380ac808b06a4022805d0186005c041808e808b01140d4801b0142005a022c01b035205bc0bc805b0b72011400b87330ec20cb202ec0c501f2031c107805c818f031413e80c501f206c41dc8179006103160b785c30ba206a40d685e902c617c2057c195021502b6223840a81530ca42cc840906ce0bf2052c2570905023e00580cd018a046a046c2750421021e17f86d7002d0086010803a810b059c0cd814081031ba40bc865480ef08d42d9406d819e006a035c05f09c9018e00d807280c3085410c822480bf002c00d403b8036002c01d4053800e00ea027c311013d00de03280d903e500c629582ac8017002c0518031021e002c0d78059024500c6005806300a605fa005c02b00d6002c0878115078e044c0188037019e1c1402a821f0c0a023c027828b0aee03d4182826502561742027c21b042a013c29a85cc809f086410a8520806304543ac400b80160a2c015804f006e031c046806d0e2a00c42bb81730639013e035812900e601dc02a805e801701ac094800b00c21cb403b8605018e02140b7806100ee03840c1400b815a020403680cf018e00dc035802b05fe02940058129051e013c0ba860501ca0ad43cd810d010e0ab42b2857b015211d202fc05f0b550296015851e810302b402a806b0252020403b408d814a031c094802b011902b6015800b02520a3c057808d88360232052c06b0521020602f874080d706ac015809f03c205ac0ba800b019201ac01581290102023615c857681030ee41df83a905660532035c0d30b5d0146015809e809f04a4027806101ba17ec3cf858b030d013e3d08037056a013c0a5871105860ba40358286809f1e8400581290e420144042804f04a901ae0058129056a12b2028c08d0e4100fe01f8286808f01ac028400b825205fc0408219015a011c052803700da002c042816f01a603860df80e1030d02960528553010305fc0b78063035e0204146839f0056060c29085350bc502060698063805604a40318076806316340f182c101c5003e018800f010106be0ba817e831709fc0d94187837606fc174843a82ff00ac38f806380c615da0b5c0d300e5054e16783e2829b085c1a685f0827b1ccc37b818081c30f041d7409d83e605ac0704083813a020a09dc36707150136026814c8273077417141178976006a027c129009d043609e8152804703fc01181570a2d042e16183710b4d03ee18f83ae810704dc01a8082807f0ed401f40f58832094c1908246813f039c04f40e982ce02ca073c0d3003501ae1a9806700d6090a06cc10d04b102ce31a817e80a31c3402880f4813f05e404f40a1826e00d405040a984c207ec28581870a59027e0398486804f1c341758323004e05fa04bc6130c4e07043174071821a041c07d406583ce05ac127404b89aa012c17681eb03fe1352025c1390ad100fe1dd83c10786084a01cc0a90d59008e2e2827504de1a3a00bc023037a00fc0bc8023007e0c9c01580e70622047400b828d05660364330804b0f0e019200bc02301ce00fc187828d05ea1b4c1ec832705ca0d9c0c4831101b2005c0cc8599068a0e5c01c403f807e008c1c180e7051a0bd408e810b0566199201cc11d012e0abc0f88071007100fe01180b3007e039c06c802b02de10fc025403f82de05d401f40718c76056c0aa869e807f00ac073811d002e07c4011838305ea0f6408b843f01b2077c1e2820b08de00fc351404b823a073a00bc13b02f2062c00b81cb0046039c17a860105160a3403880cd018a027c03a81af035a05ec0d183bd062a0c64025840301d2099a0d7c02307b20cba038c0e7023a039c31f81af0e360364011828d05ea18040ef820f00e20acc34141af8046062c073863f051a0a2c17a860103be06bc38d80708397062c0e5801780460f6400b41cb81ce008c0ef82f502de180406c8175087e0a2c1468071035e033406281cb0bda011a0e5c02b01ce047402d41af839a06ca00bc75b0046039c0ef80bb002d04c62218482818304c4060416587da17d2011c0e7004606bc06c852102c906be103876482cb008c0b24097835a06bc0d0809683230abc0fb418b81b2039a08ec2230315045e1c783a88047039c06c80230412) (q (ReplayFast.packedGroup 6 0x24015805109ba0b14029807500da012c0b6801b051a000433a811707f2100c01681a102f61ca402d80270a2e03fc0a7846280b71204361851d038e152a028c0090002005a004c2fb05be16b41b28051083a016c2338787001206040b8816f0e99016e00080630be6004c0bc812e80a30bec16f85ad06ca000424380630be6004c39486c2809f0a3414584a2809b026c012404b840a065c006404987f6036a021c60105be0c5c01583050905010618d810b028e005a017c02f05f900fe106800c8007000c054403d8006048201bc0030e2d00d6001823e8067000c2164031800617f2017c003081100b601583d90e3a11ea009c001023e05d40bc816f00aa016401a8013005e00cc016803105660d7c1db8747018500c6000802b0daa0d9423e803704be00c2016c03502f205d4005802b0002115c23e802c8067079c158839500d100be009803500be016402a816f02f205d4000811f001600ac1d6803d005e06e401b803309e6056c0a7861e806700ac005805f0e7613cc0ad815d0c7900be02f800b0056000401981b1007e00bc3a3847d076d00be130802f0df900fe21980308067002c015803f001a0d5c01b8032807f00040d283ef0316072201ec00106da02ac09c823d0d1a050c09f81a3006707941a680be802700d402f805900aa05e40ba8001023e00ac01f804106da02ac09c823d0d1a050c009813f034a11f402182b30afa09b4025803d00661b3a021c04b0d990106000811f001610aa01fc03500aa05e403483ad056e1b4201ac0010016047c01a4037863e1d1a01ac02b03ad00c601582610016006c01781f109e500be03781ff030a0b62016c01b02ea08a40b7817907a601a41ae8393002e0eec1de83910e4e060401680550d1a10aa016c4670da100960018384804702b42bb4009801203a200fc001010d006618d80a080230f54152400f8022003c00d800b00a601d400c401d80a60672008c0110033003c00ac01b0016121a008c4d9001e006c1be8011002a0064250801d00da007c325806b0046091420b85f706ae0622011c0c104f6193a00fc015001e006c05d829d0d9619cc33586ba803b003c00d8011019e005400f801d068209c200fc015053a0c4a00ec00304da003c00d800b09ca014c01d801d0046007c38a4023880e180c188818902920da41b1401f84da005401181ef09dd0066001800f0076007400d80110e2a00643ce8437009a00b200cc00f0036002c26e81a506fa0044187813b04420054290864a802b0274007401181ce003e008801502ba003a00ac015002218840a7800e802b00440ad800e80230044007816102aa1a82008c6170c5a055c007c00102b1003600081b28007003c00680350002173410f85cb036a000c0ab821900be116a007c00d0b2201742d280350002173410f85cb036a000c0ab8113021208642c080d50579000e1f58011000600d410b8219042a0034007805d02de087c2dd85cb000207b42e681b50a7206cc27b81d5070614ea007c591001b003c10f800c801f00440018035042e086c0b7821f00020054007817d02c617540f6846c802b00040bc805d077e085c1dc821b042a00ac005805f00b2066416c83a906c201a413081e5069e018404985a88023000c01a82190436173c008816f043e17042eb800102fa17840a781b509e100460018596801b1c140008593001a1652007c0010b7a00342df4003800605d4382800f001a06842c9400f800205dc2f6400d806a08640a781b508b5000e0ba859080030044007803f000600340008275059e0bca008c01f0356199c0d5801f0e06007c0d58709003e06ac00186dd001e00040cf81a702de1ae40f680490c1206a415b81f500220cfc1c4801500b6117407980f702a21ac43578077004a1d8405c824b053602c200ac02b05ee16742f9824c8023007c0d580030dba031c385400f834e007c0d58701034e007c0008339007e000c1678275001e1bfc062842f038219ac22083cb081a02f403c80ef031d003e0d3801f0cbe000c000803f05de05bc35b82750672003403e8135038219ac046844100a202f420683cb00f200540c6818f01ae00ba001c0e7003e003c0018624801f06ac00f80e70c8200fc00081a70c7207b40c7840108260232001c16f0c1d000600882ef033e06ac04080e7003e00fc0d381c50dbe18c42ee800d067e1b841678275046e006420683e1000608ec1408000800709d415f82d705aa110402883cb074a0b42000c01f033e00fc0d580810022039c318800d067e1b8400c86e504ea0b3c11b8415081a0f841c4800101da194c0b786b3026600c40018091001d00c6020805b00561ea417c400184ea00341678237082a0fc413980010dc602ec13b82928023067c0d580e7003e00fc0d380430dce18c404082cb04ea10bc20683e5082a0fc420883fd009e1b8c1f0800d04ee00dc008807b09460cd4220805106f20e8c14982b301760262008c0110cde03b405d8031070e0a4a027c00d00fe096c13985a105320ec2021c19f003e1b9200ac01500860f7a01bc28105060b4c370402f814e10f40e84027891a01d405a401f82f205c400f81a7033e06ac0d4809f00c600bc05b8473004e0f743bd8303020e0292013c09f08e60c3c0278027090613b43c680370079009e272802706060ecc0fa803d8096030c315402f813e) (ReplayFast.packedGroup 4 0x52c00586f7000e0aec01b8025073a0e5c0198190802b00a42da4011890e030c008852100520e6c00a8732802300a424380c30022047401382e680230c6c36b8010809705e4391404982ea0154000844e80870c943b3404180a600c426e80ea807b0e0c024801e80730134008400f8dae1cec1ec80af07f61792002c001065a000c196800506fa06f4188802b08c205dc01c8026800b0ccc00d8001000a08c404a838b06860102002c1450002006c19683110056003c0bc81770c0e07641e7848b08f207f432b864b011211dc0028779066100e60518038805f0a7c39d4015800200f2005c31b0279000e00d84bb0036002c068803109ba05dc06780d3008606cc010802f002a0c3c12f81b7000604ec290402f8036034c0bc8021005e192a021c04900860084007851e80870c4400d80d3008606f4187802b09ba010c010819309ca020c199828f06b60522002c31b062e0c6400285b0805f00bc06140498706010c17f403d827e0212017c01b001605c402980b2805b009401740278912122c23c855d08b100261c1800100a2006c33a80090056014c1ec82f500da0dfc01e802d0196009a01ec3d9009206240278690804f014400d828d00da0a2c004802b09ba0f6400082c5005a0fe40138269036605d43a6402d80020cbc0bb803c804f))) (q (ReplayFast.packedGroup 3 0xc3318665005600f4006803f040a034401882a10081000e000830f000a0c9c194802d00060eec00b8087005e0b8401a808f02e21cca003c00700c6002c02480c28017001c03180590056022c01184e70aca010c2ab83d101ae08ca003c001090e112c0008487000e00a400b4007800e1b5c0028486800f121c0028007001611e423081d308a5002e24380c30636009417a8397009a002c14480470905002e1ec82ab00961962003c48701860c6c0088039090e00441ec800706ae00f42fc4007890e0044146848507b2030c18d8753061a005400385e508421c942ed802102d20e6c07d400787b21d4c146828b0636) (q (ReplayFast.packedGroup 2 0xac00d800d001e002434680170202007200dc00500060c6c2c780a1010d006601585b9047200ec00b876106361a0200ac01100560112005c00502ea002a008c0050017000c00580110002005c1e2800e8023002c001858f003d002e00c806b0006198c036800b034205ec3d3819707f60c1438c400b8036) (ReplayFast.packedGroup 1 0xc243800100be01cc0bc8013000e1b22001c005007a00040088003078a002c0028019001205bc06f40098022001400580150032015c00186a9078a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12573 : (runProg 5 (evenMask 217) (s12573,get4 s12573 0) p12573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h40 h48 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := (R u40 (R u38 (R u34 Z1925 34) 38) 40)
  have u46 := (R u40 (R u38 (R u34 Z1935 34) 38) 40)
  have u54 := (R u40 (R u38 (R u34 Z1936 34) 38) 40)
  have u6 := (R u40 (R u38 (R u34 Z1937 34) 38) 40)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u48 (R u40 (R u38 Z2032 38) 40) 48)
  have u36 := (R u48 (R u40 (R u38 Z2041 38) 40) 48)
  have u56 := (R u48 (R u40 (R u38 Z2044 38) 40) 48)
  have u8 := (R u48 (R u40 (R u38 Z2045 38) 40) 48)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s12573 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1516,Z3560,Z6670⟩,⟨(R u1 Z426 1),Z2189,(R Z4858 u8 8),Z7112⟩,⟨(R (R u15 Z741 15) u47 47),(R u113 Z2727 113),(R Z5245 u84 84),(R Z7732 u54 54)⟩,⟨(R Z1177 u88 88),(R u108 Z3107 108),(R Z5974 u88 88),(R Z1177 u88 88)⟩⟩,⟨⟨(R u65 Z117 65),Z1629,Z3759,Z6776⟩,⟨(R u90 Z491 90),Z2330,Z4980,(R Z7317 u88 88)⟩,⟨(R u48 (R u15 Z768 15) 48),(R u127 Z2849 127),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3175,(R Z6098 u6 6),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z194,(R Z1812 u100 100),Z3868,(R Z6883 u54 54)⟩,⟨(R Z590 u44 44),(R u113 Z2530 113),(R Z5061 u84 84),(R Z7503 u88 88)⟩,⟨Z961,(R u113 Z2946 113),Z5606,Z961⟩,⟨Z1392,(R u127 Z3257 127),Z6306,Z1392⟩⟩,⟨⟨(R u79 Z334 79),Z2119,(R (R (R (R Z4774 u8 8) u36 36) u84 84) u100 100),(R (R (R Z7012 u6 6) u37 37) u46 46)⟩,⟨(R u79 Z656 79),(R u113 Z2624 113),(R Z5145 u56 56),(R Z7603 u54 54)⟩,⟨Z990,(R u90 Z3010 90),(R (R (R Z5709 u36 36) u39 39) u100 100),Z990⟩,⟨(R u90 Z1432 90),Z3318,Z6450,(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1538 90),Z3618,(R Z6710 u54 54)⟩,⟨(R u65 Z449 65),(R u108 Z2271 108),(R (R (R Z4866 u8 8) u36 36) u100 100),(R Z7126 u54 54)⟩,⟨(R u79 Z745 79),(R u113 Z2739 113),(R Z5253 u84 84),(R (R Z7851 u46 46) u54 54)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u56 56),(R u108 Z3117 108),(R Z6022 u54 54),(R (R (R Z1205 u8 8) u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1654 u88 88),Z3793,(R Z6794 u88 88)⟩,⟨(R u79 Z539 79),Z2381,Z4990,Z7340⟩,⟨(R u79 Z789 79),Z2896,(R (R Z5310 u56 56) u84 84),(R u79 Z789 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z3225,Z6122,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1918 u102 102),Z3880,(R Z6920 u6 6)⟩,⟨(R u108 Z601 108),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z5071 u84 84),(R (R Z7510 u54 54) u88 88)⟩,⟨(R (R Z966 u81 81) u84 84),(R u113 Z2955 113),(R (R Z5615 u36 36) u100 100),(R (R Z966 u81 81) u84 84)⟩,⟨Z1400,(R u127 Z3263 127),Z6346,Z1400⟩⟩,⟨⟨(R u79 Z344 79),Z2133,(R (R Z4782 u8 8) u84 84),(R Z7054 u88 88)⟩,⟨(R u79 Z660 79),(R u113 Z2635 113),(R (R Z5156 u36 36) u100 100),(R Z7632 u54 54)⟩,⟨(R u86 Z1053 86),(R u127 Z3049 127),(R (R Z5716 u36 36) u100 100),(R u86 Z1053 86)⟩,⟨(R Z1445 u84 84),Z3352,(R Z6478 u46 46),(R Z1445 u84 84)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u63 (R u15 Z1563 15) 63),Z3637,Z6732⟩,⟨Z460,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z4926 u84 84),(R Z7169 u46 46)⟩,⟨(R u79 Z751 79),(R u86 Z2794 86),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u79 Z751 79)⟩,⟨(R u90 Z1262 90),(R u127 Z3152 127),(R (R Z6046 u6 6) u88 88),(R u90 Z1262 90)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u113 (R u65 Z1701 65) 113),Z3842,(R Z6816 u54 54)⟩,⟨(R u79 Z550 79),(R (R Z2398 u102 102) u112 112),(R Z5009 u56 56),(R Z7397 u54 54)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2910 u88 88) u104 104),(R (R Z5454 u36 36) u100 100),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u63 (R Z3247 u47 47) 63),Z6146,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),Z2016,(R (R (R Z4580 u36 36) u56 56) u100 100),(R (R (R Z6957 u6 6) u54 54) u88 88)⟩,⟨(R u108 Z609 108),Z2594,Z5101,(R (R (R Z7544 u37 37) u54 54) u88 88)⟩,⟨Z976,Z2977,Z5656,Z976⟩,⟨Z1404,(R u63 (R u48 Z3274 48) 63),(R (R Z6386 u46 46) u88 88),Z1404⟩⟩,⟨⟨(R Z400 u88 88),(R u34 Z2145 34),(R Z4806 u8 8),(R Z7080 u54 54)⟩,⟨Z702,(R (R Z2670 u36 36) u56 56),(R Z5209 u84 84),(R (R Z7665 u37 37) u54 54)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u127 Z3057 127),(R Z5750 u56 56),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1492,Z3420,(R Z6518 u46 46),Z1492⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R u79 Z1598 79) 127),Z3649,Z6766⟩,⟨(R Z484 u26 26),Z2295,(R Z4935 u84 84),(R Z7308 u88 88)⟩,⟨Z758,(R u127 Z2840 127),(R Z5267 u84 84),Z758⟩,⟨(R u90 Z1271 90),(R u127 Z3163 127),(R (R Z6072 u6 6) u37 37),(R u90 Z1271 90)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z1788 u33 33) u36 36) u39 39),Z3858,(R Z6837 u54 54)⟩,⟨(R u79 Z557 79),(R u127 (R u79 Z2447 79) 127),(R (R Z5019 u36 36) u100 100),(R Z7488 u54 54)⟩,⟨Z922,(R u49 Z2921 49),Z5587,Z922⟩,⟨Z1370,(R u127 Z3252 127),(R Z6286 u54 54),Z1370⟩⟩,⟨⟨(R u86 Z287 86),Z2029,(R (R (R Z4758 u8 8) u36 36) u100 100),(R (R Z6978 u6 6) u46 46)⟩,⟨(R u15 Z622 15),(R u49 Z2610 49),(R Z5135 u56 56),(R (R Z7563 u46 46) u88 88)⟩,⟨Z980,(R u90 Z2998 90),(R (R Z5671 u36 36) u100 100),Z980⟩,⟨Z1414,(R u127 Z3295 127),Z6414,Z1414⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R u108 Z2165 108),(R (R (R Z4849 u8 8) u36 36) u100 100),(R Z7092 u88 88)⟩,⟨Z715,(R (R Z2695 u84 84) u114 114),(R Z5236 u84 84),(R Z7685 u54 54)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z3071,(R (R (R Z5767 u36 36) u39 39) u100 100),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1497,Z3467,Z6590,Z1497⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u86 Z1528 86),Z3561,(R Z6698 u46 46)⟩,⟨(R u65 Z434 65),(R u108 Z2217 108),(R (R (R (R Z4860 u8 8) u36 36) u39 39) u100 100),(R Z7114 u46 46)⟩,⟨(R u79 Z742 79),(R u113 Z2731 113),(R Z5246 u84 84),(R (R Z7817 u37 37) u54 54)⟩,⟨(R Z1179 u88 88),(R u108 Z3111 108),Z5978,(R Z1179 u88 88)⟩⟩,⟨⟨(R u65 Z118 65),Z1630,Z3760,Z6778⟩,⟨(R u90 Z497 90),Z2339,(R (R Z4981 u36 36) u100 100),(R (R Z7318 u54 54) u88 88)⟩,⟨(R u79 Z785 79),(R u127 Z2850 127),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z785 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3177,Z6110,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1813 u100 100),Z3874,(R (R Z6887 u6 6) u88 88)⟩,⟨Z593,(R u113 Z2531 113),(R Z5062 u84 84),(R (R Z7504 u37 37) u88 88)⟩,⟨Z963,(R u113 Z2947 113),Z5607,Z963⟩,⟨Z1393,(R u127 Z3259 127),(R Z6334 u46 46),Z1393⟩⟩,⟨⟨(R u79 Z335 79),Z2125,(R (R (R Z4776 u8 8) u39 39) u84 84),(R (R (R Z7014 u6 6) u37 37) u54 54)⟩,⟨(R u79 Z657 79),(R u113 Z2632 113),Z5146,(R Z7621 u54 54)⟩,⟨Z1037,(R Z3012 u114 114),(R (R Z5710 u36 36) u100 100),Z1037⟩,⟨(R u90 Z1433 90),Z3324,Z6458,(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1539 90),Z3620,(R Z6713 u6 6)⟩,⟨(R u65 Z450 65),(R u108 Z2278 108),(R (R (R Z4867 u8 8) u36 36) u100 100),(R (R Z7150 u37 37) u54 54)⟩,⟨(R u79 Z747 79),(R u113 Z2743 113),(R (R Z5255 u56 56) u84 84),(R Z7852 u54 54)⟩,⟨Z1247,Z3119,Z6026,Z1247⟩⟩,⟨⟨(R u65 Z130 65),Z1655,Z3799,(R Z6795 u88 88)⟩,⟨(R u79 Z543 79),(R (R Z2395 u102 102) u112 112),Z4991,(R Z7349 u46 46)⟩,⟨(R u79 Z790 79),(R Z2907 u88 88),(R Z5312 u84 84),(R u79 Z790 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3226,Z6126,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1919 u102 102),Z3881,(R (R Z6947 u6 6) u88 88)⟩,⟨Z602,(R u49 Z2543 49),(R Z5072 u84 84),(R Z7511 u88 88)⟩,⟨(R (R Z967 u81 81) u84 84),(R u113 Z2956 113),(R Z5625 u39 39),(R (R Z967 u81 81) u84 84)⟩,⟨Z1401,(R u63 Z3265 63),(R Z6350 u88 88),Z1401⟩⟩,⟨⟨(R u79 Z346 79),Z2134,(R (R Z4783 u8 8) u84 84),Z7062⟩,⟨Z669,(R u113 Z2636 113),Z5177,(R Z7635 u37 37)⟩,⟨(R u86 Z1057 86),(R u127 Z3050 127),(R Z5735 u56 56),(R u86 Z1057 86)⟩,⟨Z1447,Z3357,Z6482,Z1447⟩⟩⟩,⟨⟨⟨Z88,(R u63 (R u15 Z1572 15) 63),Z3639,(R Z6734 u88 88)⟩,⟨Z472,(R (R u108 Z2291 108) u112 112),(R (R (R Z4927 u36 36) u84 84) u100 100),(R Z7170 u54 54)⟩,⟨(R u79 Z752 79),(R (R Z2800 u102 102) u114 114),(R Z5261 u84 84),(R u79 Z752 79)⟩,⟨(R u90 Z1264 90),(R u127 Z3153 127),(R Z6050 u6 6),(R u90 Z1264 90)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u113 (R u65 Z1704 65) 113),Z3847,Z6818⟩,⟨(R u79 Z551 79),(R (R Z2400 u102 102) u112 112),Z5010,(R Z7421 u54 54)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2911 u88 88) u104 104),(R (R Z5466 u36 36) u100 100),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u90 Z1337 90),(R u127 Z3248 127),(R Z6154 u46 46),(R u90 Z1337 90)⟩⟩,⟨⟨Z275,(R Z2025 u104 104),(R (R (R Z4741 u8 8) u36 36) u100 100),(R (R Z6969 u6 6) u54 54)⟩,⟨(R u108 Z611 108),(R u49 Z2597 49),Z5116,(R (R Z7553 u46 46) u88 88)⟩,⟨Z977,(R Z2989 u26 26),(R Z5660 u56 56),Z977⟩,⟨Z1411,(R u127 Z3291 127),(R (R Z6394 u54 54) u88 88),Z1411⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z2146,(R (R Z4810 u8 8) u56 56),(R Z7083 u88 88)⟩,⟨Z706,(R Z2671 u36 36),(R Z5211 u84 84),Z7677⟩,⟨(R u86 Z1112 86),(R u127 Z3061 127),(R Z5751 u56 56),(R u86 Z1112 86)⟩,⟨Z1494,Z3434,Z6522,Z1494⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u79 Z1599 79) 127),Z3651,Z6767⟩,⟨(R Z485 u26 26),Z2326,(R Z4936 u84 84),(R Z7309 u88 88)⟩,⟨(R u15 Z761 15),(R u127 Z2841 127),(R (R (R (R Z5269 u36 36) u39 39) u84 84) u100 100),(R u15 Z761 15)⟩,⟨Z1277,(R u127 Z3164 127),(R Z6090 u6 6),Z1277⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z1789 u33 33) u36 36),Z3861,(R Z6870 u46 46)⟩,⟨Z565,(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),Z5040,(R Z7489 u88 88)⟩,⟨Z935,(R u49 Z2932 49),Z5596,Z935⟩,⟨Z1388,(R u127 Z3253 127),(R Z6294 u88 88),Z1388⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z2108 u33 33),(R (R Z4771 u8 8) u84 84),(R (R Z6980 u6 6) u54 54)⟩,⟨(R u79 Z645 79),(R u113 Z2621 113),Z5136,(R Z7565 u88 88)⟩,⟨Z987,(R u90 Z3001 90),Z5692,Z987⟩,⟨(R u90 Z1423 90),(R u127 Z3297 127),Z6438,(R u90 Z1423 90)⟩⟩,⟨⟨Z406,(R u108 Z2174 108),(R (R Z4851 u8 8) u39 39),(R (R Z7093 u54 54) u88 88)⟩,⟨Z718,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z7701 u46 46)⟩,⟨(R (R u86 Z1126 86) u88 88),Z3086,(R (R (R Z5771 u36 36) u56 56) u100 100),(R (R u86 Z1126 86) u88 88)⟩,⟨Z1503,Z3501,Z6598,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u86 Z1531 86) 90),Z3613,(R Z6702 u54 54)⟩,⟨(R u65 Z446 65),(R u108 Z2224 108),(R (R (R Z4861 u8 8) u36 36) u100 100),Z7117⟩,⟨(R u79 Z743 79),(R u113 Z2732 113),(R Z5247 u84 84),(R Z7839 u46 46)⟩,⟨(R Z1180 u88 88),(R u108 Z3114 108),Z5982,(R Z1180 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),Z1631,Z3762,(R Z6791 u54 54)⟩,⟨(R u90 Z501 90),Z2345,Z4984,(R Z7319 u88 88)⟩,⟨(R u79 Z786 79),(R u127 Z2852 127),(R (R Z5295 u56 56) u84 84),(R u79 Z786 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3184,(R Z6114 u88 88),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1814 u100 100),Z3875,(R Z6898 u6 6)⟩,⟨(R u108 Z595 108),(R u113 Z2534 113),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z7506 u88 88)⟩,⟨(R (R Z964 u81 81) u84 84),(R u113 Z2952 113),(R (R (R Z5609 u36 36) u39 39) u100 100),(R (R Z964 u81 81) u84 84)⟩,⟨Z1394,(R u127 Z3260 127),Z6338,Z1394⟩⟩,⟨⟨(R u79 Z340 79),Z2130,(R (R Z4777 u8 8) u84 84),(R (R (R Z7032 u6 6) u46 46) u54 54)⟩,⟨(R u79 Z658 79),(R u113 Z2633 113),(R (R (R Z5149 u36 36) u39 39) u100 100),(R (R Z7628 u46 46) u54 54)⟩,⟨(R u86 Z1051 86),(R u63 Z3025 63),(R (R (R Z5714 u36 36) u56 56) u100 100),(R u86 Z1051 86)⟩,⟨(R u90 Z1436 90),Z3327,(R Z6462 u37 37),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u90 (R u86 Z1543 86) 90),Z3632,(R Z6719 u6 6)⟩,⟨(R u65 Z452 65),(R u108 Z2284 108),(R (R Z4886 u8 8) u56 56),(R Z7159 u46 46)⟩,⟨(R u79 Z748 79),(R u113 Z2745 113),(R Z5256 u84 84),(R u79 Z748 79)⟩,⟨(R Z1259 u26 26),(R u63 Z3128 63),(R Z6038 u6 6),(R Z1259 u26 26)⟩⟩,⟨⟨Z139,(R Z1656 u88 88),Z3800,(R Z6803 u88 88)⟩,⟨(R u79 Z544 79),(R (R Z2396 u102 102) u112 112),(R (R Z5002 u36 36) u100 100),Z7350⟩,⟨(R u79 Z792 79),(R (R Z2908 u88 88) u104 104),(R Z5451 u56 56),(R u79 Z792 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z3228,Z6134,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1920 u102 102),(R (R (R Z4012 u8 8) u36 36) u100 100),(R (R (R Z6951 u6 6) u37 37) u88 88)⟩,⟨(R u108 Z604 108),(R u49 (R u34 Z2544 34) 49),Z5090,(R (R Z7518 u46 46) u88 88)⟩,⟨(R Z969 u81 81),(R u113 Z2958 113),Z5636,(R Z969 u81 81)⟩,⟨Z1402,(R u63 (R u48 Z3267 48) 63),(R Z6354 u88 88),Z1402⟩⟩,⟨⟨Z380,Z2136,(R Z4801 u8 8),(R Z7066 u54 54)⟩,⟨Z671,Z2645,(R Z5191 u56 56),Z7640⟩,⟨(R Z1075 u81 81),(R u127 Z3051 127),Z5736,(R Z1075 u81 81)⟩,⟨Z1452,Z3359,(R Z6486 u54 54),Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u79 Z1589 79) 127),Z3641,(R Z6746 u54 54)⟩,⟨(R Z482 u26 26),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z4930 u84 84),Z7171⟩,⟨(R u79 Z754 79),(R u127 Z2834 127),(R (R Z5265 u56 56) u84 84),(R u79 Z754 79)⟩,⟨(R u90 Z1265 90),(R u127 Z3154 127),(R Z6054 u6 6),(R u90 Z1265 90)⟩⟩,⟨⟨(R Z165 u36 36),(R u113 (R u65 Z1705 65) 113),Z3848,Z6826⟩,⟨(R u79 Z555 79),(R u127 (R u79 Z2443 79) 127),Z5011,(R Z7440 u46 46)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2912,(R (R (R Z5470 u36 36) u56 56) u100 100),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1343,(R u127 Z3249 127),Z6158,Z1343⟩⟩,⟨⟨(R u86 Z276 86),(R Z2027 u104 104),(R Z4756 u8 8),(R Z6970 u6 6)⟩,⟨Z612,(R u49 Z2606 49),(R (R Z5128 u36 36) u100 100),(R Z7554 u88 88)⟩,⟨Z978,(R Z2990 u26 26),Z5661,Z978⟩,⟨Z1412,(R u127 Z3292 127),Z6402,Z1412⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R u34 Z2156 34),(R Z4838 u8 8),(R Z7089 u88 88)⟩,⟨Z708,Z2678,(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z7683 u46 46) u54 54)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u127 Z3062 127),Z5752,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1495,Z3452,(R Z6526 u54 54),Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1606,Z3697,Z6768⟩,⟨Z486,Z2328,(R Z4963 u56 56),(R Z7314 u88 88)⟩,⟨(R u48 (R u15 Z762 15) 48),(R u127 Z2846 127),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1287 u81 81),(R u127 Z3165 127),(R (R Z6094 u6 6) u54 54),(R Z1287 u81 81)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1809,Z3864,(R Z6878 u46 46)⟩,⟨Z576,(R u49 Z2511 49),(R Z5054 u56 56),(R Z7498 u88 88)⟩,⟨Z940,(R u113 Z2940 113),(R (R Z5598 u36 36) u100 100),Z940⟩,⟨Z1389,(R u127 Z3254 127),Z6298,Z1389⟩⟩,⟨⟨(R u79 Z328 79),Z2110,(R (R Z4772 u8 8) u84 84),(R Z6981 u6 6)⟩,⟨(R u79 Z646 79),(R u113 Z2622 113),(R (R Z5138 u36 36) u100 100),(R (R Z7566 u54 54) u88 88)⟩,⟨Z988,(R u90 Z3004 90),(R Z5706 u56 56),Z988⟩,⟨(R u90 Z1424 90),(R u127 Z3299 127),(R Z6441 u54 54),(R u90 Z1424 90)⟩⟩,⟨⟨(R u1 Z414 1),(R u108 Z2175 108),(R Z4852 u8 8),(R Z7094 u88 88)⟩,⟨Z722,(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z5240 u84 84),(R (R Z7728 u46 46) u54 54)⟩,⟨Z1130,(R Z3096 u44 44),(R Z5954 u6 6),Z1130⟩,⟨Z1504,Z3547,(R (R Z6624 u37 37) u54 54),Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 (R u86 Z1537 86) 90),Z3615,Z6706⟩,⟨(R u65 Z447 65),Z2241,(R (R (R (R Z4865 u8 8) u36 36) u56 56) u100 100),(R Z7124 u46 46)⟩,⟨(R u79 Z744 79),(R u113 Z2738 113),(R (R (R Z5248 u36 36) u84 84) u100 100),Z7841⟩,⟨Z1187,(R u108 Z3116 108),Z6018,Z1187⟩⟩,⟨⟨(R u65 Z127 65),(R Z1653 u88 88),Z3763,(R Z6793 u88 88)⟩,⟨(R u15 Z518 15),Z2347,Z4989,Z7332⟩,⟨(R u79 Z787 79),Z2886,(R Z5296 u84 84),(R u79 Z787 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3201 u46 46) u54 54),Z6118,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1815 u100 100),Z3879,(R (R Z6899 u6 6) u54 54)⟩,⟨(R u108 Z600 108),(R u113 Z2537 113),(R (R Z5070 u56 56) u84 84),(R Z7509 u88 88)⟩,⟨(R (R Z965 u81 81) u84 84),(R u113 Z2953 113),(R (R Z5610 u36 36) u100 100),(R (R Z965 u81 81) u84 84)⟩,⟨Z1399,(R u127 Z3261 127),(R Z6342 u54 54),Z1399⟩⟩,⟨⟨(R u79 Z343 79),Z2131,(R (R (R Z4781 u8 8) u56 56) u84 84),(R (R Z7036 u6 6) u54 54)⟩,⟨(R u79 Z659 79),(R u113 Z2634 113),(R (R (R Z5154 u36 36) u56 56) u100 100),(R Z7630 u54 54)⟩,⟨(R u86 Z1052 86),(R u127 Z3045 127),(R (R Z5715 u36 36) u100 100),(R u86 Z1052 86)⟩,⟨Z1439,Z3351,Z6470,Z1439⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u90 (R u86 Z1544 86) 90),Z3633,(R (R Z6729 u6 6) u54 54)⟩,⟨Z455,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z4924 u84 84),Z7160⟩,⟨(R u79 Z749 79),(R u86 Z2783 86),(R Z5257 u84 84),(R u79 Z749 79)⟩,⟨(R Z1260 u26 26),(R u127 Z3151 127),(R Z6042 u6 6),(R Z1260 u26 26)⟩⟩,⟨⟨Z141,(R Z1657 u88 88),Z3823,(R Z6805 u88 88)⟩,⟨(R u79 Z545 79),(R Z2397 u112 112),Z5005,Z7387⟩,⟨(R Z810 u112 112),(R (R Z2909 u88 88) u104 104),Z5453,(R Z810 u112 112)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3229,(R Z6138 u37 37),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1922 u102 102),(R (R (R Z4560 u36 36) u39 39) u100 100),(R (R (R Z6955 u6 6) u46 46) u88 88)⟩,⟨(R u108 Z606 108),(R u49 (R u34 Z2549 34) 49),(R Z5099 u56 56),(R Z7519 u88 88)⟩,⟨Z975,Z2961,(R (R Z5653 u36 36) u100 100),Z975⟩,⟨Z1403,(R u63 Z3268 63),(R Z6358 u88 88),Z1403⟩⟩,⟨⟨Z390,(R u34 Z2144 34),(R (R (R Z4803 u8 8) u36 36) u100 100),Z7067⟩,⟨(R (R Z695 u6 6) u46 46),Z2647,Z5192,(R Z7641 u54 54)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u127 Z3056 127),Z5737,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1490,Z3418,Z6490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R u79 Z1595 79) 127),Z3642,(R Z6765 u88 88)⟩,⟨(R Z483 u26 26),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R Z4934 u56 56) u84 84),(R Z7307 u88 88)⟩,⟨(R u79 Z757 79),(R u127 Z2837 127),(R Z5266 u84 84),(R u79 Z757 79)⟩,⟨(R u90 Z1268 90),(R u127 Z3162 127),(R Z6058 u6 6),(R u90 Z1268 90)⟩⟩,⟨⟨Z172,(R (R u34 (R Z1736 u33 33) 34) u36 36),Z3854,(R Z6835 u46 46)⟩,⟨(R u79 Z556 79),(R u127 (R u79 Z2446 79) 127),(R (R (R Z5013 u36 36) u39 39) u100 100),(R Z7442 u54 54)⟩,⟨Z917,(R u49 Z2920 49),(R Z5491 u56 56),Z917⟩,⟨Z1369,(R u127 Z3250 127),Z6166,Z1369⟩⟩,⟨⟨(R u86 Z281 86),(R Z2028 u104 104),(R Z4757 u8 8),(R (R Z6974 u6 6) u37 37)⟩,⟨(R u15 Z621 15),(R u49 Z2608 49),Z5131,(R Z7556 u88 88)⟩,⟨Z979,(R u90 Z2995 90),(R (R (R Z5669 u36 36) u56 56) u100 100),Z979⟩,⟨Z1413,(R u127 Z3294 127),Z6406,Z1413⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R u108 Z2163 108),(R (R (R Z4839 u8 8) u36 36) u100 100),(R (R Z7091 u46 46) u88 88)⟩,⟨Z712,(R (R Z2694 u100 100) u114 114),(R Z5235 u84 84),(R Z7684 u46 46)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u127 Z3063 127),(R (R (R (R Z5765 u36 36) u39 39) u56 56) u100 100),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1496,Z3458,Z6530,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1617,Z3756,(R Z6775 u46 46)⟩,⟨(R u90 Z488 90),Z2329,Z4979,(R (R Z7316 u46 46) u88 88)⟩,⟨(R u48 (R u15 Z765 15) 48),(R u127 Z2847 127),(R (R (R (R Z5274 u36 36) u56 56) u84 84) u100 100),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z3166 127),(R (R Z6096 u6 6) u54 54),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z1811,Z3866,(R Z6880 u46 46)⟩,⟨Z579,(R u49 Z2515 49),(R Z5060 u84 84),(R Z7501 u88 88)⟩,⟨Z960,(R u113 Z2943 113),Z5601,Z960⟩,⟨Z1390,(R u127 Z3256 127),Z6302,Z1390⟩⟩,⟨⟨(R u79 Z331 79),Z2116,(R (R Z4773 u8 8) u84 84),(R (R Z6990 u6 6) u54 54)⟩,⟨(R u79 Z647 79),(R u113 Z2623 113),Z5141,(R Z7586 u54 54)⟩,⟨Z989,(R u90 Z3007 90),Z5707,Z989⟩,⟨Z1430,Z3317,Z6446,Z1430⟩⟩,⟨⟨(R u1 Z415 1),(R Z2187 u98 98),(R (R Z4856 u8 8) u56 56),(R Z7105 u54 54)⟩,⟨Z723,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R Z5244 u56 56) u84 84),(R Z7730 u54 54)⟩,⟨(R Z1176 u88 88),(R u108 Z3105 108),Z5958,(R Z1176 u88 88)⟩,⟨Z1510,Z3553,(R Z6626 u37 37),Z1510⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12573 ok12573)
