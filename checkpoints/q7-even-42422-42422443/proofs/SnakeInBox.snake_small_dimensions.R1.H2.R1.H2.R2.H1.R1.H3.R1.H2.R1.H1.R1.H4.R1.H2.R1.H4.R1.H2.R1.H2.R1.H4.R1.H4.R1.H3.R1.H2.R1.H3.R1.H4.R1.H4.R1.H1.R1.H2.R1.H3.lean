import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s36416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 972885281584218132) (lf 57349)) (node (lf 270359) (lf 83565970915344) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 100063074910262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877774) (lf 909835982755938374) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 40133852209159) (lf 112161125400592) (lf 945866977925742628) (lf 40133852209159)) (node (lf 1908921) (lf 136347495825424) (lf 1908921) (lf 1908921)) (node (lf 958547) (lf 963882476215304264) (lf 958547) (lf 958547)) (node (lf 1153058410315055288) (lf 891787497707962376) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1224996691971784716) (lf 107214597963822) (lf 8560136024794692288562) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 9150548914451132366872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 630813) (lf 1062954524547579912) (lf 630813) (lf 630813)) (node (lf 8657969217) (lf 1044953869933412360) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330428900450345598984) (lf 117658683621440) (lf 1062968271932588092) (lf 10330428900450345598984)) (node (lf 532543) (lf 100060390408238) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 7785406500) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 8707745985290935238668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138823) (lf 3375473) (lf 945837293393559572) (lf 1138823)) (node (lf 1826971) (lf 918820090991050768) (lf 1826971) (lf 1826971)) (node (lf 7315497035) (lf 9298276005921082507318) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 111058459811914) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 878287699444989976) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 12684976269) (lf 83567179055128) (lf 12684976269) (lf 12684976269)) (node (lf 119311441748119) (lf 136347495825480) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 7305676339897124077576) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 119857706909742) (lf 7305757431078695960632) (lf 14161191059)) (node (lf 16711622839) (lf 1008892084880785436) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564909216) (lf 909804096918732812) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935))) (node (node (lf 119309428072601) (lf 123156241842248) (lf 8560235113882099269700) (lf 119309428072601)) (node (lf 614467) (lf 112155286831150) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 118760074985514) (lf 16712016103) (lf 16712016103)) (node (lf 3506491) (lf 8707908114877520871436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 909820588183601188) (lf 2483134469)) (node (lf 15100813469) (lf 138546786975760) (lf 15100813469) (lf 15100813469)) (node (lf 130305886822541) (lf 9298077849736501100602) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896983) (lf 127551134302303) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944059559947) (lf 981891931351760920) (lf 945847188998209574) (lf 15944059559947)) (node (lf 11289920815357227327522) (lf 8264961083723387158552) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123159866687640) (lf 1135026961187209306) (lf 123159866687640) (lf 123159866687640)) (node (lf 1153060609606910140) (lf 972878683709046792) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537312403) (lf 107214598111286) (lf 8707755016679445807160) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 85766739329052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 860285395295158292) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7305676342096147333132) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 1135019269370642508) (lf 945864781184254022) (lf 10537361547)) (node (lf 1026932878448541828) (lf 1117004865827602478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 860290895269298232) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 8707610881700160389140) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 138549404860483) (lf 945859281344233508) (lf 4764803079)) (node (lf 1368103) (lf 136347495432208) (lf 1368103) (lf 1368103)) (node (lf 15034073292) (lf 1117004865827602496) (lf 15034073292) (lf 15034073292)) (node (lf 66528440393785) (lf 666607514057605128) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13758603405) (lf 107212853280796) (lf 8707746001783609655338) (lf 13758603405)) (node (lf 12617973938) (lf 1116976278525181976) (lf 12617973938) (lf 12617973938)) (node (lf 794715) (lf 630578720997998600) (lf 794715) (lf 794715)) (node (lf 2056431) (lf 8560172030501967134728) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 927848738104918074) (lf 7748515319844572790844) (lf 14429659287)) (node (lf 68723839311901) (lf 918820093407363100) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 105014500835364) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8560117989505461846028) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 119859854573658) (lf 8707908153360427843666) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 837769590544482358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726093) (lf 891820491177246788) (lf 15906726093) (lf 15906726093)) (node (lf 3408207) (lf 7305739396888977145876) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 7453376399873705295892) (lf 90119)) (node (lf 221199) (lf 83567715745808) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 8265060179407863906358) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 1062958370959122502) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 40133852274697) (lf 117658683621392) (lf 118761349333028) (lf 40133852274697)) (node (lf 32438747488267) (lf 6715317487938654404632) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852417045) (lf 1135019264605519944) (lf 7852417045) (lf 7852417045)) (node (lf 2056315) (lf 1044909887320260616) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 13086752814) (lf 8707746006181656166450) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 860268902083624972) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 1044909888126124040) (lf 17249018081) (lf 17249018081))) (node (node (lf 119307280507029) (lf 10939662400) (lf 1062952873937961020) (lf 119307280507029)) (node (lf 1564859) (lf 1116992771199516718) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 909832139229970470) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 8707754992490189996044) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1204363) (lf 3506545) (lf 8707908119275567382548) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1116978477548142608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5167947789) (lf 1008908577555349562) (lf 5167947789) (lf 5167947789)) (node (lf 16309182643) (lf 1062964968028889170) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 837759151089598488) (lf 7305793449980110340134) (lf 5033385995)) (node (lf 1941645) (lf 981868287690653720) (lf 1941645) (lf 1941645)) (node (lf 118211661586583) (lf 9298122895628379537484) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 8707628889501600137224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 123151745310766) (lf 8707709980683172020280) (lf 14161240211)) (node (lf 1515673) (lf 819740898383806492) (lf 1515673) (lf 1515673)) (node (lf 942183) (lf 118756651819020) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 846753699786424332) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 136352529055816) (lf 1062968272469459012) (lf 7969822186296669536392)) (node (lf 1663171) (lf 7516717102) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 93466273767466) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 846758097832935444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 118759201587236) (lf 4630814725)) (node (lf 303139) (lf 1116992771199516688) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 9298276008120105762874) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 630578717038575624) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143965709) (lf 107212585173016) (lf 7231925411090868355114) (lf 42333143965709)) (node (lf 12550856883) (lf 837753097870065688) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 140754468831420) (lf 7231970428395444469768) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 10537312389) (lf 963877534855512118) (lf 909828287583830072) (lf 10537312389)) (node (lf 138001394393259) (lf 981870486714056732) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 891817739512496148) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 765688910251900940) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 113262784806990) (lf 8707908146763358076998) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 1135020364117164078) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 945860937456959544) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 7748398204264028389396) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 107212584452112) (lf 103361878130724) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 7516782608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1135020364117164096) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 6936642379230459625480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 927848736091652124) (lf 8560181056392919564330) (lf 1140973575)) (node (lf 1499191) (lf 1008889885857742872) (lf 1499191) (lf 1499191)) (node (lf 1024091) (lf 860280996443275272) (lf 1024091) (lf 1024091)) (node (lf 1958111) (lf 7748524298456525225992) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 102265521045562) (lf 882808888842813500) (lf 14429642887)) (node (lf 1423205656265465884) (lf 963856089681149980) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15638241477) (lf 105015977410596) (lf 15638241477) (lf 15638241477)) (node (lf 3260711) (lf 7305757406889440149516) (lf 3260711) (lf 3260711))) (node (node (lf 85835946946058649289785356) (lf 123158389456992) (lf 127557845287016) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 100060390490166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 945863686705791044) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3539279) (lf 8560117993903508357140) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548875) (lf 3228009) (lf 891794097865015316) (lf 548875)) (node (lf 86441664369572614215221262) (lf 1008889885857349648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 9150512902146787754038) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200706664) (lf 945866978798223434) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9740205143287027277830) (lf 123158389325840) (lf 129756868476964) (lf 9740205143287027277830)) (node (lf 10994736881380117200906) (lf 7526974227183351070744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852302357) (lf 1135024762163740744) (lf 7852302357) (lf 7852302357)) (node (lf 8255332411) (lf 7748380183268449107976) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422740499) (lf 112155286683683) (lf 909824989048946738) (lf 3422740499)) (node (lf 66524279136281) (lf 9298275989428408090648) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 860278797688422412) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 6567707499954620760076) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 138549404860480) (lf 8560181070686570725444) (lf 88520954912905)) (node (lf 11806208975238779568160) (lf 918836583665713198) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 105014501474342) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 8707773006888699510796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3375481) (lf 846767993437601828) (lf 1597587)) (node (lf 6509830173) (lf 4295344144) (lf 6509830173) (lf 6509830173)) (node (lf 13758980293) (lf 918836583665827898) (lf 13758980293) (lf 13758980293)) (node (lf 8389566579) (lf 129756869156972) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624254603) (lf 83567380529176) (lf 8560172046994641551398) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1134990677302951960) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571222) (lf 1135019264605814860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 972875385174114312) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944596496403) (lf 138546786975779) (lf 7748515317645549535288) (lf 15944596496403)) (node (lf 1531963) (lf 819740901605031964) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 1044912086343516172) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 963882483530252364) (lf 1062957271984472132) (lf 1946378259)) (node (lf 6778593349) (lf 113254932742190) (lf 6778593349) (lf 6778593349)) (node (lf 7449960491) (lf 909832140035276850) (lf 7449960491) (lf 7449960491)) (node (lf 3473729) (lf 118757188206612) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 10939293712) (lf 891813885987192868) (lf 10000375941)) (node (lf 1368227) (lf 918836583665713168) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 123151745351744) (lf 16040714443) (lf 16040714443)) (node (lf 16577880279) (lf 6936606350433440595976) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474236461066) (lf 1135014318682636312) (lf 972878685990748202) (lf 9887797112474236461066)) (node (lf 16308986035) (lf 9150422813661565763608) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 105015306608690) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 972880882732335112) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 107214598438966) (lf 1044953873154637880) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1134992876326354972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945860935041040404) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 8707664920497642422284) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 945866980207509578) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1117012562409111598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722662989) (lf 1062954527768805432) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162443) (lf 7305712375291212873748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 13086605328) (lf 1044942872669356068) (lf 13355835527)) (node (lf 15503515783) (lf 112157702848528) (lf 15503515783) (lf 15503515783)) (node (lf 133605361377491) (lf 1135026961187029056) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 7748299118475156291592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301723147) (lf 1008913529384468508) (lf 8707773023381373927466) (lf 5301723147)) (node (lf 30239992635415) (lf 7896125281440327368728) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389353501) (lf 882810539452432392) (lf 8389353501) (lf 8389353501)) (node (lf 8658067577) (lf 972888579313844232) (lf 8658067577) (lf 8658067577))) (node (node (lf 13745439023113) (lf 1135009371618508858) (lf 8707755018878469062716) (lf 13745439023113)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 111063492804644) (lf 7986815079) (lf 7986815079)) (node (lf 3195179) (lf 8560136003903971360780) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 136350381572208) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 1008906378532094006) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1044942872669356095) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 7305757411287486660628) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 909808496374530068) (lf 1138821)) (node (lf 1564833) (lf 85764994203664) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 1044946171204460618) (lf 7852679219) (lf 7852679219))) (node (node (lf 83572078723204) (lf 136352529055760) (lf 129750157590564) (lf 83572078723204)) (node (lf 1053944578863022218) (lf 9150287705672744402968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 1135026961187029064) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 747672312719130632) (lf 16980599019) (lf 16980599019))) (node (node (lf 82814444134824463330082835) (lf 113254932529187) (lf 8707908135768241799218) (lf 82814444134824463330082835)) (node (lf 1405189058262908952) (lf 85766739181596) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 882810539720867852) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391))) (node (node (lf 119307280490633) (lf 112163272884296) (lf 8560199085085080240196) (lf 119307280490633)) (node (lf 11806492703664705568800) (lf 102262098051118) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 882810541734133802) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326265) (lf 945832895347048460) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 91267250044964) (lf 1409359877)) (node (lf 4362346513) (lf 119852807602192) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871693) (lf 1135009369000837178) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 1062977068226936936) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 918841536568459288) (lf 972886382303821862) (lf 13624369291)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 1008926170815397978) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329366077) (lf 6936804508817045258248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677893637) (lf 837769597188259894) (lf 882806689819557944) (lf 1677893637)) (node (lf 32439015923739) (lf 7527109337371195686940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 105013292859412) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 972868788372684812) (lf 3490065) (lf 3490065))) (node (node (lf 3959644179) (lf 112163273179212) (lf 909835984165224518) (lf 3959644179)) (node (lf 125358017388738) (lf 136347495497774) (lf 125358017388738) (lf 125358017388738)) (node (lf 16846266603) (lf 1062954527366152242) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 7231871355800711905300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 113260637044803) (lf 101162854842404) (lf 1105927)) (node (lf 160535408844834) (lf 4832362512) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714383) (lf 963882476215304256) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 972854494452875272) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 878304192388087836) (lf 7305793452179133595690) (lf 112710479093899)) (node (lf 12416606357) (lf 927825091357048856) (lf 12416606357) (lf 12416606357)) (node (lf 999919527894007962) (lf 115461539487826) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 7305793433487435923464) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 102265520652346) (lf 1044936276405190712) (lf 5838921751)) (node (lf 1548349) (lf 85769423749148) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1044916484390510612) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7305739392490930634764) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025421) (lf 1117010368419266646) (lf 8707908148962381332554) (lf 33537051025421)) (node (lf 1035945575865442498) (lf 1135030259721961518) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408012) (lf 909832140706365500) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293515) (lf 8707664924895688933396) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432016) (lf 118760543928356) (lf 7305658333200028598407)) (node (lf 1908903) (lf 1117010363385823248) (lf 1908903) (lf 1908903)) (node (lf 1089988771729391762) (lf 136347495825472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775325369) (lf 666607519426314248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 113259295359110) (lf 1116999920441557020) (lf 1044928579823796266) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 9150503878454858579992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402701) (lf 909801897895477256) (lf 8389402701) (lf 8389402701)) (node (lf 8658034801) (lf 972892977360420872) (lf 8658034801) (lf 8658034801))) (node (node (lf 31338296188937) (lf 13086818368) (lf 8707773033276978577468) (lf 31338296188937)) (node (lf 2072765) (lf 1116978477548830748) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 127556167467044) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 7453367388276404027404) (lf 3326251) (lf 3326251))) (node (node (lf 846764701413228692) (lf 138551552344176) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385855918146) (lf 918834384642572342) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 1062957271447494724) (lf 7449927727) (lf 7449927727)) (node (lf 3375457) (lf 8707709960891962720276) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 8560172037099036901396) (lf 90117)) (node (lf 270351) (lf 819738698689216528) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 1116992771199664182) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 945864786217418822) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745036271621) (lf 112163272884240) (lf 118760812396580) (lf 13745036271621)) (node (lf 1908873) (lf 138546787516432) (lf 1908873) (lf 1908873)) (node (lf 679957) (lf 981896874993221704) (lf 679957) (lf 679957)) (node (lf 1121531562716496056) (lf 909801896485879816) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1224996691971784712) (lf 102258474074147) (lf 846774594265645106) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 8265123213309972791320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024029) (lf 1062924286098661384) (lf 1024029) (lf 1024029)) (node (lf 8657838145) (lf 1062968268442927112) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428900450345582600) (lf 119857706909760) (lf 118759873216572) (lf 10330428900450345582600)) (node (lf 516155) (lf 918834384642424878) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 860280998456541222) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 882782500563746828) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204359) (lf 3441009) (lf 1044953870738718740) (lf 1204359)) (node (lf 1237135) (lf 981870486713761808) (lf 1237135) (lf 1237135)) (node (lf 5167996941) (lf 102259413745722) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 118761350226002) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 107212584632344) (lf 972878685722312742) (lf 5033271307)) (node (lf 15906201741) (lf 83567715926040) (lf 15906201741) (lf 15906201741)) (node (lf 135804250415303) (lf 138546787516488) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 7453250292487068925960) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 119859854393390) (lf 7453331383668640809016) (lf 12013723795)) (node (lf 12416639129) (lf 85769423536156) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 945860934504169484) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8707529812508821061644) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 123158389325896) (lf 8707809066472044118084) (lf 119309428007049)) (node (lf 680003) (lf 113254932676654) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 1044940128319766570) (lf 16712016101) (lf 16712016101)) (node (lf 3178813) (lf 1044912087149379596) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 118758664650788) (lf 4630618117)) (node (lf 15100813465) (lf 100059853537296) (lf 15100813465) (lf 15100813465)) (node (lf 1062962225558880396) (lf 927843785336537146) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896951) (lf 129755190820972) (lf 7986896951) (lf 7986896951))) (node (node (lf 42332338626571) (lf 1008895936929988632) (lf 1044953871946678310) (lf 42332338626571)) (node (lf 11289920813158002606098) (lf 819738702581776408) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354006220952) (lf 9298276025712291807322) (lf 136354006220952) (lf 136354006220952)) (node (lf 140754468946108) (lf 8560117987306438590472) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 86321931657349) (lf 918841538581725238) (lf 891813889074315320) (lf 86321931657349)) (node (lf 94905178124557991190806554) (lf 918820090991345692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892515) (lf 860288693830090772) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 972870987395973132) (lf 3375385) (lf 3375385))) (node (node (lf 12550643867) (lf 963883583041880142) (lf 1044953874094161990) (lf 12550643867)) (node (lf 1630279) (lf 1135019264605519918) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 882810542673657912) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 747678909788897300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 83565232717840) (lf 118759872757796) (lf 2617434119)) (node (lf 30239724199943) (lf 138546787123216) (lf 30239724199943) (lf 30239724199943)) (node (lf 1687756) (lf 1135019264605519936) (lf 1687756) (lf 1687756)) (node (lf 66528440295481) (lf 6124985639985762959368) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918820095354028164) (lf 918823944650850332) (lf 882798993238163498) (lf 918820095354028164)) (node (lf 12349489300) (lf 1134990677303099416) (lf 12349489300) (lf 12349489300)) (node (lf 8389402715) (lf 860268901815189512) (lf 8389402715) (lf 8389402715)) (node (lf 2056383) (lf 8707745983091911983112) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 972885284268572732) (lf 12282159251)) (node (lf 1423172670715281436) (lf 9150503880653881835548) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564517) (lf 105014769303588) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 8707691942095406694412) (lf 3162407) (lf 3162407))) (node (node (lf 1946329101) (lf 1117012567442522202) (lf 1044950570056351826) (lf 1946329101)) (node (lf 57729259987013) (lf 837769591081353270) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 891820484734795844) (lf 16980484325) (lf 16980484325)) (node (lf 3440975) (lf 7453313349478921994260) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 7748524305053594992660) (lf 155655)) (node (lf 778267) (lf 918817891967762448) (lf 778267) (lf 778267)) (node (lf 120410282221707) (lf 918834387058524214) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657386792662171752) (lf 108864469893190) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9739988966106397196292) (lf 117660831105040) (lf 1062964968028782628) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 6862891440528599253016) (lf 58827831894059) (lf 58827831894059)) (node (lf 958533) (lf 113257214492744) (lf 958533) (lf 958533)) (node (lf 8389615731) (lf 1062924286098178056) (lf 8389615731) (lf 8389615731))) (node (node (lf 1812111379) (lf 4832215075) (lf 882803391284674610) (lf 1812111379)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 666609717040283660) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 1062924286635638792) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101715094462601) (lf 7516741696) (lf 7453376426261984362564) (lf 101715094462601)) (node (lf 1564855) (lf 1135007169977434158) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 909818390569893926) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 891789699818504204) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3539313) (lf 1044916485195890708) (lf 1335435)) (node (lf 2214830105) (lf 1134992876326060048) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 102262098100282) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126035163082014898) (lf 115461539659858) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5033517067) (lf 878304192119652376) (lf 7453367402570055188518) (lf 5033517067)) (node (lf 129754989936780) (lf 1008889885857529880) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804116066455) (lf 9298140910026889052236) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 6936777487219280986120) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 123158389325870) (lf 846777892800528440) (lf 14161436819)) (node (lf 2039993) (lf 819740898920677404) (lf 2039993) (lf 2039993)) (node (lf 942187) (lf 1044940126306500620) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 882782497342259212) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576584) (lf 138546787188803) (lf 118760410087492) (lf 7969822190145161576584)) (node (lf 1728707) (lf 136347495432238) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 860288695843356722) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 882786895388770324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 97864319909924) (lf 9463472261)) (node (lf 319523) (lf 1135007169977434128) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 112155286896704) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 1116982327987077144) (lf 8707664936990316838954) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 837753098406936600) (lf 12282388627) (lf 12282388627)) (node (lf 6107586635) (lf 1135043453861691504) (lf 6107586635) (lf 6107586635)) (node (lf 1056887) (lf 7305757404690416893960) (lf 1056887) (lf 1056887))) (node (node (lf 702645114753925252) (lf 981891933365026870) (lf 972892980581646392) (lf 702645114753925252)) (node (lf 102816351084699) (lf 1008892084880932892) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7231925394598193938444) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 1044943972986585158) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 117655261069358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 118760075100216) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375433) (lf 8560054943508725055508) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 89620666875920) (lf 891820483057057828) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 136347495497744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107619411) (lf 117655261069376) (lf 6107619411) (lf 6107619411)) (node (lf 70926621024313) (lf 7231790284410349322248) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 891806192492920874) (lf 3154255887)) (node (lf 31339772796967) (lf 83570400493592) (lf 31339772796967) (lf 31339772796967)) (node (lf 745501) (lf 860285394489851912) (lf 745501) (lf 745501)) (node (lf 1958079) (lf 972886380290555912) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 107214866874426) (lf 7453376421863937851452) (lf 14429905047)) (node (lf 1548475) (lf 8265123215508996046876) (lf 1548475) (lf 1548475)) (node (lf 15906676933) (lf 107764957872164) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 7453331359479384997900) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 129756868542572) (lf 86322065875085)) (node (lf 1477237857281687620) (lf 918834384642506806) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 8707691946493453205524) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 7748542319452104507412) (lf 548883)) (node (lf 1319067) (lf 83570400100368) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 9150566945342316298294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 118760813355082) (lf 1990771) (lf 1990771))) (node (node (lf 9740205143287027277828) (lf 10939662352) (lf 14496464932) (lf 9740205143287027277828)) (node (lf 12550758539) (lf 8043483061248158040088) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 1008926169741606984) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 972868788104249352) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422773267) (lf 112161125400622) (lf 8707809056576439468082) (lf 3422773267)) (node (lf 66524816023577) (lf 819740897712652316) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 860280996711710732) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 6789068428839538032652) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349909) (lf 138546787147840) (lf 8707755023276515573828) (lf 101715631349909)) (node (lf 11806492703664705601592) (lf 927843783054671918) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243913) (lf 91267250511910) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473719) (lf 909804098328018956) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 882796790993436708) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 4832215056) (lf 2214797329) (lf 2214797329)) (node (lf 15906480331) (lf 1008908577555415098) (lf 15906480331) (lf 15906480331)) (node (lf 8389599349) (lf 129756868477023) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 107212584779800) (lf 8707745999584586399782) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 6863008534118911098904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 9298276018015710412876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558077) (lf 8560090965708674318344) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1677893651) (lf 138549404860462) (lf 972885284000137272) (lf 1677893651)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 76973599088652) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 1062926485121433612) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 981896882039767116) (lf 7748542346939895201862) (lf 1946378251)) (node (lf 4899512325) (lf 119852807815214) (lf 4899512325) (lf 4899512325)) (node (lf 8255266859) (lf 945860937054306354) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 1044916484390027284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 107212584542232) (lf 118759604289572) (lf 13221601413)) (node (lf 1400995) (lf 1008908577555300368) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 7516782656) (lf 13893197967) (lf 13893197967)) (node (lf 16577880247) (lf 7231754255613330292744) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474035109892) (lf 89620667023388) (lf 828755797709619242) (lf 9887797112474035109892)) (node (lf 133602945163411) (lf 9297996766251510611992) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 107764958093380) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 8560136001704948105224) (lf 909407) (lf 909407))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 1062968271664152632) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 918820090991411228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 945837291984273428) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 801717707270930444) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1044953874362597450) (lf 1286173)) (node (lf 127008023109831) (lf 1135026961187029038) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 105015709433912) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195211) (lf 7453286327881157722132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208417415) (lf 100066497314832) (lf 1062957271447273508) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1117004865827602448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953375891) (lf 123152819290176) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 972858892499451912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301985295) (lf 89620667564060) (lf 909820591002435626) (lf 5301985295)) (node (lf 65424633258023) (lf 8043699234030272217112) (lf 65424633258023) (lf 65424633258023)) (node (lf 794701) (lf 882780300131205128) (lf 794701) (lf 794701)) (node (lf 8658067569) (lf 8560199052099731406856) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759301641) (lf 1135014320964337722) (lf 891816088097570876) (lf 31337759301641)) (node (lf 16980091067) (lf 1008892085954936860) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 111057050353700) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 8707709956493916209164) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 136352529055856) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081294923) (lf 100063074844726) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 1044942878508122180) (lf 7584210991) (lf 7584210991)) (node (lf 3539287) (lf 7453331363877431509012) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 972892978165727252) (lf 1204357)) (node (lf 1269911) (lf 837755296490422288) (lf 1269911) (lf 1269911)) (node (lf 5167996997) (lf 9298167919530025418806) (lf 5167996997) (lf 5167996997)) (node (lf 7986896947) (lf 1062960575552520266) (lf 7986896947) (lf 7986896947))) (node (node (lf 1138699) (lf 138549404860432) (lf 7231889380094826070054) (lf 1138699)) (node (lf 1548459) (lf 9297861658262689251352) (lf 1548459) (lf 1548459)) (node (lf 12618104422856248573974) (lf 123152819290184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 6789167505832317108232) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 113254932701230) (lf 1044932977870307378) (lf 10134659219)) (node (lf 1405189058732695576) (lf 918820090991198236) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1585337444088922144) (lf 882782499154460684) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 113262784528456) (lf 8707773037675025088580) (lf 119309428007061)) (node (lf 1597507) (lf 1116994970222805038) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 882798991828877354) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 1044953870201847820) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 828755793682972708) (lf 2483101701)) (node (lf 6509830161) (lf 123151745138704) (lf 6509830161) (lf 6509830161)) (node (lf 15906480325) (lf 8265060181606887161914) (lf 15906480325) (lf 15906480325)) (node (lf 8121147507) (lf 1062977062656868447) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 8707755006783841157158) (lf 13624500363)) (node (lf 32439284424723) (lf 7600878297068635340824) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043033) (lf 9150593986731289870426) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566525) (lf 7231952413996934955016) (lf 8389566525) (lf 8389566525))) (node (node (lf 10182728842672787832836) (lf 878304194132918326) (lf 7748524324844804292664) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 8264979100320919928860) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 81370236092436) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 8707610877302113878028) (lf 3522833) (lf 3522833))) (node (node (lf 3959644171) (lf 1117004868713644108) (lf 972892981521170502) (lf 3959644171)) (node (lf 112163408068740) (lf 138546787188782) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726091) (lf 97864320016434) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 7305658332095684329492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 119859854393379) (lf 882808885621522468) (lf 1006706695)) (node (lf 1315106069256880132) (lf 112155286831120) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 981896874993221696) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 8559919828922833928200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758472331) (lf 89620667170844) (lf 7453367404769078444074) (lf 13758472331)) (node (lf 12685041813) (lf 981868287690801176) (lf 12685041813) (lf 12685041813)) (node (lf 1126021967331868826) (lf 14497079391) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 7453367386077380771848) (lf 2105583) (lf 2105583))) (node (node (lf 10268893331) (lf 107214866546746) (lf 1062950674914705464) (lf 10268893331)) (node (lf 35738222026781) (lf 1116978477548503068) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 1062954525352886292) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 7453313345080875483148) (lf 3227941) (lf 3227941))) (node (node (lf 1946378253) (lf 1135024766928781398) (lf 1044946172009840714) (lf 1946378253)) (node (lf 963883583311200390) (lf 136347495825454) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590604) (lf 118760075132988) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342667) (lf 801722105317441556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 10939269136) (lf 1044943972181000228) (lf 1122313)) (node (lf 12416508041) (lf 1135026961187029008) (lf 12416508041) (lf 12416508041)) (node (lf 1089990970752647314) (lf 138546787516480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956185305) (lf 828737101985251336) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9346855575561) (lf 1134996726765027356) (lf 1062942978333311018) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 9298077831044803428376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510190621) (lf 945860934235734024) (lf 6510190621) (lf 6510190621)) (node (lf 8658034785) (lf 8560235080896750436360) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330320810210796666888) (lf 112161125400640) (lf 972892980850081852) (lf 10330320810210796666888)) (node (lf 16980091037) (lf 1134992876326748188) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 129749620351012) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 7748515293456293724172) (lf 3359023) (lf 3359023))) (node (node (lf 846764701413228684) (lf 1135043456478969976) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99739700883462732043010058) (lf 963870381587365942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 107764958265412) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 846758101591228436) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 8707745989688981749780) (lf 155653)) (node (lf 778273) (lf 837753097467133968) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 1135007169977581622) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186217) (lf 1044943978019749958) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 40133315338245) (lf 113260637044752) (lf 1062960569982205988) (lf 40133315338245)) (node (lf 127555698213000) (lf 1135043453861691408) (lf 127555698213000) (lf 127555698213000)) (node (lf 7852417093) (lf 112157702848584) (lf 7852417093) (lf 7852417093)) (node (lf 9445854497302006923448) (lf 945830694041714696) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1224996691971768328) (lf 102259078152238) (lf 972885283597484082) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389238813) (lf 105012488208392) (lf 8389238813) (lf 8389238813)) (node (lf 17249050873) (lf 118756383555592) (lf 17249050873) (lf 17249050873))) (node (node (lf 84122774184073) (lf 119859854393408) (lf 8707908141265799938108) (lf 84122774184073)) (node (lf 516151) (lf 1008906378532012078) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 882810541465698342) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 972886380558991372) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1062968269248233492) (lf 1335431)) (node (lf 1564823) (lf 1008892084880637968) (lf 1564823) (lf 1564823)) (node (lf 59928551710733) (lf 918836583665762362) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 1044950575089516626) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033287691) (lf 819744752580083736) (lf 7231970444888118886438) (lf 5033287691)) (node (lf 1548429) (lf 918817891967942680) (lf 1548429) (lf 1548429)) (node (lf 119311441649815) (lf 1135043453861691464) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 972870987127537672) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 123151745138723) (lf 7748479288848530505784) (lf 14161207443)) (node (lf 16711622839) (lf 1116978477548290076) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 945832893937762316) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 666609718449569804) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 10939662408) (lf 945863681672626244) (lf 6789122479188201341064)) (node (lf 1614019) (lf 117653516058670) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 1062954526829281322) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244349) (lf 1062926485658894348) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 93466273333284) (lf 2483200005)) (node (lf 123156108116120) (lf 100060390408208) (lf 123156108116120) (lf 123156108116120)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 129750157590623) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944059559941) (lf 1008913529116033048) (lf 118758396821542) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 9150404799263056248856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117015867454570648) (lf 1117015860944175200) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153060609606910140) (lf 8707691939896383438856) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537345173) (lf 927841589735833654) (lf 972888582535069752) (lf 10537345173)) (node (lf 103916399648939) (lf 927827290380304412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 8560054939110678544396) (lf 3424537) (lf 3424537))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 1062968272603676742) (lf 14698127515)) (node (lf 47834058006599) (lf 113257214492718) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 891817741928415288) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 7231889370199221420052) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 89620398407696) (lf 1044938474622779428) (lf 4765048839)) (node (lf 56628540203047) (lf 112155286896656) (lf 56628540203047) (lf 56628540203047)) (node (lf 1835214) (lf 113257214492736) (lf 1835214) (lf 1835214)) (node (lf 70926621122665) (lf 6567707497755597504520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 918841536836894748) (lf 7453376411968333201450) (lf 1171471)) (node (lf 12617924756) (lf 918817891968155672) (lf 12617924756) (lf 12617924756)) (node (lf 6510305309) (lf 666607518017028104) (lf 6510305309) (lf 6510305309)) (node (lf 2023663) (lf 882780301540491272) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 8560172059089269456956) (lf 14429642899)) (node (lf 1423205656265465914) (lf 9298077833243826683932) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6778560549) (lf 105015306240036) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 828739305035202572) (lf 3211559) (lf 3211559))) (node (node (lf 4093878293) (lf 1135026965952036954) (lf 1062964968565866578) (lf 4093878293)) (node (lf 40136939708425) (lf 7527109351664846848054) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 909834889686761540) (lf 15906676941) (lf 15906676941)) (node (lf 3457359) (lf 7748461254658811691028) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548871) (lf 3178857) (lf 8560181044298291658772) (lf 548871)) (node (lf 188431) (lf 927825091356721168) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 9150503894947532996662) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 108859436556358) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9740205138888510980100) (lf 119859854393360) (lf 115456506216484) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 702645109048705048) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 565269) (lf 1135020364117164104) (lf 565269) (lf 565269)) (node (lf 8389615707) (lf 74774575611912) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 4832387118) (lf 8707755013380910923826) (lf 3422724115)) (node (lf 35737953558553) (lf 1116976278525575192) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 105012755988492) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 666609713080860684) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 13087146048) (lf 7748524331441874059332) (lf 119307280507017)) (node (lf 35738222010401) (lf 102258876825646) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 1044940128051331110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 972888579582279692) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1062930883705405460) (lf 1597579)) (node (lf 2214830097) (lf 100059182383120) (lf 2214830097) (lf 2214830097)) (node (lf 7315496973) (lf 1116994970222854202) (lf 7315496973) (lf 7315496973)) (node (lf 68727597867123) (lf 115456506323026) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 83567178965016) (lf 7748515307749944885286) (lf 9597722763)) (node (lf 25841409253391) (lf 83570400280600) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 9298167931624653324364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615725) (lf 7231925392399170682888) (lf 8389615725) (lf 8389615725))) (node (node (lf 7748434236364146507923) (lf 13087146030) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 7527091322972686172188) (lf 16711622809) (lf 16711622809)) (node (lf 876611) (lf 1062926485121654796) (lf 876611) (lf 876611)) (node (lf 3244301) (lf 945832893064970252) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161560200) (lf 138551552344136) (lf 8707908145663846449220) (lf 7969822190145161560200)) (node (lf 1613893) (lf 138546787123246) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 891794094777729044) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 846777889042399268) (lf 10000343173)) (node (lf 352291) (lf 102258876825616) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 113254932742208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130775) (lf 6567671468958578475016) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000833945388945089052676) (lf 1116999920173121560) (lf 801734199945347114) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 7527109335172172431384) (lf 16308953267) (lf 16308953267)) (node (lf 6107521051) (lf 105012488036360) (lf 6107521051) (lf 6107521051)) (node (lf 1056879) (lf 7453331357280361742344) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 8707809059874974351416) (lf 1237015)) (node (lf 138001260109995) (lf 85769423683612) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 909832138022010900) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 7453286323483111211020) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 1135020366734786638) (lf 1062958371496099910) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1135024762163740718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722712141) (lf 122610043519032) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424585) (lf 8707628896098669903892) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 107212852920336) (lf 945863679390810148) (lf 13355786375)) (node (lf 12282290311) (lf 138546787188752) (lf 12282290311) (lf 12282290311)) (node (lf 5839151123) (lf 1117010363385823296) (lf 5839151123) (lf 5839151123)) (node (lf 13872528070710259515496) (lf 7305577260705321746440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 972888581595545642) (lf 5301739535)) (node (lf 31339772698647) (lf 1116976278525247512) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389353549) (lf 860288693024784392) (lf 8389353549) (lf 8389353549)) (node (lf 9445859000902036996286) (lf 8707754990291166740488) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7896026202252887867526) (lf 1116994973108994106) (lf 972886383780216892) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 981870488190664732) (lf 12685107357) (lf 12685107357)) (node (lf 129757943210180) (lf 107758515421220) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326247) (lf 7748479264659274694668) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186389) (lf 1135030262339436640) (lf 1062977063193772136) (lf 103914386186389)) (node (lf 1477237857281687560) (lf 927841584031465526) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211051) (lf 118760410701892) (lf 7584211051) (lf 7584211051)) (node (lf 3424599) (lf 828743703081713684) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 972888580119150612) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1116976278524854288) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 9298140897932261146678) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255348851) (lf 118760812568650) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268778631) (lf 13087146000) (lf 1062977062656868388) (lf 10268778631)) (node (lf 15772115115) (lf 8264843990133075312664) (lf 15772115115) (lf 15772115115)) (node (lf 65426780905495) (lf 119854284357704) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 8560036922513145774088) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 112155286855726) (lf 945853786067976242) (lf 5570256915)) (node (lf 1405158271937331224) (lf 837755296490569756) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 860285394758287372) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 6936642381429482881036) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394325) (lf 138551552344128) (lf 891820486144081988) (lf 119307817394325)) (node (lf 96718788228421268288241696) (lf 963872580610506798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 860285396771553322) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211577) (lf 972892977628856332) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1089541) (lf 3449251) (lf 118758396182564) (lf 1089541)) (node (lf 4362346521) (lf 112155286683664) (lf 4362346521) (lf 4362346521)) (node (lf 13758980237) (lf 102262098165818) (lf 13758980237) (lf 13758980237)) (node (lf 8121131109) (lf 14497079412) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 107212584845336) (lf 882796794214907942) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 819738699360550936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067565) (lf 8707664918298619166728) (lf 8658067565) (lf 8658067565))) (node (node (lf 1946329107) (lf 138546787147822) (lf 8560172056890246201400) (lf 1946329107)) (node (lf 33539064422427) (lf 9297978754052024352796) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 105012756643852) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 76973598867468) (lf 3440913) (lf 3440913))) (node (node (lf 3959660571) (lf 1008918479804039244) (lf 8560199086184591867974) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 123151745351726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181262891) (lf 118760075051058) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 1062930883167944724) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 13086818339) (lf 1044936275599491108) (lf 13221666949)) (node (lf 1466531) (lf 102262098051088) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 136347495497792) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7305541231908302716936) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474236461060) (lf 107212853067804) (lf 7231970447087142141994) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 83567716073496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 108864469721158) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 8707709954294892953608) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 1135007172595253302) (lf 118759604781112) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 981870486714122268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 118757188689940) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 6936804511016068513804) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 117658683834454) (lf 1062968272872112202) (lf 15944730714125)) (node (lf 118211393151111) (lf 123152819290158) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 882810542942093372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 972875385979420692) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 107214597963792) (lf 107759924707364) (lf 13355901063)) (node (lf 1515687) (lf 1135019264605519888) (lf 1515687) (lf 1515687)) (node (lf 1089990970954113218) (lf 1117015860944044096) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 8559955857719852957704) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892706443) (lf 85769423708188) (lf 1062968270724628522) (lf 13892706443)) (node (lf 65424633258007) (lf 8265060162915189489688) (lf 65424633258007) (lf 65424633258007)) (node (lf 1024097) (lf 891817738707189768) (lf 1024097) (lf 1024097)) (node (lf 8658067553) (lf 8707773004689676255240) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143619751945) (lf 10939334720) (lf 972888582803505212) (lf 18143619751945)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 115461539381284) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 846753703544717324) (lf 3260715) (lf 3260715))) (node (node (lf 6936696433977169445004) (lf 138549404860528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829174317131) (lf 1116992771199598646) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 1062957271447273535) (lf 7449960527) (lf 7449960527)) (node (lf 3277149) (lf 972880883537641492) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 8560235087493820203028) (lf 1335429)) (node (lf 1269903) (lf 85766202163216) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 1116992771199991862) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 1062960569982378058) (lf 8255332403) (lf 8255332403))) (node (node (lf 1006739467) (lf 138546787147792) (lf 7305676356389798494246) (lf 1006739467)) (node (lf 1400973) (lf 819738698689396760) (lf 1400973) (lf 1400973)) (node (lf 119311441748167) (lf 1117015860944044104) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 6936741458422261956616) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 113262784528430) (lf 1062947376379822130) (lf 10403094675)) (node (lf 1515703) (lf 927827290380156956) (lf 1515703) (lf 1515703)) (node (lf 17248821465) (lf 891817738975625228) (lf 17248821465) (lf 17248821465)) (node (lf 3318163) (lf 7748299120674179547148) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 117660831105096) (lf 909834884653596740) (lf 101715631349897)) (node (lf 565315) (lf 1135009369000722478) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 891817740988891178) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391803) (lf 1062968268711362572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 846770192460890148) (lf 4630585349)) (node (lf 6510092321) (lf 7516569616) (lf 6510092321) (lf 6510092321)) (node (lf 13758931085) (lf 918836586081779770) (lf 13758931085) (lf 13758931085)) (node (lf 8121147479) (lf 127551134302271) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 963859940656201752) (lf 891803993469665318) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 7896026202248525037592) (lf 63225878470707) (lf 63225878470707)) (node (lf 136904298930329) (lf 9298167939321234718810) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389500989) (lf 7305739390291907379208) (lf 8389500989) (lf 8389500989))) (node (node (lf 86321931657363) (lf 100066497396790) (lf 972886383511781432) (lf 86321931657363)) (node (lf 67623924949019) (lf 837755300114546716) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925351) (lf 860278798225293332) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 747674511742386188) (lf 3391763) (lf 3391763))) (node (node (lf 6107389979) (lf 1117004870861127756) (lf 8560235114981610897478) (lf 6107389979)) (node (lf 1026932878448541828) (lf 1008918473160097838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 105015306780722) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 7748380189865518874644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 123158389325859) (lf 891816085010481188) (lf 1543577607)) (node (lf 1315106069256880132) (lf 123151745286160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 1008918473160097856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 107212853215260) (lf 972885283060613162) (lf 10537246853)) (node (lf 12685090965) (lf 1008889885857677336) (lf 12685090965) (lf 12685090965)) (node (lf 1126021967331803290) (lf 12818743391) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 7748515291257270468616) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 918841538850160698) (lf 7305793462074738245692) (lf 10268893319)) (node (lf 68723839311931) (lf 1134992876326420508) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 7748461250260765179916) (lf 3260709) (lf 3260709))) (node (node (lf 18143888187405) (lf 1008926176385433690) (lf 1062960570519355466) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 138546787516462) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314358860) (lf 1044940129527726140) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375437) (lf 6936804515414115024916) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13745036271623) (lf 13086752784) (lf 1062958370958917668) (lf 13745036271623)) (node (lf 15637733513) (lf 123152819290128) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056095482002) (lf 1135043453861691456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956054201) (lf 846751500763168776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143082815497) (lf 1134992876326379548) (lf 7231952437086679138354) (lf 18143082815497)) (node (lf 100617327796375) (lf 927825093638864920) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402653) (lf 118760074706952) (lf 8389402653) (lf 8389402653)) (node (lf 8658034753) (lf 8707809033486695284744) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345598996) (lf 112163272884288) (lf 8560235109484052758588) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 9298275991627431346204) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 129755190755364) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 972885281047347212) (lf 3408175) (lf 3408175))) (node (node (lf 846763051944411276) (lf 1135043458626453624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291179273090748661770) (lf 981884780365283382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 107759924928580) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 7305793440084505690132) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 882786898610257940) (lf 286725)) (node (lf 221207) (lf 83567178874896) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 7896125297933001785398) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 1062958376529264710) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 40133852209157) (lf 113262784528400) (lf 111058459639844) (lf 40133852209157)) (node (lf 1400875) (lf 702645107840745496) (lf 1400875) (lf 1400875)) (node (lf 5570600981) (lf 1117004865827602504) (lf 5570600981) (lf 5570600981)) (node (lf 1153058409375531192) (lf 118756382900232) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1204243) (lf 107214866432046) (lf 8560172053591711318066) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1008889886931681304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438240419868) (lf 74774576095240) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 17249050849) (lf 8707908112678497615880) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462613) (lf 123156241842240) (lf 1044938475428446268) (lf 101715094462613)) (node (lf 516143) (lf 100063074762798) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 882796792805621798) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 8560181039900245147660) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597575) (lf 3482023) (lf 118757188861972) (lf 1597575)) (node (lf 1564815) (lf 85769423388688) (lf 1564815) (lf 1564815)) (node (lf 7315497029) (lf 927843783054721082) (lf 7315497029) (lf 7315497029)) (node (lf 16846315699) (lf 1062964973599031378) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 878301993096364056) (lf 972880884745601062) (lf 2885902347)) (node (lf 1941693) (lf 927825091356901400) (lf 1941693) (lf 1941693)) (node (lf 135804116164807) (lf 8265105227498765598796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 8560054936911655288840) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 123156241842222) (lf 972880885953560632) (lf 12013756563)) (node (lf 136901614297241) (lf 1134992876326207516) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 118760074739724) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 828739301008506892) (lf 3293449) (lf 3293449))) (node (node (lf 7969822190145161576596) (lf 13087146056) (lf 1044953873959944260) (lf 7969822190145161576596)) (node (lf 1630403) (lf 123151745286190) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 105014769909802) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 828743699055018004) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 846774590507466788) (lf 4630683653)) (node (lf 1335331) (lf 918834384642424848) (lf 1335331) (lf 1335331)) (node (lf 43435743043599) (lf 1135009369001164858) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 42332338626565) (lf 89620399128600) (lf 1062940779310055462) (lf 42332338626565)) (node (lf 92487031319406406267060242) (lf 9297978751853001097240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136354476007576) (lf 1135030259722092640) (lf 136354476007576) (lf 136354476007576)) (node (lf 139105000063164) (lf 828737106011947016) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10268876933) (lf 927848737836482614) (lf 8707773031077955321912) (lf 10268876933)) (node (lf 103916399648923) (lf 963856087936139292) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 8707628891700623392780) (lf 3490073) (lf 3490073))) (node (node (lf 12550627475) (lf 113260637323342) (lf 118760544305222) (lf 12550627475)) (node (lf 56630687899719) (lf 1117005965339246638) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 909832140437930040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 83567380201488) (lf 1062952873400696868) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 113254932742160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1835212) (lf 1117005965339246656) (lf 1835212) (lf 1835212)) (node (lf 70926621122617) (lf 6789068426640514777096) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1140973579) (lf 927831143905607708) (lf 7748524317148222898218) (lf 1140973579)) (node (lf 12617973908) (lf 963853888912949272) (lf 12617973908) (lf 12617973908)) (node (lf 745549) (lf 105012487553032) (lf 745549) (lf 745549)) (node (lf 2023615) (lf 7453376393276635529224) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 1008913531397734458) (lf 8707746011679214305340) (lf 12282159239)) (node (lf 1423205656064114716) (lf 927827292662120476) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906709733) (lf 105015708942372) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 7231970430594467725324) (lf 3227943) (lf 3227943))) (node (node (lf 4093878285) (lf 123156241973344) (lf 1062977069904658536) (lf 4093878285)) (node (lf 57729259986953) (lf 9150422830154240180278) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484301) (lf 909834883244310596) (lf 16980484301) (lf 16980484301)) (node (lf 3490127) (lf 972878684514353172) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 8707754996888236507156) (lf 155659)) (node (lf 778255) (lf 981868287690473488) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 9298077847537477845046) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 945866985240674378) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9740205143286557491204) (lf 123156241842192) (lf 127557845188644) (lf 9740205143286557491204)) (node (lf 10994736874783047434250) (lf 702645109585575960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 958485) (lf 117655261069384) (lf 958485) (lf 958485)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 13086818350) (lf 891810590539431986) (lf 5570207763)) (node (lf 66524816023607) (lf 1134990677303492632) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007063) (lf 136350381572160) (lf 972886384317087812) (lf 119309428007063)) (node (lf 70922862567481) (lf 102259413696558) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 1062954526560845862) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 8560199054298754662412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3252619) (lf 828753594659684388) (lf 1335443)) (node (lf 4362346525) (lf 102258474074128) (lf 4362346525) (lf 4362346525)) (node (lf 12249124496039062568972) (lf 1135009369000771642) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121131123) (lf 127557845901416) (lf 8121131123) (lf 8121131123))) (node (node (lf 10403029131) (lf 89620398735384) (lf 972885282792177702) (lf 10403029131)) (node (lf 61026049810471) (lf 1116976278525034520) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 1117004865827897420) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019261) (lf 7453286321284087955464) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1220629) (lf 136352529055790) (lf 7453367412465659838520) (lf 1220629)) (node (lf 16711622809) (lf 8264961085922410414108) (lf 16711622809) (lf 16711622809)) (node (lf 942115) (lf 1062954524816015372) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 118756651335692) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 927853686511222860) (lf 1044942873474957380) (lf 1269787)) (node (lf 5167980613) (lf 112155286896686) (lf 5167980613) (lf 5167980613)) (node (lf 7315742763) (lf 891817741525762098) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 945837291111481364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 13086515216) (lf 882806686598234148) (lf 13221568645)) (node (lf 417827) (lf 102259413696528) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 119852807815232) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 6789032397843495747592) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797105876965343236) (lf 1134996726496591896) (lf 7231952432688632627242) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 837753101091291160) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 105014769737770) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 7748479262460251439112) (lf 1007727) (lf 1007727))) (node (node (lf 1677910035) (lf 100066497790006) (lf 945857084602859576) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 1116978477548437532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 909808494965243924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 972875385442549772) (lf 3440927) (lf 3440927))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 8707809069770579001418) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 119854284357678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930661) (lf 1044940129259290680) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490121) (lf 765693308298412052) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 4496670736) (lf 118760409694244) (lf 11208351879)) (node (lf 15503646887) (lf 981896874993221648) (lf 15503646887) (lf 15503646887)) (node (lf 63227757748243) (lf 1117012562409111616) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515448) (lf 7453151213295266594824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154239499) (lf 1008895937198424092) (lf 8560199070791429079082) (lf 3154239499)) (node (lf 65424767508519) (lf 1134990677303164952) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107537437) (lf 860290892048072712) (lf 6107537437) (lf 6107537437)) (node (lf 2105473) (lf 891787500795248648) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 1116999922454822970) (lf 8560181066288524214332) (lf 1253401)) (node (lf 16980091067) (lf 9150566931048665137180) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 108864469516324) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 972880883000770572) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 1135030264486920288) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281671176) (lf 981884780365217846) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584211047) (lf 118760409915460) (lf 7584211047) (lf 7584211047)) (node (lf 3473751) (lf 7231970434992514236436) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 8707773011286746021908) (lf 1106053)) (node (lf 1319055) (lf 1134990677302771728) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1008906379606097974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1044946177043005514) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268778629) (lf 136350381572112) (lf 127551134302244) (lf 10268778629)) (node (lf 15771984011) (lf 702645112269930520) (lf 15771984011) (lf 15771984011)) (node (lf 12617996332616565440534) (lf 1117012562409111624) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599027) (lf 8707610875103090622472) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 112163272884270) (lf 118759202127922) (lf 5570453523)) (node (lf 1405189058732695606) (lf 85766202310684) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 860288693293219852) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 101715094446217) (lf 112161125400648) (lf 972888583340376132) (lf 101715094446217)) (node (lf 11806492703664705601568) (lf 1008908577555300398) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129454227529) (lf 860288695306485802) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 8707809035685718540300) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3506553) (lf 1062940778772611108) (lf 872488965)) (node (lf 6509830169) (lf 113254932529168) (lf 6509830169) (lf 6509830169)) (node (lf 112713566560397) (lf 1116994970222919738) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936103172250681444) (lf 14496464991) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476885643) (lf 918823944382414872) (lf 7748524314949199642662) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 819738699897421848) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930391) (lf 1117005965339525198) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566573) (lf 801715508247674888) (lf 8389566573) (lf 8389566573))) (node (node (lf 1946361877) (lf 138551552344110) (lf 8707746009480191049784) (lf 1946361877)) (node (lf 67624059232283) (lf 837755297430192156) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990885) (lf 76973599350796) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 7231871351402665394188) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 112161125695564) (lf 8707773038774536716358) (lf 6107144219)) (node (lf 125907840311429) (lf 7516782638) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960235) (lf 1044940128856637490) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 81371645378580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 112163272884259) (lf 1062950674377408548) (lf 882786900221427845)) (node (lf 160531180961796) (lf 1135009369000722448) (lf 160531180961796) (lf 160531180961796)) (node (lf 13893165199) (lf 138546787188800) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 7453115184498247565320) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 878301993364799516) (lf 7453331375972059414570) (lf 10537246859)) (node (lf 12685090995) (lf 918817891968090136) (lf 12685090995) (lf 12685090995)) (node (lf 1126021967331868874) (lf 111063492976714) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 846751504521461768) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 1135014320695902262) (lf 8707908139066776682552) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1008892084880998428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1044940126843371540) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7231952416195958210572) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 117660831318102) (lf 118760812740682) (lf 33537051025429)) (node (lf 127008023044231) (lf 1117015860944044078) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429734148749317144652) (lf 891817742196850748) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260747) (lf 8560090972305744085012) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 102265520603152) (lf 945864778902454308) (lf 13356032135)) (node (lf 1368201) (lf 1117005965339246608) (lf 1368201) (lf 1368201)) (node (lf 981902380672499858) (lf 1135030259721961536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775456473) (lf 8707529810309797806088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706439) (lf 107212853608476) (lf 118758665257002) (lf 13892706439)) (node (lf 65424633159703) (lf 918817894384107544) (lf 65424633159703) (lf 65424633159703)) (node (lf 794653) (lf 909832137216704520) (lf 794653) (lf 794653)) (node (lf 8658067521) (lf 909801899304763400) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759285257) (lf 4832387136) (lf 8560199080687033729084) (lf 31337759285257)) (node (lf 1548445) (lf 9298167905236374257692) (lf 1548445) (lf 1548445)) (node (lf 7986798631) (lf 14497079332) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 138546787516483) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 43435877294091) (lf 1135007169977516086) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449960495) (lf 1062957277017636932) (lf 7449960495) (lf 7449960495)) (node (lf 3318163) (lf 8560136008302017871892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8707809040083765051412) (lf 1597573)) (node (lf 1564827) (lf 85766739034128) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 1135007169977909302) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 111063493148746) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812045835) (lf 138551552344080) (lf 8707664934791293583398) (lf 1812045835)) (node (lf 1941675) (lf 837753097467314200) (lf 1941675) (lf 1941675)) (node (lf 135804250415315) (lf 1135030259721961544) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 7231889363602151653384) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 117660831105070) (lf 7231970454783723536440) (lf 12013707411)) (node (lf 12416639129) (lf 963856087935991836) (lf 12416639129) (lf 12416639129)) (node (lf 15101272225) (lf 909832137485139980) (lf 15101272225) (lf 15101272225)) (node (lf 3326211) (lf 972858892767887372) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394313) (lf 119859854393416) (lf 972892981386952772) (lf 119307817394313)) (node (lf 581699) (lf 4832362542) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 909832139498405930) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473723) (lf 118756651991052) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 882798990016725028) (lf 1409392645)) (node (lf 10805813401) (lf 136347495284752) (lf 10805813401) (lf 10805813401)) (node (lf 15906480269) (lf 9150503897146556252218) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 127556167565416) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 963877532842246168) (lf 8560199068592405823526) (lf 1155085)) (node (lf 11289668611578869858322) (lf 8043600154838469885976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136354476007638) (lf 1117012562409291866) (lf 136354476007638) (lf 136354476007638)) (node (lf 140754468946156) (lf 7453313342881852227592) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10268876947) (lf 107214598045750) (lf 8560181064089500958776) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 860280997248581652) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7231889365801174908940) (lf 3277077) (lf 3277077))) (node (node (lf 10537361555) (lf 1135019267223158860) (lf 8707809067571555745862) (lf 10537361555)) (node (lf 125357547602052) (lf 112157702848558) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 97864320278578) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 972868788909555732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 10939662403) (lf 909830483788398628) (lf 2617319431)) (node (lf 1315106069256880132) (lf 7516717072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101190349) (lf 112157702848576) (lf 15101190349) (lf 15101190349)) (node (lf 66528440393833) (lf 630578722407284744) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112710479093893) (lf 89620667236380) (lf 8560172049193664806954) (lf 112710479093893)) (node (lf 103366442500244) (lf 83570400428056) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956382669815962) (lf 860264503768612872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 972885280778911752) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 927843788759089210) (lf 7453367414664683094076) (lf 12282175639)) (node (lf 68723570860061) (lf 8265060165114212745244) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 105013293514772) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 972878683977482252) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477261) (lf 119857707090010) (lf 118761349611602) (lf 33537319477261)) (node (lf 1035945575395639430) (lf 1135043453861691438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484331) (lf 105015977869372) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 7231952420594004721684) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133315338247) (lf 13086818320) (lf 108859436351524) (lf 40133315338247)) (node (lf 1515657) (lf 1135030259721961488) (lf 1515657) (lf 1515657)) (node (lf 680005) (lf 927853678659469384) (lf 680005) (lf 680005)) (node (lf 1153058410315186360) (lf 882780298319003656) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224988445433233416) (lf 1135014318951071772) (lf 972878686527619122) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 9150512885654113337368) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024077) (lf 1044940126038065160) (lf 1024077) (lf 1024077)) (node (lf 8657969249) (lf 945830696323792904) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428896601853558792) (lf 113260637044800) (lf 1044953873423073340) (lf 10330428896601853558792)) (node (lf 1564735) (lf 100059853537326) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 12818743332) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 8560172032700990390284) (lf 3457327) (lf 3457327))) (node (node (lf 846764701413179532) (lf 702645106632753168) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291233316286277107722) (lf 1008906378532159542) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 909835989198389318) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 7748515297854340235284) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a460588412a51b1a6c362528b8be6183a93fc0b1082949f61be86c6a4ef1ecc3ffc8010ffd455611e8398877b1a540de833e83ff01541de41fd83fa084c0ff43bb8a620eec2ed425d8ab209728a5c57900ca0f3a87fd1fb103302343e1c7590e4b20f439247178096038a003c00722a215a4387d277226514be20f9290800f001c76090530e1e14bc8a28551251a15ac8a991fb0eb61c5c40c925b251a15ac8a986b722a91a1e22284628d071a1c36c86828e1f00ec829452f8a5e14e429a870f073a0e7c899913d0862113c209470f8a5e001c76085510a7214d493b913320a610c420991fb0eae1c3c3e1927f089e0f9c89e47d1a3f61dbe2ec87638e3a1d6a297d1552516001c76080b11ebe00dc05d90d122aa15442b5905322a616bc8fd875b0e2e20641a2c6b7085a176a003d1550a7614e429b85331b96001c010802901360d14294852b0a5e185c30c914b21fe414c3e89145017602c48688f5f008249f43ab870f0ec61dbc14882770662428c16a82e904d6019489e83df0952129c18347d1800e4a4c3e89132a5270eb4946d28d25254a563c587b8a527163c2b6529185523d7a947c42922650d161a29153251b45542b5928b891644ca1a2c34520a54a2635c85da9fcf14e429983dc868b1724003858f0ada1f441a243bb902e20ec4014345a28a4a1c00380b11ebe010405d90d10b5e163c2e4856d0492008400c85510a7214cc2ba91fb0eae1c3c4018531073e44f41ee84070775001e8aa8007091e3f9a003c0070a7614e48aa9053068a44cc0278033020e09242a88535023e43fc30c82590eae1c3c3c282c506624a2414c90d0a513414c1249155000e14ec29c83452266013c019811f21fe18642a8856b22a609643ab870f0242452c40183a30b5e14c42ba928784ee428a12cc24904b149d6124804104bd481e2d685d6868b45541a2804d24e90d1600391550a7614e401984911fce1214090914a84b716bc2eb400784b6414c0208f5f068a454c00382a5224d0d162b59053009244ca003c34521a2096c036913d0ae601ac85180590046414c2d78003049645542a8853b0a6e09643ab870f0ec61dbc3c2826b0522001c174833105aa43fa1a2c25b00d6428c125855120a60124899856b22a60d1412c4dcd876a176c3dec7bd0e3b20bc40c425b8e3a414c03590a30496154412d471d80460164036913d1b9a44cc2b591530eae1c3c401876f0ec601ac851824b0ae60e7c00b91550aa214ec29c85370a6a372c13582e90e3a43442d785310c3243fc16a8331052202840558f5f228a10dc0718415240e0ddc35383549b9b1d5c38787c30ae60e7c8aa85390a6e0f8c1e78493090a11e48a5471d80da44f42b987570e1e01643af871d0f7e1f0c1cf8551068a454c2b582a30bca44cc7af83e3079a0ed4222841f0bba45121a2c5350a7601b489e857300d6428c3ab870f04960a643ad87170f4a200c1cf80170b1e154429c85c90ada0d1429885ad228a10c41dd4345866201a40338023002e45546e58dcd0c3243fc1a2834b224e0b9c11486b906ce06440e9814aa50b1efc38e92838ebe47ea940c05101c549fe222844f227a15cc03083cca4fb15448fd527b8cb205ac182526f815e49ba93cc75723f549de2459154a4eb12447f3523d85063b023e8c56b22a616b41d091550aa214dc04d802d005248f47af84250d6e496c40b870f0fa20ffc26484cb08f6452a91ec02d003248f2939c7d110761d5a938c043049a159412d526f80420064056809924db06440c28228a4d7158c12f52698cb205ac258473f8eba207c39f52678fa220ec395526580a60ef2931c67324c31d1c4008836a4bf1a6c26d525d8b4a496633b867b0dd917761d492588bb3177429185d8a4b716b421085daa4b3171405d8412a4af149c2ce5255823a046c114524b8b3e492c3b151f18876491a364c1eb03de035c114811b23e11b1e36386d70d9147c612880e3006607ac0f791f08edb057c18f81a48e431c843b652538ed61f1e3fb87c6a46b48d43b752518daa183c420924f90862082926c83b0fa10f061d283c08f171c3c3e14007800e00143c5524b90762032924c2a9212141062d785ad2081491e1d283baa48b20ec3b752438d7a176a91fc5af247d1e6618c87210f3149062d785ad21b5203e2b983cc8e271c4c407478b8666186416247198e321e2a3e2c7130f891e1e22f84c68ecb1d9441e8786a47f205c2ed523d887a0eea91dc3fd0fb21dda911c03d007600dc01a9223244a3caa91cc5db246f1f4491ac83b102d48ce379860ea46320f43b2522f8ad248b61d2843d077948ae1d2843b07791f6638e87d8a4531be433752279f56413c16e905aa44b0e941df52239e5615a4798522190761d8a3c4c789243f20bc3b9521d8ffa486e4138736a43305940b48032a42f059c0b18032a42b05740ad8032a4271a6c0e284daa42303ac081439787020e5a907c0b305314836899847f2295482e10a821b03f548262118429225d481e0e081c508294816215915ea4070944013854104e5480610b821d03f547fe245847f229d47f621384291ee53bae1f183e91dd547ee124825aa3f31b7436b829306a947de23589b0a3eb1b7436b81c306a547ce03791f180e608a2786d1f123e600dc01d8f0ca3e747c473080411c8d47c601c803f008a39228f7c23d0729) (ReplayFast.packedGroup 6 0xfb61e283eca5971ffc41452c79096040a962c7df0e654ac62fd82b6a54b088c0d552a1a43a040a3bcc7790ea549ae0a9817ca47720143fc52118e3e1fe28f7c06700d208a287fc71b0ea137361088808909b0404306884b8e7620aa424c0ed0205190e1c486428d9301443644847849a4b72169c38b05a521161ce8dcc9087092c962483f87ce4b2a41ec03b21fd0d162ad8344907702ac91d4835870e4b1a417c381256120b61ce92a0904f16d4952480f873e203a400c04524d51fde2b191fa84bb092412e42bf849e0afa12bc24904ad0e661c08398856b0e1c15a4291849a0a42147c24d051d10061d084008fcf08e490843c9873e0f221e7c39f079d0bee1c282fa84d7092c1354269849609a2133c24b04cd0ade1c382b685630e1c15843fd87420ff2159c38705650a36126828c858f093c16342c5849e0b12160c24f05811ede1c091ee872b0e041ca439387020e4a1c8c38107210ed61ce83b487970e7c1e543cd873e0f321e8c39f07a1112628784488e971edc3a547b58f6e1ed23c1c7b70f051cee3db873a84232004108474990021d223e7c8010fcd1ce640087388f5320043e7474790021d1a00ac7a900291d863d487608e631ea439847298f521ca23c6c7a90f191c6e3fb871a8e5f1fdc3974825904e20923f2c8270fc91dfe413877e8fdb20d43f647cd906a1f3208cc83f02311e7641f879c900b210c402471f90861c7a3f5c8430fd51f7e42187de8f37210c3cd478f90861e3a40fc81f10591fd640f87f48f4f207c3d34797903e1e5a3eac82f0fa91e9641787a48e5b20bc3964795907a1e523aac83b0ea91c3641d870c8dab212436a4841909a1b52405c8450da9202642586d4900f211c36a480590821b52298c8070a61200e40285308eab200c2984753901614c23a8c8090a6108463a982108e9f1d44108474b8eaa084239ec74f04211c7e3a5821082331cf408c40158e3e005238dc71b00291c5638a80148e231c4400a470d8e1a005212fc2490ab6097a1a1c38306850cfe1c1833e86830e0c1a044998a1a126224bc50d092d126e286849a889b143c226444b8a1e112a1fdc3a107f50ffe1d083fe87f30e841fc52e987124ba21dfc3a5077d497e289925ea577145495d52e184a64b82968c38925a14b661d592d8a2ab1c0c8aa52b98b6a4ae2951c629254549fe1d4927ea5eb157c93a43bd87060ef2948c3a92521452e1cf914a83ff0e940ff5265874a4992915c569245548b6029922ca5e715a491252ef80aa491a22ec51708b9135e28984d687730e941dc44178752105a181c38b06050c1e1c5830686130e2c1844475875611d21abc38906ad0d461c48350869f0e241a7427384a209ca907c253241d11f61d5847c88ef0eac23b43df874e0f7a25ac515096912ce28a84b289631454258430187160c02182c38b06090b5612a82d48533094c14c43dd874e0f721ecc3a707b10f6e1d383da88270ea420944158752105223dc3ab08f512b628a84ac895f145425745218a22148226fc51309bd136e28984da89b3144c26c44dd8a2613721f0c3a707c149ee19392eea4d31454934522f871649ea860c053245d3ef63fd8745906a1d123a6c74d04213ee67de90c48fe320043f84791906a1e422c4cfb9218116062c485810cfd0f8603b858b07c14bc612a869d0d2e0b52977c38b0c9e057c18251f9839647e2976d2ed0912121480052eda03612448cf52eb8d361b0a23cc3ab08f13ef685784911f7d3ee67dc8fbd092242b27dcc489090a3ee2974c69d06a1146e284851a877f013c1df52e78716057c1804833906a20ca971d2e325cb07940f38e46a5c739a40f18e5088f318a423c50c19f86430424390b488f304ac23c52e1875217142a7435387120d4a96fc2130436069296ec5af014214c4147880b0ef31ea43bc52dba5aa08fc10d81f8a5b3048423d52d7a11211fc83745858b12161437642c3849e0b0a96ac23f03494b4e1d5812108f14b4634e8352a59f31845b1835b187d4b361d58478a59715cc030859f1027023c40987278fee1c9a964c3a70afe0f72927c60f0ef7493c3bd52c781d60ada962c5770c360bcc298826b0e42202a1aac38906a94b0e1c4869d06a94b060e181faa57f155c2cf52bd849a02841484f919f22469c1f3918e9f230fa41f291c29ef33de47c8841b1f013e462108f799f22109c7bc52bb82c212c291dc3a10b6a48ec95cc24d01560a423dfc7f70f7d4ade109821b03551d063fb8740a56b109c2148e5c8ee7123c2418efe8d5314d429b86a88e6f14343ef87e51086209c39987ef0202080424d464384761bfc28485f3070e03ac19887f90ffa210c413874b0ef6210439b882525660adc08081030c1a183c143857500be028401b85af0aa60a443bb87730fee20bc38d88070ece0054298826b02aa190c10886d5035e1a241aa52b38be60e1c07582b4a5631bdc1ca46c981c2035c364806f00654abe2ad92ad807647ea944c55b25114aae2af85af049a028493a828f255349143ab52a7a52e1c1437652a581560a3a3c2c83b0f0906b60d685630abe46c20d6d0730ab641d20d4c1a9042a06b2951c12b08f90be61c282f88e4b1c943dd515587024552950c03d07690b4e019921705a60c1294fc7ab253b210c3bd529b82c206aa94cc60f249e1f7a94bc6990d2e153a949c5bd0c01)) (q (ReplayFast.packedGroup 6 0x521e2438d5699bb33746f98d791c7209dc67f8d8d1c0a0f94a4354898142033a66eccdd29125244a49c27719e15246a4682771a01523e13b8cf6a91b01246c6827719ea0f8c8fd875f0f7e109c1da5463a8c61d4aa45c27719e9522666e827719cd33766c68cdca50b4a141da5487809247ec3af87bf084e20b2962c03d07ce1d7c3df882d085610742b983e700c21d5c3af87590f161c9c389880f011e02342ce823301da180c962548580761d5c12e5483871250862e280bb053133761c4837f1bf6382c66e8d7f1c860e7402483e928fa369ca40882d0856107469a8e1f01625082a40c7c128ff1d8412e547d8ae6018412785af23f61d5c3af87590f161d543938713101e0f3c30f861d0c36023c2ce859f0be24fbc37c87f1101151ee01d825ca8f334441dc838b0a6609cc00b9246a7334e642cf5477a6ba1672a3ac5af0ea951ce13c8d10a8e316d41fe546f95f251aea358c0ca8db14f4209546b861a0c4463054539a3a078c6a4535f84e614fc16a527f8ab24d7c12e4dcb8a1e03cc10847118f8a1c42501ca03061e281a6c8c5631c7d363e38d875e9b1b0e2c6c4c58b00ee09ca6c2cdcb1c6a19a47174d83804209ca6b0c5bb24fd34f62af91fb0ec6496a688cd911b0a3584a358d11008236343ab875f0eb64934397871d1a7a106421d84311b1e36242af8d8324b648ae05193d501a534f66c88d8528a64bbc69e4d8d9ac251ac688804128a634f46c88d8500aa4bd46c7922b04ba3632a35d4531a7a36446c29469887a4bbaa33c09928cb00840714d9189163642a31c76123f5518640e945f8ec20962a2ec56903fd516e05194598ebe1cbc0695457889e1772a2ac5730791514e2478d90a8a301b41ef544f815616d41ff544d8146034aa25c01b0052038aa24c75d288f207c31b54458716510e5bf8311154151060368098a87f15a41dc543d87120e2ca1dc12b0c520b52a1cc5bb0bd150de2b49435809e0f02a13c05525e5360e2d794271b0550ce38e85d4a863095ca17d423019d50b622083c08f13000c00282910f120b12a15c28105c12fce63c831117e550a605080d2a84f0e242d385ad053202ec6c4542586664af62d792bca8471cb43ad54218b8a0a62a0fc3e70ae601841e7541d8dba1b9c33f541b87c615cc95f5419893a4b4aa0bc57f07bd50562b483bea82717cc306541187061a3c402540f8e024c9e11c9326a81b1ed442046238c4e188aa05c24302c2148436c84b2a81318f4336536581e64d92a03c08f280b1f0c8fd5403839e1a9c26d54018e121a029ffc70927e94ff69838398a7f706d49fcc68f067d4b0e1b992c2a7ef1c1c2f383730d894fd61208520a7e71c0c9f8c23b0a354fbe0a9863d09314fb63b08752a7d70ae417253e9a42e00cc1658304a7cf0b3c1a953e58be218329f1c1e503ce3c7a9f0c16b09694f7e2718a9aa7bb18f433753db8252049411453d9a3aa3e7420f91a8868306d41a053d7809a052a603c15102a6301a9eac4f107fd4f4e0e1836d03e94f461c481c304514f3e0e18354a79b071420484dca6ef02249bb53cb83824c3607a930ca74f05649d353c986821eb63ce87aca71b4e341da536f86ea4dba982c23d26094f1e12092c0a78b08e49598701253a1eac1cc53c3845a1bcc064937aa6e720149b953c1a6ea0402908c50902a6484428d53bf80be09aa9dec08903014eee36f86530cb24b4c26d53b9809a02629dbc16306014ed63f287fca76703841b892c0a76320a430653af82d612ca9d6c16109654eae1d583a909b14ea60e181f8a74f191c17c534d8816073426e47e3a69a1f8a9d2c74b0fd14e8e0ac86471b994e8603d8102a73f098441a539d8e8a1cf29cdc05f0aea43fa9ccc71310054d6e22584490ae64d6c1ff5397819e4e5639887c0a7270a4402f93918e361dda9c7c7d50e294e362cf938b8e261eea9c4c6a5052a0d529b1c38926c54e1e02691ef00654e160279246a7071d143d78398a703161c1ef537f82be069a9bec1c503f54b169628448a6f7174c9a95379837e0704019537782a206029bad21b0e9d4dce410860ca6e3179c363536f83864b0a9b6c6d90dbe1b129b5c73110394da614c82aaa6cf194437653658bf611229b1c6a106a6188e31186eca6c317ec15a535f8b3e4d763898758a6b71f643a853598086034a2e1c5c305314d5e3528354a6ab1c3493c535381d617cc426531d86c24c72962d2c502014d460758100a69f0a1c959413d828604f4019534d8fda126a94dc4b925354d2e0448102a62b071498a5349825e05ea97bd2f70c194d1e2f99324a68b1ecc3ff851aa687014c92353258e024c929a0c7450e694cfe0448105243a146a99ed29d0e654cee11181a4a673090c2905337a42e0c1a99ac0f308954cce4258100a6631a9c26f532f8c8e056424d532d82be0c12980c5f126014cae076844b07ce183a994c0eb264f0e5c9838100a64b4c2c97c860ca647057c18353218806136298fc56b07714c7637b8396a637071426e53198be2112298bc58b07bd4c5620184dca627157c988d2f5261f1d8c2ed530d880e02f2366c1cf0d4e1372308c6e50965182e30886cd0c154c2e11793098e020e5a983c7390f654c163818396a6071ffc3c0530181da112297fd21b02054bf6412860ea5f717c41e2844aa5f31ed441552f7a596146a96ec7470f65) (q (ReplayFast.packedGroup 6 0x34046ad806b296614fc139547d9bfe34441c4838b0a7a1514139802300d60b54675535f9bfe34441c4838b1b723694680829900d600a49af54738ec6175a6ffc27b292610f4a42949328e61c8c220855904f610646888d8d086247eca3e87570ebe1d6c68e8dff249a1cbc38e922aa8fb344413b948528e61c8c220855923f651f466f875b0e3a1d7c3978757249a09eca49843128e61c8c2208559083233dc915d25b0b5a48aaa3ec72328e611042ac91fb0eb21c4c3ad871d0ebe1c9c3ab878b0ae60e7c13d9493086252141bf83e700c252842cf83cf02de1974249850d28fa130c7098da124b60a6c35e8ddaa90b5324a398723088215646888d8d0716381c2b982771a020f9c030948523f61e2c3af8759079a1c9c389808d0b3e167437c85f1295209d45c08b9f061e3742a64d493087609eaa49d4c928e61c8c2208559049234446c6837f292601ec8fd87570ebe1d643c587270f7e1c4c7028cd31bc23464a0d87bb073e15cca5094c1079e02342cf823302a61c3407d8113022e1d2c3f993eea92751cca45c723088215648fd94730e4611042ac827b083234446c6875f0f7e522ca498d10a99351cc68894c9292613362208d111b1a37842b98cd3017e1c8c2ac827b08320dfc1f3806123f61d5c3af878b249a1c9c1e783cd29420234119815301da10fc21a8df71bca4f042d684cd01520ffaa64d4730e4611042ac91fb0e4611042ac827b083234446c6875f0f7e522ea4583b4a8e7344413b92ad8e4600ec020804904f633c421e8cde8883344413b947319fe532422094d31be638143e08761255a1c8aa69d4c9087a09ea220c72328e609ec66e855f088238e2a64d473299238e4a69947304f610ec66e54d3a8e6532471c872319fe00ec8fd947304f61d7c3df8e05087637ca702c723007609ec20c8e04a99351cc695872319fe00ec13d84190abe52dca648e170146534ca6ac7570ebe1d6c926872f0e3a0ffc06984f10bb5381670283b4a9a71c8ca68c55f25595326a3994b70e4634ac2af8cff007609ec20c94831b4647ec05087570ebe1d6c922872f0e3a0a3c06785d70bb617cc379924f106952de2d785ad1b46520c70b47239a2209dca5b872319ce00dc68654b7a96e1c8c13d94c929a11ca6394803d006e3462394ccf10086337a391c7230e5209eca68c43d1ad54dae68994831a3d33d62b9859c8e4733d46868d7d04f61ca46b5841928e635e46888d8d1ade4dac6b185af086235c410f86e309ba028412685530ae60e2c13b827519ce359c03083e729a21c8c395880d102e5284a14859f24b60c4c18884f117dd53461cf878b0eaa1c341e7861308de041c249847d1ae94daea398d790aa609ec20c94831ae2028c14d8d6903ce1af4069936b24b552f603594aea83733c40308de099eb1ca413d843b1ad51eee67883e71bc11ca6a398d790aae09ec20c8d111b1a09dc67a83b50f761c4c3e08729071609d46b78ce71ace01842b9941b294252f41898be89c0b51cc6888d8d07d20f9470254cf8d6e496aa66c6b71a79532e35e8d3c84f7344413c827aa993012401e8ce6a98f2fa41888c54a98b151414c54c3821a043c6b2943d1ae9530605080a31b32520c6f254bf8f8e1d42a5ec03d0f821eec3948713011e0c4495f4cf587c60fa467a54798916390a13dd47904f6337666e85590aae35aa66ecdf30aca35e213dd4791a22337413d8df3297a09d468854bd9c7e1214712943d29770a9c17054b9865619faa5ac53d0bd10fde1f492be84f73444a3c94a719ba0fdc245827aa9231f943f7544586f217a213dcd1128f209eca2291fa84f71d643898d111b1a51e46f08573071652442cf83e719e201ac13d82730a6614f429f85e906f2527e17394b305c15246a4f8d10a8bf1c4c2cd43f79a2251e46c6949128f2529c1fb945f10290fde1fb94b4a96f09dc68854b5a8f237eaa22c03b29250fde6888d8d1c163444a3c94a7009247ec3af87bf076a1d5c3c5839d049215cca4d859d288a04bc24394b5061609ec1fb80611a090fde37c83cd079e17c431e93dd106e1fc43e78499041a055c22483f70e3552d637c8d1128f233742e4822504320e2ca5a827300b201ac1e683cf034a17c431e860d104620843f6929d09324fbc1068159056e2a72a5ac5330a7a17a41bc82e6a88b3444a3c8cdd294e526c2b9804923f61d7c39387570f161724a2282771a0952ce1c4838b2963047c16a54af809a066404c54458df20184a50808d079a0f3c0b782330be252a4a568313288952b60a993dd295749840be54a9a8261dec41a54a7a94e35aaa52d4a51a71529e2458d7ea94b12446bf54a3892234e2a4dc049293647eaa50c061011d52760228177280d4e5602183b5272a50a266eccdd1b1a52746f08df31ad615cc13b8cf107ce00ec8fd87590e26167ca4fc66904ea370aa4ec48b19b9526e3ac8713283552662428d749c0717343aa4cdd9b1a337471f8e0300d637ec7058d051afe390c01e94949c0752647018dfaa91b01840bb808e9c070e241c582730a7e0b5408f943d1b1a526ca468e03090e3522a4dce27090e356aa46c389071609cc29f82d5023e50f4a468d75090e34e2a46c04904ba4b14a4654999b1a36b46d78d651b72012412e92c5292f09dc6755495a58a47eaa48d4911bc20f9ca4954919b1a522e1f183e92915) (ReplayFast.packedGroup 6 0x43faa94c7010be208e4a93d52507314b2e965860e8e5b1cb438a5525a5fa1ec2a91c12108ed4a8e1d592a2aa4301b41ed551f8e0e4fd2a8ec6a7039e0d52a8dc36106be2b229efc61d0d1e0b1298bc077262d2a5654993df152954661918306a90b147c23244698146108ca4241a1809e11a43b981a0a5071cbc94141a180aa013c0d047d18d6e1f42a8bc69b09ad54562dd8412aa27171420a55078772014c02780550ad60edc2b48019006a120ca8355118656131aa85c0a3084a033aa83d507090240aa04fc3a3022a027c3865507aa0e06862408e78831f06840c78228aa0f14d42a895072a1612047db9019082647ec22287570f16540c2279010aa1f071426f550d898e1934260550baa161204816550baa1612047db550ba3f61d5c92695098d0e53daa83c4811e4954162ba805f04d153de05185ad29ed540e2b983e700c20f32a80c5ad07f953fe1f391c4a9fb15d49df47218e421d4aa7dc57307ce167aa7cd4e723f553de21283fca9eb05bca79c4930cba130aa78c6d90d814f8632c93e0a9df14d4299844f07ba53b60108412a473028c2d6842524720ff23d2d1fb06ce1e943ad54eb86ea4f1aa72c0410076394aa70c29303960d3a3c4c117058a53848fd45258f12149412c8757248a1e14a72478985821e2438c875d04ad53a68fd826b29cf48c43ac54e585820afc295800f0521537e0cc84c6a9931bf41ca94830cdd5266a4c94c929bd538e2b1861923f60b0ca70c7850ead537e1528d18a993526415294c8a9bb107469754dba63a1c7c3d554d98ec2535e2b2804923f55326a648d08a9ab10742d685daa9a7055c125838904ca098c3a9870d0b4e026c14c54c9892234d2a4cc27b05c952561758318a927003c162548f84721c0c99f54838f6a20e2a3ec04b28811e36162878d0ea5519e37e866f1072514e3da8398a8371bf41cc53b1854a0b825f2cb2d17d60d6c5f2427b84f635fc13d8d6b287a52626f0c44f08c536366bf94a31ad51336910826884f709ec2b285631bf509ee13d8de1099a36329afc37705cd4ab629f85370b4948ae02594669b1b50f46c64e058ace16926f0c27b1a8a50f46f484891bf509ee13d94b30a7e184c29b82db1bc237cc68c82590eba207c6ea8dfb055237dc35c86370cba16926ffc35d0c6d3786a1e8de0953b0c3c1898a9c9bc3122c23f8e2a909b174c4264dc982ae098414247bb80be023a220cdd3090a372213dd43d0572055c125857508820e7402487bb2966184c2a2853705b20b6c12e87570ebe1d743ac92210eaa1efc40f87131bfe3784702805f07d209ac13d82689bc3055c2ba86e30dba37841da859d0832173436185e928f1381667d84851a0937fe69184851a6937861f1858f055237846ff86691b0a36c46e24dff82ae15d42cd8637090a172c7134de19c1638d46d8c06d295d1eee220943d0f7636366a884851abd35861308d1180f60a123ddc441099b124426647238036008c04c44cda87a121c715443988723582220c259287a37a41d18d1902ae15d41258757055237dc14e8d990b5e1d5430994b30881111e16c84419bf612246a2427b8eb21c4c3af8727011a023c2cf80eb04660544188863f02020be43c8873482af1c8c2208559255a00ec6d8815704ba1d7c3df8e05099a34620abcdb1255a37fc39184410ab209ec6888d8d02ae48aca418433088e36bc6dc8dad1b2a4b14938444784f6055c9158433290636c439192ad007601ec2208559049234446c6943d04ba1d5c3af878b0f7e38146f0941b0f7653046fb8de91b320e7c2b983cf0e3616bc223522b9b621c8c956803b0882156413d84191bca0fa4a40882c82af36c439192ad007637fc22085591a2236340518157245636bc6dc94951b5948ae1d08db10e464ab401d807b088215641248d111b1a50f412e87570ebe1e2c3df8e051bc2506c3dd8df71bd215cc1e7870d0b5a111e237875482af028c1d08db10e464ab401d807b1bfe11042ac82491a2236341bf85c904ba1d5c3af87590f161c9c3df87131c0a36b46f08cd328361eeca1e8573079e0f34a50870d011a16742cf8de902ae17c42238233022a1be410893b09b631c8c956803b1bfe11042ac827b083210ec21e8431245636e468a8db10b5a028ca6a91faa45709ec218843d08761c8c956803b0882092420c8d111b1a0e241c5943d04ba1d5c3af924d0e5e48aca5982d5020e00a401182730a7a0a649af947d0742028c38d80d300c2514aa3ec72304f6106421d843d086250f4956803b0882344412e8757249a0e241c5922b05aa00a401182730a7a0a649af94b30ebe1cbc6cf94971a9948ae39192ad00761104688825d0eb61c743ab924d287a09ec218843d087610641c4838b0a7e1514139802105324d7ca3e922b1b3e387ca45c5af068951f67138e1b1b4a028c2da9484a4571c8c3ad871d0ebe1cbc3ab924d255a00ec220855904f61064915535f9a5e348c68f8d130b5a02aca4252ad9a220e2ca49935f28fa52cc29f827300d64ab2a3ec72300820114024827b1a8a10f4684535f9a22524ca1e84410e4609ec20c825d0eae4934a45843d08624d7ca3e827719f6337c67b80a3290b132c1ff547d8b5a523a9afc27b291610f421d8723088209743af872f28fa10649af94851a5e525e0f19428a92737fca4b8d10a90b37fc688838b1b72)))) (q (q (ReplayFast.packedGroup 6 0x2cde1ae8b36983b018441e4ac395860c3c56f4bf3983a2fca40cc03b1032095ab28c0730dd142e6030805f2171593e6298ca106262baab26d51927d158862869620ac9745fc8b183e91da116fe2df8298ac93160c1ec563f8a6658fab23cc7b169a0d7c615564595d20c4c64e4bfb82a605445fd42d3aa320b4a33ac4ad0ce9590e2ba90b8ac831bf43808ca0ac7f14d430056398aba564a374c6eb0dc21ba436d9638ac7b02bc0568228ac77005c00c80f89f2318f41e28f91093558e62c28272ac474854b118032ac6f08fc0a2832925b607e404b8095037e0704019825505bd58d62a6847aac67086c182563187d23962b17c0290295589e1889626ab6b094c12a89832b6a2562b16c14d061158aeac8867098b713c462d5629826e2d02b13c6f1045604dcb12c633295524fe4598311127d4ed61e2851b276a4cd2b11c13f034941ee18f907a905f08bc1b0882f2906585aae1c53f0a8a1802a55c1510c7e52aa39ed5c30e79588631e9410ac3f070c1b6961d85920d4ab0dc25104aa0c0aab0c57b0b4917fe2ff9560ac330b441a956178de218cc3374fbd9f7a05eaac6d1792b1a459ab0ac32b28014eb69d695872425584e8a9913308563d7a06ac59901a95846028814aa9731b6c37294b8895b0eac1d384acac1f09541d586290a9d583602d808cac170b3418240d5861e035283dc2cd26591f8e83d83e520e11b2e07687e28ceb486425946718cea1b2c33855ffabfe2eb28dacee7236a0fa48c556098db61b94196867eac0f07140fb560584622872b01c42d1ef9580607987e382b21f8aaffc63317551f8e1e286470fc557f60a9817aabf70c74afa472d8e5a034aa55d4ab0cdd57e637d851aabef00a401180f8abeb0b2491755f382d60c22af8c159093157be16a82e28c0f166430355ed85920b923f1c7e308953076189830d183957ae18e82e6abd3086c18455e782a20be2af2c4dd09ae072496655e38dfe146a7c8c20d08953bae7c88eeaa0d70fa41f3906aabc315cc93f55df8c7e0c4433955dda73a05f2aaec53b0a725572aedc57907a157660e781c708f5562621a9588abaf00eca3d83e700c22062930c18124c219baaeac16b060d3d0625b86849c97392c7a083e71e89574e2b9859a899b13343ab43ef87de1ea63d48828aba300ec0208e5cab9f3e8472e83e71f1157361f290e8a3933c1c8d683e523914a160249284a86750cc3ad55cb845e0d84417548988621372941c04125065222ae4c041250603428e2cf0323520f948e255c7a1660f9485d55c5a4e60ffa100c6e10db61b020c1c675106e1d1c0bfc183040205faae1c79105f157065728c4b0626321aadfcc5318020c3457555bd81121672addd0951d160fa483955b9809e0262adbc069096956d60e78356ab67109c7955263a9060e52780c63f24c64dda775cf011dd63b7aad8ceef1e120f8c77255af80ea12941ef55ada006122c81555ab8c7e05446e655a98df6569e11b851aab3f413cacf8e7aab4b107441655a38ed61f1c8a5558b8032562a9d6c4b92759568674683e520fd1f2e743906f07ca41e21f6c3c507da126c3f587caab3f0f9482846078df2181aacec0391cfd566e1e2849aab330f9c1f49192ab2f19a48f540d58c7e19ca068c0d500060342ac9c03d2b25565603692c8ab270234392c725105954eea9d86728c0f18fc30386732b2320cc411558f9ed610747b3558d883e3dcaac5c021013156262289290ab0f01b41ee55858c32043416255838c5a1d52ac0c10d2ab120c6418866e8d9309443645405807650123c4c61f0f11484611b9210a67f08cc99f42d38a960b4a422c55d108955a611c9568a71702849c552c58aba4b12a54c5f32951526e2ab949aa6ef08cc9bb532984724ca2ab8c57b2ae155fe02291faa9ab1574a6a4dcb870e372a9a8c23926a155ae2b2957eaa33059cab554e582be5462a05c04929c94fee25c940aa7ef0d7c9fd537d8d3a4fda98ec22f26394a6e120937ca427090c94d4827849a209a400c24910011ede38187b68a27144c909557f80920ed2aa3c5572a8d55f605085af051d4ebe32c93aeaaf715ec2be86ec85f318fc17c55798a8214e42d255738d3e55caabbc07507b555d610d821503ed55ce0e2847109b555c62db85670a9d55be2c183dcaadb01c4114556b84da0c1a226c0f30bf61132ab4c391253e20d2ab3d1930d6e4652ab2c1571b9e368c6db833305d61492a02d405011522fe11a817c917b22f445f854eaac708bc11c823513fd457e213842122bd4cae2f880ed0f661ec439c87cf104a4cac08155618bfa153aaafc0ed0be2112aaaed2150349556e187830d1611556630c82c2aaaf540caaac7c70ebd523601c948caaa74aa495c5477a8ee47eaaa8c03b00be501aa3ac24d0aa651d2aa6d54d16f54e2e0f380d2a57f4e2c95f554f80be20f2aa6ccc109ca331aaa5c7850581552692694f6aa8f0fa441655458aea16729bad375020554d6a9a83b4a74b4e942245543a73a05ea28bc5110a2e1192aa0c55924e954fe19992b8aa7b19b4a9dc833100d54e60328579079950b6029856b285954de38a87d529ed54d63e0873101a554ce29b9224aa630154912552f8a8a11f22e2c0bb0b8a105aa96c305060e0b34581c26f0a9d2a5654a952d160613f4582552d89ca13c4585536181e64d82a95c10f0c2e) (ReplayFast.packedGroup 6 0x5d4e2be86510a9d35562478d54aea31c1c361574f8a1e142c05585b508015d36011814aae971d8497a57498b5e4c3aba1c50f0a165d0aba3c02325995d16287850b0b5a0fe2a2ac50f0a1a5152ba1c0a307f55d060908032ae7f1e2ca0f573d85063902b9dd245014e0a440dc870cae73187c16143ff8b5a0ffab9bc7c90ec251eab79c4bb0121552e07996f28ef30bac12b85250eae14acaa5473d849a1de2085c10b0212043439e57358716193c37655138176544ab98c0772e615cce326867ea3e747cc13955cd87d25732835d0d921be0f9c74f4e819efa3e141f18f9a8fc73a0483587e2ae63162c1ee4e819d1239fc1f18e80ae5f195425946218c4a1884376572d8ca21bb431284b4a0db120483653dd84721bf49ee8398a56303cc95851558e064552b95c64b0c92153ab94c7010fce212c9455727873208343d7874527795c9611c830d27064ddab91c5f3106959ce2ef9672a7fb08e49fe5591ab22556a193c64f064e5002b90c63d0ce5542e1939322a4cf542c93394f6a7fb4ff408153ef82a618f437e83990f5e1d143f68833117e4fbc244866ea77b08cc9de52dda5ba5a52b8fc6ff27e1103e207845cae3b1c1435f571b8da2183ab8cc02b0829024e254807507bd024632684b28003024c0008090a79f0db49e757178292037c0fe57158b76105ab89c5870dd95c46abd85a4ae1f17c42f98bb0acdf59bc8a1570d8e1212f4290570b88fe122c8f156e784ea5b9ab84c2392d9158ae2cc962b2ab55c1e2999224ae0b17ccaad570384720e5ab80d2f52847508ca1456ff81c25bf61bb96fcadd316642f996e928115bf60a281fcadf708e4380932b072d5be62f982b70ef6556ab7bd1db0996478ab7ac5f30c1a1dec15b555b8df2556ab79c5fb26ca5b7415b56f190661cd2b77d3fd020145f60af81a49d9f45848be83e91d9d1cfe02291fb0e7e04ea7c8c7f10f9e3e42b76c5f12d915bae076940eadd3564430746cb8be21b2a9b8c37d26e153a618694e8adcf09dc0d256e586464cb2b71c3790d8d5b8637e9155847a4552b6fd36126ca5b763e78780adb7092402f8d8f9b1e095a9f3d1e907ce471a663c0bb28424f9c0194c27968a309c1af8c6898530d745bd4b3b967630a265cc6ff0dea31ea5b9ccb9198e13c45b956d9993e31441b08b56adaf564433656b385265acab5bc5652d6d5a762e4969cacbb1becb2e5679846659e2b05c6532c15579e18895e6a66b17ec99a507b8ca641eaaeac6592ba956262de9588a79b1a8c9e653a58a1e4e923c6c24f0f1956de03695b6ad335a64af1556f88aa55ba7dec2371f7950c60209430987b317c61e835b16c15b564eb846b13c15b4e8b1928520c515ee2bd8600ada315ac1df56cf83024b741c856b3839659da61dcc3b2d663eda61dc48509223eba413c35b1875182630496948ef316d43bc8826ad8f5b1cb4a5453ad0e1c0411a945310555b362958636ad97160c22a86008c134be430456c9ad8e4c2272ace5507c6396a8e5c3e907ca472ab63d2f92d0d51c60559470ad5f0074b5756c5a0b6107c82f56c3891611fc77f56c19d1a39fc2488e60ad7f019487f47c38f86095ab5ec561212d3f967ef8fed090a3f92b5dc2e72d260b82b5cc55923d95ade2ae855721295ad62ac855f0aca46b28a7d6b50922121c8a756b5a272122489856b3890e4232b58d06d1f56122483a56af805e09540a582e4ad5b131c25f816109692aee1878abaad57157c2a9908ead533ec40bb905288b7116c94956a7a00205dc89956a5a42a06aab51c6170c6d59c63149670a8630284a1856a1808a39aab4fc55f23f55a762ae81acad373b548c2906722ce520601e94812a8d5a6637f92caaa4b1c04a92930aad0b32841878c0097db0c445f654ab862252aa544ca892d095a5e9ed847695130c4c544555b8b32183a60cc23d046a230a560d55b18320c4c56056958e020e62942c565250959861878313157124feb308313127d4d1611a817aa2ab4d148aa5693823e052ab48c3e51f0d4bde37f92f6ad1f08f4982c7030a3649dc98246098e021822b46c6db0dca19fab45c57524fd5a2697c9308aa5b0c74b0d952c96070c74b0d816b2baa582c58156878e02183259dd68706ba0d8459d5687988a0d6c5bb568596660c3454c4c19aab63062624cad1061a2f9a59fcc4906ba0d8459f4c4996fa0d6c62455efabde0b9ab41cb11061a3082b40ca1b14c559fe1f28f7cacfb086c11180bd24293de67bc8423085a10a48cd4a4d8f3a4fda50ec06504d50fb604485990c7a054c1f64a1b943628741af8a4ca247447c894841d2245597637e965ca9071dfc3c94c5b98b6318a50dc35d06c2286a9eed48327b959ee25c81a6acf308d41158a1cacef0dac1aa5675847a146ab39c5e30a9d59c6095847aacdf3b1c1f29138aca3057cb28566d828a4b52af7c36b2bdd59ae1bb814505cd58ce164963306a5576e09782e694870194aed4a1580960262501ca1514060c4c1888a42942b298450a830d149159a61ea8078accf16b41dd5465802e5192b32cf8507ce3e6ab31c2cd0c552a26546830f15112ace564830f1565598649f830f114d597e7d880411e3d59763788c76acb744f48a883e3226553861b582c929c1596616682e0acaf0a4c05e56558dfa0e52614cb4b18520d7c63b4b3986ba2ce2b29c1210295)) (q (ReplayFast.packedGroup 6 0x16e437655078bca17842a754ef86ee07f2614c6d70c552cf6b238c29167a0d846234c2986b630a2a60c12b24d1331ea10836b198d524eb5a96b720e6154c8385491a11e19a4849545dab2e479aa12d025092247aa7cacf95090a3e7a9e4c64d09614e0e06b962ea6cf0ccca498290a623541c923530b82c2193425d84b0a52b4a54ab55307847657e2965c63d02a617c407684492922126295fc6192edd4aae32c95f2a5070fa495f9546a49f01842b983a3006e154c12680a10b5e200c3a887c50e3611b4a0f52358b1609d49178272a29f113cabb4e358832119a718c44f2e6138be310847a9c47106497743c1a9de113c1e08017003251b41ee4e13889e0f726edd7372a0536d622295029b43193ca854d77a60e03fa693c22d01924d4a67ec5f3249e4aca66dc35b2615181e1888606988b0c34b634c2f8bb648d495c400d801a36d4a1e8e23090238d2006cd77185e00349f54c2f9a4e00ec67e812f04321b74290800d1bb6336c6d0833305721b8c1c48e3505c21b0c35d830b032e30bc6228ad30e0605fa693c2190dba14840068ddb19b6368419986e3071238d436187f70d761d7462287a709ee0d9a66dccdb00820a746934cdb87125084709829f1c6216b466d4dff8146079c21180d299b70e840068ddb057237fc06581570496157c8fd875b0ec21c7471a82e50c324a243a984190aea5174717400d854e38c414d8da11aee0a9469392f50eae49141bb837919b6055c1bf838b01424aac95e82af00193f962b385e89bff122c71a4dfbaf06509228ac51526cd37de31182d4909b1bcc4264df38a6e17a21a3c34705a937b65f98b0c820b0134ba040ff81fe080c08246738df21ebc3d88833104a5c6c3394de984360d4a6f2c69d0e0e53ac1ba843f0d8937561ad930b036a4f226e1c6a12c3136b60e2928d055207ea6ccc5f30dfe4b2cb8f4d6ba29e3f9245cc97d12f600ca45bc8b9116e00ca6a2c4c304fe09dcaea4d19a45e130a0bfc17f19e308d49c14117822e5ce2669c55904b12b3e7d086691f492b263348f8a91fb16ec20a48f58b42168c2a7489d8dbe0d4a3bcc25305551ace2a1853b0b491756b3882e08b6304a4b1a93788a4b15942ac91348a47155cb5e438faed6463a1b1c53d0a6a16920efc64f0609018e1658300801b010412b875f0e5e1d5c922824b2afa0ce419d82ad001a0aec17982f104c61c6c03188fd03be034a031c5af0abe010412b875b0e3a1d7c397806306c60324116825b04221bcc4044363885a033a031c55f06c500362d7855f0082095c3af872f071e003498880c914950036216804104ae1d5c922957d055a16bc2af875b0e3a1e14910876104964a0c12d822d0de6148c135800d00c65df43a945238a5215dc161880902220842223c2570eb61c74a45438f81a62cd42e98b3086c74c44064889c83bf174c47a40cb9ad6077c6ea829b054a0a9c6cc8d191bee4bd43ad871d291637ea009c5af25ea1d5c92282910eb61c743ae87970ebe1cbc3c292ab055a0abc2af80410b5e0ce419d861905d60b0c009800b0222210c1b180cb045e08ac18a40cb819608e4594436384221ecc40482bf17ee4c242ea42bf8dee1bc418b41df9ad60e240ef8d9928420a7c14e8de51bee34642d684250abe4c4435c8dfa83bf37ec1ac828703be0ccc6d6827b017e0aac6b5804107160e24a1d8de90ac61fdc30b875d103e1e5c2448d4505b252cc6e1853f057e0d8c32e86691c0a37ca1b1cdff062d0afe6b581df066636b413d838b071250ec6f480410fee12246a28ded02ae1d5c91092450c2e158c1d194c104960afc3aa8265051d0afe0ab8527051609a402c805f295e33c20efc38907160afc6d6943b1bd2111c1c58389057e36b4a1d8de91ad609ec02094c102ae092c669837f1b86095c3ab875f0eba491439787a7051a0a4415782ad0a4e16cc291826305de0bb404f8dfb06c6077c1088809071e1acc1b2436386ce032c1b186b304723732291cd6b04f601040ab8dc304ae1d5c91083890dba0e2c37393bf19e20a0cbbf8df2857f35ac0ab82bf0b62370c17582590a4614922d8c2bf1ad616c401d97808b63095c6b542bf9ad6055c3ab8785057e16c46e142bf85d61de400282be8b631d5c56485230b612b263c292450522003cbba82c48b631d5c3c2924502ae149c29585b10b6616bc16282c1001e044c179828d055a37ec6fb82a91a321d64389875d0f4e334c1c4837f05020ca4195827f1be633c4567978506c60d946168ac903be1accad54acf94aa56f456757858e024dcabc1d2450eae4bd2bc0c27f19e15dfe6fd867f0cd22f9abbec61b1b9956562279594aef700fc0f080d2aef3157ca3992f4aeef0d7c61257758c3237eabb9c23504722842b00c5fb2c015dc62d785daaedf15d4175859f101a48843c2826b00160b0abb6c24d01421c32b5fc24b2d7d4e5e9cb882ca4f3158c93c576ba38e12148dd5769886e5d9e02980e2aecb1564a3d935d29f5133626691faa4ef5c7c93b9694aec7071412081f8aec302240bd4bef81d64f0256dc57f07b107260e681c8957f2b6c189830f157d2b6e56d831117dd5d7ebaa854f081a1372417c30f105d5d760e786a706a507260e480329e030c447805719ae32153abadc21d09bd5d6634d84deaeaf15fc25a5331839e4cc2baac69f0d46153ab17c0192c5d) (q (ReplayFast.packedGroup 6 0xfce1f684f713d50fb61f689fd07e6278cb5a850311f10fce1f684e913f90fb64d4951713c65e644e583f32a2e278cabc89a913e624bc013801f074e0eac27389bd113202644a993e107d9226646689a9004e007c44c80990112226411980ed02a20e14a8b89e30a1613ac47c8de512de06f49d2871f09961d0c9a496bc87e70e9c1d483ab2f0627641e2846b23660fcc4de84eb2dfe23e2bccc45f09ce26f2bcbc7b30e721f9abcac941011221d2bc9c099071d241e1c18387120d5e4637c96e8af1b0e9c1d5863d2f19229e2a585390a8e15041d383ab0c7a18fc45e93e1114d5df611d92a0ae6f0dac16482dea76b17ec9da566ba36a53e49aa85992a794ea6194966aa36b0e9c1d5863d0c7e5df2445c36d27510fb61d383ab236a222c1e283ed2e6e5e4c04488952f222262bc9c3a70756233446497918b32132c8de5737874e0eac2658ee887db22344f088c107da278a445c54b0a72151c2a083ab117a276444589d713a202242cc9736a36b152c29c85470a820ea48da83c5117a276444589d70112166477951b5874a0e9c1d491b4af1f03ac495578187520eacbc04947874e0eac4a393e11385577e1d383ab2bbd23761d383ab02a6054446e578d8c7e2372ba0c3a7075618f431f9740af130384a77578593a24f844a555a58e121482aa9c6f727f953e61c3892aa8c70f1499a53d98e02183a9aac5f312554b5e2f989c8a553258c99889d0a32f028c2da82908f5b1eb49fb422184421bb27cacf951ef9463e3278302a20b48844be50b9a2da0f8c8bf50af802a1f6c2004ef98492010405193549d6309242af85ad28c53a4e74983ab074a467c24091aa9d270eac23f848b23bd20669ec8819232e10947be4985930a465c2118f7c932b11142324819883a20624c2c41b08523e3240cc42b1f190e3e1d283a707560e3c4c282e9074a0e9c40c8eeb0f9609e4140854b00620ea44ca91c51df23b7c7788ec11d2656942b282eb1d620b54198829f23f6554c7524ef985d2152c01883a5075200ec1f29197226642bc175910505aa0cc477c92a904ad3be614f92b921b926561d283a710323bac3e5824904f20e6c1d483ab0abe265401d83e5232e467c85785ad0af25a7c3ab87550c2e46aa4cac3a5074e206477587cb0abe092413c839b07520eac76f8ef91de23a4cad285ad0af25a7c3ab87550c2e3c124c2d0b9132a0e941d388191dd61f2c13c898500760f94857897d29ce095a85cc995074e0e9440c8eeb04f20ea41d590b9238a463c1f29197233e42bc4be876b09961f64a27829f21b9463e1d283ab1dbe3be42428f04a17326541d283a710323bac3e5827921723b7c74995a512fa48843ab969ea173157c1d2803b07ca42bca7c897c932b0e9c1d591bb074a11fc8c74819874a0e9c1d5978510320ba44ca90b9071e159401e91fb0eae4884942806112fa20f443e89a7121e1c042f9883529521e04215873926a142e61d283ab25ad37a6164830306021b7c6f44819af0a20644cace87130a4a1240cd78512825e242a5803107520eacbc6827910324a148419089206a414c175904905aa0cc4265977e90330e9c13c90b90b1e00f44ca881904ae21f44d3890f04721d7c38085f30c1e1c9c415808f0f6a0c34b4a578d92825e14bc480270a825e2e1398284af130c2c1958329135221f445a863f046a1bf40a883990f5e1d1441988bf092219babc2c3a51dbe0e9c8c7978522660cac194828120de26a443e88b5234e00ec11a825d0eae1e2c9f7941eaf0b21f41d2906f06160e9476f83a7231e018401d881904ae269c487875f0e4e52841868313128226a4bb2864f1b3250044d15759933a11acbbf55a5807a012474352ed8aba5692497c5f3125d1c96392808ea4931b7c36b8680943b1c143404995874a0ea48379083083e10749248f2e930b0e941d48edf1de2107420f8f03055239624bec579143925e697691ab204e121c8ef48dd92ae4f844ed487d90fa2654a8b898512f221f44ca9517130a25f427588dc92fb03844be498d8dc21b0a4bec87d132a5e142f3887d132a545c4c2897989ce25f2484c3a907565d62459c0eb0476040243ec50311ba2424bc5978d2dfe5e24459898d0de65e3c2e4887d282620a439c934b12f15e3e28188dd2f1a0384bc2578b8a062374bc5978d92fa140c46e96b509da2612bc5d6ff116608cc43e578382c25e0abc4c90901d621f2bc3c4c12a1a12d2bc2c3a50752110c7bc897caf070e9c1d584b9095d5e06460933111555dfe1d483ab12b64cc44cf577d929a4f844e94943a7c2250aaefc87527c2222aac8c89510fe166444385f1074e0eacbba83c511164f84ac893fb08c9564643a887f0b321be443495912bbd5dd61d283a70756464423f91bcaedf5dbc4f586ff13e55dbe37c86fb13d15dae11995aaae83235c9f088eaaa2f0ea41d5951690db21b4470573985920b8226fc68909bd5c36121970c895b193425b84acae6f132c77d571b81c2110a436c8a1004e0e9400f886d01320224b5e848308fe39aab5ec3a5075639c42468edcad6b07149d5565789fe139c4f241bf837e05040fc5607847e581ab23c50316bd58ee37684cf1c5d54562279514ac6b5144183561988ae58eaa28c5870cb25142afcc1cb2cad57ce215841f1c3556f605c8416ab2f161c3269450878310c41e0550b8b6e) (ReplayFast.packedGroup 6 0xdacb9c460790e203cc4434595920203ac43a43f38c9e0c1a1f6c6d90b290e561b7973886eb00f439242a385460fcc46e839507da0e6c30386ad12ba215c4da888306ea4c1c48b864313711ab64a383f28c0f181c15183f3072a236434e88dd11ca0e9c1d58e930bce5ab41b994f08c0f0fcca8b84eb05460e541f689dd124622344f089652efd0a8e1f983950c0e5e0c35688ab2f020a8c27588a08d5b0fcc46e839510da1ab44cc486d8c0e5e0c013801f0132227c1f9951707da00c4abc88a70546052c436813711a213ac4f048d1874a166423f9002914f0e541f6896b11a221e244fc6072f060fcc1ca83ed004e007c44f95790132229c6f2895b12d621e445588d1811226a2453c6072f06009c00f8099072a00c40a5886d114e13acbc0486d8062007c0a5886c914f0e541d283a707565af409b900b1ffe0f94275977e913f0fcc46e839512ba258415184eb11c90a8e34e87070545181e46e83ed074a0eac303889f114e26c448b89b92af2266437c85992dd2122c8d048a791ba0fcca8b845f11d213ac4e2489f8c0e0fcca8b889f08be254c4e2460787e6545c303889f114e5b54abc88d12dfe0fb42cc83952eea0f144cd84eb11d523461ca9758913f23748fb89608c0f2374303889f13310a8e1ba94eb26de0a8c362489f87e60e54356d37d12b5181e1f988dd072a181c1e2896326fa26c2303c445074e0eac8dd84c308c60eac1d383f32a2e0fb4b7f9579237a16644f084eb11ed0fce1ca83ed074e0ea41d5893f07e625cc99889e50c0e276c23589f92af226b42cc83c52379181e1f983ab07520e544b9933113ca181c47f81b7126e27bc49f850f07da0e9c9f0978312ae23441c28151062208ac09b95dd01da227a303c3f311ba27041f683a707562764b7f93e111a227e44ab889f0df2270c4d643f3872a140c4d784e912c2140c1f9893f072a0fb41d383ab11da27844ec96ff0be24f84bc0894b0c0e5dfa1f9c4e90d5a140c1f686330de224fc28783952af25dfc4d783f313c217c42cc8e3d2a7926be1d483ab26625ad446c488d87520eac446933110f1266e1d483ab255124fe49f839507da0ea41d5893712ce53e48da89ef26621bc44f489a313ba4d542cc850b0d1a494249bc4f507da24dc44f89f9135a25962cc8d9892c323741ca83a90756257499889b2927f25941ca83ed07520eac49f845f139255e44e789610b3218cc99896f7138924fe46e839507520eac4ae89c1266224fa4b2c8dd1332117c4cd466f8c7e0c3c33748dd91ba250e20c894309fe26f246ec8dd12ca0a7c273936f2a2e1404476496591ba10641d283a91ef200b400f829d26de038a46ed517072a139c4b245958dbe1b0a1cac59509fe0e542ca88dd2d6a24fe27489b2923b08cca55439591ba0e9c1d589d927c25bfcb5a83ed0b2a21f41ae893f072a08e411a8868872b1bc41ca87af09d220cc1f9961691bb23741f685950de226bcba0887d06ba24744508313046a498cb0b491d935e23544d788e12f0623ac2ca83ed0c661bc4b7488f691bb23744d7859509ea23c246ed6b511ba13d42ca489991324b5c48e48dd8b2a0fb434789dd0a1627a431986f12cd6268a2cac9af0b2a0e9c1d588ff11ba4f844e889c113b35bfc45349d18b2a26bc4dec8ff2d6a595a46ec8dd0b2a26bcb5a88fe91bb16544ab89af11fe0fb44f589ef13ca274428589bd2f1a0e0c49b89d9100a1d0c28589bd2f1a0e0c40487f1125e276cbc188d1135a237418893bd113d27ae2ca84e113c926f61d483ab0d121a54a8789e4935f0fb42ca89af0a060e0c4de49e386b60e5a4ecc5f313f1274637c89f8937b5e341d383a9075613ac27b89e513de4eac26b845f04361b7c34489cf13f212d428785f10df2276c4048f91135926be2ca89438a02140c4e048cda2be45e420d91668b2b545c46684eb128611141f684632af2165445396ff11ee23844758599078a5dd2453c027003e130cbc945958b2a0e0c4668695128655e40de850b07da0e9c1d593e12f06229c4d789bc93971be44e1c5991e0126f64d3887f12821be42f880ed2ed526be013801f013211141c1959101da08cc04489a912a20544188939d26ed26a61d283ab0b323b8423f8efa928f0e941d485e72e35229e28583ed1192229c45a86f90be2166492849439352233434a850b0b2a0e0c1f683a7075626f4474845f122e26e44cc85f30df216644a1925091d30fb44748887135e5bfca8f84c31176266c4e484930df216647808946937b13ac46649a989ce23324b7c2352d29254e23589c2928718f431f8943136123361f689e10df216541d383ab119a117c4469579133e27142cc9775078a27449f0978312963c0446048cd936623344a989e107da0e941d49579133e0ebc2cc84212331254e4f083ed074a55e44cf83af0b3246b2466c9b30b9221f446689e107da0e941d49579133e0ebc2cc8423233123364f083ed111a1be411c93531245216e37284b48b2b16544f484e113c1165623384192ede1aac1c183ed0736233442d89dd07e61424491888d0be608ecb8f8d990ff24bdc2c88595100a1a4434983ba919b5dbc1c183ed0a161a5427088cc925f11acaf848f98be621c2466d1b526aa1b54412955b134522662f885fb12590fce1d383ab0c7a18fcbc243ed87da27ac1f984e113c50fce1f996b511f1))))) (q (q (q (ReplayFast.packedGroup 6 0x44b2151cf6107c63d6200fc3a505460cac00f83ab064e44c42409138864f0a8c195801f075647fa0eccebd07c63b0a040c3e507d244fa013c4bd064d007e151865d074a0e9c040846f10fa3a4c00f84bd004e27a4496889527e61ff490d87e700f602140ec89511b4209e43f1851304ad07661d3802708de21f474982a3003e12f44f48703047a0eac98589d7125a4ed44e483a903b217ac22e8223043a1b4444a93f30ffa486c3f3807b0ff61fb4982830b125e2784b36933112122cf20ecce930546007c25e802713d221f444a93f30ff24a743fd87ed125a03ac381823d07564c2c4eb850d07020ea441a82611b4225440ac8647125e1c7c40289e1035e137a013c87d0e02009c11e95e30ffa20940ec8899071e183a0ecc02710fa08f4af187fd104a486c98283590e02007c18582a30a8e0e9c1d4838f0c1e182c2f585f311f2172422e80e5020202fc0ec89010c9e49ec155920f069a58ca0ecc87d004e08f4af187fd104a1c041c7860f11f2486c1d383a90bd61174072810300f6040411182a30756007c98585f3123e1fe4982850907020c2c0ac871f2cda076446a438f871e11bc2cb858f01020a8c32e83a5074e09dc90187e305d216521c7c58f004e21f411e930506b2007c749830b050a00b60cc82e6804f00b474982a3003e12f49aa83ab2616274c43e87011256224494588231042009c3f6929d13ba20d41308da1129a00c6323892e805b3a4c151801f097a4d5442e83ab2616274c43e870108de19741cd83a5074e0ea42c785931256224411c978f005a11942338445083200c413082b7010e1e04042807f25060f9c39c918d23160404235846d014642bc2d694a880630c2c142402d9d260a8c00f84bd11225e3c43e823912560eac98589d30a1a4d5438083810616152c018807b033209dc0818da10e66486c4a6929d0f62056432392b32e061d3c402828706b20b7c0d786892cee0b52013c82b0f6a3a4c151801f097a27a443e83a907564cc44b38cdb2d6a23c200fc027003e026443e808111921c0418588a310d217cc016846511760e3c3c08829256214e63078261095b163c142402d810200c4013802d003e1114256845f116e250c2739517118112b643e808110d208e446488a30be61c04429846f054619741cd83a5074e0ea44628467260a59d46cc92f708320d643fe85930b2e190c90d88ab0fce4d441ae928307ce48e48c5438f81da0a8c256846f10fa08e4040854b0a72151c2a087390f9e040c97d807b071e22f2303c45d08c9165612c851381060c62237c081061622d443e82a31d2612f44d1887f04764c141ac859500f611bc4d6836111c2051496d446f875613844cf851308dd165643f82390e06146c3fe921b0fce243a1c7c4bd071d11be27b88e0878f5ccc2608682876717cc44143b18dae19fa08cc7050cfd02061d883a70756241c2ca93e101020ecc4ad887f121e267408c823301d614340a99374876702041d383ab0b2a0ba401683b10a8e0a64013801f02de02641cd83a507520f1c13c83b31d1e3b7476c8edb1d3e39fc772824b00ca15e413586170b6a158c39043b3874e0ecc7778e8d1d3225f4a7394d6876715841d383ab090a0ecc7488ee91d0a01942bc94e910f90f1e1d3816f0546165432783ab27c20c2c013801f01320e3c151867f0e121302043c7e7267a20d2041c7950eb1020604088710112243a040c0830b2a009c00f816f01320f1c044802d0762151c14c88950be60ba4aef850d109e21e4040808702e605e4483830b07360e941d383ab0e960a2c14482790fc621f438082570eae5cec38686070c1e5a1c1f383e90b2651d4237918c8c0f0a8c1d383a91052084407286072d1a11723a5c279074a0e9cae6906a8b130fa487443c7810609840b98179074e0eac2ca93e10762241c4ad887f133a14344d380eb0be60adc3c08211023306f40da899f2d6a2382041c17302f205dc1518595074e0eac9f082e9005a0ec42a38299120e009c00f816f01320c2c8c782b9078e022403e808312b6243c42a899d01d61434142874d134e17cc2c48875051204643a5887c8e9b03ac42a82a30cba0e6c2c789a70be616244be876b0ed21e5c18b93d9105208440dc81bb0e35162601883a5003e0eac15b85890f02052c10896b5037a267a1e3c3b105460c2c2ca918f057205cc0bc817705d200b42a38299120e009c00f816f01320e6c1d283ab10f2577c427887f10e2021c040828510fa163c44a874d10da0a2c3f983e5078e42b481990b504ae185c2b193ec8fe70e941d383ab216e42a424290bc8e9b14341cd888705120ab444681190e974efc322849b0fe61ed43a5833526110466286839b0ed61c6c0dc874d08da0462446c5f312fa1dac9ec871b105206e41084887874a21d44be83e5244240fc93c90e290eb0e941d383ab21ce436424290ea90db0e941d3886c8b2b165443e486da1360f9484e45958762241c186893b2f2a21d448085950fce08d4151873324361ff49f9894d095a252428681530e3e06f40da894b2d6a235a1d8c87d061a21b443a890107622534381979527e248743f343b190fa0c3443682a3095a2524bca83ab07524cc44a580270a8209cc0b783a5003e0e9c4a0809908d63a447748edd00ca15e41d983b129d23a12441c261056d21b618586ac90af0e040db94da8d5b) (ReplayFast.packedGroup 6 0x49c1a3476580821fda291c5650a451c862ac957e8c9308f4bb9416381625da2031c16300c5150e3818cb8877b0e14ad542d38ca60b4a06ac6fd01a90b1e3249614837313ec1de88930be621ec16381b910aa219411a96c90b921b1a1dec54310a206e41de8765136e1c8412087071b5a139c4ef472189e6279a1dec54313120ef41198855115d150e428872103710ef64bd8769111a007c4488253055617244bd84fb01d621e416388510a9a14ec2a4854304824a6c90581fd03f6260cb8c92ef035e222441488210e721e6c08080c72d8a22541de488989f6504c37c8889131d225627d85f301d60e1c12a8251253a1c7c41a82f1022224f4a71886d060225d44c7830b2c55224642885090a16261c94d89828ed325ec27d80eb037202fc15481010e661e6c44887690a12142c4c3885f1305224643c82c703720ef44c1885f111b13cc4c3476989f617cc94e8835256603ac43c838706721c7c1788769127921e6129825503724ba443c80bf09f621dc07582c712d2503c4ac487984aa094c0dc92e910ee0b1c27d82ab0b9225a42f9970912b121a6884842d1e95213e94e88348ed313ec07581b9070e0954128936d2c5a4f02163c85104aa094c0dc92e909f60e1c0128251003a21e43b4895910f6262407585f310aa222416388af131e090438382330df236b44c1850b037a1a54ad5893d063a22323b4c87909f60094128801d0ed2215444488cb112e27c411985f3109e5a54185888c8ed321e412a885510d21da4432823506265a543d783f510e60c74170476990d21d963b48764911b0264142476584721d9427d486990aa1bf427d82511126231c075823906260e643d783f50c86253c03d831d05090cde1899154858f222442a886904aa094c0dc92e9130e256443d88af131e0b1c3fd83371279222612a888386560b823fdd5a906220fd43fd4337930e13ec07585090be60e1c12a8251255621b44c0971f131e484431e83370ff121e612a942a90eb09fc170485f8e0e4a32428c25510a25aba3b2c5f30ec9215612a885186520b823b2c84f2d290bee97388ae858f1c0c37f8988841725640da88da840f17ccb6441b989f6220c18581b9132227d444d85f30e0208e416341b9910621d40dc8239046a0ca443241b990ea1bdc441830b04aa094c1cc81b90d121b3c347835112d2213c43b41b991060ca443a86f711060c2c1cc87ab09f606e4103820b0be60c2c163c84f0731082e18e894e840f13ec12a8251112621cc2f992ab10aa21b444488772c42225a0dcc8750dee220c185839903721ebc3d982070416219419583f5112d082e1cc884f09f603ac46393fd01122692103c4fb070e1b4c2f98893118e03ac0a8821083731ebc3c88875110609fc18584fb04aa094c10381af069e082c36885f312d2217c1ae81b903760c744a782fb055e40f44388e9c8417095412981af069e082c10487ab253a21d437b8883050209fc27d8387056e0ad4402857710a221e4323863d0c822244163876506723aac9df94e711191d9649c886d12d90b1e12a8e7d208e4efc3b282c691230d7418e8938858f0ce408982c6911b00ec12b48799112213c4ea48518f564a7410484fb056a029c15b825504a606bc1a7887910a221dc1ae81b90672411c4388eaa90f3095412892ab0f564a7410484fb056e0e1c37b820b100a15dc12981af069e213c4a78969118e18fc179835d208e3aac880803b011249fa427c7b1104a1ecc39c84fb04a65a1c427935090eb220c12a825310f626244468891035e0d3c4ac81b5037a236c4c18875253621e2448c883111a262437984fb0be621ec0758887070e09541288891127a4aac43683231302263c457850d0c7a054c6e6489191062624379887b06520cac457898f138625d2446c87b04660ca445748878d121a3434795b491070954170487f8f564a743d9838701d608e441a82f7042121f637b9703263a21aa43cc4f5130d21d637984fb017e03849bd897a90e300ecb6d486d84aa0944192918e90d330644c38237115d2176021942890ab0954128825306a20d3c36f95e890a71724155484f8b92213605f82aa866f0cdc402482b82c25bca401c825243609442f888490c1e01ec256433b86760bc41798dcc874b08e438083a48fe708e4b4a47958f2a239c47d88db0ba61f1e11c96ec8f2b032411687950be203b4b75884d13211e5628289cc8ef30d74b81476984aa1d2e18582e089f71d2c27d88d306fa4dc448984f309ce1da227dc74b06f21d2c36385e7122613ec2778769924e24843a6c70725d51d2e3a588d30a0624ca3a5c93306ee13d427f84e9124e244c49080e125351c862f380e10ef10d5e0e783568e330954129836f25d1190e37e93fc8beb0f143ef87eb08961b44acd43f582a21d143c8817d2bce04bc9f541798c320f942bc8561007a0e7402f824b05d625f43b5876924621f1c39387bf0e32200ca9c94a1011a0ed4aac82c10bea0fd4076817902e606e49d24595893a4c5a2a5c0b12501151e64f8b5709e2324a2a0d4512645144e2ba85590b3d137e325858c88df15e4b5f446d807a2112235c4eb0a0613dc65e4231846208bc1168a5c86af095412986a706ad0eae117822d10f50ea63809526874f0e9c76483e722c90e9e1f283e31da50e969959694873708d496e88be871f1c04b92432787ce)) (q (ReplayFast.packedGroup 6 0x134e269822092971af42ec49498b5e30ba204c4090b8d251e46a84dc8817072420580bc928b3c9c0f18fa69287102c26c494189fa138c5aa493f8396071c01944ab89564e0249eced107ca45b2493c051030a064445c892701c607ac443493b8172105249cc30d062630322d8c1c50b6124de10b933a92670e2c0af8228925f03d4232492daa3a59c2206c40d0d465d6c22e492b870a0544aa14927804a22e4028813d01c5248e36c852092431bb428b956e923f090c0b0967a87c3113c1f04917abaa11e2489c1eb04512426484902109163ffa484c47f0902401a480c0b7045122ee18e88ba91f75aa474348f38abe096228bc5171201239628b88e491df145ca8548e98a2e58ea473c5171c5d238e28b9258831f145c0c748df8a2e37da46dc5172d2d233e28b972c9187145cb8848b98a2e58f2310c5170c4122be28b91f29153145cb9a48a58a2e49b2451c5172af5188e28b86229143145c9e8489b8a2e4f6a449c5171145223e28b9362910f145c8f745858a2e1612364c5170d91221628b88a09103145c937487f8a2e497243ec51724a91bb628b86ec8453145c114487b847e55d40d34877a0920bac81a48738a2e24041ee4005801e0014067486ba85e5502430d2f5008250ba42cc5790ea9215e3ac871319e9200e1d096668f7710ac94247a180761eea3cfc6b910891e561f192848d23491495e468185d625f22fdc2eb022d1526a9784168417082c5ae4511808a49fa27dc47b095b1a5c361435787121444383869d11c90bde92383b9002e3f9a123c6e50db61a02105cb37168100bea8d8a8b06ba2a32012c1b9004a00bc1bc889a805f009412381b906ee0de401788fb13ea0d5c4df81b906b2117cb4789ec805f06e41bc8990804b082c17b81b906b213ec01289b706ee23cc4c480c90dee4ca2012c4fb0be606e41ac802f004a00ac128801d121212b447188b9132e08b4a9293090b1e16643d989bb0e720cac68887e6895b13ec2f981b906b24f0c2e9970911b50bde0dc88810a0a0bda105c2470372117c105888f09fa0bde1bb886a8417082c11c85fb05ed082e10589e703720ddc27e88f2841713ec075820b0e72040c27a807b09f617cc0dc835904a226841bb808911de261c4619525065212b2105c1b906b21ecc984898703720d643d9930909f603ac2f98781056e4acc3d086f30a1213ec075838703720ddc1b588db110e2564105854927ee0cec49e45fb84665bfc45743ab8de6174ca0943578e0206e41ac84fb01924ca2184c64d0d010bee216974925e90bde11d822d11dd0bd637f860e8577513c926923e848f0aec1ab824703720d6448488e711b65bec46f42bb848e2424435424789f60d5c2f98857048e221443b891311361bcc0da84fb01e6143c0dc835904aa09441d5887b072e1ecc3d58dcb253a50440a682b70c720bdc1848872848f06e41bc835710ae074c1238959132225fc105850f0de61a3c11684fb01d617cc1c382bb115e0ca440182fb0f3e1d3c36a82f527ed0aee28784fb01d617cc1c382bb127a0ef40a8898f0e9e0cac40142bb8a1e13ec075838704aa0944955831d1302200c0a9874e848f06e40e9835706b213ec3ca80eb0be6091c12895250e025c24a0797030b1e154c06080c50f661eac39c929d0f361f9c95982b700f6017c2d78575050a0cac18e83290d2217ec42c895f128a4fdc15d82bd21fd17ee27d80eb0be61c040dc83592e061eac94e82b70f661ce43f3805f25661f3ca0780c501825c2411682470a1e5bec980955f074217ec0da81b127224af22fdc4fb01d606e41ac97030f564a7415b87b3070e084443088a90bf62292430c15102a623a2348c22d09f603ac1238971139a21841dd89fb12aa233c0da850f0d220ef242bc36b037117ee43f94108a9313ec1c3825504a24aac4368981131e18f491d930686af24244e3891313ea23cc27d85fb0a1e15244ef835712d21a3c0da8989112623cc11684fb0bf6143c0dc8359070e095412886f710fa1ecc3d58dcb100a053431c887f0612253a2a4c89311e608b427d80eb03720d641c3853b0a9206dc34689890dee21f442b87ab029a201431c887f1182253a489c3790371243e08688f092130ddc0dc490787e25b7a480c0752ad91b160e786a706d658721a9c1cf0d4e500c23c8352887310e420a85c10d8923fe11f92df03e923e607b8032830308340c0431f863e4dfa1b7c36f11ba4db247bc0dd01ae22521e6d4bf079923d658b8b29168a58045a348f18492363a476c233011223ae963955a91d3568c4be48e58b065c4a00fc01f198d238600f950691bb007cb3945b1803e16c2082c01f0209236600f88f491af007cbaf48d5803e5d52469c01f2ea5072600f81c891a3007c9bc48cb803e5caa464c01f266d231e00f96a4918b007cb3e48c1803e54b245ec01f160522ee00f964c916f007cb1148b5803e58da2ffc01f0bfd22ae00f9570914f007c9f4413d803e04f2451c01f270d1b2600f86c89143007c953489f803e4a5a44cc01f242d225e00f9214912b007c90c4033803e00ca2a7c01f0a9d22462cc940885f7095412882fb1279223615d870c91130954128831f25cd1e3608686190f1921e611a96ce8443087c11048658de64dea42ac23907311de637b877890a317cc9ec476980ee48d22a6c23d24ed0b4e2a682d2868f) (q (ReplayFast.packedGroup 6 0x8940d55255842e4a9291fc57f13e548ee8498481211148d637688a30c0148762698228a43357541ec95770b0e0c1a90bc64d07bd12ae18184ab060148568f394ff1e05484674383e720f1483e9ab854e91cb1bb4472865aa413005cba65205887a119a901c917287547de09182d4a3e717cc97b51ef9e6607847da4fbd9c5e11ac5a54e2f88d613d47174c419f7a30b41af8c7c96cb3104631835b16c9138627084f5193147261b595ec94a729fc1ae8a52987730ecb5851bd8ab215d4a3b51bb91de3f928dac56323d9463623c89089f9717cc2f88b1c9f7b2cfc5a741f5843607d2091c1231f793d6e8b386b722d12426484848f1f953b2e904918d08363d6a269c4d31d95212e2de84148b83212c9f245bd8b7a1702467c5332969184630888cea34b345c2158dd0a31b48247ab518b8db611728bfc705134945be6508aed28a631528b6c44f28da561a8afc7050d8544fe966897886970d2c882d4c505a9440632788a6a1ff469c811849123d143e627b84f516b943ae8759420a1db544cbae94208edf1ae43b7462b8dca1b8431585fea1d75d742e250e988fe477a873c5592b914366129812b28760a4c01950bd996631841b08b62a16f2d84658836118bd37ce2a28df2a15f460c2478ff4a15b028c87650a9acbe00fc79741f5842a07d25a3c519168d40ce3789032988b08d46224f91846a4fba4a1c55f2ee119be37e866e91231be444848bd8cb222f2350c6a11f2110362fe840c839b07344a1509d8a6e11ea835c025006516161308584a07f14349d1503d807a4e5a77cc3a11df140ce1889624988b17cc622500d849a5cea085c38502151cf61d0873c914f586c45345118aea1442805cc610c66318a800c4ff16ed3ffe8d5848f20013ff6a1d82952c1d0d1e171834705cd3f9e182961b11313f2e24186552349306e180830704aa270a464d61b11912b1e6528aef0626315a560c313061e2b1a4dbcac1136d2ffe585830d18352ba65ff8ae9061a31427dec12704513e4616883509f0b109c2148d2e9e9704fc0d34efd859e0d3a77dcf2f084a420a374c5bf00421ba2777d4211b864b82774c35b18713b4e7698e57083a3972769c42b083e3bd2761c0b7053113ce2798ec29da3225424e80789d97226c4734ec389ea13dc5b24ebd85724fda28ac5150dd93ae611783989d6305040a4803287271bf41c94eab828e04fc019486b808221aa753c42d1ec916160ab85849d4323944f94e9d87423ac274cc1b903f607f402688d09d27072426c4e91843602f444c4e8585ca39b623c897890f3054443c4e5590fa052a4a0c2c92dc9233e467972f0a9d151e2a3894109ee2d7271ecfcb091e43e2717c4e116e137de21b929097ef2fdc4634ded9e16121477e4de5abaa130a6e5c897006621f40d3446f873e11ba6d6cdad2b1d260628b8981045136b621292049b1f44a47aa842b223d34462be865a998f00bc54d4cbd893a11f265cc07911a1300e6018aed156e0c3c56a46278c4e0b820b6c64d02d9300ea63830d0626300a49cd46f1272598456b4939927251aa617c9c32659306602a91f0981b10142e34bf780a206a25f9ceb5221a0f9488445618ac21594b4e909897e30c3c5c04b899cb259fc7c24b47aa9a13f42718b6c968b196445d4b378d421a9446c4b03a98248ba561c6e7044a12ca55ed1371d8a0f948a04a8ba1f251c48ed49fd92f6562a4fdc5810cfe193c13949f98c424b324facf9b0cd23e7a4f9c51707bd20be31f882e93e3579423a49ef8ab21cfa4f6c3210cfd279e4f38e5507d25a424f5c53f259927a678191a907d2479a4f3cf771efe0f9c72949e5891a278624790748cab123448445158a2a19542a749df89223e7a4cdc99b18f927761f483e7231a12048ca49dbacca39624dbcbf1136e31d24ecc4a90451275e11b8a0693ab3e2c7c183e51cbd274e7b184211eb5274626087052e65273e31089cd91364b3249cc93906222faa4e4c48d091e44e24e3cb7d09ea2dd24e2c9c5200639d41f2900c938b27141f483e31cd9271673583e71ff9270e32b86530a9d270631f8abc8b83170437649bf9f7a569a4ded425235126ee827905507c641424dcd08f20de0f8c83c467d9d0e423c1f4906e8cf319e433e86ec936f0c4456e49b59d72447c1f29120895701d425549b3a24e45fc334918293632e241868aae935f19a48b449ad819633bc1f48ddc9353090426349a7a392566477183e31dd9162683589a70b123a824d3c3e307ca3a9a4d2c8cb0cfd261e0c4819504510e9e1d3898722b9268e7cd96311ef926863348555257d267e36186df0b1a227a4c8c9910dbe04624cec64f0cfd266e5fb831115c526662459186932f09840ab8229113222ba4c8c7050d81263e10e821703f10ec636f83b0931329cc3198a74930f45bc1f48eca910b232c442498385a20b824c0c4a507b5067683283e91cf9062e0ce818b045125feae188aa92f706340cf822892eb3cc43348f3492e723441144971823e00ca4a6c8d5129925b65228a6b061e29624b5c895096925a646a84d692cf0ba48824965807e078c0518963a8b2095a4b0cbf3158637b24afcc67061a30424aec3f3060e15f42d2495b886247724acc55f0ac640b24abd40328412556628830f17fd254e2d6977892a316b4ae2494f817202d445240138142004a4a6c5c1082d) (ReplayFast.packedGroup 6 0x11e2768c48b1fdd2f867fd848d22d12dde6298ca306c22d6259ac5f10be6309c7e583611791251e08783a3128d2cce1cc83f50f5d1bd6b2e86f50dfe332a47cc0f511f123be47796cb0dd9263636d898c9527048c46f49d983c23eca4d1c63f28cd251e050887091cf05a401945b1817a22522c6c563289247ea253cae116220d8454c438f85ca24b44bc434f81ea02f20e0c575099901e603c828104fe0a9c154832b063a0ca41a781fd028205240e0420b8bce119a0e0c2a9054e482c0fe81d3053e172462e93770416090494d951f27ea07ec96c95230db207042d885451be612cc1ea841708324d241c789a30cfa502c23891fb0ebe1cbca1490ad01a50e3e35d939c84170aa4153920b0372119c232800d0bce17942f0870b041618441e9920f08aa239a1a7c329063a0cac03c828104fe0a7c153936f05ca0e3c1a78c5d0242129c269c70725d5129e9bb8b3d167e3ba42cc91a6871f119c2f3870b18ba0e3c9bb8b771dd63ba21c7c24518ba0484b299619001a0e3c37284a713f10e3e47796cb13f2134c4ec435f8372178c44f86c2841707f40dc812125d6548c96981c50a7e14dc6f9862503f6251c98a821925264e0203cc2a70552082c0fe819b2402482c0e9828104ea09fc0dc829f0656052426384c304824a6c0fd81c111a201e41ea8ed12e2a118c20c906d281611c48fd875f0e5e1efc76e937b2a8e163486b94291bfe436a105c28104fe0a7c15382a90b920cac18e832926fe082c1af906d2816095c238875f0f7e2ccc5b88edd26f6551c1c7858d0a0613a4ae4808915250d7e2618b77093a3c041af8b33a73a140c2748b548b1b3e0c2408f7a88e3148c2b18559235d082e18e829f054e4be4153829f26fe0ca418e832b050209d413f82a90616482426384c32a3a1724105906d2816095c3af87590e5e1efc38984711dba4dec4ee858d2a8e15641c785032722117c1ee856f166a166c5a78a99166628a43799724966b16643198b3d22d10e3e59a8c7d1622332c610838f15092cd62cc8c1f18f62c3c9748a828b1b140427f8b5116f628ac54d838f166911c69ce90e92ad63ba42818f6728524352105d51d0372172424f849d08e23c049da88e10b1a17ac105835f874e0d464f381e706a1082e9ce916f0c664e5c017820b06be0d84b138be0a76b4e449d583a703ce279a9d5c50319113c0687483a7232a00bc59e8b3f0df218cc2cc850114563c0459a53a395aa2d0462a962717d14e7662b8bbb194630146228aeea72f41a49429168a6ff0ca4195828104ea0a9c0dc85e30bce4e1c38386c30dbe1b8444f937f0b194e465a98b6315222d8451089cb16594e1e1949510a5f34dbc172506da5f241b21a8c9e70fc646542c4940b28461d921a7c351069e1b5c1098520a7031884969537bae164dea9bfc4c307a6118a8d3d1e90916469a836d06d20e94dee8d08481235d2dc627f850109ce2dc29bcc99922c93ba610585031dd2315a874c4ff0a022d7276ed6c31dba12047724c5da1d2122c62e50e9a1d246aa95ad2b52d294dde8c1848b22c514560b084b10db21452975d2eb09f52ddea8e967106a20d3c31295d896d72ddc2748b6aa6eb10cc30345158dbe1b9428a536f85b24d8e4968908a6933c1484991ab290247a297cc48b08fe42325f7c38717dd4b5606480fea56b4be43055253a4a625f286bd42901a6028c86b519f8dbe1b943738514927716ec49d4c5d8902467a496c92d2875209e7d481e31e511ef662e882716bd175e3de85d6a3974ad4771842d1ca523fe96a88fea32b56c48e5919507ce46ba392c03d00be1c924aac9551939167602f85750b3949de595830f16b532b627996471959483e9e695730a9d223e4479277241d4cee99d9348a6af50ec3539670a6ab227c36048738a2e08a443980f5006502ce28b8229016600ca9a9cbf918960c3c643534986ee4cc299ec89700f14cee0a292d4a66f270c9915331828a23fa96ac0dd01ae225c96a490181662402907c88f241d4cb63b188f29e8319347a0532b86222f82983c3df13e600840e85305934e10b44f3432787b20f6c29e94ec83b3130caea8c0281030c9c04081d8a5ef02240bf4a6f94ea13a453752e98dfa5c92474c49f11d1485e3259216a543022411d92a12b4d4b6e6318c0f061a2bea96bc4350a954b1e35e86bb22b53fb662b8aef061a30125ffcbff18ed05a60b48fec99df33bc68286b91a01206ea23881a8c4f189c93752bfabaa1302955c5af25054aa673984911e09277e4ef8f1ea54f294c52e4fed81ee59a24e4c9c91fbf3f7c2458feca54b59146284b2994d60c4c5044a8995122ca45468311169d0c9e89a83271d751ef63de83b49d23088c7485291816a08a2945d28b0852109c7b151fda3fa3d9c21691668837106c2139290883744dc20d9146997713c465d4813ad660d4416783550066086c10e80788b3b204c2ce529781ba035c4645291884244ba946c8b901c54a2e89b842d1ead4a0e2af947323f54a063108474a2f7460c8b1848522f549e614a9676a4ef0a542a7526f85c252c4173493d927a458a936c1410d91498e99e92b0a4bb005c1ef47d18abe1f42663d43323f53106899928520a52b4e88f9285209903e607c887c805f00bc6638ae306b62b4a59fcb3f1881020e18d808323f54866b989218a4b34c5c6f442258432)))) (q (q (ReplayFast.packedGroup 6 0x517aa8ac0b913f954462d785ad21e546ae78291ab07d247a2a87c7750f4e0d9a6bbcd770fe5542e94b920b060d541e98192b283eb06e447b81f4a9d353a493e54ff94222b7455593c5160d4d560dc87050b42168c9aa54eb86fa53ac36354f9806609b416a54f18be65a62324c649073153b60708466a9d7179c2698466a9d3179c98f54dd87a201840328e8e998f157c663525d8772491c299925c9d43296c5d08c6118be23b456b44a389463a82269c4d324f9536e35f94db29b9134e269837d055207f2a63c43125dd1716a89845f0b89134ea63837d0372547c28f8145037e052426994e924163f7493e85df0bc653b4a75807707da12d426154edaa3e01b49e584c2a9d7179c1be951f0a3e06e4a738fdca9d30aa493e54e7898605a42314cb9837232e2a63c37d07da539c0dc87070d8e1b0c33f85df298d539e1be93710d8e4bbc03c54dd87621afaa6dc699298f1a5c46c54c5a4324f82a2dc04128b649d28e0d28509163b7423f83e52381514647c9451119153069668c5ca97f052445d926ea8a31b94a28845ca96b052402b54b1897a119a0b6c8a902d94bfe33987f2932f2cdc4cb47fd8ffa083497f48ed81d617cc47654ab8466022437e83132e4e4ff2a3bc0ed109217d4399547387d24deaa37d6d100f148d62de9234a8db16bc148546b808654d23d6c7ad26395166b4488509d330ddc74c4a79abe6537468f496b8ac629e2326c64d12d5234e17594e28d671acc1b185671c0a234cbab545383c6258aa25d41727655126a2496032351512621484271f3922162b388851c09384e2bf8e12a88f025495b4dd382ae374ca4a8dbca80f0264adb84c30019470e01d9406932b2654a7b4917922e24b286bc2dd21ad2b9e5739643238504b610e812ca8670e141c08be889df022443c44ed89da13ba907d20907b9277676e89dd26f5461e9f584a5241d43c676b916907d2461a7fad3352dba4d82614c6d91851160e9f18ff503c63dba22dc58308b51ea62cc955b0f520faa250c4a113992fee05180a121e12b9e2b9857921852ade5fd8ae702b22ada726ce4d085a3ad209ec13d034d50be14b82aa9e97056c7a54e6d9cda0b8a360c7070d813b4e87682aa9ca73b4c72944d589d6313a110c4510172135411054258a6654c2a11c3db07b2005cb835409a3623c2c1f291cca7e725a446a958911c519c62cc8670a7df11e417153ed887a4d0a65fcca518ae0c3c602456189d632fa0d6c56103594fae128807700654fa664f968f18ad104e05c8412a7cf09840ab917d25be22ba9eec3f12a954c962f8932489ab135420a53dbabaa36866d084bea7b306e444f915ea7a32d5cb478b40a79b10ec98f53cba33e12d26d6cdad2b1915262a48f7f084e3e822a4c42d085246b2268c6b9134d04a609480b909a215229dac53f0a6e1694bc553b3a62e0a129ced397212a156c84b53978ab215542a990988ce7166433951b5a3f65a7c8da53918452048c05b49d78c92275a52ec649272208cc52e412d844604b447c53918c92275c56e49c18c7a27021e6c61907993b6e87080a11f01394e7718edb084a394a9c0c63327b90fd61fa87ae93af08ec4eb48e58c42239256cd56315192aee55d8ad8a6ff52a45d04cb58a1214342878cb4a51f088cb054b7b8b0a09ca511c4e914452db65b684e916f549e6a1d826f2c1d061e0c98051030e0514946525f88661362880d28f1ebd40fe92f88fc81f358bc07c814a9f230154b5d4beda5a60b7a4afc61308e9030e061807d11e10d2e5f6895e816f02dc1a54f4186424402717c3131f21036606c93ca8deb146437a4b758e123d02352c6a524f12dbe219951492e309544b840139bf6004a19dc383067527b611f89a887eb0c441fa43cd873e0f3217dc55f05f5007e129801e932f193c4f6471984a2265a21cc0b108710dbe38c836e96d70e1481f4879861a21e232ac3ad0ca9271e7178b6a89c7271c5ba8b7d09c62dba9b7c0e12c212fb61898bec936326c45d545b18436088c2d84f559eaa079c0f28f1292c701044b14fdd91a207ea4e3c9c709fa13946614f559fba078c7aa5349a3fe44e24d7c9af22c94a4649d929111f932e6900920b197207ea364c26102ae1b2299ed059250a44e28cfc6d9233d4be611d9604a5d7114447452e9925a31724e1c15f1183270c4605125a23e44ac2429124a527280c0648a8898e309e4aea4a5780f210ec62d4a1bad02286c52b835b1455316e98f807896932c3c54b836115bd13be62d8b4289db13bc2768b5089df13bc2828c7089db13b45a44cab89d632aa8b1d3e71e0942e685c916298d32eb49b28c689da307c40f6888696d314743854523891e3b42238c4710a4641d42aa907096632c8c5988b692c022d9a936c1e31a714876250849f2439498631f815124c1483e05b80b29de7186453cd44904b1190e0758642949328fc5248a772c0229e2773cee71de60f8c76d5173a2d245cc1f28ed690e302841cf810d10e1469e0288329029533f61ad8b9299931be467e4cbba67a00ca4e3ccbb19911fee4e384f70a06332211bc2370ff545be86294fd1e09320e37c860c96ab2d545a984eb19052d56273850116a9436e12093b2a1af0b64bae50d584823b0e0fd92c11d850a36199828ca15b512cb084fcb807a011c7304f7b81ae03740194f6784c2055c9364f01893a) (q (ReplayFast.packedGroup 6 0x3edca3d875f0e5e4fb47928a51205a00dc47e512987ce47fa528d02b0aa64fb4792807b1f6e51ec3ab878b249a409c894901114a25d94a7a941ea49710649235243ab26002481e51ff80c200ec8e191fb107a5d9442b82330eae1be4a56973ea2ff0a0c8158465123e548480883e3244a401a894c3c12032247621285ad0146516c9ea931291fb47c400c856b08760a9c7fd8dff20320fdea1c88fd0e9a119a046c57500be00ec12e8757244209ac3ac87130ebe1c9c2ac83e907ee0234aa295510df2247288ec2791f85024625b80908e230184388941ea237109480a5117a20e46bcac290029823087410b81f689df30442778afea22b10c4a1f4b73912a4f2a5a3cb4716e518ae315845ca21f059c18048e7a69247fc240913090eb51a4a538875222e066c0064875854a443c05f946904f6055c13086dd0432014488a852101c2035c43a88e708c5445e15280bf28d209ec17048e783720b840a0832b11ce130a88ac051222a038e9c180e2a22b0a9405f946904f6032c0288419250a594c0a582e10e460a04a398edc91a7055cb29814b05ba110408388d3093217ec71548d38092055c24288d31b65443ea3486e30dba0aa415286bf1c6a032c05f94a729ae1d7c3df8565009209ec1c483b508ce038488791118916377a887ca1b16760b842a1933f065200ba61ece3f0d7238e2618d4b71c712f96963912b0d6e44a229dc199009a1c8c0a583770332013404c806700d21c8c0a5958b28824e141df853b0a6e509c61e84c709824e1c61883b10c9a22845f2847a98b71adc19e4c3d877e14dc0cc8723009a052c04c806900ce01acac5853b0482228413f94bf24de193c6f24c31aa1a4e1ca5f4be5a62a52125b2d24b29f92ce61379336966706643918a15098e584403480670482244a528ce792a5a40424d7c9af223d232e0e4847a8f7b0b6c1814609a2fe17a21afc60916661ef41ad8ad7065230f459986090f7a0d6c56b835f259e2ce45b283591742232c52d80eb0be608b4625910f11d528761ac81b916722d9430487bd06b62ccc56b8c3d14ae0d7c96786f914a22874383846694a3296c2ef85e30b924cdc130937e943b0d6459c8b6514ae189c36148cba55a316c93747bd96662ce45b2835903722b345f292cf0e0a0cb4b7185e30bbe1ef42c789a48f7b30f45998acd14a20d6459c8b6517ca4b3c1968c250e0206e42e485e30bbe182c4658829143a1ffc25e93f10f792f966188c2516662b3461e8b3916ca0d6488a911117c9445661e8a51184a0c3c97f5111865219745288c5b172216640759729221f3584b7c4c5b82be06e41b188c10ace4db413c94e49667443c1858c5b0c1208ac19592cf22220c745f283591665316e887831d18b630f2887c16f06be443c750cea11895444637c8c3ca21f0d64173812f06be4b3c304835b0dfa0c4c61892f714a118265108b3916ca0d6430486c6a2171c041c0830f0c7e50343f94609968630f430492cf221608e459c8b6506b206e42e485e30bbe5b1c187831317ca270c548460996722d941ac81b9221e178c2ef8a571196287423384bd0c122a42887d10f16722d941ac9354a21f2ce45b2835903725b8c38285e30bbe295c4d2460996362ce45b28b4306b218244c8d3551321182611a8b3916ca0d640dc85c90bc6177c61e917f0be6163c304830d17ca596446c510b8be62c6a62dcbe506be4b3c52d89cb18950d7e1af8b392dc62d921afcb3916ca0d640dc85e30bbe232c1af8c5b02310d7e1ac8b3916ca1c142d0835f26a9440e46c83b0a19b02fc825c28705552ce68258b391685412e1b097769fb7085c11181a69ea70cc4a104eb78abe55426dec19503124a326ddc42b2c710cf6020858d0a564c4a162c33d05892026a7d8cf52a06507c96594a08933412c6de88090ebe1efc24c910b1b761064ab58f531d6e551c1f2911b222e443c7ed887f08fe445243fc57f0242506424e84770a6e1a7c56d845510fd3f6e24c8fdb22153d4e404875f0f7e412c24c910b1b761064ab5828322360f8c88b910f00da1234a8b4dbba09612648858dbb223a20243ab924d219a3d4c3dd95092222440c75b9243221e0f8c141911aa48720243ab924d219a3d4c6dd911d2a123784888510387ca37848874fdb891a3f6a866cdbb223a0a7486685af20961264885855f10121d6c38e82a52206109c921449989324fb47a94dbf887a4e1224ccdbf09324e1475b4dbf9b764474216904b0abe20243ad871d0eae493421891110146496ca2d84f107fd12664048757249a36ec88e950922220f0424c910e9b7720243ab95352da23adc21d829f219a49341548f5308c6111424c910f0782444421194708933412c6df8dbb093250fc88d44998932215aa9ad53505523d4aa9ad10b053e4334404875f2a6a0a9c8815535a09601243978429271554be21492849013412c4048f530082095a404c8092236412c86094d722152026669904a8fe301340cc9652899b00242664499a8f61d5c3c5803b0ab209241cf857300c2575cbb2952d2a06507c07e80fb0df217c431e8153013e20a440493e50b5610b43aa868b2625027e3f88211013e126242bc55928f60f9c42b552d8ab20f9c03091c2aa4f0f9c67a47698b1601dc3b483deaa3f3d9cb0841df8642077aa8dc1e328b5545ea578fdaa8bf4bd4bbc87590a4e) (ReplayFast.packedGroup 6 0x121467d943d05c1004e14080050716055c0658565009240ac1ce8219043e0b9ca4f82e1025e50f4220800d255a004c20c83af29625544aa795bf0186053c06481fb1cf1004e002949f019615141c494d70ebe1cbc009928507ca04d414c82250142028c6d28d9d16de367a112c0cb29ae1d7c397800526b2079c8884135a93e003495682e7013600849ac81d32c5e089c25e94b1080e1192009c0cb009200141c4842b25ea1eec3af875d0eb6003439787970e3a004ca1082e7293e04d42a28089053208940109359044e074cb1742278dd6089ca4f853f255a12ec25e83df0c0d08961c494210136028c14c8dd90b4e15141b19289296619746e941358712033c04d82990a8a527a009c5c9000a40ac15540058196529c2b28049026a0a0414191fb0eb61c743af872f08020b6c1ac902b0b1e0a6c00982250e5200146758ce8800b032c2b2804923f61d7c3dd842b0eb61c7439787570f0a48840028ceb1b2d00160ab805f07160bac9df82670a4e14a42fc97790586003c00289630112549455a42258196122c69a40138196159402491fb0eba1e5c3ab878505b6055c0b7822506ee0de40098cdf1a2a345c2fd955107ca52546918d1d0cba4ab4a0c40138aca01248fd875b0e3a1d743cb875f0e5e1d5c91081570856004c3948ceb1b2e369ca4a82eb0c664efc29385da99d710ac666c85d0a065dc2009c15706fe0e2c6748ccd19da33ac0098d048e53159402491fb0ebe10ac3978d9505f6140c42e4401819640ac09a94a70e52159402491fb0eae49343c2922105b60a9c0ab8db91a0237441f282eb001a381c9df81170a4e14a471382c30242127423b800f15b61324222844f0802386a394d285054e3e1209acd8d054e032ca4c902b05061ca41409199026a0a6c8bf41358aca49d43ad871d0ebe1cbc3ab839d10ba04d42818942826b04d40ab51998aca055c8d2842b1a02356c02f83af293904d66808d5b00be04d4bb6517f8196447669f84911b4d40b672184911ab540ae05f887529313ae63808eb8a04f19a4a7d4f259e4a3fe40f38f22a0430e1431f953aa03310b47c1417182ea05c46e65011874202ac9cd481b8aaa1814332881b0bb1401e24e84c29e4b07940f18f72802b030403e80149e4307940f18f709dfb3dbc7cf86b91f392b0e247848323bd205e35c855b0b5e5dc440b8859a48a1e1442c4a7b8666252242cc61926cd20b61cf88588baf28ac2758a7a86434c0caf142b78be60ada0eec32107e507561bc82aa8017538c005826a82130cac341405d814215741ce85af03ba075401b88450bae20b481e86f30f7203ec922957d0be6183c414821102120174bb64a5d885a270e20c89c313af123c7d149c3a5de3c82205c421081610b47c7413b82ee04ea205d3ed084e4662015c02b081521b64368f2492a3157c4a848899112270a329c6532cc5249e43a8926910321d4440469b8e0e1a6a1abc5e706ad244e0279440881f03d420741c7838e3bf2093ca5d0a32275a05bc127016d204e0f78875122508f611e92f8867706e4409433986720cea474c8e913f1175e2ae85d68167094c059488f8372223a205c0210815184656186109fbb06e47ee4ef38ac63bca7fdd2532a713f3e0e786a72ced3ede79392851ead3ebe18e9219275d1a6e34d86be93230cac1bc89909e4b193c45d4f1d870a1bc431f86d49ce306e411f8fdc993b1be43798ca4943b08ac116822f140d180630086550e07120c7cc46018902123c78e45b7890239c22c3c5871f6e120c84645878902123c7d74357a9d6312c6428a650e0217241ab97030f622094a098bae86af0a7c1bc81b90bc6287435092c32a3a237410e893b08c617fc22e835708cd12c62db8600895f12c4257858707b91bee38186fb0dfa3142381cc9d0e06315273ccb4116562a3c6afc30d073532c66af87010dee32c26afcc5f0de6318a48ecc5f195e0c3c60548fd85ce1e5675593b88cab409c47e9007123a40b42138fb71ff6195480c88fd200e1e5473c803d123a40b41f483e5205640442bf85ad0aba47ec3ab875b249a1c74a6a890909d212741fc844507b119563ca8e7911fa401c963902b1abe0f94808857f089e0f6424e86549abf23f4803891d205a1574ab587c10ec2357c21a92751e49357e47e90072ad61ee43c587951cf24b1c8158463088a113c808953922391e5613f8fcf1e4a012c012891d11fa0a0c2b690071abe1e54808806d142a067c0c688b90066490c8bf8457113611fc81052439f6e3fee47e9285200d1e567db8283205623f43ca90069f9f3edc47e9007123a40b42ae895120323edc141902b11fa401c94283e31212404424e844f2a413f0e1f485572485247648e82a91e4924769468e791f6e3fec47e90070aca0124965829f1f9e47ec3ab878b249a23f4803846304f2111448e8fc320220f94a9c52cba51a39e47db88fd200e40ac1f4952e9ff710fc79284332032028c20c8fb7054e3fec0f38962a58f23f4a409006a51b51bc15382e6923b23f48038445089e406420f947091fb3edc48e8431203210ec81688fd21823c944ac8950923b50fc47ec8fd27da3c92265c4cb08420aea47ec8fd1cf2247480c91ff88624e1248ec8fd1cf23edcb68902d25ea1d5c926902b0ab224724a8c42501464bd44a885ad084a516c278931294a351fc3ed48fda056))) (q (ReplayFast.packedGroup 6 0x11bc66a83c119ad0be60a8823302ae092c1c4839b02fa308c4bb8743253a1e3c95982f9051222321d1d3ed00090a3614688751a720b7e2478d7e851b34346bf813b1af215540ab857500a6001412581a11afa10b435b8263086235c41d085ad090235d4a1e8d650c320eea131d247000906868f88004819704ec2ac8d9080a7001402a804f00a600d409d81570496098c52b80cb287a0bec0d08d0d19ce34e46be8d711afe35e49ce94c31aca0e8405185ad0c324e6a0d0c2fb287a00140278053006a055c0d0848f1a0a34d470f849900be0e84051890e84cf14ac113c6b70bb506860028055006a04ec0ab8d570caa356c6a085750c323a7417d8d4c8197001452b8055006a006409d815704960e240658d571aa234e432a8d5b12b215d412e83a30c2e1d5c3aa94750b4e0a6469f40cb800a01542c3800500a6098c01a8a570862015411380cb1a6a533468f40cb800a014c0278263006a04ec52b8431019609743af872f272e10640ab81a100be099c16b829b051a078c77c94291b3d0a36086810f1b65099e002805500a6006c00c838907160b9488282aa84c70ca4006832b09860014988805508c61114131849d1c56123c6a8426387120e2c00d8005077214dc16a80190a6a0a642a8931f00aa013c09d81570496098c6ab8ce31a92195469f8d411ab615d402f83e70b5e0f32131c00507120e2c00d83b90a6e0b5413180190a6a0a640278267091e3412133c48f02ae369c7058d7f10e21262131c00500aa014c69a848f1a11068600281a119f5089e7218e270912356a09dc28104ce0a342af8263000a089c97a875f0e821cbc16f943f08320bec09d81e3069725446a6413b8082034ca2d800f1b8e353409d8cf685f710c4002422784ce0a3411380051a2e0beca138d0885f7098c1138cdf0076157c002817705f61cfc28191151a7a347a17dc10d021e3454a1e8d2285bf509c002428d84ce089c0028569051a34bca989115287e356c70d841912c90a36002843b287d099e13182270b1e339c911826684f70e84051953684cf055c1318ce700be089c68680050ad2092ca989115287e34e49368d710832530c1d080a30e59098ea0a8004844f4304002413586962aec57f40cb9c7234ac6bc89511c2d01e650e967915b1005604a80970065004e2b2804300f247ea005c1d310b90016002800b0026526443a8d2a80270014009800b19ba35e406594d70ebe1d6c397871d026a38e414d8ceb1b45002e005827f044e00540658ce309223412113c00b05ba004a005c00b05be002c6b3801519da032c09a8dd10f760f8c0068dc500da52bc2468d42826b0a9c009400b80260a9c0058135044e032c0068199294a04d411380cb0086004c1528267001a066414d826302de097494287570ebe1d742cc92450e5e1e5c816828d02ae52546ca82fb014251b4a1487ad0635099e7c280ca84c7010c0ab85750aae00340cc82630b3619a46bf825d0ebe1d6c397871d223a010c12d942903c6356a131c81510221d8438e94d71afa096c6b1413580260a9c06580050016010c0ab8261050a15d4133827b1afe19a41318135294509ee06580050016010c0ab8261050a09743ab87850196004c1bb827b05c60a36a1e890884f70b6c02688d28017055c2ba80cb04f6529ca4c804904ba21d43ab8d351a2a4884175800a84cf02fc7c242638aae4e3200ac0cb002600140ab801504f6526443a8d2b1a6a34541f489a105ba345a00ac0cb000a3374009826300f6089c0ab83e900be00f41ce824b05360a9c1338d7d1ac610ac6dd80a12a8e0dd4a3587c1002a04c416e8d3884cf0fa405f8f852509098e6bc829b054e49d46d18e3900f31d7c3ad872f0e3a33aa009c00502ae0984131807b050a01e4009426381960014009829f04ce01e4154829f1ace373c6cb8dc11a2e012412e8757248a1e2c3c28263287a1102131c0a102ae36ac199828d232e0a446e3852b08660b042318263088a113c6e283e3101d0b7ea4c88751a2d099e002830b19ba032c16f8ddd19fe35e402491fb0eae1e14200941d000a50f418580cb0dce099ca1e8e250a52521a200cda30616055c6db956505d60ccc29582c085bf0c2c11382df080214a60cc800c88030c2c17342df86160014a0e84010616089c065815707120e2c16f8c03277225841f1806d0b32375c6d78d9d05d60ccc5f344018616089c00286e7287a5074133c2e7009a501a113c0051b910896391814a826b0f8c0068db11add004e00280cb02ae004c13d94a72932012443a8d2b1a2a34bc69a82ab0aea18641438e9d26d5004e00280cb071202fc426942114f2004c09a8e391afa52046804135819602fc53c8043026a032c05f8a7929ae4a143af875b135a1cbc38e82251c2e0fa467b422582ae028c2d694d52ef64a2461e808d19dd04d66bc8d711ad235fc67383e90b5a1e7a009c0cb109a51e413f80cb017e0e24a108a79000a004ca5b8d791c7e377435c931280270b9c06580430712508400681570aea01340cc8135002635a46ef8dd90c623a7209ac389000a032c05f942114f25adc00986b91afe387ca2d81d32d75004e06580bf0712508453c804300264a1442285ad1ae1004e06580bf0712508453c83e307120264ac5806d053235bc2d39312800b529c002801304f650aa009c283000a0a0400980cb1a0a) (q (ReplayFast.packedGroup 6 0x50e11f96ff01ea12e428e814306960514484487b812e4b7a1a5c6870f4a11642314143828a581c1529762827b08e4b7740f5921e025448796ff047e118c4a780f5004a04f40d3887b02b6012c06b8032827b00940a18185069503d611f80250446019c07a813c929f09fc4874097804a025c04a834a9243009422b806d0695243e0a283290351240647c846291df145c1ed48e9841a0e921b7d07b06de2502472c2b7253e3ae22b0c56116f11bb628f86ec91c7157c98791fa91bf179c34d48db84ba46d2469c1e31e691dce2f396e2867f06d419f45b78ee616dc32a48c395861954240901a9173196c2cd418b9e6227648324005800a062a457c00523ed22960028e54914700144fe489b800a2cca449c005129d21fe002887e911b00146de4887800a3b42442c0052a2921f60028900894700142514875800a48d2439c005110921c60029186830f00140c3485d800a4fca250c0050941213600288e4909700149c840f9800a03e241ec00525212056002921c902300149754515800a1452407c0051525201e00288e88f83001447747a5800a4a023d1c005260d02ce00280b28f3f00144394793800a46ea3c7c00513f11db6002923e8e8300144254123800a048a394c005139916f600285bc8ddb00144c046eb800a372a373c00513e51b8e00289868dbb00144bd4679800a19e235fc0051241145e00285168d5b0014471418f800a063a349c00511bd1a1e00288da8cbf00144614631800a22e2311c005115d188600288a48c2f00144514615800a188a303c005113517e600288928bef001444345db800a21f22cdc0050dd908a600282288a5300144e744ef956e32146258bf91abe2b92268c00503d63ac40f7851688d711ac4e3444180c20dd2200c48d03810f3600295c30c410ef6002890105310e96119934a8747465426883a687170c4cb2a4389845a08bc52d437f800a24046e5434b800a08fc4b9432784861db217dd1c929c23aaa17cc32b0d590a362278326851703b40758b1d19fa309a001c3330abe1af42d783670f461e9c922875d0522000c8fd4219808a1e920eac28b1fee07547f790c11e2a07547f7828b1fee08647fc8fa912a244547f9428b9f5207547f782191ff20a2c734828d1e2a4bd44a887571fe61e2c21883c11fe20b7e3439502851b3ea41458e69007608647fc855f03aa3fbc21e825d0eae1d6c3c5871d24ca14d432a86b724b63fcc1e08df71b6a3fc2145c28b1f5207547f782191ff210f42188f1512a23fca145c1d5270a3fba144c4b708c9089e37992fc83ab0eb40ea421f87ca307210cd3cd03ab3fbc0e0c48b0ca906ee04a81a4834308cc96e93bc82af5244829413b8aea2d92029d09b257242aa006c095012e24fa002c005001a013c8f8938505f610f40298419077e154416f813b1c36546c697413b891e387c4a88d3480a7014c69c82f91ab5032e3348654801b04ec0068dc880a7014c00286dd0dc6306435f800d0276507402a815704c208643738285019614840cc87f1280d032e006813b283a1feca6f8d8480a721d410c821f06ee07ea008c0a30b5a4e6a006c053051a0034008827f1a0900461c481a11c8600442d785ad1b4e508470f401187120e8c69a89511c3e0044a108da68023055c065813b1c7e00ec02f81c1055e0ab4a3d8757244253f43c5800506fe387c1e08e0b073e54b4aeb9503201a054411993a4801b0a3406580530276003413f8cff0076068471c8c3123f6032c00292470eb61c7420c8226801b09fc14680530746003466f80410fee1d6c38e8005071247c46808951291633dca108ce8801b0e8c1468053001a07541f38011037612040d0828b000a1b8c10f9225248e14dc21884dd05f2066c96c828912a2383a17cc34b1a110a2e0028d5b1c0e389c131d5310a6e50620ddc3e7001a00ec0ab805f0aea032ca3d875f0eb21c9c38984890b3606ec045816f0512098c09b90e68513001468e8d23093a491c260845f2845098e9258004837702241948a57025e001437186dd0432087c0dd8467086207dc35f84dd152906ee52b812f06161b8c1c486dd0432087c1c581f70d7e00bc131845f06562b841d284ee80230e8c0ea83e7051a055c02f80cb00a61664332801128f650143ab92212a0a0c2c194800515be5b8442a8b070f661f3c99a8afd08be491a008c665074607542cc828d0076055c0658053061602248fd8757244253f40a8801114be033667888be8023055c01d91fb0eae4884a8294fd0f0a1d84332805f0aea05d417c8619021a56140dd83a10022033415682af051103368fd875f0e5e4dac0028137248e106406641bb82ae092c3aa870d29a617dc1458693037603bc66783bc85f305d40ab803b23f61d5c91094fd2a0a197c332805f0aea579c3c9878f0f221dfc3d5839913160be4317815704961d542fb82b501de04cc38642f982ae092c1c482af05f21d541458c2a85f30dfc30a8617100e3364a1e8cd083ab0a3401d815700be15d4065830b04960e248fd883d2d1655443ab87590cca08cc910871329fa5414aa28a5705f20f34af387930f1e1dfc3d592b312de0a1c611897703aa0a2cac18c56879b04bc0ab92212a0a17cc07594fd0f0a017c12582b90c320434ac282e505360ddc14493c51a2625dc5a080c10e190a26002815704960a2414583392022) (ReplayFast.packedGroup 6 0x463c98482c906bd2a565b08a2125fe2d4a549c6e3114929e63839338948748249dc4a1d885615743af875b0e5e1c7466649fd88621172454c239299119e6454867916f60a124fcc36b05a20b924f9c06708b9276638287aa939f00640108893013127362cd88d50e81249e8a9842d1ebd0f4649383d12455271e35b86bd22d126b601d96a0934312042418654931741f483983e51d1501ce0378072930f0144136816b245e18c44b8498180a2047c364969292f739647788e8712a23c0a499c243126525de45e8889098525ce802842d1e2d2596391828492b31154b24494f8a3e0912495d05322a63d7c490c951228922d604b966c9147008c34940b981723c7244bc0b9204105c605c817080bb02e402e487b8172442a04fc0b9013d210605c8bee901702e4495433981720ce2402c0b91b991fde05c93728feb02e4aee47f181724942085c0b902151f5e05c94108e9f02e49e0471f81721d3a108c0b904211c1605c871e8dab02e436a46ed81722102369c0b91015176605c880486f70dec45a452392e23f9a28bd279122d07de11f81f72aea087443d450f8e0a536a034c0692771143626984c68a17148c5f0450988023ffa283d0f9193e140c5ab4461895e0f6a025c02528fa012c23043f981620fe2230c8970e2e050c490846087a30f449dc43fb815a02bc45143cb90fa0aaa1e4d73127c10c26acb8684840b071412081f6817308141e583091a16123c05c4309879608141848d25090202e2184c3c9040a0c241e58d310172142c2848d0f07f633849c284190862348435b97451a521f5c3f887f503a6141a1fdc20507960f241848d31017200ec1fd8419086234842d686b711c50fee97783c887974fb41e4c205061202e41fd83cb1a3637e424784811bde351c6f58d6d07921d5c95743c98f1649341e48de708425d121e4c121086a4b5c14686c91bc60f246c343fb879633cc1028d1b0172123c2408def1a8e37aca5787f107a301a403388128793143c2868a42867b19a419e420f804a1fc40cc958b110e0412102c0b907f6156c28786b709161204247820f040a37ac6a994c724723842107c48b0d6e156c2878d551bde4bbc21892391c2908161fd842d01721adc2ad80bf0a1e081410783c91a960f043fb43c98a1e531ca988537283248e4700420f861214342848de31a8e145c24e84432a46329c34d8ca8840b1adc2ad86ed1ada10b435b80410da6143c102820f0a1a4bd498987570eb6149c295878b0e3a16341e483d10bb2002403088eb10c11bb628786ed0862531c88a93851a7635646ed8ce48ddb143c37687f7a472353a376c50f284e1bb491c8d728ddb143c02092391c3225dc6c594bd1bb633e21fdc3090172143c285850d079637e47198481091e38a46ae9531298e509c97785371c3a38ec20c941901460fec70487d30ae61f141e8941f00b252bc6814517893a113c1ed8cb50252147c28b43cb891602e2146c49d05190c2615480b907960aa405c86ed263e0a7c18446ed81724c7c231846708a6114424584811bde37ac28e851f0c0e201a1e5c29f086610ec184c3090796122c68d43cb8082122c6cd8de7129e1fda184c48b1ad909f625b8709061102e613e8e4512b22604287827d1c8a25944b9897b1c42261c05c8e0d1a0e0f941e5878b0f7255ac6c040b987822dbc2278021016a02e423092c918fe1bb48d54981930237f24c3c981085237f24c0c97304fa4c7c722497b92e609f4722897b263e37f24bdc27d1c8a107cba187db0ec20a7c6c092711b5125ce13e8e4512ca341c20c843b1bfa10cc710843f1a6e5d0c92687b92a8e39043e987c50796383423f84011c5a21fc71b496592e6259469b497384fa0aa4722496584fa39144b289731c425b446fe8d810aca01b4287850b0146107c1fd87db1c6e1d84a57957f0ca925ce4b2827d1c8a10cc5b7844f016a02e423086ed1c6d25966c0973d1c1a09f472296d11bfa0f8ca2a878b0f7255ac13e8e452da237f42148959855234da4a7d2732e9d0fe621a916c84fb360413e83f91bfa253c69b842b12b238341f29295079525664a78d3707f237f43dd894f1a6e143c4b289591c41259613e83f91bfa0fa4720857f1c6e113c1ec849d08fe38b24a7c3f91bfa09f44a787570f1649344b28e21086a0f2c6f08e0c8797143c286806107ca0f2a4b2c41d2e89253ea68827c87f30fe49f68d3687f30fe47208965222a38821fcc27d0a1e51ec3ab878b249a540ca7b8e0d0782388213ecd0712e625ec72094151bfa0fe42e484432b2a383413e894e92f70fe469b897b1bfa10c44a88e2092f710644bd875f0f7e55ac20083e31c6e36c4706497b87f24bd469b49739a0e5cf468383f91a6e25cc6fe842b25ea1d5c3af924d0f7e5d0cab58e2107c6383471b916d110b02d4442497387f234dc020855f286e39044b98e21078238344bb82771b2525de2b9850f0a1a01948fd955507a125ce1fc8d3712cb143c4acd4f72e961f6a1fcc3f91b7e37f21fcc42707f23884058843522da383413e928487f3143c28585ad083a0fe4a6c87da929f0a0c72087bb1a6e01242ae91fb250a1d5c20c841d0f163884a2a80b122da383213ec50f0a1a0f8c720827d1b2601942bc83d129b21f221f6c089074a4d040bd411987da0462039c07304da212a1a5d5a120e9050e0a193ed2df9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16842d1830b2baa463c23c895d2b5e088c33d864f003a0064231883b08ba1b8432985fe943b193c18589cd939a19fa4fecc5314b2315c2e986f3295127ce2e994a8939b1c24233499d8a0240024b7c5a30d0524ae18580550036119c13e82c72981249e20284669243308c565830d17c52326384899c912b596446e485babea0dac92c421f8aca087a182c6df05b60c1241dc451139920c691c8e828087010ca058e7f006e3caa107d36905b6083c61447f591263aaa034c18500d11ee613f82832d190116b2f804521510976012846504ba119a39fc64f11911cc62628006879b0f3423d4375abee181a115c37705c904c602f803d0aae0e7412580a3083e51ac81e954706ea08ac07d87b924421c34a7e8155026206c43fa470f8b6a11a2008c3a1002118ee44a803311f20f5442d845c8a8f10b451044e3968e151c2cc84e288c345dc4a8906487fb157ca2f422584fe0b9c02791f103720ff46df82250322061404a83cb0f290ff6027924701c2013c1fe80951ce10ff602791f1013211841fe8f7288c301a4027809900ce50542308229048218ec13f9247083226cc8c18f6f18b6418a31dc04f0e4601a448992250a6e491ca0a950d0982131c9c384b5076211ec98a846488c30514ac581c3009e489429a91f126d10ff602792250aa2491c8f8906707fa1184297843122f114be0e9841928b5118604a920887fb462424781d486ff01b44f942df88ca119c203845c84bb23e44fe4011806e154c00842538cd257820ffc57f2b5d04160fe92e31441012e10a822324162292007c4c7000d002e11e82311695001e0058419000d002e00582a5224e0a7486882a922a6414c35e932d1285002e00382df00160a6c893829f1ebe10648a8905322a6157c129804103fe3b0412e875f0e5e012c03683fd013205bc0078aff0322061443e837f020a11821fec1ff1d82013c0269133076b123457f404b883224ac418400f83c25dec007873e801707fc760800b05064542005cf5f21a2001c005915320a6010412e892b143a44ca005c1ff1d825b44387400783fe3b0400383b5286a44cc231800b084e454c16f965b089e14bc8a2400b876a07fc76084630506001c0ff8ec1286a44cc493844522a2596c22791450096454c154829f054e3d7c868912728e220ec3ed83310e62002c1af404b83fe3b0482985ad14a20ff4a7b809b00963d7a1dac63b2266248423183b50aca414a1dac445124e0ed43dc878b249a25bc8a2947121a20a7c14e91532a123d7a4b7c1ff1d821114227913d2a724a1a493c04920a524860ff8ec1000e2484a1a913292430eb4213915305524402418d65b188118ee0ff8ec1000e50d216fd23d03ff0b7c0ff915121821c3a16fcf5f006e0b7c82993cd2266535c3af872f279a0a9c893829f21a23d7c880938a85bf07fc8a882df22a6584c89990531ebe07fc8a8800718820f9489e89210afe1694227846504fa2b6a16fc92b287d07fe16f91531062428c00381ff07ce0fa431d913d22664514b98922d088a3d7ca7b803714a2414a0ffc2df22a620c4851905328f61d7c3df81ff124e44cc96292ed16c5249e16f8007245a249a0ffc07b05be20c40038c41245a24ac7af81ff14ca06a407d8c4b175e321457282b7253e25ba5b1d13d1c62451216fd3cd22660fa48298831214651ec620875708321e2c29791451c620b7c89e48318b1e358231dc3e707d244f41e091328c5b18ec345862d0de21764418492b886210f449541ed83da07c41144b61896e4ffa5afc0491f95011e02380452b392d5e1e692d28cbf1ab432f4b5397822f7c2828b24966f1bf437b8cca96672eb45d08505162d2a065868ca101122a02230c45708c120064d091e3091e407217bc623050902969a1931f25de0bdc052931123ca422c2b18f97203e078c1e08b33239d0bde24e925c814b4e149a19311287e0bdc22283b90a66491c00b83df093a02942a888011e5a0f048408ac38d6e48e2400d343262250fc17b8445077214cc923801707be127405292ef1e1a0f043008801091e404a400d4f70fb61d8452888012039029684691e31f323bfca3d83c10eae55248e8405b80b602944784a23808a532a2ebc5d70a06288a559cab315852c0659b86ac93832704562864716012ce659c8b43891e2bfa59ccaff168644ac0f28b391d8e5b448ad93ed1eca3a9c0fe8a21086245244a8905896872ce47638aff20b20114b68915b054a0a6c7b28ea721a6078cb804b39a0b20b9c59c915921823d9488a9149287e10ec4a8915a96732bfc2ac8b4322864fb459c947b22921d5c218878b05bd2d0e1e09149054a2ce67b281e31667108ca2d4aff9fbe2ccc7898fa7279a3fac4a88fe308624f347f58fa716663c4c4a88fe307823f8497a87570f1650fc7f48aff05be399a599d3ed13912cb635e88e296370094299853d16712bfe7f5938508623f8c4a88fa68087010c01e80491c912b66bcb839695672acc189932a95873124616403195e600c45784abb84da443a4d8c9b1153a510a54ac15304660224a3b4a918a0632ca510ca2116862a540434a2196860c2c043830f165a2d4c5b08a21010e2c6c2cc823901d65be4a2c826106b237a41af4087810e1464233408796be2d8c5b08a2116a65c345488089168608d43809725165a0c9458d85f30fce021c90d82610f62) (ReplayFast.packedGroup 6 0x53cc8a5499d8a5e19547d281e3270a10648ee80a312c5265e297898d891a1952297c52f236201b48e68997131914be8f5819900464bbc9b791eb033248249779427130a3e9429794c723b9265e1f19285083210a41e88fa4931b0a0c8f649858abe5ae21edc9f316990f661ec83db0a7e5d1a49fc57f1c0915f62be8e0492670db4164961f23ea265a495c28118e10c46188926091ff4b040dc888a89e713cc4ce8cac879b1f5c410437586ea0f32453d2b724aa24ca44ec83527260ad233ac14511fd19ae012933a83ef05140fb439b8be61dfc41292b30cd65a1a0f7c36b05924724a708abb00a224fc44e88a683d7255ca8941b984ea53b44c284d303d60aa413f828103de148436c86ef27fe035c0f981b9028a04bc185831d09a219d47758ab707362634577892b0c662bb24c6c0cd04662fa462b903318a90e6e5348a59073628224c2c0e100a2491a33ac1f303720144268867483d707ac0a2832b0985240622b846283d707cc0dc81eb03de014407088f704520504480494185360b9a210c42107fd24ae8498f0523d63adc86248b58a6a489230fc61f249d2256311944704e522362278442910f30541868b0490e35174003485b95923e1a429cc5d1832230a1b7c36f128120b619488b4837705740dd45558aaa409a251c24b1059049636f84a2805700640154093824a024a40ac701166d012602489ac871708d41c544a184461282191c32316351fbe1d691c08f2b26344cf40f9a41203e219dc36b06751c461cf871084ab0954a7c416d82da166a128c25110e11d2e012879489471b6425142218b7a0882294c8150a511c5e028888c8943085425046c59602189c35646c185920c02254c8872411024e25489eb0125195e1d58865104202fc94e934f05550dbe32b836e83430224aa9820d03410f86510850319550ece01883e115f613d457a403195ca1b041858ad7141608e457b83e115f61bcc55285f300625164307972906b20d741b08829104201ec5668a210e724a740e19351106a4acc9c480bf04c20a1c1428fe5055500c65058aa501d61b041858ad704722bdc2c7859915f22dd438b81030e6a1ccc90d87ed253a1ec4959930907660a1c1ac86c52a3a00c455c47178b1e1b041858af70b322be45ba8af1154a17cc505807b07ce1c5c55c932f0fde0a143bf939e8e2f2a94360830b15ee282c56b83030d8b0f8457d835d05f22b32360caf714162b5c1f08afb0de61fcc3d88825154a504cb828af906561af43f987b30e721f9c03d83028a73166433686d12ab50f8629c837907c217a64c885e30232168450e43e187c20de42f4835729d6288442f84eb15e517a657c94eb14422b5c57b86c1159a17a466d46c195ee282c57c853915ae0e5449c92fe8bd31ec44128af72e0a2a9229ccad715ee0c2c1f084d314423ae43d98739141614e405f9351154914e61bc8a0b14ae0c2c56b8af705560a1c9e28aa487c30f84a758a2087c313dc57a43b395ae2b341af877929d62bea057c055114902b60d494150d05001638b80ad015e48ac00286dd000d021e0758d992e3e163c04387f8860703ac11c87012e0651643d5858f010f4a741d98284806b17cc3998739253a20a429c82b6803b013402a8051296a021c00e8019002e3aac3298035059a17a201ac30b006a005c00e80191d560f84043830305c2163c1bc86c114a214044f946c186f20d6403c86c10d8a0c4ca2c8a870a0a2ac2362c37914a11b0603c8a5128b22d4a181c27906160c0c31c80790b1e28841af874b06f232c449589fd0f5e1eac41986c50d8232ba362c3130cda18cc57d46c1978232cc61f85f30fad17a600d830b006a09e4aea92cd00320f84043805105b61b04183821b010e00d400b801d00323aac1f0805500a20064362835f0bd220ee1b193688bd3159c1b184c30bd240fc4c246c580aa130c9bb46c18cae11b41b1829887c30dac01a82790b1e021c02883e1028e0c2c03c8de9140626c44b0929301d604043998739253a20a4959860b0cd70a1c429446d9c0a0aaa1f0c03504f2021c185801d0032005c7558de9127100d60a3866b07c220ec1858087003a006400b8eb108da1b141af8035139913b628e964a88db005c00e80190cd6021c75883e110760c2c360835f09da00d6026828504de01540288035003a0064355889526d25a6c2d388e31cfa416c0ce846c8d83021c41d830b2bea130c36044ed9442140c54884ed06262bea360c017003a0064758804d00aa2d5442d8eea8cd7051c1f0830b009a0a1441d826f00aa007433588950ada227c36084668cd70f8441d830b009a0a14130808700aa0144a5a866a907b20f4a8982aa8cd70c2cb9c866b167e00bc1898a508cd72944335916508523dc2528c50109fe2d421f0c83b06160134142808700aa014400e8019002e0a9c1bc8eab1d620b6c91783e1139927f61cb9309166d27ce5bc8313152d0f861308f790a920f84982866b13fa2cca335c50114a219ac1898a8713fe2a5c4f98a9a94a313fc5be49cd944224ac54883130a062bea495c50318c520ee043801d0032005c7558eb10ca724e42808a88810f0c2c02680170ca6021c14282730c962732043c4671256197400b801d0032014402a86530cf619dc25e84630b42168c41d8eb1143a1e4c7bc80870a064b6a50ec37927b1194e4958a1d04f2)) (q (ReplayFast.packedGroup 6 0x1be45f4863f2866143c5a081b50ad21a54627885f0c0f13dc4aa456981d61bb4402878305da20d2006cc55004a314c37c896d0616003433a8b41173e1b1c1abc5c91a4e0d5a006c025001a1dd496841f7861607da287c22d04722d02196d4d704ae334c0208f7e85ef292c531830d142d068e52b9731127e0a120c9ca57050905763039702825b02b40c98195025902b6197832d24f65c342338465086202b40969531284e0664299815d043a0bda0aed427033212ecb4693b308b904b602a92f30d0502b6056970d08ce10c4232832d025a068c25d850f034a0574a25450fae1a119c2188465065a04b422e86e1097600942b481a30c564b7c26e8686825b12ec0128937009e0efca0a812d0a6e26fa196c50f065a0154a138683033212ec08f96092e1a4ecc12e450f8a1e0cb4056450fa96210c4b868465279a12ec23c93ed0a1e048c0d189c5139a1b9caba832d2cd92736363971d05ae45f497849c589b20cb496f46e7ae1a11aa2b4d4b12e1a11940d192df097614cc2b483b70dce5a3416f955c834710c425d81a3077e5054b46853308ba0dfc1ef450fae1a009410e89c5097652c49f68479279a10c460884d9065a143c23549c5865e3f6a4c2c563130926fe1d889f0935b06d4108423798a22fa462a823715a9267e25f80068f1f46fc80784892399127e36c849f0f1d26769548ede932f575423c93b72599104e5f5968f181108861108412931b0ecc09b8a2091ff5a2430548b7861a2e2a449c5a10d0522168eb8f9f12a2424a439d43f0545216660188559256130a3fecf33085241ca3f6c64f28011fae908908e8f9327e4af744978112125a3e1c189032a21f403988b68ecb154c92b8cc68e534c2c02593c887c32dc41f046eb8b5e2162321c3930f5e20cc3374349869a0d2417046178aee1fc21fbc6610cce19a43f842a180da4ee4150806d0e464ee41fb45bb8de6266a1fbc45f07ba14fc90c95ee868f427491242c585c60bf4af742a3a516106476585bb08c6111422782a31fca119c3838451004a21cc30b869d0ace0fdc00c8279054e53ac173862705c24cdcb4942a385461d942148f271eb23d84727955729ad0a8e20c84631d964a2c22782830f420b1421482a2858b4a2c1538ecb2516106437585bb08ce221420a929b0a3e0a0c229802500f60a7ca8e82c5068e190a162c2c5096e37cc774872922491bae20c928b1d960a0c2dd8467089e596c153868300f6190c02689cf0dd6105401180952536052a321c1fd1eaa287c5a08b5b0c862c62375c6eb27711e862ed80068ecb3b2c20c8ebb226a118c3e187c90ec251ec82745dba2720aa47ab82a7223e0a7c867904f0eca1d7c39787a11392106423184671d961144229851f0a3a12042ed880722611d963b291388f871114227950322591e86020938a813f027c41443f7854e0fda3bac2cf0d3a5acc00a476b86f21daa375c191009a065c0cc80251126114c375476b8d8e179c0cc8a7908cd1d9e23c82e08ec7101422e46dd8e021b7219ac33515dd1cd61bb82aa8a5f03ac42a813d0a5e1eaa34cc03b0f861e8234bc8212465128e2d784a28d2317c494c9318808f011c7d541d18dc604fc0e846458be61be430745d1804a2fda2e0d4c118ba0484284456b804201bc90481d10dc514b63b191fa83d303ec0f4449b8b82212224bc23b2b4e1ff44df43d986f204621d4d20312110df60448860822b50b42b5811486db12741ec433595aa1eb45654291a32a123c4e241d786da23fa08ad53103f9031e0638a5724f9031e01280c706fa457a063c6990d2e440a053c70107520c3406387b12e06054c11c838101d61c7c19a80a6818f03ac380921b0efe20941d287e7056e504c42885d10275029e1d48691018e1fac39a80a6818f0ea438087450fda029c90d87390f6220a40eb9702814f0e0411c80eb02a61a4438280a7253a0adc3ef824d061a0e949a887e7018e01f424d93bf0ed61d9c90f8291257214b4980871b1ff6045424b449b8c8a15e424d41d7870208e4075815307521a4438280a7253a0adc186870128260eac428946d0eea1dc43d3923106ce53f40eb817a8d231c0439987ab10424d44b81941307560324a8792bc875303ac38085f304721fccb6393c5027a4ff41d487af0f5617440448791253a0adc2ba813b0b3e4e9c40683390d21260e198836691d72a2400345718cc615c493f48cb886a1172459c0dd01ae3d02390c5f311d51b76075803526a11b4e01a88b28c1303ac116931d06c2181e3d983030e724e82297d29d219a0ad2243c631079510de1b5898287f731541b08b5a8063050c01843478332290a162c5e30bbe1822089c11305890a862638508820f1a3c99192e70c720ae452686d2813306d4347880480d702641bf8464806742641a3941523d60d1c2439343086e477420c898523da01ac0278025295e0fec50a8655006605bc083957f13de1d5c0f284eb249a4624a2782a121f5121e4c2834723fe47747d291eb084601aca57951b0ca90f8e114860711950d1e8d891eb00d652bc4c6406b850647b413f806b218e265c297865500da47348f587210eae1e2c1a393ed23620f8c4cf949a868f265c297806b218e01b48e6806723d61b749f6915b0caa06b48d8957f090e1d5c8f2922112fa0ba417584990c520d1a4cbc99723624e14218899c933f) (q (ReplayFast.packedGroup 6 0x16e66f988cf1fca11b42fc85b90d59249e4fa8f5e920f028c82d47b7861e190a352cdc30d4a14f23b1d5cb1431032e0658afe871714f42ff876281ab0e2c41c8a4b150a29b454180d514c50e2e5258907150a0d643da8a632caa1edc1c5822f14fe285c0a18a2a920f2a141878a628ecb51ec9ae8764908b08e451240498be614ba023cb5f0092011a3e1d28520822112012c0250f850056012801491ff009449943e3804a0f8a362c0250d8923f60128cba83df00940f747f5804a1fd231dc0250c7523e60128f7a89a3009426848f7804a23f2315c0250c5523860128b7291bb009475548d9804a514246bc02527951936012864c8f2b00943ca485d804a21722d8c0250b6123560128b449183009446048d1804a3a4a463c02511f114560128514918b00948cf479f804a1e7a45dc025266d18460128610915700944a6489f804a3a4244cc025185d217e01289a4907f00944b44827804a25fa3edc02511ed1f5601288e08fa7009446e47c5804a23623c1c02511ad1dd601288d4839300940e44751804a2342388c025118d1bf601288c48ddb009445d45ff804a17fa2fcc0251155157601285f88a9f009444f4547804a226229ec0250a9d14b629689428a1f08bc4fe44e180a25aea23dc38313590f7e21689d287b3255c2e243938a7a0f7c493845c847708ec7648105279a3b52082c23b1d9204142188ecd072639444a88e7c820b0e4c728842d04763b24977810487274fb4764823b89163b5a0fcc3770482071411d93bb03f108ee1bb81fb03f206fc364950a840732246438a65270232020d3c23b0466143c628814315a904f62708c9309d2327a05dc6ed07262bac0d38c53046a0e0423d8ca3027a02ec101824101c22d8422f90db14d207ec6478c8b186a06bc0a980ed13b21de2101c47b0a8e328a05dc39315d6080c0d38c5308f6328c64283d90dee04f4384802504fa323c0a9855d2b7e193c33f95eb2a321e4ca1f88b31d620aac05d8f788abb576c066447b834e134c1bc87730e9a2d521c9c1a72e1a04f20d3cc9b034e13dc5ac41a7a9d613d4651413d827a328462986fd034e2d641018aeb2c9e04dc71780cd15fe323c0a88c012bea48bc61a969305b60d6c02a911f091644aa09ec1a716b215740d38b5918a604f43b98c84834f0e4c0a181a708f6326a0d3c00d0726050c101823f028a057c0d396e727b50e4eb278ca104062baca758ca30c66001c26184c718a608d4a3383930c7e0d7460095f518690e4e31982030726190c3d58c01253a575427f8261190a117c64592b1176d1bb61bb8b5906f215762818ca28407080c1bc820319460ddc2a342038406328c2ae84d316b2295c42f84eb1929157664d830b08f74554629420388f6080a1eccb5907b20324534447b8a8e11ec27481b92ec632522a3c50316b111ee94d84d3192a13a465143d996b21bdc3558b7714d21414642932707b203b464543d988be080e27a8c9a8233046452b85c90be652a4b7a8a591412080c1038c452d8e2914594973907b2293c1ae8a6c8233295c38086f30df2315c08c8c54884317245d78cb1190a52a45324351883210ec1a843ff9f220b9a1b6d62f05310cd64e884c68023092c0084289866a2a3a112d4612511028e83180a327da3ca2051c3ff06da118405f82251cfa10ec218906720be0a24a98853720d21b1c35b842101461204830812108f64a6c9f4442187ce4174a0c848120c1028e35b85ad01462d742758345246e1082144c3ff087610c420c828887ff4bbc9e69067017e07f4413854686db50fca13855d08324454a13828983aa089473e80bf0512418424490688513419c82f8f2901461bb4a7b83ff06da1114264846125e6006c23d847705124ab2376c7111e52417c051812f006e1f4c3ea87c50dda043482384790926127482e941f08c21c5614082e68e23017c03090310b2a4172376d05f07421c54125824f2062411c2ca847920ba124ca0f827908c10db62d680a30742154c01b94f707fe1114264836d2ce2417482380610ae6093c086871b0e221d44249895e8abb0754246843b20b50176050842b0aba0174a35454b8372152a373c7db13291186230937888d308e447f446188c24f348c24461a7da0dbc0ea8f711e4207f42168a2108621182087c0a3021e4e3c23446958886118a1b7c69506de4f349bc4695933251a48b2436f9ee241948c2836f298e4de21b7c95122ed04f6b208a690192074c34a835b16ee30d41b7800d027a03ac5db4695ac8229a40649329176d1a3611789e282bb08e4075815c8c0f130c9fa439b86b23ba41bdcde906af09b417dc02505f507de05f839a801b07dc0068c0306ae0dec93b43578a024d4c30381f7001a13ac1bc85e710be0d5a0fbc1f7197d0d5e5fe830f192d07de4b6800d06ae03ac0fb9277263a1ecc39c836104720c2c081807b06065a121abcbf1177107de60181f71806050c1ab89548ceb1bdc11c83970f661f3c39c85f12dd61f1c424955f2a4a03142e7883e801b2e7c0068c5286af13e40709352801b300c9d485f318aa1be45f4863f180625b4a19850f16820d5c611836b001a32fc9e193530d1a313c33a84fd12a91a3634681b70ad119d67e781cf0d4e117c14384dd120e31321abd43312da2fa462a863f0df217cc2878b41036a15a43478c5706f20d5c4b685f318aa) (ReplayFast.packedGroup 6 0xd8c08e85671c0a3f9495694450e0e1b0c191869d24dd047604981590406179c25e811d2426090c0c9838506b24bbc25e96e30b1e179c0c4813f028e090c0a192ad1a22147423188c7045208847bc8a21062224741c494590a062f0a1c2c093097a090c2f381590326062417082ab10fa237442580f708c5064e0c4819306c65ce41de82aa83270b6c13c92e682b3024c2f38147023a05640c981db85c20aac01282848327076c04984bd0406003483d811d028600340c9826104de1f4c874842082b3024c25e820303b6056408e921302860a9c977856d05b604fc0a38385001a4b9c1b5931708c6231c315840d082207421c2c8990019076e0ac92ef023a277490993b282b3080c04985e7097a04fc977811d2426050c24f84792dca0e143b392d30a7e14dc2d285450c2611dca22869b081e4ecc8ca89a713ce1f8c98286610cce19a435b898909164c4c5108ca9181e08b46f88ee10b5216ac0ed815901f62012207d3b3008646544d387e30d6e16321c2c093023a484c25e8479027e127cb72800d0407024c2f384bd027e4bbc08e921302860a8c510838508ee127c96984792dca14fc2a285370d3e169410194450d364eac040851d081d080e909847902861d34bae831104060d7c04084ed081f25644264385a5de239a049c14725de0474909824324aa06ac45387112e1a4ce423186db070a48343438093081d0e1600683851dd6024c62e4385a55a170208ec2430332065c026811d0c423d2c4638462823b066499c811d043a1b6c231838508ba273c00a4385809a01b40e4870702860f82188c31118b2119c3258c4b0e0e0e14630863d17420e1c62f87930b3217cc3f8868906f21b0a325cc5f070a312c805838518c20c4462c979117410e161c28c4a8c8f16843258684870b119cb868a5b0d4a318c1888c59076608cc0a98c5f196219645f583850c8e2e8407585f3074a1ccc94e87050bb21f5c95981af0d12309414396768cb32e84327832514b61a9423383b31962317c38480eb0be60e9439c88290c1e163c33f431188ce296c1888c4b0cb2009c3528325076632c45d08c5f16ea03ac14180350749196662583110cb2296c6308ea129ca09845d080eb2df2317a188cc4b08ce0c4440dc32b04f90c4652d8467103600c4044823309a6318c5f58c610de2402c188481b98be119c40d87070d4a2024750481b94b62e840758beb08ce206c3848c4b144220241d98151026e0fb240dcba119622fac630863f2016312c2cc96d72e09202625c9338836303ac0da81b111391e4e62f8cb10df21a94630472982661cb238bc0170042482412187108d4b0de42f4c32b0bd101263808048833b067448346798cf61e4a328c36b0d4908862de822081bb0374a5a464d94ae0aaa0f7c31d03dd18960dc91a6834f08e40d3449f8dca127a2f3c1450e2d00ce0198f0a8b635c34016458b87ce202228bc6ad0cf1030e01d80c280b700ec02d43ed84660fb2145c28b1435135e358881a85bf261caea423d864a5ce2118c0332811082e0a281a8822b24bc16f40df8ba62b7a06cc43d087610c47cd908f23ce25448e9402d94ae119c1188115005a09e4aea82a70bc2036449f96cb0d89036608a802d14ae082c11882792baa0a7c06c8467047a12ec06f97870436497c235423d846200b42b38467022a17844628a5704f2575414f80df2d5900b6233843b01b2082c283802d0462119c15482a7032617942f0829f117a36241a883a6822b03641188a57022a05840b5829f054e0ffc06f8c5c822b08c423381152e5e12cc32887d4822b04540168467047a162c03b8a570faa582c9da423d822a24fc0168192822b08c452b93c90d06159c13c895d053e037e153892d12a9036601684d7032608f423385e50bc20a7c52b895507624f3c93c8467053e0a9c08a802d01be135c0c98a5726be050428b823d0462193406c84648aff14fc3114517a7d60364b9844d7847a119c15382a9022a00b406f8a57266208c414f827926be2554aea89170e52135c905978708b61b1226bc46704620a7c15482a7022a00b406f823d14ae4d7c4aa8279122e1ca40a095d5266216c4bc3857f0d8a12c406c863a847b0a9c1548a57005a4cc423384c70bca178411888bd0a2d08c652b802d046219ac26084670bca0a9c1739531047a25549518c5c8463082c11e846a81bf037ca5a400b8462002a11ec46714ae0a7c15385e10bca00b4a8e823d050a4c5c2f38625107e135c93c8954907f087423386e126e9189626e84d90c4a49e45f645e78866119a11ec4670bc2179411e85a112aa583c219883e847b119c14f82a72a3a17942f08a57047a24fc13c92ad2ac249bc60d822326e908f623385e7005a17942f082a70552295c1429317097e267c17395311dd60034283920b1181002e11e88450015255652b94ba929b11e461d41f1832a07c412247938cee1e4a47bc94f04511ee613787d48c2312a49dc4517824e295c2e487b9000d00b628b84670bce295c01682830d061c2c093958b0bca178415385c905ce23dc034806d1182184439887b992c226c48f989b68a2f119c52b802d054e0aa404a84332da217942f0829f11ee0b8449795f90a2e3172016c02d2b16295c3dc82a711ed1ee64a687b908ce019c0369374929b00b4263493388062342016ca57054e00b22fcd77d2e3d)))) (q (q (ReplayFast.packedGroup 6 0x3b40838ae1036230b40d98bf518aa022411981cf05db2d3c07083772535073e0da8137101506ce36f810715c2117c63381b318da06de5708c55063a05ac53080ed060e09845d59263074906ce5308a9518a9041e0d88c2d11be31f43478c790de6117c63385f114c203b40a18b4f18aa08b40da81070dbe1b5c4048c6d25f62dac3f08bf50f3a3af4b72410798f2117c63385f114c2050c5a7822d11be31f437980ed036230b419481b50d1e4d340838bf516d631b4909891f012a1d2a083cc7908be319c2f88143169e237c63e86f3036230b4194838320f6486408393fb175609849ee95e4836306cc9be81cf0d4e13741f88c7d036259da0d9cc79036631f463081cf0d4e29845d585f301d64f0c1d58b4f10424a7415a828706e20d520d9c6a70e0e0dcc36141b194c231e41438bab25661e0494e87cf10424c041d58c6708be0c42062c9610be6280c0758387018a1ccc39c929d10520adc30785d905de198c5fa40c5940603ac1d2800c81732a2403c89610be6280c0758387061618245708ab5116222b40db863f017206cc3fb921b0efe172c0808103018a06c20dbc9610be6280c1c38ae1156a18fc2b4415593362b04b4140c192c226c42f98a0301d60e1c00680c109a6436c1208939036e0ad40aa8287046608e49e7899b15c22ad406f86890de218fc3fb41b78be603ac3c0929d0e7220841d2955b07562c420aac93903860dac4b089b10be6280c075830b056a0a1c0e381fb017e0554432899a82ab02fc47c85f70db903060068961136217cc50180eb061601e4544865326fa055415a82871f9e030405f82ed036e2afc6378cc306c2503a0aac0790be603ac3c0929d0e7220841d281032ab601ec253830315c103065018a890b660304062865326fa01e4006836b066225844d885f301d60e1c35082ab0b921f5422f856f026a16ec41488210e721f3c94e8849266a4d9415a82b700fe0e7c2da92b9049a06c43b8889d0e0a48c40aa826a8b7725842f9860d2d0e16ea2d9c65326fa10645448079001a0cc44b089b10be6280c07581010e66117c94e87df026a0ad49b2828725723f3c3bb82ed0fb206dca2742ed8be603ac1c3874f02021ccc39c929d10520adcaad82ed182613c4610435f88863de41af937684bf1dbc12f45a5856e20d4b06454fabc2540ca0f8cf501da18f491496f10201151e35e86bb00650e6e18983b2864b06a40a3871084cb23740d441e9814e2bbc2a38c9f2e1a07a20fbc0170042025438841e98a8e327c0538aef18ae07dc0f480bb0e02050c536800d17760e6c0ae41f798ae29b405d8547193e07dca948c8d08be07dc62b8a6d01761fcc3d987390f5e20cc0f487010a8e327c0538aef02862d7408e8c89123e4b54648807b035212f4b908ca483ef163c62b8a6d01761fcc3d5929d03ee01ec0f48a6d0176153c14241f798ae29b405d87f30f661ce43f38bba83d3029c1948aee814f07a4053816f158e0be47f641e9814e29b4119816f017630e40fb8b5d18ae2b1c7f68ee919b61ebc3d987ab0e8a4a7419281371922054c0f4934483ef30e42a38c9f014e0c2c0b78ac704fa32440a98c571fda0e0c536823301760ddc0fc8bbb193203ac0de871f243607dc9a840a798ae029c65280bb177617cc53687f30f564a7441a82610f5e20cc3c893c50e0203ac11989ab1c5e32442c68c050cde0544af3826510f618d406683390b661e322c6c31d2ba9029e53680bb0fe61ebc3a28bbb278a08cc2a38c9f0cba0cac00384b71922029c9358c89025e04dcbc48b5c864b29b405d83252baa153e13097231775151e53680bb0a8e0c2c2a7807b010e2eea2a7c0bb14da17e40758bba8a8f455462b41e98e9206d40f4847a830308d41cc87af0e8a06049fe453ba0e644243c491a28a4b09242b9855328f6215c701875689db1adc1a2852b12d5116e22d87c108aa1a52265c54f0b8e14f206fc0df15c511de2a38300884b122c01944238eea136a210c90720ea1ae4839418f831e23da208d5e508d5103e8ab83e722811036074810288173c7c88d902487bf0f7c4e98423228d0fe611c80ff02024d4404480ed154d0ef63d987ab0f9e4a7499a914b25610e1656e93a916950aee55093a9162d086689a905522ae1eec7b0420b9dd602ea04ec00b0416049a002c45f15b5000e00182830405000e1148203209e14943d091370006074c0028f570546079c88f829b219e16bc2819312800b0a741528005219e447c20c8435225e288c35e8aff099629ec4a482bb226243f419884c9024250ec31482772baa11f2001c229040602747ab82a5223e0a7486787a1226e413c29291350d7a000c87e827721420e141fc8435225a0f4457f8219090655fc19891310eae259ca1d4385a23e44dc35e904f225e496c40e876119a5027611480bf05460e1414d911f04521e8489b86bd209e0104292913524ea57243af875d0eb61cbc3d3871d01a6252c04e860527fa0da21c2c0bf0546413c02087a1226e5c04867422984062ce429d80068407080c75d8229279a3b12114ce7b04063aec11493ed1c9d08a61148e9b25ea1d6c38e85af068a3b1a114c29b053a393c11d855f1d8e08a475f85ad084a0892114cec704063aeca638b428443078c01f94288407122c76341938816270c21191d882b317f42e3411d8652024e04984bd02b2) (ReplayFast.packedGroup 6 0x15b408f8053032a00b42598467083205840a3808527d6094431882aa810b15b4a4987e3074e269c8ca88d70b4e0892029c11f08ca59c43149419080617fc22e8147118d010e25992ad000a1704170846504f224ac0b4814718ba436448b40058086295c00292130ecd010e02182ab0876047422f84b30886073c875942105b2484c1a940438876047406d80850876047422f81210c4a090c90985d10a3a2d5a002c43b023a117c0a182150966295c14f843f034607bc13c92ad06c6159c45d926f28063b742eb807f096610ec08e843f0086295c14f845f034607bc20c800520da095c3af872f0eae4914956856706c609e445d926f066210cc3f7805303561aec28189d5289a46720d5c4b314ae085421d829f023a10fc22f81a303de001476e804320da095c3ab92211c0a15bc9df82690ebe1c9c0b7808b0eba1e9c47392ad0ace0d8c13c88bb24de0cc40a3824308661bf40d58365061e087466541ef823a0d443154085800a090c21d84b3023a0bb414e843501b62374194832500b2484c21d811d08be12cc0b781ad20da3b74a02808507022b6c0f782ef04610e06142807713b90bbe21d811d083207bca888b2c843b147421d811d08be085425986dd017e0874176c44307b20aaa10ec5f301d620541c085c9053e068c1a885e10bca5bd4a09846d0af6197c410856f0d121764177826a83df10ec2598215028600141409213255a4b4c0a3811d08be2b6c170811f06c609e42c7841902de06b405a843501b6237447e805901ca087426c80bf05c23b74473906d007609643ae8797280a105c0f7860f02021ce441482ed102a182c59884eb06c23302176d5ff05da1914041460f871a08b447a460b8c1e182c2f68224882f0b5459f8b3d05d22cd418a955b071a4cca05ac11d08be090c22180b5280607349b440b5831218f420b80b50dc5001621d84b30c560a049569213000a4b4c2599173091612048b0463d843a56f447e86310d290016002811c8c570e9cb25819b09724eca259c1db08770ca417343fda2e245ac4a88f6883b7509c1fe811d08760154259819b27da076a313c025055512cea988533284e0ff41218329114e22541424411a2ea46044a88f6e87fb00b43638329284e0a141708055005a4bbc08f841127d6036c155802500ee362417d8419028a189c59e819d08c23dbc4d983fd2301104602a82e1023e509c14295310a6e4bbc016814504ba10c490286e50dc25944155802509661042313c05505c2047ca13828525de00b40a293eb01b60aac012942725de03642cc87fa8c433e8c72f83e91f05184e84c91ed2a5a47322add1e923ce3e6c8e9855b158517f601684f08bef03ac2fc45e3826e16ca2efc5f12465171e20c8f79287e064a2ddc0e70e5916ce11988e92ec1167e52b904b0b07541cb8f45698a5224222a7c88523d513ee0f18e5e89e31194446846689cb013c173968d05c204b40348db12a62047cb4983f304ba4f1c29b926e824b049435f44d388be2f1a256c1990c2111d622f80a488973ccc7c495d12bc110e62e3856d0a791056403890888071194201846687db01bc13943cf85ba1ef219fcb11042a2c22055c0ab141e0f3c4ff84e509e2284410a8a168157284c20a8a170de628042f984c9079e27fc431886707da2844503807906c24c749a394590f661eac2e785d30b961f3c94e879b0766117c50680f326c24d9414380ab1f9e4d6c502868b0fae186c19f4415842a28441f6c3cf09ee27fa1e7c3ed079e4dc450b43cf879e0ddc1f680e1042a4a6c50b84e9141d0fb61f694eb142d0fb61d983ed09f228421f6c215142e13fc1d943cf89ea28420f9c1b903e60b8203ec0ed0be21c0411c83810f661eac3d887390f9e2094424844b27ca01f42b985cf0b964e642cf868b101a17643c58641079d0f1630d8846827717cc11c8701072e081ca2c87ab0aa604ec4274099845a02621d5c0eb07d90e0e22f8443115621d21b9c1f711b90dc62a795d6842f59c49178687251e11d210ac3790d8e1dcc1bc85e90e0e134c52b85df0bc60dc410b8439082a0dcc99c85212c5e08542c188c111d50dce383837106f2177c3b98217082a00a427d80191276118c229931f09a6147c5498908842f178c3b9837908c60dcc2ff837114ae17a438383ab08ba0e0c10b8223050614841e284c30d6613ec090967105c90f163b9811d126d0eae2f1877306f2118c1b985ff0fa60dc498f85e90e0e0f4c3d283ab0986047448443ab86e21c1c2f1877308c60dcc2ff87a510a50e0e1c185e306f20dcc3e987070f2a09bc34e837914ae189a1c1c3792ea10dce1bc870709590dc61bc874c860f2d3c2758c6e85db2ea46358a5f18ca31e40759463078a18f439b41cf8b8a0a7422141b7885a56ca0d9d41b2d2a32ba0d8c1b118fa041c27a8c748363041c0d7c02d2dc5041e0d78b4f020e140463041af820e134c63e84ff18c1041e5308c7908be319c076810715c206cc0d881af09ba0fc498087e90e760e9462a41b1839e29840838ae1046606c461688df18fa1a3c63c86f308be319c2f880ed07060bb498093a50fca054c36a8c6d0c7206da176c1b311be0bb463e41cf836629840838ae1046606c461688df18fa31e422f8c670be203b41c18bf502a2073c9d282ed87e24c6c2818b4e839f06c461681b505d906ce530845f18ce)) (q (ReplayFast.packedGroup 6 0x39c05f81330b661d143d787792e06031c1ac93c6826702fc12081d3020604bc09c813327a6034c07a872b1222245438640f181e205ec59040f1830203c40bd8a2081e3032428180f102060c940648b19078a031c25280f481e303c4081832501921c0425b817b16322c7cb928a9516260be407a417b8a060322078c103064a032407884bd150e2a8c1b096fb02f503c607883c586561c24323896f0ca20e5610995a481e3040c19280c9018e0d7422f80f1163a5bec58c43258302032451d8a35064a0d6e2818a18864b03841bb929b051f13a451c418189fe03263528103019229045ec81e9030208e4984970d0f5e1ecc55887450e72022407f92d5017e2c9c2d9812f29dd0606064810314822f640f48bc304724c24b8687af0f662ac43a287390302178c59340c982061c041ac85e914822f640f4970d156203245e18181164e0d6c06382f92e4a2e2a0c0ca4116c2117c5e68a95179103261ac85e903d22904b868ab10112040c38080c903025c941858b8b03f2139c5e940c986b217a40f48a410112040c59380c906b635dc06382f9116d040e0818bdd042a2f54106c379035e0e52081c28f16460ddc106828f1646040c55686f7147a08e41928bdb062618cc1e283f9018e0d7445484e90c7e2f3c0fc8b8687f32f6c31983f9025e40cca568b872bf62f2a1fcc24111150f160818aad064a2f6c3198313147a08e418e89a3170d0c96195828f164608341208103155a28f41928b8705f2193c063951906ba02ec45980891d3208ea192c103155a1bdc51e972501750836355820c851f0c9498e87b30e72040c5568a3d047202ec044828f0a0a2efa147ca3d08be21245e241038d56040c04b8bd50286140c591410382062e1c3558027051d040e1e2810317b50f16b8686ab051f0a3c591832589fa2f52147c143041b00fc5ea41038d56197441780971646050c5ea40f1818e1bdc34687b1104a1ecc3e787ad049e1eac3478dd506ba117c081886f146628dc2f885df264a1f5c2c985970b96186c298873d243e4c64078828e8207031c37b868d0f6220943d987cf0f560d7410685f12df61f1cb75955f0bbe1f5c48685730205083622f832481eb031c3bc87b30e721ebc3a2845f01ea2c72081c5cf0d1e1eb41e28dd481eb117c48c891b176208e420c81d302862a9c1fc83a5034203a4081403f8a3213d45208bdd126a24c45d684f7164e03d45588bbb007e119a04bc097096505ee22f8aa6818f031c5cd817b012e2e5c1068b1502862a7c5178b8d29562e3a106ca2f173205ec5ce8b8d0a0a2e441b080c71736025c2a68b9682f7031c5cd8215035e2e5a063c17b018e2e720bdc17b1722158c27c8b9682f7158c5cb80c7173a05ec54f8b99145e03d410640c789b2031c58a417b8ac62e5c0bd820d89fa2c520bdc56317322e5c517890512062e3401f8b8e8207083407d817a81d305dc0998139020603fc20685ba807f074c20c86ff092e523c950803f01ce03a43944563945e08545ce8563162a050c54f85d116c2117c5ca8b8f152a2e4a2e8c215173a13fc5c8457b84825c5c7ee4563971a2e6451783610a0a2e442a6cb8f2df6117c5c944d9842a13dc5cb44b389ea2f7a1cac5e9066d0dee25988dd00a6119413c8168831b53ac0c684f7162d06360c68337a9d613dc592418da9d60cdc543818d066e2ab4b47854d06b60c2c54e8395153d06be04b8519035d039606d8466812f063427a8bad17ba0cdc558854d2d1e0c2c1878b8b047e2c9c0a280e5012d08fe1ac835b06f62e720c6c4f5148253ac27b8a1881eb051419480e5105a19ac0c680f4812f051411f815f012e45f2072c0e5126e01ec2fc44a586ba5bea21fcae115322c443d68ad088770b8c15c82e726be0dac144442b8ba607a220bd1eb091e4092087d42705020b8c9f6827905ce0dac901810f0caa1c0c13c942705020b9c171836b2406161c13c93ed284e0a044a082e7054e0b8c1b59203021e195420b8483222a25448e8441780663e9484c90fb23ca251c86343d589023e5a087d415284e09e414082e305ce0dac901810f12820f5420b848f27da3c344d084471f91105e1ea943f08325054a1393ed1e1a09e414082e305ce0dac901810f0ac625042478f0f07b31adc29643d5a84e4fb413c828105c60b9c1b59203054e0f5479184891f2d0f561409415284e0b9c153827927da3c34171836b2406043c2b191fb0eae49344a0848f203e3f3488a870f202d043ea138586818b195481c8f35210e4234125805f0742043a05cc0c501710e4e140824704f224ac1f9918f0fda088c0b382cd0f8a0e4c23243d384f20a0c49583f300ea512a1c0c12d09650d4eb2e88150dea31d21a8c21503d10c962818b1c85df539495f40cd980e32c40664299a2723d940d5842b22b509a68f691292399094635b8fa11f123974bb28f32843b047423341cf871611920d5d66f2679068e14c85c30b7e1ab41b14071897a12dc384832b03461c2419581ab262e005c0108023241201d4038873f048222844ac869305c106ae0d1920900ea01c40f641a3a82e485c33f419b8fc619f40cd84b72765066e33e84c1050a19f43f1846508ae12940b083d507a617f4b1780511e8209ca0b0c8130bf9014e3f1867d0336014c042c4bb2765014e33e819b0fc60a1498b9213005a0a1425982e705c2) (q (ReplayFast.packedGroup 6 0x2cfc145822d0e4105560568067032206640cb809506e61fd444084428267066408440c991020f2a048c311019232c45398caf217a0572033c0ad277201b4033806901220f44099846302aa48241bb82412536148441e918a82ab024413f8463015a04cc09a851f00d2562c39183d1277201342548a4309864a6c2ea883d0c7504d69dc806d00ce01a41e882830952290c120929b107a118ca5c845c8267119c048c031070e09fc056807b27721c8cac5806900ce01b4099821508be02440e281bf03da0384120929b21b6175410385e10bca235c2618521000e1bbc0aa8961140604d455985f30d1e0732103c0e121b61cd488282e0839b17242f085e509361fdc46b8233138107160488133015a4ee413b827f2a32575436c8607037f290c0564091850609fc13b813308be02b49dc806d00d21c8c048870926de12a45218b5727ea139417681838bc2179442f413384fe562c39180ad277200c401680ed0266060c0708735035f003c14389611406160c4db4183a7ae02b2099c465005a01a413b827f009a443c46c86c105b610d4202936881db1194016806d00ce09dc13f8283009a52e412e837f09be232c2b684050716217c21b820f0d0502b613f80ac81930e6c18840ad81924e1409980ed0306117c0648431012a03b40c1891f05060324056804f042a0b9c171836b2876234446192250d52147429985372c7e22e2099c0c9087a03b422f84190306247c1218283015a013c10a807b20f65cdc18f8323244a14749f780310aa258fc17382e30c0209641ac82cb10021d7400a8797013604cc435881504722b620c1c0c903064e120d3c387017607a464e85f30ba6081c3fb868f184506862f9859907de556a0cfc31713fa1ecc39c87e7150a14145144183850603b4064804f0e46562c0c0827700f608a4bc4818d2baa060a0c6c031042a0034060802f0171060e06480ed0506013c391958b03021bb416986d90dbe130c2908213291211f4461418190da1f2407f417b8176327410394a914b1054e774802f967e286c59e88ed005d050e39182e706d603fa099c91f02de085409993ef002a0c54174865b0b36073435441398be61ea44be96f8826701ec1da8002817325840aa8ab314061bcc347815d0171040e40a945913fa05742cc803f14ed03fe17180f5ad1a1c24464869281e3057401840ed88ce0a0c064827700622ce4218806b012a4814a77804f08ca00b417182e72dc60dac901893308d501ae027846500f61c8cac5806b11b252e450189b70bee2582073cc17061e31ca064c27705c60b9c1b583a8818f0ec4af78c0d04de14f2056c683033e02b203ec287256600c201fc7ab253a1ecc3e793612562513c4be844c806300c40738031173e031c018803f042a2eb45d48a3100fa2eacaff80ed174a224441b8747019208cc04495fc81db00c45d4807d1756166401f82152bfe031c5d686f3146203b40e980e1057602244e5818316fe0c2caea837704da15ea076c031007e08545d68503162d01f6018803f00fa206c5d2407d806228c40768aa1046600fc063807c81db00fc3848031175228c412184bd004e0cbc22f81f716fe191c5d183dd0d9620ac5d2407d82a65d843a1807d01da17d2073c03f042a039c5d640c7806200fc10a8bad018e039e27f8310818f00c401f8215175a031c064c5030575031e0978031026e5e2458b407d88be2e8a01fc03f09ea01f204bc32f256e25bc449865080fb00c45d6820d007f2e9c018c031018e025c0d7803f164214045de80c90ee601f2064c0c70062025c0d7803f0a062c8201fd3a9018e039c018803f1555031e063821501ce00c45578bdf02862c941b080c8818f03c431980e7020603d406392ff0ce202ac41c81430f6a1d8a063c0f10c66039c5518a33034e050c1949467018e18fc5c040f5861e03c401880f51362050c2818b1281eb0c2c07880e701ea140c54381f909d22aa207ac30b01e2050c063c35b01ea1de406340f58c66040c38087af0f6220cc41285030a722c62063c0c705922aec17d40f1842a039c08187011562290449a893102860ca411c8b2703d2166497f830f171608fc984952508d21ebc36885ed0bde20cc33686350c5e14041dd40e7806203c407a821501ce290207ac03102de00fc07a40f1806205bc01f80f101eb28ec04b94ab176903c628180f1046a13a407a8313295618cca33863f17022ecc58c831d03f103d6081823502de00c45928bd104820ddc0e29763253606fc07080d71ece06e45e0855d050a07e42e9858f13624ad2078c235006228fc2818a19051e0ddcbb1929b025e06e481981f9145903a6a5581e881cf2f7ca558bba819308540188103147e2c945ef8505178219d4269409797ae0cdc04b407d812e2f6201fc18d012d00c6018820d007d00c607881d302060c940c080c90cba00c45da8baf121624340a190db08be2a8c06380f52e1e1de403e82270f6100c60788103064a06040648701006224a449280e7155603a4063972505f22e12074c1d302061de43d987390f5e1d1411c85b301d20682073c0f103025bfc5de403181e20c940c080c90206050c073803108be436c55384a5018d039e0788103064a060406487012e4a03fc063835d0ef25bec3d9873901cd03fe47f90db1705039e081832501121c040788239030203241d280ff081a) (ReplayFast.packedGroup 6 0x4414463829508ca484c23c80b4835702c401380ad00ce06fc0f7802d042a0aa414f893f255a16e49378419018254740d582030bb659c494283e5090a44ea0f7c205015a13840f78215015a02c41558287004e06b40df803100ce4ab493783310182083414c820f17ca07a2107c067281609643ae87a70b1e2af44da82a30d7208941b2825f0a5616a42d58815278a25ac44b8a4a841b030478088e683df131c0dfc0b1004e02b42f486c5037e00b433c845f104d06fe056820509c202c42d185a1040a009c08f80ad055602dc32881be8163019c14280271b1202c434181cd9dd6057e00680068163009c03382851b12081405680b1005a0aa414f815f03de024c25e800d083205ee94285da82bf019c01682851b120984018817b039a046405d40b1804e019c1428d89040a11c401880ad0162057c14e84e102de06540c4892d0c62237402c820d097a3b7400291c2841b1b1c0e2951d08d5057e0338285040a02b4155815f028e00920afc027015a0aac05b820500ce0a142b6815f041a19441a4851d0b09083608f81bfac5e44120bdc06707625a3438492090a2d057e01380ad055602dc1028067050a36240588031048a188c2b784c700f217a40af841909e5057e2f4865d00ce502c0bd928524fe46bc89a91ad04be1ae40af417b80ce502c8ca89a713ce02041d1825f067a057ea788bfe8163019c14280ad074e084c94284190162179c4c040b1883202b403382ab1b1e00740129692804f02c410280ad059a009cb9c82790b1e00c4033817b042a229c3f6815f1c0a24fc0a988cf127a1064b69415f80ce229c10a815f167e138410a8b3d143600c41558287199105ee013973904f200c4016817b29ca4db44cb81a3838a45ea0bdc02704f2138401697390062057c0e286a52c5e20ea0afc99722f5009eb9c827900ce05ec10a81a302de057c0138093000a257420c8ee9250a154411d95512149068e0bd82152e72068c1548567053e16e43ea85e10b4225da0d1c4e1055658bc0d1417b925609e46d0892b098102c61068205006202c403388a7050a02b416689812e72019c4538079042a1a0c1428261037e17240a9964b02f506fe137856d05564b841af40b1841a00c4016800b041e05bc2b6868300ce0a1417e826d04de0ba40569739059a23041328297055602fc0588227037e0804265422788e209643ae879700ce592c4d9831922462b4a107c245005a15b41068067050a0bf41368205015a5ce4460820f12e20144155942106bd083610282cd00ce0a1417e826d006202b4106822711ba0654049863110fa1ee41554227815a5ce408f80f5042a1384b5d822702a6019c238828504b21d64389875f0f7e098411d8461074e084caa38419003a44846c781192a4d084e2308067042608ea113c0ad00ce0a141369739023e03d4b5d821504de3c041ee845f003a054c8924213935e5d948ae420d80ce0a14136826f005a15b429e85a7041a23740ca820f8c6250ba106d7390062083419a81c4841b019c11d803b08c200b423882590ebe1efc27082ab284236b4b4d95471eb6238a102c0ad05cd07b6006800e839b085401883a70102030401741c580ce065a0dfc067006b2cf459f80351435065e59e8a1b010e2cea056c2db015904ae7758e31069e5cc2056c2a5015903c617f86ec806b03ac08086f9006902b616b80ac81b3083478b40ad854e03640d6819701e204ac1d780ac8257019c02391fb0ebe1efcaa38e6d12f243fc495812b0c5257ba0cbc06701b206a40cb80f12d4e0ecc1b58123037e09e41d441bf80ce0a149828e311031065e06c80f1032e09e44bc836b2405065eb53806703520a140918eeb1c62110a091c379087503c6033899c81b30a9c091819701b20a9c091858f030a03c40e280bb03da06fc2e9835108cd06fe05d835914ca083407e803128b20c42078c2a700ce011c0d691fb0ebe1cbc20c8941037e03c40e0c1cd0419048e09181c1091a048e09181c5a00a25040784123838a119c231851d0a3e08147bc845308a2048c20a4205841a2424b38820503c62882106c48f1f0507b624791b0838b250420084430832019c02381ad23f61d7c3978909025206fc07881c5039b123c11090e2838b019c24789d4837f40147c08edb28a503c603380470caa3c5c2238fc481b30a9c06c80f1032f4a1420c8f791212463423384630256147440840f181b2019c196875f0e4e11c407891af1dc244d4801949d291a017c2449191216216548d040f181b202ec1968359032e119c0aa82150c0a07a42e9831101e229920cbc4430eae1e2c0c28909231a59c409484930806507c10a956703d106160338e6b091e3b920aad1b1091e401206cc15508ce118c28e851f01b2240422a856882ab019c22180d91c620a12094c5fd089e127428f812911dd03660338290815b277c3dd89bc80cf0554b68810f015a261403392ef032e01ec114812d032206640c2814502de09643b5875d012a0dcc3cb87f5110203240188359037e0364334854e837f0c6c0df822f047228a20dfc9fd0f661ce43f38a850a0628a20aac0ad00ce0874141815505520cb43af872f0bca02b413b8067032e178445d85b1083200b41538215032206640c2814500f602541b9809b0062117c99c86d723f24d342ea84af241a54840068e81217201044b180cf167a))))) (q (q (q (ReplayFast.packedGroup 6 0xae414481e9015a18cc18996290ca902ce00f810f057223240598aff051204dc9e840b3803e043c464865d05d200c44c282590eba1e5c15c8317007f07a401f87ad27a102b605d806700fb29ac1818c54807f02ec0338c33010e293a015c01f021e0b5c033828504de0b34165837706f20dac14d82a505b600fc49b832700fa1654b388467005609541db81ce80fb019c16d832705ae4b7c00f810f050a09bc17f82cd05960ba44c282590eba1e5c03e84bf2d5a5314052930d04aa0edc211846a80fb05bc32e8319167100fe16582e900620ddc1bc836b05360a9400f82d705b60d6405693ef01662ce400f84c72ce2043c4c282590eba1e5c01f809100fa2da423188110326166428083da80fb01e403381b100fa0c0c27f8a84807f132403c80671e1a043c142898504b21d5c92682610832117c01f8431016a19a43198e3d0a5a123c81440b58caa02d4aa580f3289e5be47a4895321f502d6545859907b604dc57e403f8992493491081b113fa040c01f8cb68167007cb38810f05ae019c142968d0762232423382fd059a0b2c9a68255076e102446040ad803e043c16b8067050a0bf416682cb05b60ddc1bc829b015a131c26193e108ea5312056c10f00ce0a14137826d2d1a232412284c12f0e531405280c7076e1e7c0e4846a80fb2a040cf401f803e0b6452b80ad00ce0c74140856d00fa037405989791d0a0e3c0fa8ffd21b20f5cb9740b380fa007c194832b05b202b426397632ce2242203ec01f14ae019c16c80470502236c3ab9221063a09d40d680ad057202cc05a90ff1f7226741c791bd2d1653f434c954f2bce520c03e40b58166007c52b82810ada0c7403382d9015a3bac05a89f9059e44fc4bc838f053a3ff4149805707ae41aa05ac0b3003e0c7416c943b12f102ce00f831d06520cac18580310166085405a814d050e05a405d81e927460d849e28a1e82d3007c16c80ad0a15053600f82d9063a02b49b140b58166085400f806705b20a0418e8329065600c405684c3016a053414e9362829b0b3c00f8a5700ce0b64140856d063a02b402b864d016e0a4c328906b07ae0a4205ad43b02a6075487884891d9d02ce9c3801e804f08dc05d86fb278a192453580ab07ea291200fc027040a007c05980b527fe05340a280ad255a06bc937414d80ce0a143418d89039902d6059801f015a02d414e92e8816b081400f80b3004e051401880b50257019c0078119940626dc0438960816b00b405682ab004e047c0e9896f112602c47fe809b08ce10644b18f948167007c0138205029200c40569739029a1fb40fc8241042e49a40598279016a248c94b40b58482019c05a893f197102d60e980b4816709040fc821724d205240a280ad00ce0a140598261130209b4078829f0ea2512c0958119041505361668205003e009c01680b304f2036e4cb8c5c816b0aaca10881900ce0d8c9b4809b0042258ca0b8f7d17124a12059c149015a019c0598284803f009c1028145023e007c05a80db04f205340b480e111f2019ca734169804e02b494d967102d224fc2be84c3241612d20b4c027015a090415580b703f50536102801f004e051426340db804e0514a758149015a019c14289811b12036c120929b25823f74b38926f0042151429b88e10985036e08f802d0e1615b415580b701b60d242c2865081b71ba434940b5828a21540a48145015a019c142898104da3f7412080b4803f009c102814529d604bc0e98031015a036c00f82790cf619dc2d085a30d8a05a413e807108f205ec05f82a92706038442e81ad0e82118c22c825910261d740a687a70356106c46684ff06d20d9c17b8887071a06f442041ab876629bc1d584ee82f709040a48067197105a60568027003e081406d8145098205a414e93830fb624b4268978682d300b405685a30b420aac05b8eef02d1007e013820501b605240a2811f015a019c14283b11302007c9e380f4803f02b4016856d0556007c01082710161007e05b802d003e05a6221846681b70524166886d0c9e035c06d82790cf61f140ee85bd052e227a06dc149015a019c14288c9016b00b4059c56d05fe0bf437688c101ae50ba058c0b70ca24412013c0b30162081401380ad00ce02d492a817b02d2090c1b981ab01b6024a0d5c24306e606ac14995f9055610cc0494169804e02c405980b5015a019c95b8169053a24b40df82d106aa1b7c95d85c0837f05ec0df4169805a009c05880b3016a05ec056806704f20aac0df829304ca11940b4847918b906fe05681aba55a49ba0bdc067012e50ec62e40b5840a02b4270817b016a02cc0588205004e06ac0d7c0c1000d06ae056926f0a7e15141b6846c82f7081405684e102f5068e0338a03136e258407586ff0da505ee01680b5004e00c405681af055502d605980b1040a009c08f80ad12de168412380b50e121a4c1ca888e816b081405684e1004e00b405885a1015a17a4059896f00620aac05b8ffd0ca2068a059c205004e02b403381ab016600b404984bd08320014006817a816708140d58189028e009c056819502de02c413c811f00ce06b412c875f0e4e02cc14e8631125a237402c80b51dba00ec0478005097e4b5c31d8464816b02b403386c509761b844ac833b11fa49bc46395c2816706240a380ad032a09e408f8067055602dc43e884b0166) (ReplayFast.packedGroup 6 0x19547e086190aea10c480b83a105361d4c2da8fcc8257043c52b82dd00ce3c3446d87590e261d5c3c29221130a0ca41958fa501ea0f5480395ce81eb0b7413a8a571f4a3c8c79d95812b0a1444a8286992a8a553c33282330be603ac19c829b1e8d016e04e82dd00ce3c3402d80f4820708ac4c640f586160b740878a5711b61d5c3c2831106520ecc1ac823507221ebc3a280a906ee2632054c655117e18640a8814f0585016e02d810f14ae0b740338f0d11b602a432a84310ebe1cbc4a88221053643ca054c48f0151039615783388153016c0878a5705ba019c78688db0eb61c7421882dd12a2522c14d8fc680b702740878a5705ba019c78688db0eb61c743ab87852442261421880e513ae0b74072810d00ce3c3413a832906560c2c2478f3d1a663e4c02f857529fa0bcc1d08d3d240e3a74478805b0d6a4f7c30182bd0c5a02a40b8836b15a103960338f0d0caa533478d409d821e295c16e80671e1a236c3af872f001e02747a88fd90536525c865409d85ba019c786809d06520ecc052800f0932043c52b88db0eae1e2c16e846306ee111451080e52a0604dc7eb40e5801e123c7e8409d801e126416e809d0862003c24789511fa50276007848f1e2100ae2168f10804b0c441d9823528b20224538401f80ce00cc72f89511ded006e218841080332d6c59587b71681003e00793ed003d003e007831d06520b6452b80310056193405b801b01ca5b8ca77864d050e295c00f810f130a09643ae87a70616019c1dc92470a6a006446190af26d259c49ab833109ba00941e0916327c61aec1b3402580f202ec0f4809d004a195c50f40ef842a119a072c00f063a00ac326801b016e007c16c88c32ce24d5ca4440cd902a0e62059c0eb01de033a04ec0bb06224f14532401b801e0b64a77802b001e193400f8a5700360d3418e80b7050e0ca419582d9061600c4b71809d0d9a59c408783e10986124c2638079130a09643ab878b16d2253c22f8125016602ec0f48c9d27460e649e283bd14cd02ce4c282590eae493403385b70c0220041f38ff50f1e53dc8d99009091246e204ec2d1016e02740f585dd0942114c0c7409d8862007a014c98d07660334188401b863a006c00c80292a660b5200dc64d063a295c8829369003622d2012cf2503ca1ae432a400f803e4f34007809d000d003e00f809d021e019c142802b27da0aac0b28055004a0ffc900920b016605a44258241001d02ce00f810f00ce0a1402a802507fe4fb49059201023e52e40598d8901ea212a059c01f021e0ec432e8be503a6261402a82290076095c3ae881f00ce0a14164826d05fe148ca10809b26360f7c2ea89631eca5a8c7ae409d803e019c01580b305ce0274072812b02f6040c060417b80ce02fc0188103034504ae00f802b016605ec173809d01ca01540878067050a00c4155829312e201cc0c993a9048204aa0c9c0670e2e019c122810383b60032072c10f00ce0a14937853f0a8a14dc1398021245a4da204ec01f021e00ac059817b05ce047c02a8067050a0b2413682ff05fa148c04e88a72a3e019c45382ab10fa09041ff409d80aa043c033828504da148c0728055021e019c142826d0a46026c01882ab050e508443e819303a653a49d48067013a043c142826108ce10644bd8963124e3dbc77e8c7d02062a020c9c10f05d2261412c875d0f2e00c4122816f063226cc36381c482f702cc00f810f00ce0a14018802b27da0aac0b28055004a5aec900920b02d22584501884b010e09044db4169803e043c9f68067050a0aac02a80252d7609b44d48fdc82cb00ac17340b3803e043c341802b003e043c033828527da52e41738055023e04b4b5d9201241602ccb9c88a11b1203d612080b580aa0972059c01f021e04b49f680552d760ec408f82ab00ce0a14018942101ea4c6c09385d5016649bc882853f1b0502ce00f810f023e4fb407a898504b21d743cb812d00aa5aec90581d305560a1c32e8067050a0984174826d05fe148c18b8319013609643ab924d0bd2019c233978708320f0c4b18ff5016602d408180bb011229541ae8a828207019c2f986dd05660c8452940b59cba540472b40b39eea12047b6402b854e00aa01fc3c908ea4f82015c01f021e0b5c03382db06b20dac1bc8377006200ac34181a9000e02e4152802b007e007c08782d700ce0b6c0d4868300620ddc1bc88c308f23ebc9d7845f078202442a7848f081500fe16b800705ae007c087868306ee0de42328467086211142ad854f0cd21fea015c2db00ce0ddc1bc836b003e043c16b8285005600fc05a8243016502d649b93e70a7e22ba059c2d700ce0b6ca1d801f021e0a146c480b30e165ab436f86e511462dea059c06725be043c1d884db08d500fe00f82d705b62ce4015803106ee0de41b5801f021e0b5c033828506b200fc05c802381ea1c2401189fa807f0dac015943b003e043c16b8067050a36241bb82db048a1304bc3821b02ca15fc162402b80620ddc1bc836b05ae019c16d8359057200ac059832703d24f4401f84fd18a102ce015801f021e0b5c033828500620b6c1528f0d06ee0de41b5898504b21d7c393826106b20ae403c80b3016a040c114414d8be61692081c0bb03d217cc64e85a50efa4a743ce87ab0732308c9fb8b40816b0d6416b82db06d60de41bb80b30062)) (q (ReplayFast.packedGroup 6 0x2fe202dc08914e219cc5394047808e00cc16e801b00765a7c3ae87a70eae48842af8a570616003c13a80a50186126485a8f831bf6553c4e381e7235e541402d91bc8187295c01982dd0d8e1ae40f440a58d8e3d6c0f4404780660b7400d8a57001e019c22180471dd6113c875864c808f106401d969f0eb61c743ae881f0eae488401982dd0036295c1858275008e030c8d780a52161030e01982dd14ae1b1c00d803b2d3e1d6c38e875d103e157c194832b0186097c35c92890b325b32061c3e700ce18848ca80c30a3213c2023c44300ce0e9c09482ed09e100ce03282a5001e0b94019840105020344033801b008e5a7c3ab878514ae003c88b9107235e56042a48281003646bc007910704ea42c47bf969f0ebe1cbc2af832914ae0a6c39a803121be01e4059852d0d620392068c01b2b5900ce019801b0802061204ed019068a3cda019c0330536019c00d8047013a10042479018813b5a7c3af87bf0e5e551c0e040338536295c00d8067008e5a7c3af87bf0eb61c74033809d00661004735409d884e25ca019c6552a8e0364a458fc48057003c0338ef71d5e1bac751401b803600cc00781f3065210f4856401b805609d40878a570616019c00d823b013a3a547838e5b00ce3c2435c88f30eb61c743ae87a70ebe1cbc020855f001e3acc6fd842d03ce0d144a580d101a60da429393c5099902760338a570056006c0078cd30ebe1d7439787a7013a574472e8eb50476079c6ff85471dea0d9c198833328423aa207ac43112f502760198e230056295c01986c700ce006c669875b0e3a1d7440f85590476252ca63801f25121ae429581e90b3218da00dc02b001e00ec00d82570ebe1cbc04e8a57021e3e842308dff23b2531c17240f3a18602948f4409d821e006c52e803b021e00ac00d82570eb61c743ae881f0eae488423082750616027401994c701e64a2405285ad217d03ce4a891da814b157c01d928904be1ae4293852b0b5216ac9df86370df2225a04ec55f0076095c3ad871d021e118400786bd24b6250c7c780f31e89006e00d84190056003c97782e48037006ca3d875f0e5e00ec0158a57001e02747ce9181271637fc87a80f323a9027600d947b0eae1e2c01d802b06520cac52b800f05ca54c497794c709864e1c29985350926147c22f941f014a02743af872f1bfe47748db848104c6473a04ecfa509023e241318f96803751ec3ad871d0eae4884015827514ae0c2c04e80f5003651ec01d875d0f4e1d7c3978a5703ce1af406983672626026c19885a726d1006e363803b0036460c853831129161f4435b9505278a29d207ad47b1ede1d6c38e87570ab2003c7cf8f4f1dfa496c3758f8d1e8603ce21890ec813b00ac52b80330d8e51ec3ad871d0eae1e2c1d68329065654c497794c70a6614d426384c30a32147c22f8493283e027405280c38ab2252c0f386bd0c0657240f487a901120cfa052ca5706520ff49078ec30c9902763638559013a1564007894b0d7a496c30181e91f263d343d48ef2813b3daca678f7480cb003c172405ba78a0da2019c00f05ca00ae15280330056019c78282dd005600cc24780671ce500ce015810f05ba019c0198e75091e3c22019c02b021e295c16e80671e1a236c3ab8275001e00cc20c8e4d014a016c74b8e5d1cee3bb4086839f00ca5db414d8ea880b7019c02d842d1cbd016e033842d00b500ce0158a5705ba019c04e8033091e39da054c31110f20eca04ec02b14ae0b74033800f013a195400f84fb086208ac510409d80560b740338275013a123c731409d85ba00ac0338f0d013a186426b8329061615d474e848f1cde10c4188817f076502760078067091e399202dc48f1c8d00ae01580a90056016c2168f9f05ba040a015c05b14ae0b740158137021e2972015c05b083202940878a5705ba019c78688db0eae48844c2835904ea0ca4195802b013a03cc06194fd2a0a0bcc07a91cd0c260f9caeb823306d60de40d340c39f8242ec086839f2a5a030caeb40f586b253f4a8282f306d60ddc1bc8079091e1064052900f07ce069a079c7590e261d5c9108a570616003c7ec909f221a53f4a82839f2a5a376caeb94fb046603cc08580c2813b295c00780f51ea100ae0878a5705ba019c78688db0eb21c4c02d8419014a00ac3ab878b130a0ca4185837700f210b47c583e706e100ae52b827500b6043c16e80671e1a236c3ab8985091e1064052800f0056186404e812b1f75027620c80a5053610b404e412b873e149204ecf1909463c3a02dc09d00b602a652b82dd082d027602d810f013a47a404e805b05ba123c0879022813b016c0878a5705ba019c78688db0eae48841ac827506520cac185809d01520c441d990c522de190cb45808914e502a604e8a5700b610c42a7409d85ba019c786809d00b6123c0878a5711b61d5c3c282dd06b209d4194830b02560c441d9823507221ebc3a280a8825718647df857508623a7480a4103891e3c7a04ec05b05ba003c24c848f1fa9016e0878a5705ba019c78688db0eae1e141ac83290616003c04e805b026e04ac18883b3046a0e443d78745020602a207aca5705ba019c78688db0eb21c4c3ab878524422614ae780f4826f043c814848f23d904ae087809d00b6295c16e80671e1a236c4c28275049204ac09b81e3091e516c4ad41378ec2) (q (ReplayFast.packedGroup 6 0x1d64389801b001e3edc7bf8f830aaa1da47bb408ba50a0e1c01d969f0eba1e5c3ab87852442006c0078067050a163c04780c321c64324867909b0c32017c17580bb03d20b0413582bf0be61a3c30b4081854a0274040803306b2002400d80310116163c23380932892009204ec081001210641ac829b0062022c2c78279013a030c86e848b21ed030e01d969f0ebe1cbc05983870eb61c743ab9221248a157c95e942904b614b4a18868f036a17cc91986f301fa20843f8929d0f360adc9fc83390aee4efa04ec03b2d3e1d6c38e87570f0a157c00d800f1efa0e740038f9f1e9e3d0c79c82670b5e4aac29682af00be0bac160884324661bcc1e6408b8036003c03382850ed23baa040c37906d60ddc01983590012006c152829b0062022c040809d08c6119c049851f004a21cc2e3801d08a6229204ec03b2d3e1d7c3978419006200240458081018602cc13c844307e203441f280131fea027494185a90b560ad43be879d01b2117c621834116cd0366221840308d5027601885f3056a1e0494e87cf1042214404e923308be31a2068c03b2d3e1d7c39780b30eb61c743ab92210036003c06890e32136432486782eb0fa204e427640d180765a7c3af872f01660e1c3ad871d0eae1e2c922855f00ce4af4a14825b0a5a50c434781b50be61bcc348923301fa1fc4411882910421f34108929d07d6125415b857929b9030e20c8009007600cc221808f07ca030c2278e130bfa2b6c25c92088187122c7c5408f8abe3e0c1ec8f3e810300c4004803b2d3e1d6c38e875f0e5e157c00d800f00ce0a141308769010216244f38549014202cca14825b0a5a50c41be96f90c12020a045c03b2d3e1d6c38e801b001e019c2c783e707d20a143b491951eee016ea4585888013022c02d80090036003c04782e0813b17cc428923305ea31da047c01b00ce043c018828504c200ecb4f875f0e4e0d64341803b003602ec056814d0ef61912046c01b00ce2a141818c7c8117006c033810f0062003c004805b050a1da4130803b2d3e1d7c39787270eae1e2c05d868305c20534b718359054a1e040f480ad0f9e174c49380b30d6e254498c9503238d016e004801b021e00ec00782e10036019c14282612d3e1d6c38e875f0e5e003c15280310ed2458c4ed842d0fa213b405996f8801300ecb4f875f0e4e00cc0048001801e006c17092ef00ce043c1428055007601940b780008013016c01993ed25de531c007801b05c20d6420c8067021e0a1402a803b2d3e1d6c38e875f0e4e157c1bc829b00ca00c43b4816f025a023c046808b001201844308f86811f096c90390ee811b03ac00d8067050a09842f98303056e5be494e869718f9016e0198e230066006c033810f050a015400792ef05c2023402d803300765a7c3af8727000300040478059001e006c1708359017654c429992ef00ce043c142805506ee01941398031031223741828303269a13545a0408d82de01961bb814b129e594c3b480f90236117cbc3405b8066006c08794c7001e0b849f683e70076006c03382852d3e1d6c38e800f05361da402d895121ca522c8dc405b8036019c2af8f8b1c963d6442d82510a59011e2b2803b0b16087a019c01b001e0b8a015c25b0561006e52b802b0066109402384190652003c02d801b03e642b200dc01b0066011c02d828114ae00ac09782750a92019404690c680cb122c019405b880200ca023c03329ae1d7c3df802b0036019cab5804706520cac52b828113d2269c8038dec808f00cca6b875f0f7e55ac015801b06520cac52b95470502019c4f489a7200e11fc8f0403394ae006c033802b1dc600ec0079109050209d4a4991ad216647ec3ab8759248a1e2c91087850e2653f4a8282f305e200cc20c8047017e0a9414e916721c254fc19982af055a466c217853b0fba1f7c22491a92a060a348c94047883246b4a4980671dc600ec6fa800f22123e0406891bd0a26553c2f986f9190603f407d87f71052187408982108067295c00d806700563b8c140803b2926003c884832900660a9414e969b21c20ccc29d806500a207ccb29403394ae006c033802b1dc60a0401d949323f61d743d3875f0e5e3e0401982dd2d3619348d881e71bfe1aec8cd8f5306cd00ce00d8a5702aa00ae061809d00660b740338047047623cc3ab8281053a016c20c841d0a9600aa061c281008e006c52b80672396016e04e8067008e23cc3af87bf00360ca4195956b00b6122c8d5405b80ce130c76e849d00b5027601982dd00ce011c11d88f30eae006c0078ead1dca1bac74f829d00ce011c00d8a572396019c00d804700660b7411d88f31dca157c3ae881f0d72003c75686190c6e502c12f82811dc216640614047850209d40238427008e00ecb4f875b0e3a1d7440f875f0f7e1d5c910803305ba006c194832b0616019caa3956b08c203ccaa3937b200e016e2459194808f0a0401d80330652003c02381f300b61064856405b8066003c0f992d700660b7400d829d2482271c471404780ce295c00d804700b60344007886900660b7401d969f0eb61c743ab92210abe0c2c12482750a9247f436390190dd61ae430c87651de617342c8809d0eaa5414aa793c5132503462319305014b113c7bc405b808e00cc185831d025e0ca41d98311065608d40d987af0e8a016c11a817d02a2) (ReplayFast.packedGroup 6 0x53fc2cf915515bd0046019827505ae004202dc0ab01d60e1c54c843f161a2b145888ae115a223942f986f305e60bc404c40118002004c00d9035211e42447d8904921260434248861920de00442189082806700c418e8275061600cc152829d0002011c2338215003e40d484790911d0e3ec4b55824b0aea017c04080390cfa0b9402d9092806700c418580670002011c1558467042a007c84790911e5e00cc04094572421019e13a82d705360004009939d1e1a118c222903521223a1c7d890432092424c125805f014216bc086861904f611bc841844f20f10196000909120de1af43e1406180020e1c0558061094e2d240c591ef0c0a17cc9e292b315c62ad43bf86af0c7e1b52030c0ab151a4f1454b405b8002410c2d781632ece420c04d83a12a5624b484440478002418a01dc0ab076603ac080921b0f620334571865715bd00ce000909120c63ec477d81e11441007e18890b7144201241b08a7480370004743401380023cba007c18701c5002602480308003018401d801b001e002417182e104f2043c2c780670002004c019846708c60854049844f1ca60d641bb801f006100ce00d800f001209e400984ab05c2019c000820306ee00cc22f8adb04fa484c0c640338012043c2fe80138012043c13c8067001e006c170835905c6163c000837706f200c400984670126472c00fc0790036019c0008203001e192c1d9809128b20c348c78c0a8027003c00d800905c20a6c087827900ce502c0d691fb0eae488400f800108324a14019809d1712004c75240338012043c033801b001e0b8c000803308be147c28e86951dba04841ba849f099e21d2019c009021e019c007801b05c20dac1bb82e3000207c401984428083051c09f88c711f900ce232810f0806101c22984511dba0744294867b098d007e00d80670002080c0078e8f1d5a1a0476c40098036002400d8067050a003c3b48067003e00cc1968eeb00821d7c3df8047010255aa023c06700023b7a019c03325de007c033800101e9010603380011e05007e00f80670002472c00d80670082007ca05800100b6080a020c00100ce007c1968757249a269c02389e70eb61c74a848ee7001e010476940478832006c033801f28160004101804700b74a1476c8ee104a63b92023c067003e0cb43ad871d001e279c4d3804708be010401582aa808f007c03389a713ce0cb43ad871d0eba1e9c3ab924d000211944ca8ee7080a101c020823b26d2079c35e898280830a6c02d9194803f006c00782e325de006c00782e300020104a63801f0036003c171805505c20d64033828506f2019401881e9025a18cc05640418002006c00782e3298e007c20c8067050a261412c87590e261d6c38e875f0e5e01541708359075a0984101837905360194018812d070e011c2f981a1011a094437980410166022cb7a4047808e3c1c77686692ba5011e12d92071d450006000803b8036002600794ba8003006c00782e1054a029400494490001002605280010036003c00482e1054a023a004c0a50002002401d801b001e011c13c82e1035a0a948fd80830eae4884214809e808f00cc00084190036019c142804700a2179c7b380e2808f00ec052949323f61d6438980cf0002002402380d10852019c03f8fa081a346b48d885552325011e01d80a5292647ec3ac87130ebe1c9c3ab878b003600040048033025e08641348f63226e450420f8485008d033e05280010036003c17082a5011e00ec05280090002033c0d691fb0eae488400d800f05c20a9413c809f0852020a067c01b001e019c1428769134d0296000841925de00ca000c00100c3006c00793b08003000403080092352122c8f5409d8036003c03391c5250a027a030c00100c2027413c803b035a47ec3ab8785001200cc007887f014a033c06880d309164792069c485022e0bac86340d18932121488940cfa21242cc2fd91a2814b006c89b915b090a453204ec061001e006c03387690509018600080090076006c007806104f206b48fd87570ebe48843df809f013a55aa04fd1372212464c34090b2813b00ec0d691fb0eae4884007801b0012019c5f98abd0462571c175897d0916464a041cfa51e763e047a88d2d1ec605e47c44061801200ec00d80670492524c4d391fb250a1d5c3af8759226e37d47c09193235a1e2c393871300c2575c04195268003003c00d82e106b200040878683001221c4033828500621da490a80ac81075284a8195e1283e03f407d857102e617c404f8c8280ff2b3c22540018076095c3af87270066000400d8067021e0a1400787690066015492382e105360de41b58359130a00c401d82570ebe1cbc13080092b9e531c0328bfb016605bc09680cf01a6184c03f80fd081e020c281800f049231ec62389f71996143c38d86690f664464088847a81074d1cb7c8082811f1064052846281170d1427685ab07ed002600d800f00120b82040c41901de030a015d0eb0d290026040837906ee0d6400482a5053600c404e808b01860984018803b2d3e1d6c38e875f0e5e1c9c2af8311196228841c4808f072e02cc3d5929d029a00aa045c0090116030e21580ba813b00c400484190116002420c928504c200c401d969f0ebe1c9c00780bb03d21da42f9814d253a208491984432ace0fc4aa58dda811f09e4942803b2d3e)))) (q (q (ReplayFast.packedGroup 6 0x18cc04c8499014e033c04d861f013904ae0f4800d019b039435b80cc8043005416d8379054a0a9c1ac8031028e00240a7802106a604540ad80950e9601a40c8812b09e2046a095d5310a6e24bc1f1812a82b70a143b48162822b02ec085cc5502ba29aa010c01500120de415282a7048604741b981f700421fd42218147027e04aca9885370a6604741a392d3269a117c36f93ac8187140c5ad4021848605bc95b8285114e188ca128020802b002400a82e68043524c1428d890206003402880c301c900560048021002903c6056801301be042c3cc86e68043008407881a905060422078c4bb00cd0086171810f0d0612ec23c814c802b008413b801502b600249ed800905c60daca1d814c8043002400a815b004209e49ed8021021e0024073c2e306d650ec48440bdad1e51640738cc480a30034028402180120b8c49b92df06f2056c385836b06ee0a9414d82a706b200c4142802100ae15b408a82ff01e222242de80bc822b36240818063801a2722010c28505c64b7c010826f20f60b2c14282e308ce11949868255076e1e0c2354021a876119c2329321004100560ad836b001206a413b82e3035205f403194e50a820054372811482fb50ec461415b86d600240ad827705c6480c0a6415b8012090c0dd8327034a4ed40ad95ee82f7453c08d400994ae0a04004417988ce100c2214175832e011a0b9c87d016105c624580cc80bb2bfc07280f501c60174077416985ba1a0a094c12901590006000819a80a70004029416580020dea0b1c0010fd5055e00084208147000405141558002262a0a8c0010695053e0008156829b00042c3413b80024e7209cc00112e904de000906c8263000433e412b800248ea094c0011df50496000959e823700044dc4117800226ea089c00112890446000819c821b000447d410b800221da081c0010fc5040600087ca81fb000491340fb8002410207cc00120a103d6000904e81e7000482a40ef80023c9a074c00120990396000905681c7000481d40e18002410a06fc00121050366000902e81a7000481840d18002424a067c001208903360009058818b000483c40bf80023eb205bc0011d1502ce0008fb2815b000484840a780024262052c0012111027e0009076813b000483f409b8002423204cc001212d024e000905c8117000483440838002241a03fc00102ae5ce459f4067800225341714065800206dc3fe406180024164245904e80a3000410190510882413a024c0011d1219a4746403b800223ec17182b9087d00e60008e4900ce20c2019c0bb027629aa015c0011f61009e000908724724262010c00b168e138ca2c8fbc8023000481a400f800241ba004c27f0002003c195800900220ca42868021063a2da400c87e301ba009c16c81b90282012c27882ab0986401c120929b005621f42e2863a804f0b944c7978913da118c0eb8455101d00869f681fd25de54c49c3801f8a6a15ec9e3802126d10046195837700130004004800f065200449f686c7003206743f1829d006200bc0e386a11f9e32f4836401980021b1c0f484210032426435d90668033000435e805080230a94004c00106520c7403c82750616006400490951e663a2c6bd95bb206e41cc09890850022419c1558031050e5084024802723de435c2e2401185ba00ca004c00100320ca418e800f061600e403082d9036e00ec3638009033a1f8c27882ab006200ac22f801e8013000436381b7017607a4210801100ce4e8c0048fc280c30004363806500c20672032c1e90d7a142a01cc01905ba0de4000803901065b041f481e913ca019200cc0010652006405186c700fe3ccc84c81e70d762df45158b5101d22a6a03fc001001e00640518329129e0c74185806125de01549c3845f01f1018636386bd03d200c401782ab050e2da44a782e5016e01841a6812500fe022c9728b7d145652ac5a8408b8002022a03fc0011d12062c0448a2a803300040078329063a09d418582dd003242642478fb4803300041bc8f0d06b20064047808d07820a6c1b58031208201fc02dc0d50112016c58792ff15c5023e0008e8d091e3982046c0010106022e1f3907f091e3eb2041c0011f66123c84b407fa00e01fa033c00100cd01fe00086b7018900660f4801900c9019e35b8e8c8023000400840658d6e195200cc0010d6e234c00c4051891641a201dc001212e122c8384039800227847d5403380023ed484c849120e5004635b8f34801f09fc000801105ba0b64848904920c6424c019829d0372014482188170832003a019c0012122418c84986b9209218641278e87211e4e7418582ab1e5e0a1c13a8037206a15d4019832921da43ac218845f0cfa5b8c0538038806700040194039806253fc2ce8583015500ce77d880321050046000830b002209d4195831d006200cca77829d01c240d4233800120860abc00082151d0e3ec40ba909101c20ddc01c8081268619f201cc311196214bc0668a7307ea291a019c0010022243c018832b06ee0c2c05594ef017e03841d9909108ce085401d823901bd0046000803300220a9414e80471d0e3ec401c805f8002106421e84350cfa0192008c32900620cac185801100be0004023908f1d0e3ec479781e1009202245148599144d012605d8a1f00922d0202fc2ab050e00c418e832b061602ac0238061042a) (q (ReplayFast.packedGroup 6 0x2c018800900a209e40218101000e02e425582db0a11010e262892b0232010c092405180160014000804b898e04c2013c20301e60fa407a4011821e1a0a000c0110012001417382e108ce047c9b7800100220424087800905c20e4c2d0896f005a0aac7fe8c5c802300b44c883770a0e00b400882a5001200040058025021e13c40804025850a36240b1401180020024008401594120c0c56a401187261a0a000c00b005a00c400280091322000405d81e90022009c012810f02ae05c457480870029009600480050062002c0168991000200440138051050a3624012814102923d9c02594b92f0e02d40bc85d480a307a405d8051010e13f450f405195d25b640744027800a00240008011098200b44c8823d12561634917802513020ec415594210a0e4c6c09e402580120b9c008c02d132200041bb8506800300b44c8800b000a049c01880090002163c0878011004a1b142f58027024a05540a880510d722ffc17b85432d3203ac9508b0e80a3041404183e50125009e36282e105ce19dc33d810f004e014406b84d080a31b8422d402783fe047c2d185a1005a09140b984e10555009633b827905dd0046000802d021e19ec2c78031000a00241ac82a51c6a0044012802708ca130409b844302422042021c10f0bf9009e000810f00120044073402588260094054401184f2168c2d083f3231e0f4c11182cd08ca0e2c23340018016002414280110002362408182e105ce52e408f80b48003002c008811100120a14130802d132200140938031047a09b40cb88b309820aac91782872972508415c82e7059600041e380b502761bbcb988445004e00e4021851b0ff24a743cd82b305621b3c10480eb06862952021cb07011229f201cc1270be60acc3c0929d0ffe2084af1860d254e1af40448b0a804f00e405b401180160024142802d1322001414d837700223624081846708ca10c4a5c845d04460fb4299853f2a621304bc3846b08e6009a008c00506ee0914005800900220b6c00081df044602ba008c00900160a14b4683b104de0a6c01682e3059a0b2c008802780125a34016846708ca031c0a683b70b2a0972008c1031c6210e2005c027001609dc00282830062002402881ed05d21634398801108ce119402182a1088a3fec0624051804e002c0284027800a131c005c2830012002c3414015815629641868a448017002c002958b0e46002417394af01da119a005c283006200241ac8379004e0d4c00a800b002a009c028c277000a0a0c0188009000e119c02182a10235010e233843100d5005600a80278506002434184ad004d010624e8d6a804f009c1b580050e46002417195ef287614dc1df8908804f09dc004864f05dd005600284c68017053c08a40058016001400a82830265002e0028015025a00240058279004e010425d80208083220c096809724063172013c00b000a168c2d08279002a04b4013802d027e0514152836b0082010c0ca84bb0cf619dc3d1877508b61ab2021c015004e00b4002812d001609e4152804105b619740b78009000e119422780f08017002c0028015025a002409880850205009eb86800480431d9c09b400b802a0014b8681450d4a141a002c0150012002c010810f050609e49568027000a010c9ed80da8087051c09f8283000a119446392ad24de010c25f86e303960592021c2830085009e01082790506043c00580150012009c016805126da5394006806080a3002400a800b00420a0c13c8027005a043c018814503d2055c0b8800d1bd24f6c0ba402786c6043c0a2816f042a047490981e908321d9c473800d064637a44448e051dd215440ab823b0e4a034a010c00b002a051c0a280090042066413b80950e9601a40c880c9005a08548f8811d0bc2179460d845f26721b5c8fc934d0baa1454a90811b001a3ba40744021801600540a3813f02de0024142802700420654029802d097e0264028922f05be189a028c02d050a362400680f301ca02042a980510402097204cc00b002a009c02981450a0d014e00a800b004e00840c4819500120a140a3816f042a047425c8419262e014c83d826d0f72121c46e40538012003409580f323e2176c2ab8050804f0e0402940218012002c00a8021005a011cb718285028a04ac1ab8ee88043229c0af400b802a04bc0b7800906b20a9c15282db0016043c1418279255a06b49738021004e02640209419026d010610e84650082101c2214099a55a043c25c92d3026d009e08792b7020213c412192130ed90086006820301b203f494587248017005416d8379054a0a9c1ac8031028a05bc004813b0042066414282610ed2026400584bf0a0e48bc081809d08ca531c22287fb0272026c06a802701d619a4b7c80bd18f5026e281863309ea2cbc3db83848133005416d8031001200840cc82850ed209841bc836b054a0a6c1538359028e04fc0a2811d0972026c081845f0a3a531c5ab809d014e09b446885d70132158418183068133175c07580992df22db42758cc0814f002401882850ed20274081851d16ae54c42998261054a0a6c153835904e615ac0538a49020e0c0c59885031995029e04c80d501d65be463d830f183d0276079820307ce03e204dc0210972005416d800903320a143b48379054a0a6c153814503d204ac83d92d3019a030c04cc0490272) (ReplayFast.packedGroup 6 0x3400482772baa006a005c00900c2006400b800f0016004c0008009001a0b8400e81f92ce204da00ec013001a002400280310002085442a800d05d25ce4774823b06de022c334803318a900660048061000a005c16d800f0026002468c800c802f0024173800f0016004c0188387000a0024152829b054e005c2c7885900ba080a00bc2a5054e019414d80130012524c00b80f501de038c050811328d5005e005800900260a94153806500ae003c002800d2b82130c91788d502d624242b688c12ce21a8c9a6400f8002002413e802d004a1d9c00b85a104f2168c00c800f11cd006600b8279004a000401680710016004c00e82a90031007606e82411971003e00482e1023e000438480052d761384b17801d001e0aac3ea861508be12c2007c00f0161005e0128001005a00240058005050a1c2417083b10042160401196b3002e01bc90481c304821c62012c001005a04bc004827d0e12002c0098005054a0a9c1bb82db00ca4824b1780210b4209e42d18677231e0e0c277402193f60a1200dc00900cd002e0008215002607a4002800900f60a0c13b800b003601a401081d9000603cc5f28557053e0aa407180ef0546140c9ca40218002085400981e900120a9c16d80cd0602003200dc00b04ee001400980091bca018a009c01b021e000410a8031000a0024010802900260b84051802702c60a140128077262e0b24581802f05ce1b242bd92ee804f006c00980a3001200c400080210052043c00296d1000e0b9c977802b087a009c39a402b842a01fc060815280270024018800100360084014810f042a00141ac82a505360a9c1b583770026015416d815b04ee562c00384770171004e014810f042a004c0ad810d0572053c21f401386b200a4087821504ee244cadc800700b202e4aea813b00264e149f780ad0056038402280c515ce0344052843101f60934050839f2a5500a608787ed12de0efc012402180360004002800927da008417082e725de0154a9896931832007a010c0290036043c0048021050a00141bb803500aa54c4904962f098614cc46a8272806b006c0878021006a02340474035803600840878009050a00042ca9317007e3622014c01b021e0024010828527da000438493cd0a3e00a417082ab00e627ea014c0010e12006c087800900420a140028377005248244fd40298002006c010800904fa4fbc0878285262e16dc01483e7100100a604f8483017d008600d93ed00020014004804f2da2008415596bb004f0efc29a90d48043002400280310002006c13b8021075a01ec001821506b20dac1bb8de501710086b68804f2b161c8c08781810e7e052c9c284ad040d006e0008031000a002400d8021004e04c4080800705ce00e41b18035127e505c56d80f700ea113c014881321aa1cd2014c45f005251947bc40398042002400d80010fda0b1c01bc3c524dd009e141811b00da4ee417340218036000410a8031000a00241ac82a505360a9c1b58377004204c40808007004e02e490c844f1ef200a2013c27d24920b1c56d87c5089e0562010c359042a0a0c13b80070236008405c95d52c6a48640bd8129005100863848308803700240308005003600240008021004e130c01a82850206165409b4035a55a24ac060926e804f008400d8001042a00c4002800906b20a94153836b06ee009c13c84c30b1a02e410180cd00b500a610a845f0121009e0328215050a040c01397310f0e0242010c01b0002001400480210052290c44d929b0baa04da014c03700430014ac582770506006c0008215006200241ac836b06ee008402682db1b6211dc05c811680430014141800106ee0dac1ac82770036085401880090986163405c8041022d006e000800904fa0084004800104fa002c00d8215000a0a94153837700ca00d409283d315b6117c014403580020a941538065000a0ddc03c8359001209f4005801b0cee09e42c78031006a0ecc1888067061a0f3ca2c8c0a806b0ddc15382a50012000413e800b003619dc2d185a10e120014016962f0705006e14293170205002e00282830002002438480350016006c0c18134806f00241734035800a1c8c000802d26de04d2016c009000209f4033400b80160014ac582770e46000438480090556003c00d8135040e290a00dc00900160b9a007c64f047a0fcca8c85bf0b8605b2005c001000a184414180090285000600480050002003c26380350176002c0168031000e02b400d92a508ce11942189205010e111406f8013006e499a007c035000200c4002800900a2003c2c780bb0be6049c00396992549003e005803900a2011c01d829d005a006c007803d00be119a01dc00b00120a141308005006200e401a8051017617cc000802d05560a1c15987810ffe1bec09380070a364a9201cc377006a0de428340358002002c0168031000a002401d8035021e0b84051828504c2131c0b1802500ee0b2416583ff29d623e41a982ab029e0a1c00d8039150100d601d8001001600c400280090096131c080800708ca113c22b84450232002400280310016000438a84c7005a06b41708127059224aca2580ad008e034406f81672a321ae491c816126da00d201dc00100160014004836b06ee0de4021810f00a2056c16d814f007501460028001098d010e002837706f20dac15283590002))) (q (ReplayFast.packedGroup 3 0x2d04ab48a1e8017004c0058359000e043c01880050012048c0068017009205dc06580b2801b004c005800d000a3512005c36b000e043c000800500120b8c07f802312c9001e004800b000e0054005801300020024006800f048207e410b8c5c801f004c00a800f0016000410a8009001a5ce47748046802b002400580010fda0b1c01b800f8016004c0008031000a00241b5800f000e0b6c1ac80bb0be60e1c00a800d157648bc9dc8017029e4ab49698c5c802f01f405d4015817608540f486f30fda05a4a0089210b1e18e434787f0801f002c004800706b2002c00980bb00620014004800f021a0052007c02d0026) (q (ReplayFast.packedGroup 2 0x400380030022043c00980bb042a07a43798359029e042a001c0070002001400493ed0006002c97795311832007c1ff400b80120b9c001c007021e0004002800906ee000ca9882db095a4824299828504e6232468c400386ee0d6400393ed021e0eb40188013017617cc004800b000601ec142811304c2) (ReplayFast.packedGroup 1 0x1042a004c0f48009000e043c0018011000a028c173814f18aa0fec1ae8c3721b64bba002c0090062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36416 : (runProg 6 (evenMask 217) (s36416,get4 s36416 0) p36416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h46 h84 h86 h88 h90 h100 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7132 u44 44),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R (R Z4736 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R (R Z5614 u100 100) u120 120),Z1897,Z1897⟩,⟨(R (R Z2855 u87 87) u120 120),Z6571,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z150,(R Z4014 u72 72),(R Z7266 u82 82),Z150⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u46 (R u42 Z2142 42) 46),(R Z5755 u100 100),(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨(R Z3120 u122 122),(R Z6755 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4320 u87 87),Z7585,(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z5045,Z1388,Z1388⟩,⟨(R u46 (R u42 Z2366 42) 46),Z6022,(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R u63 Z3273 63),(R Z6875 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4530 u96 96),(R Z7725 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5433 u87 87) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,Z6999,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7162 u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),(R Z4759 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u46 Z1932 46),Z5652,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u113 Z2952 113),(R Z6627 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4052,Z7333,(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),(R (R Z4955 u87 87) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2219,(R (R Z5786 u100 100) u120 120),Z2219,Z2219⟩,⟨(R u127 Z3163 127),Z6784,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4350 u87 87),Z7634,(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),(R Z5098 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2503 u110 110),Z6071,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩,⟨⟨Z610,(R Z4574 u100 100),Z7756,Z610⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5455 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6330 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3595,Z7034,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7194 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R (R Z4812 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1969,Z5679,Z1969,Z1969⟩,⟨(R u63 Z3030 63),(R Z6707 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z249,Z4104,(R Z7387 u122 122),Z249⟩,⟨(R Z1257 u26 26),Z4987,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5867 u120 120),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R Z3225 u122 122),(R Z6824 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4432 u100 100),Z7658,(R u90 Z491 90)⟩,⟨Z1471,(R (R Z5138 u96 96) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6118,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z6937,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),Z4620,(R Z7786 u122 122),(R u79 Z646 79)⟩,⟨(R Z1763 u106 106),(R Z5479 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2743 113),Z6450,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7066,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3971,(R Z7242 u82 82),(R u1 Z92 1)⟩,⟨Z917,(R (R Z4857 u72 72) u96 96),Z917,Z917⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z5723 u96 96),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨Z3075,(R Z6731 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u86 Z293 86),(R Z4152 u100 100),Z7451,(R u86 Z293 86)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5010 u96 96),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z5955,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u127 Z3254 127),Z6845,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4484,Z7691,(R u79 Z545 79)⟩,⟨Z1516,(R Z5162 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6170 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z6979,Z3496,Z3496⟩⟩,⟨⟨Z688,(R Z4700 u120 120),Z7840,Z688⟩,⟨Z1817,(R Z5587 u96 96),Z1817,Z1817⟩,⟨(R u86 Z2789 86),Z6534,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3682,Z7109,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7137,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z4741 u72 72) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z5621,Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z6595,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z159,(R Z4026 u72 72),(R (R Z7278 u44 44) u82 82),Z159⟩,⟨Z1037,Z4908,Z1037,Z1037⟩,⟨(R u42 Z2146 42),(R Z5760 u100 100),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3124,(R Z6761 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4328 u87 87) u96 96),Z7595,(R u1 Z408 1)⟩,⟨Z1393,Z5052,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6030,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6882 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z595,(R (R Z4542 u96 96) u120 120),(R Z7732 u122 122),Z595⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5441 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6262,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,Z7007,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,Z7170,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4766 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u46 Z1942 46),(R Z5659 u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u113 Z2958 113),Z6667,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4074,Z7353,(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4961 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2230,Z5806,Z2230,Z2230⟩,⟨Z3175,Z6791,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R Z4355 u87 87),Z7641,(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5116 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2515 49),(R Z6083 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z6906 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z615,(R Z4584 u100 100),(R Z7761 u44 44),Z615⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6347 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R Z7042 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R (R Z7222 u44 44) u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5707,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),(R Z6714 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z262,(R Z4112 u120 120),Z7413,Z262⟩,⟨(R u90 Z1262 90),(R Z4991 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨(R (R Z3229 u110 110) u122 122),Z6829,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4448,(R Z7666 u122 122),(R u90 Z502 90)⟩,⟨Z1482,(R Z5143 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6134,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R Z6945 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R Z4640 u120 120),Z7794,(R u79 Z657 79)⟩,⟨Z1786,(R Z5487 u87 87),Z1786,Z1786⟩,⟨Z2753,Z6470,Z2753,Z2753⟩,⟨Z3651,Z7076,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u72 72),(R (R Z7247 u82 82) u122 122),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4865 u72 72) u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z5731 u96 96),Z2083,Z2083⟩,⟨Z3086,Z6737,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),Z4160,Z7458,(R u15 Z305 15)⟩,⟨Z1341,(R Z5017 u100 100),Z1341,Z1341⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5970,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u127 Z3260 127),Z6850,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4502 u120 120),(R Z7696 u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5180 u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),(R Z6190 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩,⟨⟨Z692,(R Z4712 u120 120),(R (R Z7847 u44 44) u122 122),Z692⟩,⟨Z1834,(R (R Z5598 u96 96) u100 100),Z1834,Z1834⟩,⟨(R Z2800 u120 120),Z6546,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3688,Z7115,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R Z7144 u122 122),(R u1 Z14 1)⟩,⟨(R u15 Z741 15),(R Z4747 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z5630,Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u40 40),Z6607,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4036 u72 72),(R (R Z7285 u44 44) u82 82),(R Z166 u20 20)⟩,⟨(R Z1048 u22 22),Z4912,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2156 42),(R Z5778 u100 100),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3137 63),Z6773,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4333 u87 87),(R Z7611 u122 122),(R u1 Z420 1)⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6038,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z602,(R Z4550 u96 96),Z7738,Z602⟩,⟨(R Z1627 u24 24),(R Z5445 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z6290 u122 122),Z2652,Z2652⟩,⟨Z3575,Z7014,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7177 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1951 104),(R Z5663 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u42 Z2971 42),(R Z6682 u44 44),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4079 u96 96),Z7359,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R Z4965 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2238,(R Z5815 u120 120),Z2238,Z2238⟩,⟨Z3188,(R Z6813 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z460,(R Z4365 u87 87),Z7646,Z460⟩,⟨Z1447,(R Z5124 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z6914 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),Z4600,(R Z7768 u122 122),(R u15 Z619 15)⟩,⟨(R u42 Z1726 42),(R (R Z5465 u87 87) u100 100),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2713 49),Z6418,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3617,(R (R Z7048 u44 44) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u72 72),(R Z7229 u82 82),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z5713 u96 96) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3056 127),Z6720,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4120,(R Z7429 u44 44),(R Z271 u22 22)⟩,⟨(R u90 Z1268 90),Z5000,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,Z5903,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6834 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4460 u120 120),(R Z7679 u44 44),(R u15 Z518 15)⟩,⟨Z1495,(R Z5147 u96 96),Z1495,Z1495⟩,⟨Z2541,Z6146,Z2541,Z2541⟩,⟨Z3464,Z6969,Z3464,Z3464⟩⟩,⟨⟨Z669,Z4676,(R Z7807 u122 122),Z669⟩,⟨Z1791,(R Z5501 u87 87),Z1791,Z1791⟩,⟨Z2765,Z6486,Z2765,Z2765⟩,⟨Z3661,Z7098,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3992 u72 72) u87 87),(R Z7254 u82 82),(R u65 Z127 65)⟩,⟨(R u84 Z953 84),(R (R Z4873 u72 72) u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2121,(R Z5746 u96 96),Z2121,Z2121⟩,⟨(R Z3095 u44 44),Z6742,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4176,Z7466,(R u15 Z315 15)⟩,⟨Z1355,Z5023,Z1355,Z1355⟩,⟨(R u46 Z2358 46),Z5990,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3265 63),(R Z6858 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z567,Z4510,Z7703,Z567⟩,⟨(R u86 Z1534 86),Z5186,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2596 49),(R Z6202 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3519,Z6989,Z3519,Z3519⟩⟩,⟨⟨Z709,(R Z4722 u120 120),Z709,Z709⟩,⟨Z1871,(R Z5604 u96 96),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6557,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,Z7119,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7151 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R (R Z4753 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,Z5648,Z1924,Z1924⟩,⟨(R u49 Z2921 49),Z6619,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4044 u72 72),(R (R Z7292 u82 82) u122 122),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1075 u87 87),Z4919,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2212 u44 44),(R Z5782 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6778 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z429,(R Z4337 u87 87),Z7630,Z429⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5092 u87 87) u100 100),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨Z606,(R Z4556 u100 100),Z7745,Z606⟩,⟨(R Z1631 u24 24),(R (R Z5451 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6310,Z2664,Z2664⟩,⟨Z3587,(R Z7026 u122 122),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R (R Z7187 u82 82) u122 122),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R (R Z4808 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1960,(R Z5671 u100 100),Z1960,Z1960⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4088,(R Z7365 u44 44),(R u65 Z238 65)⟩,⟨Z1235,Z4982,Z1235,Z1235⟩,⟨Z2275,(R Z5863 u120 120),Z2275,Z2275⟩,⟨Z3195,Z6818,Z3195,Z3195⟩⟩,⟨⟨(R u42 Z474 42),Z4422,(R Z7651 u122 122),(R u42 Z474 42)⟩,⟨Z1464,Z5129,Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6102 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6927 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z630 15),(R Z4612 u120 120),(R Z7775 u122 122),(R u15 Z630 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5471 u87 87) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2731 113),Z6442,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,Z7058,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3943,(R (R Z7237 u82 82) u122 122),Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4849 u72 72) u96 96) u100 100),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2013 104),(R Z5719 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3063 127),(R Z6726 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,Z4144,Z7444,Z282⟩,⟨(R u90 Z1317 90),(R Z5004 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2343 u110 110),Z5931,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),Z6839,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4470 u96 96),(R Z7686 u122 122),(R u15 Z531 15)⟩,⟨Z1500,(R (R Z5154 u100 100) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6159,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z6973,Z3489,Z3489⟩⟩,⟨⟨Z679,Z4688,Z7815,Z679⟩,⟨(R Z1812 u100 100),(R Z5505 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u22 22),Z6502,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3668,Z7105,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,(R Z4004 u72 72),(R (R Z7260 u44 44) u82 82),Z139⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4892 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5750 u96 96) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3107,(R Z6747 u122 122),Z3107,Z3107⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4184,(R Z7487 u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,Z5027,Z1364,Z1364⟩,⟨(R u46 Z2362 46),Z5999,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u63 Z3269 63),(R Z6869 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z582,(R (R Z4516 u96 96) u100 100),Z7710,Z582⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5190 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2610 49),(R Z6222 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,Z6993,Z3525,Z3525⟩⟩,⟨⟨(R Z720 u110 110),(R Z4728 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1892,(R Z5608 u100 100),Z1892,Z1892⟩,⟨(R u63 Z2824 63),Z6563,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3758,Z7126,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7134,(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4738 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,(R Z5615 u100 100),Z1899,Z1899⟩,⟨Z2860,Z6578,Z2860,Z2860⟩⟩,⟨⟨Z152,(R Z4016 u72 72),(R (R Z7267 u44 44) u82 82),Z152⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4902 u72 72) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5756 u100 100),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R Z3121 u122 122),(R Z6756 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4321 u87 87),(R Z7587 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨(R u46 (R u42 Z2367 42) 46),Z6023,(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R u63 Z3274 63),(R Z6876 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4534 u96 96),(R (R Z7726 u44 44) u122 122),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5434 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6234,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,(R Z7000 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7164 u44 44),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4763 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u46 Z1933 46),(R (R Z5653 u96 96) u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u113 Z2953 113),(R Z6654 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4064 u87 87),(R Z7338 u44 44),(R u1 Z201 1)⟩,⟨(R u86 Z1112 86),(R (R Z4956 u87 87) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2223,(R (R Z5787 u100 100) u120 120),Z2223,Z2223⟩,⟨(R u127 Z3164 127),Z6785,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4352 u87 87),Z7635,(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),(R (R Z5099 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2510 49),Z6078,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩,⟨⟨Z611,(R Z4576 u100 100),Z7757,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5456 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),Z6338,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3598,(R Z7035 u122 122),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R (R Z7197 u44 44) u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),(R (R Z4827 u72 72) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1975 u110 110),(R Z5684 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3031 63),(R Z6710 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z251,Z4106,(R Z7389 u44 44),Z251⟩,⟨(R Z1259 u26 26),(R Z4988 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5868,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R (R Z3226 u110 110) u122 122),Z6826,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨Z496,Z4436,(R Z7659 u122 122),Z496⟩,⟨Z1473,(R Z5139 u96 96),Z1473,Z1473⟩,⟨(R u113 Z2533 113),Z6122,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z6941 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z647 79),Z4628,(R Z7788 u44 44),(R u79 Z647 79)⟩,⟨Z1765,(R Z5480 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6454,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R Z7067 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3973 u72 72),(R (R Z7243 u44 44) u82 82),(R u1 Z102 1)⟩,⟨Z934,(R (R Z4858 u72 72) u96 96),Z934,Z934⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z5724 u96 96),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨Z3080,Z6732,Z3080,Z3080⟩⟩,⟨⟨(R Z295 u72 72),Z4154,(R Z7452 u122 122),(R Z295 u72 72)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5011 u96 96),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u46 Z2351 46),Z5958,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3256 127),Z6846,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R Z7692 u44 44),(R u79 Z550 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5163,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),(R Z6174 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩,⟨⟨(R u46 Z689 46),Z4704,(R Z7841 u122 122),(R u46 Z689 46)⟩,⟨Z1821,(R Z5588 u100 100),Z1821,Z1821⟩,⟨(R u86 Z2797 86),Z6535,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3683,Z7110,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7139,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R Z4742 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1906,(R Z5622 u120 120),Z1906,Z1906⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6598 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4028 u72 72),(R Z7281 u82 82),(R Z162 u20 20)⟩,⟨Z1038,Z4909,Z1038,Z1038⟩,⟨(R u46 (R u42 Z2153 42) 46),(R (R Z5765 u100 100) u120 120),(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u63 Z3125 63),(R Z6762 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4329 u87 87) u100 100),(R Z7596 u122 122),(R u1 Z411 1)⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6031,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6883 u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z599,(R (R Z4543 u96 96) u120 120),Z7733,Z599⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5442 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6263,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R Z7008 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7171 u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4767 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R (R Z5660 u96 96) u120 120),Z1943,Z1943⟩,⟨(R Z2961 u122 122),(R Z6670 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4076,Z7354,(R u1 Z213 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4962 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2235,Z5810,Z2235,Z2235⟩,⟨Z3177,Z6807,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R Z4356 u87 87),(R Z7642 u122 122),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5117 u100 100),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2518 49),Z6090,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z6907 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z616,(R Z4587 u100 100),(R (R Z7762 u44 44) u122 122),Z616⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6402,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,(R Z7043 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R (R Z7226 u82 82) u122 122),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5708 u96 96) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),Z6716,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4114,Z7421,(R Z268 u22 22)⟩,⟨(R u90 Z1264 90),(R Z4992 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u46 Z2300 46),(R Z5872 u120 120),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3233 63),Z6830,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4452,(R Z7673 u44 44),(R Z507 u106 106)⟩,⟨Z1490,(R Z5144 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z6961,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R Z7795 u122 122),(R u79 Z658 79)⟩,⟨Z1787,(R (R Z5496 u87 87) u120 120),Z1787,Z1787⟩,⟨Z2755,(R Z6474 u44 44),Z2755,Z2755⟩,⟨Z3652,Z7079,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3978 u72 72),(R Z7248 u82 82),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R (R Z4866 u72 72) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2084 42),(R (R Z5740 u96 96) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3089,Z6738,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R Z7460 u122 122),(R u15 Z308 15)⟩,⟨Z1343,(R (R Z5018 u100 100) u120 120),Z1343,Z1343⟩,⟨(R u46 (R u42 Z2355 42) 46),Z5978,(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R u127 Z3261 127),(R Z6851 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4504 u120 120),Z7697,(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5183,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2573 113),(R Z6194 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,Z6984,Z3505,Z3505⟩⟩,⟨⟨Z702,Z4716,(R (R Z7848 u44 44) u122 122),Z702⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5599 u96 96),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩,⟨Z3716,Z7116,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,Z7146,(R u1 Z16 1)⟩,⟨(R u79 Z742 79),(R (R Z4748 u72 72) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,Z5645,Z1920,Z1920⟩,⟨Z2912,(R Z6610 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4038 u72 72) u120 120),(R (R (R Z7286 u44 44) u82 82) u122 122),(R Z167 u20 20)⟩,⟨(R u86 Z1057 86),Z4916,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R Z5779 u100 100),Z2189,Z2189⟩,⟨(R u63 Z3139 63),(R Z6774 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4334 u87 87),Z7621,(R u1 Z423 1)⟩,⟨Z1413,(R Z5089 u87 87),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6042,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨Z603,(R Z4551 u96 96),Z7739,Z603⟩,⟨(R Z1628 u24 24),(R Z5446 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2653,(R Z6291 u122 122),Z2653,Z2653⟩,⟨Z3577,(R Z7015 u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7178 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1953 104),(R Z5668 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u42 Z2977 42),(R Z6683 u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4080 u96 96),Z7360,(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z4979,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,Z5816,Z2240,Z2240⟩,⟨Z3190,Z6815,Z3190,Z3190⟩⟩,⟨⟨(R u42 Z463 42),(R Z4366 u87 87),(R Z7647 u44 44),(R u42 Z463 42)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6097 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R Z6915 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z620 15),Z4604,Z7770,(R u15 Z620 15)⟩,⟨(R u42 Z1727 42),(R (R Z5468 u87 87) u100 100),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2718 49),Z6426,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,(R Z7050 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R (R Z7233 u44 44) u82 82),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4845 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3057 127),Z6721,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4130 u87 87),(R Z7433 u122 122),(R Z272 u22 22)⟩,⟨Z1277,Z5001,Z1277,Z1277⟩,⟨Z2340,Z5915,Z2340,Z2340⟩,⟨(R u63 Z3244 63),Z6836,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R Z7680 u44 44),(R u15 Z519 15)⟩,⟨Z1496,(R Z5148 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6147,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R Z6970 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z671,Z4680,(R Z7809 u44 44),Z671⟩,⟨Z1808,(R Z5502 u87 87),Z1808,Z1808⟩,⟨Z2767,(R Z6490 u122 122),Z2767,Z2767⟩,⟨Z3663,Z7099,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u72 72),(R Z7255 u82 82),(R u65 Z128 65)⟩,⟨(R Z969 u87 87),(R Z4874 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2122,(R (R Z5747 u96 96) u120 120),Z2122,Z2122⟩,⟨(R Z3096 u44 44),(R Z6743 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u120 120),(R Z7467 u122 122),(R u15 Z320 15)⟩,⟨Z1356,Z5024,Z1356,Z1356⟩,⟨(R u46 (R u42 Z2359 42) 46),Z5991,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R u63 Z3266 63),Z6860,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z573,Z4512,(R Z7704 u122 122),Z573⟩,⟨(R u86 Z1535 86),(R Z5187 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2597 49),(R Z6203 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩,⟨⟨Z714,(R Z4724 u120 120),Z714,Z714⟩,⟨Z1873,(R (R Z5605 u96 96) u120 120),Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6558,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3724,Z7120,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7158 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4756 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u46 Z1929 46),Z5649,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u49 Z2927 49),Z6622,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z194,(R Z4046 u72 72),Z7297,Z194⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4920,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2214 u44 44),(R (R Z5783 u100 100) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z6781,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4339 u87 87),(R Z7631 u122 122),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5093 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6063,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨Z607,(R Z4560 u100 100),Z7746,Z607⟩,⟨Z1659,(R Z5452 u87 87),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6311,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3589,(R Z7028 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7190 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R (R Z4809 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1962 104),Z5676,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3019 63),Z6703,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4092,Z7368,(R u65 Z239 65)⟩,⟨Z1247,Z4983,Z1247,Z1247⟩,⟨Z2278,Z5864,Z2278,Z2278⟩,⟨(R u46 Z3196 46),Z6819,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R Z480 u26 26),Z4424,Z7654,(R Z480 u26 26)⟩,⟨Z1465,Z5134,Z1465,Z1465⟩,⟨(R u113 Z2529 113),(R Z6103 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z6930,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z632 15),Z4614,(R Z7782 u44 44),(R u15 Z632 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5472 u87 87) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2732 113),(R Z6445 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,Z7059,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3954,(R Z7238 u82 82),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4850 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2015,(R Z5720 u96 96),Z2015,Z2015⟩,⟨Z3068,Z6728,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z283 86),(R Z4146 u96 96),Z7445,(R u86 Z283 86)⟩,⟨(R u90 Z1320 90),(R Z5007 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2344 u110 110),(R Z5935 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),Z6840,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4476 u100 100),(R Z7687 u122 122),(R u79 Z539 79)⟩,⟨Z1503,(R Z5155 u100 100),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,Z6974,Z3491,Z3491⟩⟩,⟨⟨(R u46 Z680 46),Z4692,(R Z7816 u122 122),(R u46 Z680 46)⟩,⟨(R Z1813 u100 100),(R (R Z5506 u87 87) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u22 22),(R Z6514 u44 44),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3670,(R Z7106 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u72 72) u96 96),(R Z7262 u82 82),Z141⟩,⟨(R u84 Z1004 84),(R Z4897 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2134 u106 106),(R (R Z5751 u96 96) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3114,(R Z6752 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z354,Z4186,(R Z7488 u122 122),Z354⟩,⟨Z1366,Z5028,Z1366,Z1366⟩,⟨(R u46 Z2363 46),Z6006,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u63 Z3270 63),Z6871,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4518 u96 96),(R Z7718 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1545 90),(R Z5191 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2621 113),(R Z6225 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,Z6995,Z3536,Z3536⟩⟩,⟨⟨(R Z721 u110 110),Z4730,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1893,(R Z5611 u100 100),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6566 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R Z7127 u122 122),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,Z7135,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4739 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,(R Z5616 u100 100),Z1900,Z1900⟩,⟨Z2870,Z6590,Z2870,Z2870⟩⟩,⟨⟨Z154,(R Z4018 u72 72),(R Z7270 u82 82),Z154⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4903 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u42 Z2144 42),(R (R Z5758 u100 100) u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3122,(R Z6758 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4323 u87 87),(R Z7592 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,Z5050,Z1390,Z1390⟩,⟨(R u46 Z2368 46),(R Z6026 u122 122),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u127 Z3291 127),(R (R Z6877 u44 44) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z593,(R Z4536 u96 96),Z7730,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5439 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6254,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7004 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7165 u44 44),(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4764 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1934,(R Z5654 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2955 113),Z6662,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4070,Z7343,(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4957 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2224,(R Z5788 u100 100),Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R Z6788 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4353 u87 87),Z7637,(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5100 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),Z6079,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6900 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z612,(R (R Z4578 u100 100) u120 120),(R Z7758 u122 122),Z612⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5458 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6342,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3601,(R Z7036 u122 122),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R (R Z7201 u82 82) u122 122),(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4828 u72 72) u100 100),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨(R u63 Z3035 63),(R Z6711 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z258,Z4108,(R (R Z7391 u44 44) u122 122),Z258⟩,⟨(R Z1260 u26 26),Z4989,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2293 u100 100),(R Z5869 u120 120),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3227 u110 110),Z6827,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u90 Z497 90),Z4438,(R Z7662 u44 44),(R u90 Z497 90)⟩,⟨Z1478,(R Z5140 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z6943,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z648 79),Z4632,(R Z7789 u44 44),(R u79 Z648 79)⟩,⟨Z1770,(R (R Z5485 u87 87) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2745 113),Z6458,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7072,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3974 u72 72),(R Z7245 u82 82),(R u1 Z104 1)⟩,⟨Z935,(R (R Z4859 u72 72) u100 100),Z935,Z935⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R Z5729 u96 96) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨Z3082,Z6735,Z3082,Z3082⟩⟩,⟨⟨Z300,Z4156,Z7453,Z300⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5012 u100 100),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u46 Z2352 46),Z5959,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3257 127),(R Z6847 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,Z7694,(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5164,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),(R Z6182 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z6981 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u46 Z690 46),Z4708,(R Z7842 u122 122),(R u46 Z690 46)⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨(R u86 Z2798 86),Z6538,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3684,Z7112,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3793,Z7142,(R u1 Z11 1)⟩,⟨(R u15 Z735 15),(R Z4743 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5623,Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6599 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4032 u72 72),(R (R Z7282 u82 82) u122 122),(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R Z4910 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5767 u100 100),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u63 Z3127 63),(R (R Z6763 u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4331 u87 87) u100 100),Z7603,(R u1 Z414 1)⟩,⟨Z1400,(R Z5054 u120 120),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6884 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z600,(R (R Z4544 u96 96) u120 120),Z7735,Z600⟩,⟨Z1618,(R (R Z5443 u87 87) u96 96),Z1618,Z1618⟩,⟨Z2645,Z6282,Z2645,Z2645⟩,⟨Z3561,(R Z7011 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R Z7172 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R Z4800 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u46 Z1944 46),(R Z5661 u96 96),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2966,(R Z6671 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z221 65),(R Z4077 u96 96),Z7356,(R u65 Z221 65)⟩,⟨Z1141,(R (R Z4963 u87 87) u120 120),Z1141,Z1141⟩,⟨Z2236,Z5813,Z2236,Z2236⟩,⟨(R u46 Z3185 46),Z6808,(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨Z455,(R (R Z4360 u87 87) u120 120),Z7643,Z455⟩,⟨(R u90 Z1436 90),Z5118,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2519 49),Z6093,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3375,(R Z6911 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z617,(R Z4588 u100 100),Z7766,Z617⟩,⟨Z1712,(R (R Z5463 u87 87) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R Z7044 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R Z7227 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4838 u72 72) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2003,(R (R Z5709 u96 96) u100 100),Z2003,Z2003⟩,⟨(R u127 Z3050 127),Z6718,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z269,Z4116,(R Z7422 u122 122),Z269⟩,⟨(R u90 Z1265 90),Z4993,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u46 Z2304 46),Z5875,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3234 63),Z6831,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,Z4456,Z7676,Z512⟩,⟨Z1491,(R (R Z5145 u96 96) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6138,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z6963,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),Z4646,(R Z7796 u122 122),(R u79 Z659 79)⟩,⟨Z1788,(R Z5498 u87 87),Z1788,Z1788⟩,⟨Z2756,(R Z6476 u44 44),Z2756,Z2756⟩,⟨Z3654,Z7080,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u72 72),(R Z7251 u82 82),(R u65 Z118 65)⟩,⟨(R u84 Z951 84),(R (R Z4867 u72 72) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2087 42),(R Z5741 u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3092 u44 44),Z6739,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R Z7463 u44 44),(R u15 Z309 15)⟩,⟨Z1349,(R Z5019 u100 100),Z1349,Z1349⟩,⟨(R u46 Z2356 46),Z5982,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3263 127),Z6854,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z562,Z4506,(R Z7700 u44 44),Z562⟩,⟨(R u90 Z1532 90),(R Z5184 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6195 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩,⟨⟨Z703,Z4718,(R Z7852 u122 122),Z703⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5600 u96 96),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2808 63),(R Z6550 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3719,(R Z7117 u122 122),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7147 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4749 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,Z5646,Z1922,Z1922⟩,⟨(R u49 Z2917 49),(R Z6611 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4040 u72 72) u120 120),(R Z7290 u82 82),(R u84 Z175 84)⟩,⟨(R u86 Z1058 86),Z4917,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2209,(R (R Z5780 u100 100) u120 120),Z2209,Z2209⟩,⟨(R u63 Z3140 63),Z6776,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4335 u87 87),(R Z7622 u122 122),(R u1 Z424 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5090 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6050,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z6890,Z3321,Z3321⟩⟩,⟨⟨Z604,(R Z4552 u96 96),(R Z7740 u122 122),Z604⟩,⟨Z1629,(R Z5448 u87 87),Z1629,Z1629⟩,⟨Z2658,Z6298,Z2658,Z2658⟩,⟨Z3582,(R Z7022 u44 44),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7183 u44 44) u82 82),Z35⟩,⟨(R u15 Z764 15),(R (R Z4804 u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1954 104),(R (R Z5669 u100 100) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u42 Z2979 42),(R (R Z6686 u44 44) u122 122),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R Z7361 u122 122),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4980 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨(R u46 Z3191 46),Z6816,(R u46 Z3191 46),(R u46 Z3191 46)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4367 u87 87),Z7649,(R u42 Z466 42)⟩,⟨Z1455,Z5126,Z1455,Z1455⟩,⟨(R u113 Z2526 113),(R Z6098 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R Z6916 u82 82) u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z621 15),Z4608,Z7773,(R u15 Z621 15)⟩,⟨Z1735,(R (R Z5469 u87 87) u100 100),Z1735,Z1735⟩,⟨(R u49 Z2719 49),(R Z6430 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R Z7051 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3934 u100 100),(R Z7235 u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4846 u72 72) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5715 u96 96) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),Z6722,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4132 u87 87),Z7434,(R Z273 u22 22)⟩,⟨Z1287,(R (R Z5002 u96 96) u100 100),Z1287,Z1287⟩,⟨Z2341,Z5919,Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z6837,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4466,(R (R Z7681 u44 44) u122 122),(R u15 Z524 15)⟩,⟨Z1497,(R Z5152 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R Z6151 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z6971,Z3467,Z3467⟩⟩,⟨⟨Z676,(R Z4682 u120 120),(R Z7810 u44 44),Z676⟩,⟨Z1809,(R (R Z5503 u87 87) u120 120),Z1809,Z1809⟩,⟨(R Z2775 u22 22),Z6494,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R Z7102 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u72 72),(R (R Z7256 u82 82) u122 122),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4875 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5748 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),Z6745,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4179 u120 120),(R Z7481 u44 44),(R u79 Z341 79)⟩,⟨Z1357,Z5025,Z1357,Z1357⟩,⟨(R u46 (R u42 Z2360 42) 46),Z5994,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u63 Z3267 63),Z6861,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z576,(R (R Z4514 u96 96) u100 100),(R Z7707 u44 44),Z576⟩,⟨Z1536,Z5188,Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z6210 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,(R Z6991 u122 122),Z3522,Z3522⟩⟩,⟨⟨Z718,(R Z4726 u120 120),Z718,Z718⟩,⟨Z1874,(R Z5606 u96 96),Z1874,Z1874⟩,⟨(R u63 Z2820 63),Z6561,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3746,(R Z7123 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,Z7160,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z4757 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z5650 u120 120),Z1930,Z1930⟩,⟨(R u49 Z2930 49),Z6623,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4047 u72 72),Z7298,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4953 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2217,(R Z5784 u100 100),Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z6782,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4340 u87 87),(R Z7632 u122 122),(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5094 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u104 Z2497 104),Z6066,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨Z608,(R Z4568 u100 100),(R Z7747 u122 122),Z608⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5453 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u20 20),Z6314,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3591,(R Z7029 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7191 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1963 104),(R Z5677 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z3024 63),(R Z6705 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,Z4098,(R Z7369 u122 122),Z244⟩,⟨Z1248,Z4985,Z1248,Z1248⟩,⟨Z2287,Z5865,Z2287,Z2287⟩,⟨(R u46 Z3197 46),Z6820,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨Z486,(R Z4426 u96 96),(R Z7655 u44 44),Z486⟩,⟨Z1466,(R Z5135 u120 120),Z1466,Z1466⟩,⟨(R u113 Z2530 113),Z6106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R Z6931 u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z634 15),Z4616,Z7784,(R u15 Z634 15)⟩,⟨(R Z1761 u100 100),(R Z5477 u87 87),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6446 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7062,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3958,(R Z7239 u82 82),(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4855 u72 72) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2029,(R Z5721 u96 96),Z2029,Z2029⟩,⟨Z3071,Z6729,Z3071,Z3071⟩⟩,⟨⟨(R u86 Z290 86),(R Z4148 u96 96),(R Z7448 u44 44),(R u86 Z290 86)⟩,⟨(R u90 Z1326 90),(R Z5008 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2345 u110 110),(R Z5951 u122 122),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),Z6842,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4480,Z7688,(R u79 Z543 79)⟩,⟨Z1504,(R Z5156 u100 100),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z6976,Z3493,Z3493⟩⟩,⟨⟨Z682,Z4696,(R Z7817 u122 122),Z682⟩,⟨(R Z1814 u100 100),(R (R Z5507 u87 87) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2779 u22 22),Z6522,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3671,Z7107,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4008 u72 72) u96 96),(R Z7263 u82 82),Z146⟩,⟨(R u84 Z1006 84),(R (R Z4898 u72 72) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2135,(R Z5752 u96 96),Z2135,Z2135⟩,⟨Z3116,(R Z6753 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z364,Z4187,Z7568,Z364⟩,⟨Z1381,(R Z5033 u120 120),Z1381,Z1381⟩,⟨(R u46 Z2364 46),(R Z6010 u44 44),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3271 63),Z6872,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4520 u96 96),Z7720,(R Z588 u44 44)⟩,⟨(R u86 Z1546 86),Z5192,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2622 113),(R Z6226 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,(R Z6996 u44 44),Z3538,Z3538⟩⟩,⟨⟨(R Z722 u110 110),Z4732,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1894,(R Z5612 u100 100),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6567 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,Z7128,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R Z7136 u122 122),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),(R (R Z4740 u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z5619,Z1901,Z1901⟩,⟨(R Z2880 u40 40),Z6594,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z156,(R Z4020 u72 72),(R (R Z7271 u82 82) u122 122),Z156⟩,⟨Z1023,(R Z4906 u87 87),Z1023,Z1023⟩,⟨(R u42 Z2145 42),(R Z5759 u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3123 u122 122),(R (R Z6759 u44 44) u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z406,(R Z4324 u87 87),Z7594,Z406⟩,⟨Z1392,(R Z5051 u120 120),Z1392,Z1392⟩,⟨(R u46 Z2372 46),(R Z6027 u122 122),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨(R u127 Z3293 127),Z6881,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z594,(R Z4538 u96 96),(R Z7731 u122 122),Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5440 u87 87) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6255,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,Z7006,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7166 u44 44) u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R Z4765 u72 72) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u46 Z1941 46),(R Z5655 u96 96),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u113 Z2956 113),Z6666,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4072,(R Z7348 u44 44),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4958 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2229,Z5803,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6790,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4354 u87 87),(R Z7638 u44 44),(R u65 Z449 65)⟩,⟨Z1430,(R Z5101 u87 87),Z1430,Z1430⟩,⟨(R u49 Z2514 49),(R Z6082 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z6905 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z614,(R (R Z4580 u100 100) u120 120),(R Z7760 u44 44),Z614⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5460 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6346 u122 122),Z2700,Z2700⟩,⟨Z3602,(R Z7041 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R Z7216 u82 82),(R u1 Z44 1)⟩,⟨Z811,(R Z4829 u72 72),Z811,Z811⟩,⟨Z1990,(R Z5706 u120 120),Z1990,Z1990⟩,⟨(R u63 Z3037 63),Z6713,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z260,(R Z4110 u120 120),(R Z7397 u122 122),Z260⟩,⟨Z1261,Z4990,Z1261,Z1261⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5870 u120 120),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R (R Z3228 u110 110) u122 122),(R Z6828 u122 122),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R u90 Z499 90),Z4440,Z7665,(R u90 Z499 90)⟩,⟨Z1479,(R Z5142 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,Z6944,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z656 79),(R Z4638 u120 120),(R (R Z7790 u44 44) u122 122),(R u79 Z656 79)⟩,⟨Z1773,(R Z5486 u87 87),Z1773,Z1773⟩,⟨Z2750,Z6462,Z2750,Z2750⟩,⟨Z3649,Z7074,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3975 u72 72),(R Z7246 u82 82),(R u65 Z115 65)⟩,⟨(R Z938 u20 20),(R (R Z4860 u72 72) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z5730 u96 96),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨Z3084,Z6736,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z302 15),Z4158,Z7455,(R u15 Z302 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5015 u100 100),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z5962 u82 82),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u127 Z3259 127),Z6848,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4500,Z7695,(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5169 u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),(R Z6186 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3501,Z6982,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z691 46),(R Z4710 u120 120),(R Z7846 u44 44),(R u46 Z691 46)⟩,⟨Z1828,Z5596,Z1828,Z1828⟩,⟨(R u86 Z2799 86),Z6539,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3686,(R Z7113 u44 44),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,Z7143,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R Z4746 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,Z5624,Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z6606,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4034 u72 72),(R (R Z7284 u44 44) u82 82),(R Z165 u20 20)⟩,⟨(R Z1046 u22 22),(R Z4911 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u46 (R u42 Z2155 42) 46),(R (R Z5776 u100 100) u120 120),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4332 u87 87) u100 100),(R Z7604 u122 122),(R u1 Z415 1)⟩,⟨Z1401,(R Z5055 u120 120),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6886,Z3318,Z3318⟩⟩,⟨⟨Z601,(R Z4546 u96 96),(R Z7736 u44 44),Z601⟩,⟨Z1619,(R (R Z5444 u87 87) u100 100),Z1619,Z1619⟩,⟨Z2647,Z6286,Z2647,Z2647⟩,⟨Z3572,Z7013,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7176 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R (R Z4801 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1947 u40 40),(R Z5662 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u42 Z2968 42),(R Z6678 u44 44),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4078 u96 96),(R Z7357 u44 44),(R u65 Z225 65)⟩,⟨Z1142,(R Z4964 u87 87),Z1142,Z1142⟩,⟨Z2237,(R Z5814 u120 120),Z2237,Z2237⟩,⟨Z3186,Z6810,Z3186,Z3186⟩⟩,⟨⟨Z459,(R Z4364 u87 87),Z7644,Z459⟩,⟨(R u84 Z1440 84),Z5123,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2522 49),Z6094,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3378,(R (R Z6912 u44 44) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4592,(R Z7767 u122 122),Z618⟩,⟨(R u42 Z1723 42),(R (R Z5464 u87 87) u100 100),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2707 49),Z6414,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7047 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3894 u72 72),(R Z7228 u82 82),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4839 u72 72) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z5712 u96 96) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3051 127),Z6719,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4118,Z7424,(R Z270 u22 22)⟩,⟨(R u90 Z1267 90),(R Z4999 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,Z5895,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6833,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4458 u120 120),(R Z7677 u122 122),(R u15 Z513 15)⟩,⟨Z1494,(R Z5146 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6139,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z6966 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z660 79),Z4648,Z7806,(R u79 Z660 79)⟩,⟨Z1789,(R (R Z5500 u87 87) u120 120),Z1789,Z1789⟩,⟨Z2764,Z6482,Z2764,Z2764⟩,⟨Z3658,(R Z7081 u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3991 u72 72) u87 87),(R (R Z7252 u44 44) u82 82),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R Z4871 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2099,(R Z5745 u96 96),Z2099,Z2099⟩,⟨(R Z3094 u44 44),Z6740,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),Z4174,Z7465,(R u15 Z314 15)⟩,⟨Z1350,(R Z5020 u100 100),Z1350,Z1350⟩,⟨(R u46 Z2357 46),Z5986,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3264,(R Z6855 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z565,Z4508,Z7702,Z565⟩,⟨(R u90 Z1533 90),Z5185,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,(R Z6198 u82 82),Z2594,Z2594⟩,⟨Z3517,(R Z6987 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z708,Z4720,Z708,Z708⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5603 u96 96),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R Z6551 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3721,Z7118,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7150,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4750 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z5647 u120 120),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6618,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4042 u72 72),(R (R Z7291 u82 82) u122 122),(R u84 Z181 84)⟩,⟨(R u86 Z1059 86),(R Z4918 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2211 u44 44),(R Z5781 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3151 127),Z6777,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4336 u87 87),(R (R Z7626 u44 44) u122 122),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5091 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6054,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,Z6891,Z3322,Z3322⟩⟩,⟨⟨Z605,(R Z4554 u100 100),(R Z7743 u44 44),Z605⟩,⟨(R Z1630 u24 24),(R Z5450 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2659,Z6302,Z2659,Z2659⟩,⟨Z3585,Z7025,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7186 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R (R Z4805 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1957,(R Z5670 u100 100),Z1957,Z1957⟩,⟨(R Z2987 u26 26),(R (R Z6687 u44 44) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4086,Z7364,(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z4981 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2274,(R Z5835 u120 120),Z2274,Z2274⟩,⟨(R u46 Z3194 46),(R Z6817 u122 122),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4368 u87 87),Z7650,(R u42 Z472 42)⟩,⟨Z1457,(R Z5128 u100 100),Z1457,Z1457⟩,⟨(R u113 Z2527 113),(R Z6099 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z6922,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),(R Z4610 u120 120),Z7774,(R u15 Z622 15)⟩,⟨Z1757,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2727 113),Z6438,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R (R Z7052 u82 82) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3938,(R Z7236 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4848 u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2010 104),(R (R Z5716 u96 96) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),Z6723,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4140,Z7436,(R u86 Z281 86)⟩,⟨(R u90 Z1315 90),(R Z5003 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2342 u110 110),Z5923,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z6838 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4468,Z7685,(R u15 Z525 15)⟩,⟨Z1499,(R Z5153 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6158,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z6972,Z3488,Z3488⟩⟩,⟨⟨Z677,(R Z4684 u120 120),(R (R Z7811 u44 44) u122 122),Z677⟩,⟨Z1811,(R Z5504 u87 87),Z1811,Z1811⟩,⟨(R Z2776 u22 22),Z6498,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3666,Z7104,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u72 72),(R Z7259 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4881 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5749 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3105,Z6746,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z344 79),(R Z4180 u120 120),(R (R Z7482 u44 44) u122 122),(R u79 Z344 79)⟩,⟨Z1361,(R Z5026 u120 120),Z1361,Z1361⟩,⟨(R u46 (R u42 Z2361 42) 46),Z5998,(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨(R u63 Z3268 63),(R Z6862 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z579,(R (R Z4515 u96 96) u100 100),Z7709,Z579⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5189,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2609 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,Z6992,Z3524,Z3524⟩⟩,⟨⟨(R Z719 u110 110),(R Z4727 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1875,(R Z5607 u96 96),Z1875,Z1875⟩,⟨(R u63 Z2821 63),Z6562,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3756,Z7125,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7161,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R (R Z4758 u72 72) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,(R Z5651 u120 120),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R Z6626 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4048 u72 72),Z7330,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4954 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2218,(R Z5785 u100 100),Z2218,Z2218⟩,⟨(R u127 Z3162 127),Z6783,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4348 u87 87),Z7633,(R u65 Z440 65)⟩,⟨(R u90 Z1423 90),(R Z5096 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u104 Z2498 104),Z6070,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3327,(R Z6896 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z609,(R Z4572 u100 100),(R Z7754 u44 44),Z609⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u20 20),Z6318,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3594,(R (R Z7030 u44 44) u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7192 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R (R Z4811 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1966 104),Z5678,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z3025 63),(R Z6706 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z4100,Z7374,Z247⟩,⟨(R Z1256 u26 26),Z4986,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5866 u120 120),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R (R Z3224 u110 110) u122 122),Z6821,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4428 u96 96),Z7657,(R u90 Z488 90)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6110,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z6936,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z645 79),Z4618,Z7785,(R u79 Z645 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5478 u87 87) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),(R Z6447 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R Z7063 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3963 u120 120),(R Z7240 u82 82),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2058 104),(R (R Z5722 u96 96) u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3073,(R Z6730 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z291,(R Z4150 u100 100),Z7450,Z291⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5009 u96 96) u120 120),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2347,Z5954,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6843 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4482,Z7689,(R u79 Z544 79)⟩,⟨Z1510,Z5161,Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z6166 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z6977 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z685,(R Z4698 u120 120),(R (R Z7836 u44 44) u122 122),Z685⟩,⟨(R Z1815 u100 100),(R Z5508 u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2788 86),(R Z6530 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3680,Z7108,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4012 u72 72) u100 100),(R (R Z7264 u82 82) u122 122),Z148⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4900 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5753 u100 100),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R Z3119 u122 122),(R Z6754 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4188,(R Z7573 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,Z5034,Z1382,Z1382⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6018,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u63 Z3272 63),(R Z6873 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4522 u96 96),(R Z7724 u44 44),(R Z589 u44 44)⟩,⟨Z1553,(R (R Z5432 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,Z6998,Z3540,Z3540⟩⟩,⟨⟨(R Z723 u110 110),(R Z4733 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1896,(R Z5613 u100 100),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6570,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,Z7131,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36416 ok36416)
