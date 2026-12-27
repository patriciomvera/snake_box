import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s27765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 1116994970222805008) (lf 6509830169) (lf 6509830169)) (node (lf 178127595151426) (lf 9298276023513268551766) (lf 178127595151426) (lf 178127595151426)) (node (lf 1925227) (lf 1044956066809110620) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 864774697781821464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1941645) (lf 1004411577950584844) (lf 1941645) (lf 1941645)) (node (lf 68727597867109) (lf 666609713080860684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243008891927830546) (lf 963877532842246168) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12550824083) (lf 9150566931048665137180) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 134155384815652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 828760191729549348) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 136353669906467) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1117009268303659066) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 1099000916973879352) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 7231970451485188653106) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 6778363941) (lf 138552693194768) (lf 6778363941) (lf 6778363941)) (node (lf 15503909063) (lf 122609103093823) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930661) (lf 666607514057605128) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 7315234829) (lf 963853889584152600) (lf 7315234829) (lf 7315234829)) (node (lf 12470404365078690807826) (lf 801722103908155412) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549845) (lf 6789167508031340363788) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 94568939651116) (lf 14295474325) (lf 14295474325)) (node (lf 134152768077972) (lf 94564443078700) (lf 134152768077972) (lf 134152768077972)) (node (lf 14564384921) (lf 1004418176765280294) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 909830483788398628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069845) (lf 783709901133381648) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187741) (lf 116561118363712) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8560199085085080240196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 954848893110288408) (lf 2617548809) (lf 2617548809)) (node (lf 1908953) (lf 1004406080123928584) (lf 1908953) (lf 1908953)) (node (lf 7584211023) (lf 990866690986508296) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 8043555121041219354652) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237843) (lf 1004423673115541524) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 882786895388770324) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 107214598438966) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 1116987273641852972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1004413778987139114) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527037) (lf 1062968266563715108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638221) (lf 981870486713761808) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 119860995244110) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 1004421477447696454) (lf 7315693605) (lf 7315693605)) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 860169) (lf 954863186761662488) (lf 860169) (lf 860169)) (node (lf 1053962173196812426) (lf 1062924286098661384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 8560117987306438590472) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 13086867472) (lf 5570453523) (lf 5570453523)) (node (lf 925741) (lf 963856087936253980) (lf 925741) (lf 925741)) (node (lf 134705007206549) (lf 108858027065380) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950812216) (lf 801731996492808228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094462613) (lf 117660831105102) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 1117009268035223606) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 1099000916571226162) (lf 14832803997) (lf 14832803997)) (node (lf 2105567) (lf 8560136018197622521894) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 819750793317302288) (lf 1826977) (lf 1826977)) (node (lf 141300197695649) (lf 119860995293274) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040927463) (lf 1062972121162809418) (lf 16040927463) (lf 16040927463)) (lf 3309861)))) (node (node (node (node (lf 548869) (lf 3506497) (lf 548869) (lf 548869)) (node (lf 10805813401) (lf 981890277923356688) (lf 10805813401) (lf 10805813401)) (node (lf 1459221259480481796) (lf 1135026961187209306) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 1099000919389798492) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 4094009387) (lf 116558433730584) (lf 4094009387) (lf 4094009387)) (node (lf 15906611341) (lf 972854491702034444) (lf 15906611341) (lf 15906611341)) (node (lf 1675407238955417700) (lf 747674506507878412) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268876947) (lf 107212585173016) (lf 10268876947) (lf 10268876947)) (node (lf 12416606357) (lf 1116978477548830748) (lf 12416606357) (lf 12416606357)) (node (lf 9076798001593970114710) (lf 1004400584578973734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 1044932977064558628) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 981886979791339578) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004411581171810364) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 8560172056890246201400) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 3691307015) (lf 119853210615824) (lf 3691307015) (lf 3691307015)) (node (lf 14564253893) (lf 1004379691844468744) (lf 14564253893) (lf 14564253893)) (node (lf 13429734148749317144620) (lf 8117233999950018412552) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 981868288093667352) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 1004406080929234964) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 8560136003903971360780) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 837765199141748782) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 116559776055340) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 1004423674323501094) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 1044938474622779428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 116558433288208) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 963875880890449984) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 990899676537126980) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8707908145663846449220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 860199) (lf 702645112269930520) (lf 860199) (lf 860199)) (node (lf 1044953874094915720) (lf 1004411577682149384) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 107212584452112) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 783712104586002460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 1062972117538930708) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 1044916484390027284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301641) (lf 981891933633462330) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 954868685796278318) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1044957720505810986) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 1098999263142838308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 1134992876326060048) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 117654187327566) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1044957722384859206) (lf 15906709733) (lf 15906709733)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 32438613270539) (lf 819738702581776408) (lf 32438613270539) (lf 32438613270539)) (node (lf 1663117) (lf 666609717040283660) (lf 1663117) (lf 1663117)) (node (lf 16577896691) (lf 9002857859474782650376) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 13087014928) (lf 14161191059) (lf 14161191059)) (node (lf 532497) (lf 981901277469032476) (lf 532497) (lf 532497)) (node (lf 9003002018649834406036) (lf 122609640030244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775456441) (lf 891803990382395428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119307817394325) (lf 138551552344142) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622809) (lf 9150566945342316298294) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 891813887665029176) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 8560172046994641551398) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 95663954444304) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 14227996768) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 1044950569250971730) (lf 16040911015) (lf 16040911015)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1135012667535654928) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1135043453861691488) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1099005867393450088) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3178869) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 1116976278525296664) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556239) (lf 1044912086343999500) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980549875) (lf 882782497342259212) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408787) (lf 783715955829489692) (lf 14295408787) (lf 14295408787)) (node (lf 16443138197) (lf 783720900679024684) (lf 16443138197) (lf 16443138197)) (node (lf 66526426882073) (lf 1004406082137194534) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 909828284765110308) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 13087146080) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 1135009369001033786) (lf 68723570860077) (lf 68723570860077)) (node (lf 942115) (lf 1044957721713770556) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 8560280143281303289912) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 136347495694352) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630345) (lf 74773166325768) (lf 1630345) (lf 1630345)) (node (lf 16980484331) (lf 765686706262540296) (lf 16980484331) (lf 16980484331))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 103365704237196) (lf 83570400690200) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410819158163) (lf 1004411578487455764) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986798647) (lf 8707836057283482812428) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 981880387217866798) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 963864884700430380) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278171) (lf 1062954526560845862) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 1044942872669356068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 83570400100368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 9298140903429819285568) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 1062957271447494724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 8560262143176444936274) (lf 3326221) (lf 3326221)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 466981) (lf 7895981166252251250712) (lf 466981) (lf 466981)) (node (lf 12175328519692063694914) (lf 1004418174752014344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053))) (node (node (lf 18143082815497) (lf 107213926793232) (lf 18143082815497) (lf 18143082815497)) (node (lf 7583686701) (lf 837755299040804892) (lf 7583686701) (lf 7583686701)) (node (lf 134704470319253) (lf 122606955348004) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122649) (lf 8707628896098669903892) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48932092846101) (lf 116561117995072) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136281) (lf 95665028595758) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1004410480989077554) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 6936741474914936373286) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 864785690750451728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 7516979278) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1004418179181199434) (lf 15906676933) (lf 15906676933)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 7896044216647034552344) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611403) (lf 747674510333100044) (lf 15906611403) (lf 15906611403)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 138551552344080) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1135023664799907868) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 122610311200804) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641107641) (lf 1044926379994693668) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715631349897) (lf 119860995244067) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665770) (lf 864793389479493690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 972882535221231672) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 8707908129171172032550) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 864791188308672528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 138552693194864) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 990910671653404760) (lf 1908841) (lf 1908841)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 119860995244048) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 14965792804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 6936606350433440595976) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 116558434009112) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 122605478903828) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 1062926485121433612) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108257235077) (lf 107212853477404) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443220117) (lf 837764096207568940) (lf 16443220117) (lf 16443220117)) (node (lf 1549304248486510616) (lf 1004411579695415334) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 1062950674377408548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 136352529055856) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 105559559356480) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8560172059089269456956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1135043453861691408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613961) (lf 801715506838388744) (lf 1613961) (lf 1613961)) (node (lf 16980484269) (lf 882780298319003656) (lf 16980484269) (lf 16980484269))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 1134990677303492632) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8043744303020015894674) (lf 1004418175557320724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 747678904554389524) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 9298140892434703007788) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 1004400584847409194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 1044946171204288548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230805) (lf 783712100156669968) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 1116998268758130752) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 1004413780866187334) (lf 7047258181) (lf 7047258181)) (lf 3293461))) (node (node (node (lf 2617368583) (lf 3178845) (lf 2617368583) (lf 2617368583)) (node (lf 7046897701) (lf 9297933715856727310360) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385788735498) (lf 1004423672310235144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 107214866432016) (lf 5570207763) (lf 5570207763)) (node (lf 7583834159) (lf 8043645193033766928412) (lf 7583834159) (lf 7583834159)) (node (lf 119311307415701) (lf 122607894986788) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926621024345) (lf 8560136008302017871892) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252200188107210772) (lf 107215269527616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 864791191529979958) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 1004418177570586674) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 8117396146029278461990) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 94564442800144) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 117661972037718) (lf 4362575929) (lf 4362575929)) (node (lf 7986815079) (lf 1004423676739420234) (lf 7986815079) (lf 7986815079)) (lf 3522847))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 9150422813661565763608) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941701) (lf 1004403881369075724) (lf 1941701) (lf 1941701)) (node (lf 16309182643) (lf 8707836055084459556872) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 878304192119652376) (lf 15944596496403) (lf 15944596496403)) (node (lf 11289920815357025861650) (lf 9150548916650155622428) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 47834326425623) (lf 129749620351012) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 846770192460890148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969822190145161576596) (lf 14228676704) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 963886880972783674) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517664) (lf 1044936275599810616) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 8707691958588081111082) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 1135007169977434128) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 117655261151318) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 1044957723592818776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 1135009369000722448) (lf 4362346513) (lf 4362346513)) (node (lf 178125514752004) (lf 119854284406874) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742795) (lf 1044957723861254236) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3260781) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 864774698855563288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611397) (lf 909804096918732812) (lf 15906611397) (lf 15906611397)) (node (lf 13724936103172250681444) (lf 6789068428839538032652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243006692703223812) (lf 981891931351760920) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16308986035) (lf 85769423945756) (lf 16308986035) (lf 16308986035)) (node (lf 8191327264458147414166) (lf 860280998456541222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 846774590507466788) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 136353670520952) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1135023666813173818) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 882808887433527356) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 8560172053591711318066) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 117654187327504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 122610042732607) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 963853890657894424) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469747699730) (lf 1004400583371014164) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547861) (lf 8707628891700623392780) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408773) (lf 94565516730412) (lf 14295408773) (lf 14295408773)) (node (lf 134153036513428) (lf 94565516820524) (lf 134153036513428) (lf 134153036513428)) (node (lf 16711885013) (lf 972882534013272102) (lf 16711885013) (lf 16711885013)) (node (lf 70926889492573) (lf 945859281344233508) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888187405) (lf 819738698689216528) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 1117009268706312256) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 8117540277710028996676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 7046750245) (lf 7895909108658213191704) (lf 7046750245) (lf 7046750245)) (node (lf 1777801) (lf 882780300131205128) (lf 1777801) (lf 1777801)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3539327) (lf 3154239495) (lf 3154239495)) (node (lf 131403384938639) (lf 774704904257503260) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 1044916484390510612) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 909808493555646484) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1135014320695902262) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1135001672419770412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 1098997064119549988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 85768349646864) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 14227865678) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564549) (lf 990900776048754758) (lf 7852564549) (lf 7852564549)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 7046897673) (lf 7896026202248525037592) (lf 7046897673) (lf 7046897673)) (node (lf 1663173) (lf 1062972116733624328) (lf 1663173) (lf 1663173)) (node (lf 8255332435) (lf 8707691939896383438856) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 14228676624) (lf 10134659219) (lf 10134659219)) (node (lf 4362444817) (lf 85768350056476) (lf 4362444817) (lf 4362444817)) (node (lf 134704470204565) (lf 122608834625572) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 828753594659684388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462601) (lf 10939531342) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184567) (lf 963870382258569270) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1004406083345154104) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 8707709970787567370278) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 837765192095219728) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 119860995424346) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 1099000918181838922) (lf 16577798375) (lf 16577798375)) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 12953329821) (lf 105559559241744) (lf 12953329821) (lf 12953329821)) (node (lf 1745093) (lf 9298276025712291807322) (lf 1745093) (lf 1745093)) (node (lf 8255266891) (lf 1062977062656868447) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033287691) (lf 3441009) (lf 5033287691) (lf 5033287691)) (node (lf 3020251149) (lf 963853888912998424) (lf 3020251149) (lf 3020251149)) (node (lf 1062970471896088716) (lf 1004421473555382284) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1675407239156768868) (lf 765688905285795852) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 117108257235091) (lf 1116999920173121560) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443187379) (lf 1134992876326748188) (lf 16443187379) (lf 16443187379)) (node (lf 1777753) (lf 860288695038050342) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 1062947375842476068) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 119859854442586) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 9298140900131284402234) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 1004413780195098684) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8560199078488010473528) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 6912663591) (lf 1117012562409111568) (lf 6912663591) (lf 6912663591)) (node (lf 13356277897) (lf 666607518017028104) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314407980) (lf 8559955857719852957704) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 981868289167409176) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092925651) (lf 882786897200971796) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 8707709956493916209164) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838675991) (lf 864786796906020910) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 116559776186412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962530456) (lf 1044940128051331110) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 68727329235005) (lf 1062952873400696868) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 963853888912556048) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399599773) (lf 9150548936441364922432) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925283) (lf 1004423676336767044) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 9003056050843736145988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 3825524745) (lf 9150287705672744402968) (lf 3825524745) (lf 3825524745)) (node (lf 1663051) (lf 909801897895477256) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7231871349203642138632) (lf 16040943791) (lf 16040943791))) (node (node (lf 95667109314694) (lf 107212852920336) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 819740901605031964) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 1099000914557960212) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393817) (lf 1062930883167944724) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 18143619751945) (lf 107214866743354) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023607) (lf 864786793483468846) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 1004403883919212594) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 1062977062656868388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 783720896249823248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 117655261069390) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1062958370959122502) (lf 16443580645) (lf 16443580645)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 58827831877675) (lf 9150404799263056248856) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832722117) (lf 76972189581324) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 7969876220142187741192) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 10939662352) (lf 12013723795) (lf 12013723795)) (node (lf 925761) (lf 116558702313500) (lf 925761) (lf 925761)) (node (lf 9002984002601856041108) (lf 118753631862820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956283625) (lf 909818389160312868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094446217) (lf 117661971955747) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 9298276005921082507318) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8560199068592405823526) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 95665028186128) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 136353669906528) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 1044957723190165586) (lf 16577781927) (lf 16577781927)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 117653516173328) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 1135043453861691504) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 963886878691082264) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322848423038629232654) (lf 1044957718492545036) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662549) (lf 972854491231846412) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537345173) (lf 878301993364799516) (lf 10537345173) (lf 10537345173)) (node (lf 12685090965) (lf 819749697698054188) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769369) (lf 882810541465698342) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 972878680487821348) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 136352529055840) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1116994970223247418) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1062952873400983612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 8707908139066776682552) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 138546787385360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564253833) (lf 122604673597448) (lf 14564253833) (lf 14564253833)) (node (lf 15906726061) (lf 801715503818375176) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246853) (lf 3441021) (lf 10537246853) (lf 10537246853)) (node (lf 129754989961386) (lf 1116976278525444120) (lf 129754989961386) (lf 129754989961386)) (node (lf 133604958691475) (lf 909808494965243924) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986667575) (lf 8560280119092047478796) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 95668451147822) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 963864885774172204) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 1062972118746890278) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 1062957271447273508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1116976278524854288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 105560633245760) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1062972120760156228) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 8560280160873489334360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 303113) (lf 774702705234247704) (lf 303113) (lf 303113)) (node (lf 12175256455500754599946) (lf 972852292678778888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 8707610875103090622472) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140957193) (lf 95668450738192) (lf 1140957193) (lf 1140957193)) (node (lf 532527) (lf 837755300114546716) (lf 532527) (lf 532527)) (node (lf 121510599237829) (lf 122607492284452) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528306077785) (lf 7231952420594004721684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 105560632983587) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 1116988373153480750) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846489067610) (lf 891810589130145842) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056831) (lf 6936804525309719674918) (lf 1056831) (lf 1056831))) (node (node (lf 8117414155484147122316) (lf 116559775629328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 136347495694414) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 972888576562495562) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 8043618169236979400728) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832722061) (lf 1004393985764278284) (lf 14832722061) (lf 14832722061)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 878287699444989976) (lf 14161436819) (lf 14161436819)) (node (lf 32439284424723) (lf 8043744272225569259548) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254355) (lf 127556167467044) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956185305) (lf 1062940778772611108) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119309428007049) (lf 119860995842138) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665754) (lf 864793390553235514) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1004421476508172344) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 9003056034351061729318) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 116560446799888) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 1135043459767304312) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 1004423677678944344) (lf 8121032807) (lf 8121032807)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 14227865616) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 122606687084582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 1117009266021957656) (lf 7315234853) (lf 7315234853)) (node (lf 63228026216531) (lf 860278798225293332) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 1098955282677268492) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295441557) (lf 107212853608476) (lf 14295441557) (lf 14295441557)) (node (lf 103366442500244) (lf 954868685662060588) (lf 103366442500244) (lf 103366442500244)) (node (lf 14564384981) (lf 909832139229970470) (lf 14564384981) (lf 14564384981)) (node (lf 16846119099) (lf 1098979471933243428) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 138551552344176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696652828) (lf 963886881375436864) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8707746011679214305340) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6862891440528599253016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143173) (lf 1004400582565707784) (lf 15638143173) (lf 15638143173)) (node (lf 1135037413930598572) (lf 891787497707962376) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 129754989961356) (lf 9298275989428408090648) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929188018558074372242) (lf 972858889748545556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 765693303332306964) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 94565516967980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1004406082405629994) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 1062960569982205988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 819740897712504848) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 1135012667536048192) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 945864779774967878) (lf 7047258149) (lf 7047258149)) (lf 3326229))) (node (node (node (lf 4764852231) (lf 3244381) (lf 4764852231) (lf 4764852231)) (node (lf 7046733833) (lf 954858788715085848) (lf 7046733833) (lf 7046733833)) (node (lf 15772377291) (lf 1044940126038065160) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 105564055535632) (lf 5570224147) (lf 5570224147)) (node (lf 7583686673) (lf 864776896805077020) (lf 7583686673) (lf 7583686673)) (node (lf 134704738771093) (lf 122608163455012) (lf 134704738771093) (lf 134704738771093)) (node (lf 66527500640313) (lf 8117450179329202356244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210760) (lf 1135012667535679552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 1004421476105519154) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 8560118003799113007142) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 94565516541968) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 117661972168790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1044946171204460618) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 10268778631) (lf 3441003) (lf 10268778631) (lf 10268778631)) (node (lf 6862972516324592599178) (lf 954868684319883288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1613965) (lf 882782499154460684) (lf 1613965) (lf 1613965)) (node (lf 9224480056519836713138) (lf 8560280116893024223240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 107212584894488) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550856883) (lf 9298122869240100470812) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 129749620613156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812229816) (lf 972870983906312228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822186296669536392) (lf 14227996707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001394393259) (lf 981901279482298426) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 1044957721445335096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 8707709972986590625834) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 864793387331960848) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 1117010363385905238) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1062968266563772504) (lf 16712016103) (lf 16712016103)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 116561117970448) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 1117012562409160794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 1062970465587028060) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 9150449835259330035736) (lf 1417261) (lf 1417261)) (node (lf 14832672909) (lf 1004413776973873164) (lf 14832672909) (lf 14832672909)) (node (lf 1675407239156768882) (lf 7231790286609372577804) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1243008891726479364) (lf 107212585041944) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8929061901273685835922) (lf 1116978477548699676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 1004396186532397094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 882803388063301668) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 117660831187030) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 963872581281824826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 1004410481660166204) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8560136028093227171896) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 117655261069328) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 127558314950719) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 6936642379230459625480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 9150548914451132366872) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512453668770955282) (lf 828743701672427540) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513108) (lf 8707691942095406694412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7822122132367603810436) (lf 107213927350316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134153036562580) (lf 963886880033259564) (lf 134153036562580) (lf 134153036562580)) (node (lf 14564368537) (lf 1004421475300212774) (lf 14564368537) (lf 14564368537)) (node (lf 70926889361469) (lf 972880879511109668) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129505521685) (lf 837753097467133968) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107373) (lf 1135023667215827008) (lf 12685107373) (lf 12685107373)) (node (lf 1892515) (lf 972885278027612228) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 8560262135479863541828) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 466983) (lf 8043483061248158040088) (lf 466983) (lf 466983)) (node (lf 1908873) (lf 1004410478170505224) (lf 1908873) (lf 1908873)) (node (lf 7449960527) (lf 1062924286098178056) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 95668450910254) (lf 5301723143) (lf 5301723143)) (node (lf 855780147877691534) (lf 774704905331245084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 1044957719029415956) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 972858889278357524) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 107214866595898) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 819750797209681966) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1004421475568648234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 1044956066809085988) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 85769423388688) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 138552693194830) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1004423676470984774) (lf 7852564517) (lf 7852564517)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786177097736) (lf 8043600154838469885976) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1810635) (lf 1098953083654496264) (lf 1810635) (lf 1810635)) (node (lf 8255332403) (lf 7231970428395444469768) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 117660831105040) (lf 10403094675) (lf 10403094675)) (node (lf 7583834157) (lf 1116978477548552220) (lf 7583834157) (lf 7583834157)) (node (lf 9003002018649834406084) (lf 111057050353700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554793) (lf 846767993437601828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954912905) (lf 13087014990) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 963870383332311094) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763703452) (lf 882806688410271800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 9002857875967457067046) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 864786790262095888) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 1117012568583372890) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1004421478253002834) (lf 15638257863) (lf 15638257863)) (lf 3375401)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 105560632983568) (lf 12953329817) (lf 12953329817)) (node (lf 1876165) (lf 136347495825504) (lf 1876165) (lf 1876165)) (node (lf 7181262891) (lf 1062977070374420584) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 7315234859) (lf 83569326800920) (lf 7315234859) (lf 7315234859)) (node (lf 61028197556295) (lf 990868890211549196) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641320661) (lf 828739301008506892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 10537312403) (lf 10537312403)) (node (lf 12685041813) (lf 9298275991627431346204) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769431) (lf 1004403883113906214) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 846777889042399268) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 119859854573658) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 102262098362426) (lf 68723839311931) (lf 68723839311931)) (node (lf 876611) (lf 1004418178241675324) (lf 876611) (lf 876611)) (node (lf 8657969217) (lf 8560262128882793775160) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1135026961187029008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777863) (lf 1004384089891045384) (lf 1777863) (lf 1777863)) (node (lf 13429788191944845590572) (lf 8707529810309797806088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884139) (lf 9150566928849641881624) (lf 130304812884139) (lf 130304812884139)) (node (lf 118211795902611) (lf 1004410478975811604) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 8117450174931155845132) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 116559910821934) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 1117009267364134956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1044926379995160614) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 1098981670956531748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 981868287690473488) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021037) (lf 9298122889031309770816) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 1044942872669577284) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 9003074065242245660740) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 9297861658262689251352) (lf 7046897703) (lf 7046897703)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 7969741112153366380552) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 94568939094032) (lf 1140973581) (lf 1140973581)) (node (lf 385069) (lf 7084387479601361141788) (lf 385069) (lf 385069)) (node (lf 134704470319301) (lf 105014500835364) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393785) (lf 1098959680723779604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759285257) (lf 107214866874426) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 9298023799943902789678) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 1004406082942500914) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 1099005860212703268) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 819749693805658128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 1117010363385823310) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1062972120894373958) (lf 15638241477) (lf 15638241477)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 9297978751853001097240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 122604942032908) (lf 15906463941) (lf 15906463941)) (node (lf 16443662547) (lf 8117450172732132589576) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 13087146000) (lf 14161207443) (lf 14161207443)) (node (lf 925713) (lf 116558702444572) (lf 925713) (lf 925713)) (node (lf 9003002017000365523092) (lf 122610042732580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238745) (lf 972868784883023908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307280490633) (lf 117661971955779) (lf 119307280490633) (lf 119307280490633)) (node (lf 1116998273120780440) (lf 954868686601584698) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8560262118987189125158) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 1116988373152940048) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 138552693194848) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1062972121699680338) (lf 15503777959) (lf 15503777959)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 6443089936) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 122604673818632) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3228021) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 981901277200597016) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 1062926485121916940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028053) (lf 990868890009763852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525703317) (lf 116559172567068) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220153) (lf 9297978762848117375020) (lf 16443220153) (lf 16443220153)) (node (lf 1549304248956297302) (lf 882796792805621798) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315739) (lf 990893079265738788) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 138551552344160) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 1135009369001164858) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 1062972120223285308) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 9003056044246666379320) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 136347495825424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1777861) (lf 860278797419986952) (lf 1777861) (lf 1777861)) (node (lf 16980484325) (lf 828737101985251336) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 3506557) (lf 11610988677) (lf 11610988677)) (node (lf 129753983303820) (lf 1134990677303361560) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 8707908114877520871436) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 95668451278894) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 9150548925446248644652) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1098983323579875366) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 1098986069003108388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 1134990677302771728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557073053) (lf 1116998268757999680) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 860197) (lf 774702706307989528) (lf 860197) (lf 860197)) (node (lf 12175328513094792527882) (lf 1004421473286946824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 8560054936911655288840) (lf 7584194665) (lf 7584194665))) (node (node (lf 1204243) (lf 107214061027344) (lf 1204243) (lf 1204243)) (node (lf 385041) (lf 9297996768450533867548) (lf 385041) (lf 385041)) (node (lf 134705007239381) (lf 105015708942372) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077753) (lf 8560117993903508357140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 105564055928896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 1135002771931398190) (lf 8120705081) (lf 8120705081)) (node (lf 1567305453124927516) (lf 1004411580500721714) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 7231952430489609371686) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 963864884028997648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 138546787385422) (lf 1564847) (lf 1564847)) (node (lf 1099008067021611204) (lf 1004421477716131914) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 837753100017549336) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906463885) (lf 1004400582834143244) (lf 15906463885) (lf 15906463885)) (node (lf 16846315731) (lf 8117540244724680163336) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 783715955561054232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 963856088607408156) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 127550328922148) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185273) (lf 1098969576328445988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6789122479188201341064) (lf 14227865635) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 9150449853951027707962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 70925010313249) (lf 1004423675531460664) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958079) (lf 6936804527508742930474) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 100062001020944) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 981902372954128470) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 1044953867785797695) (lf 8121032805) (lf 8121032805)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 14227996688) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 105014501302310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 8117197971152999383048) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 4094009357) (lf 1135023664531472408) (lf 4094009357) (lf 4094009357)) (node (lf 50033618214931) (lf 1004393986301149204) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114389) (lf 8560036924712169029644) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 10537312389) (lf 10537312389)) (node (lf 134153036562610) (lf 864785693971841068) (lf 134153036562610) (lf 134153036562610)) (node (lf 136903762043093) (lf 1004413778718703654) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298289549712696230074) (lf 882808885621522468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 702645106632753168) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 981901279884951616) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002893916859104002108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 4630618117) (lf 4630618117)) (node (lf 319525) (lf 7084252369413516525592) (lf 319525) (lf 319525)) (node (lf 14564237449) (lf 1004403881100640264) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 909801896485879816) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 1004421474092253204) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 828743699055018004) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 116561320263734) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 1116987273641721900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 882798991828877354) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653501) (lf 990910671452045348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521223348365) (lf 837755296490422288) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091053) (lf 9298276011418640646208) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (lf 3375385))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (node (lf 466953) (lf 783709905562746904) (lf 466953) (lf 466953)) (node (lf 14698504331) (lf 1044909887320743944) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 7969822176946659196936) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 105557613084688) (lf 3422773267) (lf 3422773267)) (node (lf 532525) (lf 864776897878818844) (lf 532525) (lf 532525)) (node (lf 134705007206597) (lf 107758515421220) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943320) (lf 8560262109091584475156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 14227718179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 9298023804341949300790) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 1004423675128807474) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8707691956389057855526) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1116987273641295888) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 1117010369560117334) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 1044957722653294666) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 10268778629) (lf 3506539) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695816810658) (lf 7896071238244798824472) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1941725) (lf 1004410478438940684) (lf 1941725) (lf 1941725)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 116558433378328) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 981870487116922908) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 129757338239012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9187586568371679461560) (lf 1044928579017981988) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576584) (lf 14227996739) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 116560715579450) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 1062950674377728056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 8707836073776157229098) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 102261024309264) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 1135024762163822678) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 1062972122102333528) (lf 16712016101) (lf 16712016101)) (lf 3506491))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 6510092321) (lf 963875879145439248) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 1135026961187078234) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 1062972122370768988) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 3020251173) (lf 9298023787849274884120) (lf 3020251173) (lf 3020251173)) (node (lf 15906414733) (lf 1004418175020449804) (lf 15906414733) (lf 15906414733)) (node (lf 1675405039932162148) (lf 8707529812508821061644) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1243008891927830532) (lf 83570400190488) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12685090995) (lf 1134992876326617116) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061472918) (lf 860285396503117862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 972875381952888868) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127819) (lf 117660831318102) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150619963546) (lf 9150548933142830039098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 891816086688284732) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 7969876246530466807864) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 3691372583) (lf 1117010363385823248) (lf 3691372583) (lf 3691372583)) (node (lf 1630405) (lf 630578720997998600) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 7231790284410349322248) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9298122867041077215256) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 1004403881905946644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 7231970430594467725324) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 981901278542774316) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 990896932522786854) (lf 136903762026649) (lf 136903762026649)) (node (lf 68727329366109) (lf 990895278289027108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 864774695634010128) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107357) (lf 963875879816708160) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1004421477313478724) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 9003002007648207601732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 319497) (lf 702645111196188696) (lf 319497) (lf 319497)) (node (lf 15638143113) (lf 891787499385962504) (lf 15638143113) (lf 15638143113)) (node (lf 7449927727) (lf 1098953083654012936) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 13087146019) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 9297933718055750565916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 1062930883168428052) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 990873288056274964) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 116561320296506) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543159) (lf 837765195719196718) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 1062970465587003428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 1116978477548142608) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 981902372551442510) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1044943972181205062) (lf 6778560549) (lf 6778560549)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 819738701508034584) (lf 1400875) (lf 1400875)) (node (lf 1941707) (lf 1099000913752653832) (lf 1941707) (lf 1941707)) (node (lf 7718199347) (lf 8707709954294892953608) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 119859854393360) (lf 12013707411) (lf 12013707411)) (node (lf 7583670289) (lf 963886878959517724) (lf 7583670289) (lf 7583670289)) (node (lf 8117540287063797563540) (lf 122609103093796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775456473) (lf 882796790993436708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101715631349909) (lf 136352529055822) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1004410481391730744) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 7305793449980110340134) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 963865983540641808) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 1135026967092887642) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257831) (lf 1004423677276291154) (lf 15638257831) (lf 15638257831)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 105563922071704) (lf 1116998268757737488) (lf 105563922071704) (lf 105563922071704)) (node (lf 15369674949) (lf 138546787516512) (lf 15369674949) (lf 15369674949)) (node (lf 109412288176133265261412394) (lf 1099005860212703327) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898341) (lf 83570400542744) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 1004423672578670604) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114419) (lf 846753699786424332) (lf 16712114419) (lf 16712114419))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443220147) (lf 7084333445201925619756) (lf 16443220147) (lf 16443220147)) (node (lf 53332287348761) (lf 860290894061338662) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599019) (lf 882806686598234148) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 1116994970223116346) (lf 33539064438813) (lf 33539064438813)) (node (lf 876579) (lf 1004423675799896124) (lf 876579) (lf 876579)) (node (lf 8657838145) (lf 8707836081472738623544) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 7516979216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908935) (lf 105012487553032) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314358828) (lf 747672307484622856) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125901) (lf 9298140881439586730008) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361361107) (lf 891794096455729172) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 9002893890470824935436) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 963865988708352046) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1135023665873649708) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978131) (lf 1044957720237375526) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419804) (lf 972885277557686308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 83569326358544) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559213) (lf 981890278326222912) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 1044957722250641476) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8560262138778398425162) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 954857689203441688) (lf 7046750217) (lf 7046750217)) (node (lf 50033081278475) (lf 945830694914506760) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877742) (lf 8117315064743311228936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973577) (lf 94562496643088) (lf 1140973577) (lf 1140973577)) (node (lf 3154485265) (lf 954865386053386268) (lf 3154485265) (lf 3154485265)) (node (lf 117112149942421) (lf 122606686879780) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 8560036929110215540756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48929945329673) (lf 1135014320964337722) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639543) (lf 963865985285799982) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 882803389875388466) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 1099008059235991588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 837764092583575568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581247) (lf 119853210615886) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 1099000917913403462) (lf 16443613413) (lf 16443613413)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 954865385784950808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13624713357) (lf 860278797688422412) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 8560172030501967134728) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 136352529055760) (lf 12013756563) (lf 12013756563)) (node (lf 7583834129) (lf 1117009266290393116) (lf 7583834129) (lf 7583834129)) (node (lf 9003002018649834291348) (lf 120952655151140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641238713) (lf 990883183660941348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119309428007061) (lf 117661972848726) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487979) (lf 8043645209526441345082) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1004418177973239864) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 8560280133385698639910) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 1135002771930857488) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 136353669906544) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1099000918718709842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227955)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 117661971955728) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 122605479125012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 630578717038575624) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 4094009381) (lf 116558433878040) (lf 4094009381) (lf 4094009381)) (node (lf 12322920488879339913230) (lf 81370236092436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582645) (lf 1044912086343516172) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 981891931620196380) (lf 10268876933) (lf 10268876933)) (node (lf 16443187349) (lf 7084387488397454164012) (lf 16443187349) (lf 16443187349)) (node (lf 1549291054346977304) (lf 1004410480183771174) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846315707) (lf 1044936275599491108) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 136347495825443) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 963875879145553984) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1099000917242314812) (lf 1925349) (lf 1925349)) (node (lf 141304157634752) (lf 8117450201319434911804) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 138546787516432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1908933) (lf 1004393985495842824) (lf 1908933) (lf 1908933)) (node (lf 15906676909) (lf 846751500763168776) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611119757) (lf 3539325) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763674252) (lf 1116976278525575192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056162730178) (lf 945837291984273428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 107214061568046) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 981879283209945132) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1099000915765919782) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 1062958370958917668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 774704900767711248) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 1135012667535917120) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 909835982755938374) (lf 7852597349) (lf 7852597349)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 3825508361) (lf 9150359763266782461976) (lf 3825508361) (lf 3825508361)) (node (lf 12175328519691862294538) (lf 990866691188293640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8657969261) (lf 8707628889501600137224) (lf 8657969261) (lf 8657969261))) (node (node (lf 3422724115) (lf 107214597963792) (lf 3422724115) (lf 3422724115)) (node (lf 925743) (lf 954868684588318748) (lf 925743) (lf 925743)) (node (lf 121510599237781) (lf 101161445556260) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528305946681) (lf 8707691946493453205524) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054144109948558278664) (lf 105560633008192) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 954868686333149238) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853205) (lf 1004413779524010034) (lf 14832853205) (lf 14832853205)) (node (lf 974959) (lf 7969822193439333613606) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 981879282806915088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 981902380738756694) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 990902975072010314) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 1677860873) (lf 3211625) (lf 1677860873) (lf 1677860873)) (node (lf 129204227498123) (lf 837753101091291160) (lf 129204227498123) (lf 129204227498123)) (node (lf 1810629) (lf 828739303625916428) (lf 1810629) (lf 1810629)) (node (lf 16846315699) (lf 8560262102494514708488) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 878301993096364056) (lf 1220629) (lf 1220629)) (node (lf 11289920813158002606098) (lf 963856089681149980) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426781003847) (lf 127558314950692) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360920) (lf 828755793682972708) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969714099905612644488) (lf 14228414560) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648939) (lf 9298023806540972556346) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695256) (lf 1044940129259290680) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1827007) (lf 8560118005998136262698) (lf 1827007) (lf 1827007))) (node (node (lf 2214830097) (lf 100063074762768) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 9150566962934502342742) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 1044953867785855064) (lf 8121098345) (lf 8121098345)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 3020201989) (lf 136353669906448) (lf 3020201989) (lf 3020201989)) (node (lf 98531217821735768159698950) (lf 122608834625599) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 8043744270026546003992) (lf 7315365933) (lf 7315365933)) (node (lf 12470512453668972421186) (lf 1004396185324437524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 8707610877302113878028) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670533) (lf 94565516541987) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675520901268) (lf 9298023798844391161900) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 119311441764505) (lf 945860936248999974) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072701) (lf 891816085010481188) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 774702701744422928) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 116561118232640) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 7453376426261984362564) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 2483200005) (lf 2483200005)) (node (lf 3825524773) (lf 702645109988229144) (lf 3825524773) (lf 3825524773)) (node (lf 15637979273) (lf 846751503112175624) (lf 15637979273) (lf 15637979273)) (node (lf 7584211047) (lf 972852292208590856) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3473791) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 954857689471877148) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 990873288258060308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 846758097832935444) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 100066497790006) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 1135001672419639340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1004410480452206634) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 1044953867785797668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682645) (lf 864776894657298448) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091037) (lf 117661971955790) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 972886377539240006) (lf 7315693637) (lf 7315693637)) (lf 3408153))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 860217) (lf 7084369463003828371480) (lf 860217) (lf 860217)) (node (lf 15772246155) (lf 1044957718224109576) (lf 15772246155) (lf 15772246155)) (node (lf 7852679219) (lf 8117396129536604045320) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 107215269134352) (lf 5570256915) (lf 5570256915)) (node (lf 368657) (lf 9298023790048298139676) (lf 368657) (lf 368657)) (node (lf 121510330671253) (lf 122608700391460) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943288) (lf 8707836061681529323540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84122774184073) (lf 14228676686) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 116560447275062) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 1044957721042681906) (lf 16980353237) (lf 16980353237)) (node (lf 2105583) (lf 9002839861568947552294) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1135001672419213328) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 1135024768069632086) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 1062960569982378058) (lf 6912794663) (lf 6912794663)) (lf 3260709))) (node (node (node (lf 83572078723204) (lf 3178861) (lf 83572078723204) (lf 83572078723204)) (node (lf 8633859947400709554314) (lf 8043645190834743672856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810573) (lf 891789698409218060) (lf 1810573) (lf 1810573)) (node (lf 68727597867123) (lf 9003056017858387312648) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182728842672787832836) (lf 963859940656201752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 981870488190664732) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 134148203995172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 1062942977795899428) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161560200) (lf 14228676720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260044443) (lf 116560715710522) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 1062972119954849848) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 6936804531906789441586) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 102262098051088) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 1117010363386036310) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1099000919121363032) (lf 136355080093924) (lf 136355080093924)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p27765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ee2b4857a8aef15a42bb45798ad215e2847c207211d419e1e79066a0e3086483850518ae64142834c3d120d141ee1fe907aa0c30d9483050298bda40a2858c205207d09be306826ea06319e48184fef87de3fba7fbc5c11fed3e1e1f88f86858f0f54163427b843609ea13fc21b04fd09f610d827c8a7f15c429f446187f6118219ec3d306790d061e9834086870f4c1a1438387a20e0a1c0c3d1070108e610c8238846b086411a423b843208ea140c21b050112fe1fe84be89730ff425c4233843208ca284c5730a11141e2b985068a0b15cc282433b87a60cea19fc3d3067d3f1e1e88fc6860b0874182428384360a0a212c3f9084912f61fe84bc8a0315cc28045038ae6140a1f2c3cf07c90f9e1e783e687c70f3c1f145478ae2151a2a1c5710a8515062b885408a8b15c42a2509387f2424a845c521211512de1fe84b6a087082c8214feb8ae63faa7fac3d31fe918be10c862ea15f224434350ad90ca1f0645187c0859308cc11c85e9059142ae7e482390bce11223e9c7d303ad42a60209006a14f0414852d04b200d428e06c8406908b21ac42247f391461fca850c18f0395427e343909da00e205c44c509b81ae101a84cc20b07d1425e10683e8a12b1ee444c470180ca1c02161c779058607c2849c0710bda1092848c0c9018e00b2847c5690f1e15ea846c2df05c2283225dc3fd0975422e09b9084a113060c0d947cf901a1f3a2bfc5690afd38a61e981350675387643288a19146228252fc359069e0d5452f4e159c3a06b40d78e149c3b38a40d48e1ca10f179c2ff507d80ca011c03f440787de0104081904b080d12ee33c84ba96b72d6c83e50858ae61b042108506a10715cc7e490710d82141a25dc0f309750e161e88384a1031814042859304da21d43f5c8030fd52d6e1a9834d16b541fe0f081ed02e941f65358347150941ee07484bca0f341bc8385077808e049483ac01f00fd41ce2b9852aa0e3019411c44b78ae215cc25b506f8bd617a43bc506d84e20e0a17bc21705ed2e065778b8107162e8a835c3fd01d212ea834c7130709419e3c983e6a0cb0ff425d50638432179c11a5061879e08341d983e6870f0f441c3505f831e0742165c3d5059541761e7820b07c5416e16390598c9a192c2d8505789e21462204c295081141563b2875b0dfd414e3bf8732a0a304dc2824405807a10123f3c1d903c605da137c215012209ba204c5bf0c0a0fbc10a8085007a09bc3f38408902f217c40b504f83b2078c0be4fe59fca040a3dcc85f0f7141361f781ab1fde3fe4825c8190f77200c3dd50498b3e168438e4fc98bda3f22823c5c90bce1c3a822c7930e99410e1dc879307d141063c183daa07f15a43c5857ca07b0fbc202c5bf080940462de803520213f4e2de8fd2a07717043028215010a3fdc1368fd50fb540e638787910ef140de1fc8573084940d637486f50ef140ce048826c8fdb22a43f649e585ae0bac4f24fada06617142e08faca0673ccc2de8f3482ff094c1238ee682f705ec0ed817ea06303cc25f432b87960caa817c037080a01e43d38810a05b00dc202502b87f201ac2125029865e3f22813c50f15394096016818b03e1408e43187c991621f22810c13702f9407e2898fd68e1f1c3c38685b0846f086411b4fc984323f221f5c3cf0f2a0d8c1f5501d879e0faa80dc5cb0dde17fa29dc1850a754066404886990d621a280bc04b01c600b20eac135041a0d840be41d383a607640ea4ff981ae04127c3c5df00be10723d3c8ab0f4d1e8e2d990091f1a17347898f870422010c3d1822320123e3478985c91ff1404610882a504451e8e8048f8d0fc21e8c40b85cd1f0e0fbc789804320211c0603884488dfb1c043ae86fca02b22043ee5013908222ec3de50118b661012807c7270c5940363cd880e88030fbc200500b8caa18a27fbc21100763fda804c2551e25401e1f78408a00b08240bc5003817206dc0de81f0a0030de40f84fff880a18b47fec813110322744404ffb837602e27f9c1c101711f9e7f987e69ff30a6c7c7479f8f3e225c3444ff7854e088a7fac6c502820cfa412c8251fe722a44074ff182ca057c0f84fef8b8601042044fed81b204127f5c6c5028214127f4c1fb03ae15ec3e888bb10c13f9e0828fe58fbe1ede44487b69fc714ec0eb885111621f4a7f0c82511521eaa7efc6e50dd61de27eec12b0d5a056c3718fdb8f8621ac4524fd983ba076c165876d06813f5e1e581290d5e0cb437187f11176227a70fcfd705360a6470f4fd79c2e0a8472246f3812e02e2373c6e70de61de2317c5e7066601b411c462b8c5e160c31540e58c0618b2071c0e501c607c22e8c5cd0ba23d2a3a8c3d505911d3e3a7875b0ea1208e42f8822905b20b43f3481b915220923cdc79b10353f5645487e69fa71ca43164877826e07c241fc79f107d1e763ce8876903b1e7440e4fd19052227441e482d915221fa162c3d505891fbe3d1882c8fd31fbc44e87e89f9f1e043c586249f9b04ec09f802c827304f409c802c9f9704cc098802c87d30f3c1f44fc980e208e27e3c3a104160fa27e2c7f9117622b2751c29b05320a1c7514fc39e820a847494fc19e9e0a8474d4fbf943e286c2868a169f7b076c0f181d09f7707740f281d09f731d8c3ad818f07093ede3b1876100d201b40f8440387de100a7dac20707b5) (q (ReplayFast.packedGroup 6 0x15f28bdc3b507d13ede3af8fb7059545e620584eca2ef1acc097832c9f8f0b2c86c875f1f8d45d61cc8393163145ce2a881b4a2e304ac35684fc9ccf3cac1298e66a2df0bc433e8322a2db196444687589cfb39f41298f4aa2cf459c8b2516b8b8e401a8b4c3670f2a40728b3c25f04a23d2a8b2d16504c2094c78b51659cc2095471a475790ca219c450888d0dc61d5c32c51638fee21b28b0c5130a1e30028afc139005a0bf419f5017812e086c80b515d8a9e2fb285fc1fb030a153485f857aa2a30d448a8515b86a204a4357832ca2b30a8414d8e969f870a8414d8e8c9d6b3a9414c8f1896733d2c14c8eb4958f14445ec4ac195822ce42a68ac69583152c2a88ac09d633f0c14d82991d61455e0a08508a1b7080486d4a4d8a9629328aac20102b5454e35686e0a2a304a48a340ed81e203b40f8514f95761434553514d8256451a8a5c4a90a0145268688135061a05e28a3c7870402144c86d51458a9e115a8a1c36502e945060c78386a27f2aec2a58aac823f082408f8525022a05da89ec78b0c461c142a58734a27702cc08e81d2a23f04bc88f48078ff6201a89cc61704fd44de064822d059544d60858119005944ce41f84a4a107011405c47cb895214120d8c5690a1e04ac841857e819f060c1e481f7019e06c406680d30fa21f040aa40cf8f961f1c3e087a5019e0552898c4b109cd44be16281eb068544b630d8280a2571f0c3fa5113a22606ca894c4951066219a893c1410a0d449609b8506a15715ec8558732a18f1e048635123a1220b2a88ed11d09521d942a1512187fa0fec2a0502f8a4a05e208fc56103c604cc09890c3023e40ba88fc6b30655447625485410a0a11747e6511b90c215f288cc19503e1445e28f8506a22b1f3c0da51138f9a1ff2888c7c10fa1443e02580b8a21b09cc3a8510b87921fe43d28373024e0bc419f51098a4a05ea3f7c497092a176c3f78456a1cb0e7c87251078f622062882c819200d41e683c807ea1cf42ac2bd485190a2218a86bd0d7200d4396873827107d207640ee90e4a19f1d9c867510383ba0fa2880c84110c215fa1bac18306e943fe0c5818d0059064e0c981f086eb0e4c1ba50fd8252056a87dc19103a105762bf90ad02b943e635e87788ce719cc3bc505f8416417a87bc75f059543d640490f390d215fa3f7c7ef0fad43c625485430eca1412877c1f721d643b61c98646a1d715443c0857ca1d31e4c84b50e784e21d6c3af838703ca433a872d0cf0ece0e1a871c18306eb1c1c1ba50e18c2e09f243bc57310ed437e44b8806a1bb187c24550db8afe42b40ad411f8166047c0e650b38f1642cc85850d9858a0b2c3258280a1af1f8c40c50d583d605d2869c13906811ac638d85468c8f1c1c0c183c90aa21e040fd856910c2218c3fc87c9112e0dd41b981b3036a1cd43999003010a181432f80d70c5221fc7ea87ed10de09b417b86b10c8e21ca868c135067d433e13887508f9f1f3c45b50cd83ba07ac0bb50cb826a0d02864c065046d431e859857ca18b04ac0ad50c3841204540e650c183321c6c2a250bfa04606d285ed0190af942ee3e487bea17320fc40a50b78e0a14e285ac1eb02f942ce39a90ab912e218a846d007102e1f5a841c7a510c14206105901ca0f3018403181f0a0db1e843eb505b8b9217fa826c20d2039411e0eb887aa083007403f503b8b86427a819c5c9210d40be057802ca05b1c1429d501f8f02403e2a8857aa0071ccc2de873485870f541614fff8096400a7fcc21521013fa62b48fe89fe70fbc7ff42c984320b227eec21921553f661ea905a9faf086483c4fb587de40ba5adc5111fb9297e10c908293cb0d447eb48c38b7a403a460c351203d22fe16e908c917b0f5483648bb94be2d6a45cc2ed13c922c610c9046915f0f1c82048ab854e40ea454c3ef2059228e020904c913b1834819453b8ad614ea447c1df1fb121ae0228ff290bf01047fc426d842a09b222cc3f308b115f62b4857c882f0fc420b441d87e21072196c3cb065911561f9845486e30f241b842238422088a17cc21705f121561e38fb487b70f1c1ed480d8082100a251c3f5094510661f8841888370fc420d441f87e2107a24fc3f5093d129e1fa84a689430fd425044958ade12523eac80d0fa9202e406880a8fff20343ff47f7901a1fda3e2c80d0f89075e43581d68f9b21ac3e6483590d620d2401c86b10a91f0e43587c28023200c0084801900620023f1c8030fc51ec640187b08f53200c3d447a190be1e823d7c85f0f5d2236447888c9067223c41948439146210a44bc8b1115d214645888508ff722c43fd4873917621ca3d2c8bb0f49213e45d884e908322ec4204831917620c23fcc8bb0ff11fc645d87f09113222444b485d91122172426c8891099216e44e885a90532274414484b9156212a437c8a910dd1e664548798907322a441c4759917e1d6243ec8c30eb121ee460875890eb22f43ac487391721d62307c87d0c1d21c643d860e8b2721c42c9486f90de164a3ecc8750b251f5e439859283af1f5c0eb47d58fb2075a3e8c7d503ad1e963e881d680231e9400847a18f4200423ccc79900210dce1e4837286eb0f241ba45398ad614e227dc56d09f513f62b684fc89ff15b427f44938ade124a24bc56f092d114e1f9845288af0fcc22b445187e61142252c3f50949) (ReplayFast.packedGroup 6 0x1d22687c0a101460e1a685c6c522ad341e01d80351c35340e85c900684570e4c3444229842608a4115906c999b03846664cf38086088a149c29307a1333633384a49937171c5c5c043200d229e40588a695ab2e2c5c8854d15a9220e444888298df16148034c5ba13a1a2202cc213011201640084c2fa00e30767fe8628977b401c85c84a296bb196c34348c38c0a230a5abc0870a5a115a05fc0bf04aa2d7205fc0bf231e2d5c5ae825318b52dde32a82a10c512d7605f918f16b92d86363836c96bb2d5c6798261185d2d5e05f83d307aa418a5a6c15102052d2606c8102959b0aec15886170505208e41187d694f706b40824a2781ce0c121a3c34716c1288e33680e909a241924adc0970505254604280aa8fbf181443747dda1e61fd23e1c51317e90abe2db82ae8f431074251876b907e20823b1c50f18091d1628885131445189e51389b30a1e28c2157c65f055d0f16333886e81871704111901501c902fe05f8d130186349c66683c518de00ec3a287db0fc21f7440d87af110211e42318d311a36170431382a701ca021c8a280ac8e8b33341e28c6f017e344c7fb91b0878b46cc05fcccd0086171c1e28c9b017e401c40c88150fc6222411191af1a1e0c4c18c8d0b1a6a0d543b5868687a3171c1e840c3818602fc666847708fa11fc2328d131a6231bc68d85c70086189c7fb80870fc21f743d7888101560bbc31446838b760f4602181e68787176c20b41c9810e02b2061cccd07a20f3c14291af0186343c6818293052234c4637874503920f0a1e2d1b7199a00fc05f84391a26171c1e287e105ba088a1e2cccd0b8e00fc8d142af8da61a1a0f3d0d70445077e3fa87c302b102fe05f8d2b04aa333205fcccd017e1d8c061c285199a46848709198817f0abc53d8ccd007e03dc1e780bf0b0a171c2e285c11a2634d469883c5020a1ecc41c868301862b5c35087a08187077c0f380c28f43349c1e78ad715be133468f8adb0a961292341c1df03ce0f3c24284dd16362b5c1dd81ca878b333405f85c11a62171c68982af078a120c69343c5999a170469885c71a2606ac2438c6e8187121c0e640bf999a0abc01f82230fc21f7c69a86830f7229ec666803f042230741e883c507a60f541e78103020a07d40618ba516da2d245ab89510d2e060c0948ba3017e456a061c7b9199a00fc53d8105020607d41088c1d07a20f141e983d5079e1a743508bbd12b62ddc5ae8b4d22b6060c09480bf8fea075c06180bf0f411a0e3ef8d35199a0abc01f82230fc21ee453d83d1079e040c08286832022341c6878393035a2b346934d07862a0c3c6858d0702a2199c69184c31a3d40461e883d3079e2db45ab839305ea343c1878d06986b19b435246838fbe34d466682af007e088c3f088170f721f6c3f68a7b079e040c0828c350d0631bc0d48d0f062a0c3c6858d0702a20bdc69183510dda13545d14683999a088c3f08817090a1a0a61ac2af199a00fc69381ab18de401c8d947df8ed63334157803f04461f7c44487e1102e1ee47f78c351a251dae32f876b1a0d30d61578a7b07a60f3c61a840b16ad29ee06c80d71a3e29ec6834c358d0e333401f8103186a0d446854c35999a00fc1e983cf0d0e040c363814306d929ee1e883d3112b03cc33c83048ed70f441e9865b0cba0c140798d1e855f333464d82af0626465a3b1c2871a051a0e8038d12855f33341e883d31a1e46bc1578d0706120c440738d0b1a6a0c142e2865b0d06225411187df11121d8c3b58686912b333401d804318de121c689476b8e56349c1e883d3079e1b5c69184d716da2d5c1c9835115ae044c53d476387a20f4c07383050cb633341888d350b8a1a22341c2af1a0e0f441e980e7060a196c66683111a6a17141848d0f1a621ca4341879f0fbd1a0e6988ccd1a6a343c80891ad1869189e30291a51a050abe66682af1a62170468791af236e1dac3b183d307aa0f3c8da831702d634d43a4836d0cbe1ca43638b1f169a1a0c15982d7112a46944408626a36b33348cbc2511a150abe68791af199a0f441ea9197236a0abc30b8c6f050600ec04091bb0fc21ebc8dc51bb999a088c2e282511a6a0c5c68551b9999a00ec8d780ad035e11f469351b59a1e465c8d78ccd1a060dbc15884871a26171c02182230fb63f548da5197a35e0f441e78b1721c2465a8d7cccd050a0a9414791aea36f33341298c34a36b09bc23a8d1aa36711ec68951a187a20f548d051b188f234c28d7cd311a0643861e883d521c146b66878d0b1a6a1dac3b183d30ee20f3c69887490e522d741a6834f150e2ef48d5c16d0df546a62da900aa34f021405651a587a20f5430086030506028c68d51a3902e401a8d0c09704f5467e0d58104a33b199c07084a2a337088c34388890fbd466669882a718dd465e1b78d02a32b197c34351938cda41ea8c8c369023605e28c7c3d307aa46360328232a2e314448b8518b87921c1c439510d8436086416346738cee19ca5bac7070e692dbe016909122192b365b88561159a1a745ba8549071219f43c3855f0aae2ddc5b783990e0a2c5c4fd8b732162218c44b872f0c3e462623f82ba8b2720fc2c95187826e05da894c205017a44a42bf5185841a0f8a8c1c12b0f0e460610081590f8221942bf454383321c6c2a150ab8f0242aa8bfc1830e0e0dca8bec7810a96))) (q (q (ReplayFast.packedGroup 6 0x192640a840289a700e406c83f5237610121a5c52509d503f61a586491bf203f426b84d30982135466291d31b5d13e627c84f7091e123482344bb803a02e207ec6491bf212ec6ee80fd14fd12ee232834a81fb0f0407e8deb097636bc8178c9306961f5c23e8e0c8faf021c01e83f50b7e180c803880f102e206c69884570826126c47e87d6897711dc1a540fd81fa40bc64940fd8ae212dc2d38573097200942308ddd07e6168400f90371b924694662866d1c2212ec6af821701aa0d2c543871f0aca06743248df90072021c07e87b30f6e1e6440a80571fde46dc62f4649921628ec8d98a870782242c5b08705147619f42b8834b0e3e15942a48c250ee607bc2b981e103d2159c27884f31b92424c54b8a890f022abc81781cb07121ccc45688730c920b2c52d502f88fe0d2a557c76f0a161d844858aaf0dfe0c5c51d4b618ae22a5251dc90b0a162d82485c40b0a160f043b0876f1b5e40bc7088a3b0dee170c8a7850d1216100440a88890d0e15cc2b8849b0cbe37ac8188d5ea29f36bc8178e110b861dbc28587610dee0d2c2b08a870ae615c44828a4715661b5c2008d7b10321f8c89f8cc509d6101c81891c6a27f0c4c6c88cf7073233ca817cdaf23a20d2a543c34b205e33145438e0d08ca11fc23b8ddd192636bc30180390b7e401c40c88130f622204072862505ce4702062c4771b5d030606080c50f31425645086e2a05f0d2c3b085730ede40bc2af84d709c22ad46fc86f7229d40be5438a9d155e1a5c8174aaf878215cc2958aaf1bf140be3b487610ae61dbc7088749062635ec37c852b1bf21b5c54d4b6187821d843b78df90dee2abe54d850d152d2a36546850d152128ee2b88aa907821d843b78df90dee28ea543c47d0695240e0f081e9062a073a1a5ca871c0615c44818a45069607840f48aaf062e073a557ca87062a0d2a543ca87198a38447018571120629141a58121062636443958a9c950f38447018571120629140ce834b03c207a407b81cf060e0ec46af8cf701ae197c01f85c501fa1ecc3dc87ed11320bdc343832716c129fe2168dc894e715c48174a3f8ae615c48ab4a3b8a1a2ab2481c34b1c061da43b081e103d2240c51d874b062e073c89f4a3b8e3e0c1c3a083131abe38446628cf701ae197c2e2803f0206425434449038ed21d843a683150e8d1b360f081e90ae22ab42a68a4b15360efc09081ce8697380c3b487610ede15c46bd8a730df20d2c3a583bf07662a1c3668aad0a9a292a366ce031af61d843b78a730df20d2c3b487470e960efc1d98a870752384461285710f0e1b34481835514fd240e30f85670a9a28fc51d870b12062922543cab306aa2a02481c64122d90d2e7018571148a1d843b78a730df238446bd81ed0ae6240c5328ab5120a2acc3958a971b2204841d89179150240c41a5833f14cd29962b88a4503c207a42a58a9d024207340e780b7076229644da82e3150d240e7018571148a1d843b78a730df238446bd81ed0ae6240c5578aad0e562a546c88121076245e453f903106960cfc5324a739c0615c4539913f148b29148d88aa90aa22aba8d8c54d0a9e2ad289fc5710d4240be54a8a970a9a2902539cd7b1c061da40f6876103c207a43b78571227e36441f381d1039e048418891a5067e0e146f58a730e9a11d46ee852d152929ce2b8902f14fe29cc1c68aaea27f07b43b78571077e0c3c1d8833f205e299453f834b155a1a7454a502f8ae240bc5408a6706962a5c34e8ab2a05f152c5438a6d153a0d2c34e913e878315cc2b883c1205e2a7c55091b11c0615342a58a43154e1a843b48761077e1d2a8d8c3c108ee36bc8d884d70982135466291d39bd6384406c85c3080d46c61e084771b5e15cc81791b11af61d843b78df90dfe2a9436b8e1123a313842648cc5239f37ac02091cd81b2472e4068d1f9a3e20628e4cafb015a188c57b51c781ae357a817d1b10782046c0f681e1205d47168ab84eca387118c6d751b7887a36ba8d1c03d234525b60898564878346c41e0896d1b5e11dc1e0c5710ae62f5c5ec87690ec207840f48e03237e15348de8ae7078237742968deb096e469433681cd09021d1a1e0ce030ae615c45eb8bd90a9a2b9c8df91bd03c207a423484671926074470683c1236e2c924b6c96d08ca37724b6c57312da1d840f08bdb08fa11fc7068c93080a00f440c87b123820bbc80e8b9aa3830a8480851bf8ae615c42a58bd6a37b15cc5ef51bba09603fa8dcc517109620428dbc2a719ed46ce8d08deaa36346c42b991b306ca2ea41748a24a36b0f043a651b386ca46ca883d107202146ce175857305da281a8d8c573154615cc17689aaa35f120470651ad81d212fa8d2c5730ae246628a2d1451925468633684b6a33303a425c51978f7604128abc3fd2061451612a8c6ca1e70c9c17b4c819902424c63950e195e2435e2a58ae8a1731c6c0cc8386a13b180c617c5bf185d1996332870705f12936106836b203929165228a4d148d3f9e3a28626905f0a8c7f347eb8946003420e40ab8c1a02141488457105e1fac3d8826d05aa02aa7f3c1a91fce088a836c6d30bf141960a1852aa02b0f0415d5011810e02aa7f2c1910a8d34c60438d309a6b176c02b841a9a63180c22a4d2b865e08e2693c7130e91348e3c1880707b5347e3dd81029a373f947fb4d138d3e) (ReplayFast.packedGroup 6 0x1241fb80fd028615cc2b8852d1bd640c43d68d5f198a085c06b8039035604143d9879900a601fa062c0c51bba0a448e140c598be0a446d780c51c0610d407e8df90ec6053c2968cc50f5a37aa062c0c505230a44235c04319ed0a4670885c3200e2054444846b0cba0a4434344098a6e06246ee861d08e211cc6a48e0d0812324a154c61d1a910a4607e8e1108d619742e19007101e20e414880d9094603dc24c82a907fe050c36385111bf241cc23a84ec90a70804332c7870af614ee70e86e288eb152407e865d0b86401c407883901b2128c2888df90d5a04ac40a888910321eec40d8c250ace3fb434481f50e0a1df423a86e3092305342218c5e88eb0614452889f1006075c439853b01161244303845485233844235865d0552170c8038815111220643f187b101fa050c2b98cc508ea1b1c34482911c061f5c6fc86d70a22144c5638d7b0ac244fc57a44759c2211ac32e903a852315c4296854f0e4e3774706861d08ea18542308d491926020414880ac88d70aa470885c3200e2054444880f0fda206407e8c250ae6159c2b88deb07fa40c46af865f00b233148d288fd099637e43438e031c22197c07e85110a2615cc344854f02422bd202cc65f0f76170c1f7885f01ae1a2434381f5030a199417c82f70a9e14e41c9812910a6215c3f987ff0faa456c02c90e2855338442e19007102a222440c87bb101e1fb41f780fd184a15cc2b882a91bd60ff48188d5f042e197c2358e030ec623f4662885f01ae1a1c0fa81a105ee1f442a886888fa315cc2b3857117ea2f3c09791710182210c3e848fd898a46923b1c0fd0ec215cc3b785711bf21bdc3e1876317ed1f0e2b985710f8511ae70885730ae20ff48188d5f0cbe205444488190f76170c07e846b0e3e23f42608df90d0e1f0e28887c291fb15cc2b883fd2062357c8d28565198a067442f446b9c2215cc2b883fd2062357c1e0c65f0d110aa670885c3200e203c41c865d199a127c2528d5f01b233141548e030782384407e81430ec21dbc1a286f908d6143c6fc87d789ae41ca235c57117c2301426b86d71bf10f0666283091af50aa61548e1086970d645ad42a98b86401c40788390cba129406c8cc5199a357c40a88890d121cac1868d9081fb11ac6ee87d70c06296c6d782a91c0603f46f5852d07820d2c708865d094a003c0028457107b209481e434b81fa37ac1548e0308d637742968a5b1b5e1f5c1e08ccd1abe0d2c1888cc48783180c41e883f1052205422b800320790d2e52d8daf239e03f63eb8a5b1b5e15cc2b883fd2062357c07e8cc50082035c68f903c81fb2a1c07e42a9855203f40f681e11602331447e8deb069613546fc83c102ed0d2e52d8b01198a0aa447e834b01f923f652d8daf008245b440c87bb0ae615c41fe903111fa357a1e0c3c109e210c46e44b0196020aa28b6c7d714b636bc5b0c5bf0801134e06a8406855315c45b08565033a296c6d7847f192600f42358ddd010e1f5c2b9903d10321eec3d880ad055236440e38cc509a603fc6f580d509712d8652d8daf08fe324c01e846b1bba1f5c2df86030e3e40f44098881054218b252dc47714b645b46f58b611c221f5c30f846b1bba1da43b085711c0645e63a3852d18171c9c5f34a5ba2f245b46f58b611c221f5c30f846b1bba0f043b487610ede15c46fc86f714b6137c70187470a5a1c9c605850d180d45e629280fc94b745b46f580fd078207b40f08a5aa2db1eb407e81ed03c210e421a817696c32d846f5914f899a46825b0cb61086a37e2817c25719ed2d8607e83c103da078428584f11b922bf62158177062e05f2557c50b0912139a3cfc79f102923f606b81028faf1f5c8d78c928faf38342358ddd155e1f5c70184791b5e00f447e91a11bd614b44b68cc5234237ac201880f10720c446668d5e91fb11e46d7803d0fae380c2b9857115fa37ac1fe903109a2357c66280d711f92bf607e87d708f2046c24c80fd0a4a139a52dcdf914b605da4b6c0a703c207a42b880f7035607342968ae88faf2bf44b68cc500721cfc3eb84c9239a37aa3ebc0390ae215940ce87d7020d25b639f80fd0ae213844b64b01823603f257ec4831b5d2abe7068aaf0f56384423c8daf0b86401c40c87e3044633da557c03d08f236ba543c11b2349230e1738a18914715c457e850d16011eb626791a48f570a6467b446b8ae615c430e8d490f5637ac2358cc5234a133c07484cb09a236bc25f8e031c22169c2e184610132324c01e90071026220423684671c1911b614a88c288d72a1c64985730ae20fec3d58deb2062357c2358e0d0c2a11b423884611b5e380c01288a3097e19b4708446b950e324c01c861d1a9202142b9857107f61eac6f590311abe035c14a8aaf1b5e11ac70181ab015a1eb43db80fe955f0fbc5438c93007215cc2b883fb0f5637ac8188d5f01ae347c2024a878ae615c41fd87ab1bd640c46af80d708ea38342378daf0b7e101a3d5c7ab08d2324a4a8c57115e22f9c2a68bec92171cb40d78af0910f16fc7f947ab99ee119c70682a70b8218746a480850c0a242c3d587b11faa221c13682d70c5118762b880a30c3a1182485c03b08ce383415389511216470a52dc4f108563722485c3f5121528ee3a185649217021430282a7080a203c7ea82d504d90a461488cf691fb06ac07f87d78f6e)) (q (ReplayFast.packedGroup 6 0x33a224bc0870ae6159c2b8852d17c22f044b88bd714322f8c10280bd0c821e2c27b8c1f1b9a370424b860309ea13cc41b883316ae1f543ac882b01be198c89944f787e6159c27884f7184637f42bf85b50c06218441888730cc61fba36ec26118b119262b88be1164e154431c8be68b23468405381e103d215c46608cb5039a32e429680ab15d232d466091a1197214b42b8847581522862055c52d0ae22c9c29680ab199216d43018b57103621fc80540ab88ea06bc65480ab193111d62b88ae881fb020407e8cc1196a11d42c840ab80760ab40558c9e8b23021c2c88839193216ec01d84910fc21ebc40b80ad200e06bc6568ca9099a0c3c65c8473194516463ed8c99092316ec01d822288eb03f414c8c9888e714b466642a98f3a17e207ec08109c6134426d80fd0552021410a84731be6379c6ec8dab07ea18342dc803d200e203c40c88390622357407086670946004443784f100a6175c81b8dc488e7020427184d109b603f41548085042a11cc6e88dd51b3e16e401e9007101e206441c84750b1612442bcc3111aad12462688dd107ea136c6ea857301c2128c00884f11b72424c68e80550862313223ac83907ea021410a83111aae038433384a3002221bc27880530bae40dc6dc44738c1a11cc6d1852d16ae20ac41f8ccd06223542239c60d0b7200f4803880f10362d5c209c25519d10aa669f8d411a86351c2dc803d0a5a401c4078839199a0c4469c40fd89c6029c07e848a83cf0a9c67340fd89a2138c04080fd19be33c46748ce70b7200f4803852d101e20e4666831119a503f630b85cf010203f40abc741055a18ea07ec4e309a2136c04480a70ae607840f4857103a203f46d38da31b3e36ac6c2852d035e2bcc34e88a281fb00ec2dd90070b7620643f18cf2811300ec2dd82a3011236146c78d8d1b1614b4803880f107233341888d4c81130a1430b85cf0e8218ea040c08901021eac6494089811236bc67b85c70102324c01e81e6818b100c8cb88188103020406281571bf2135470184c31bd611a46ee852d08d237740ab8df914fe020406281571bf2130c6f580891b5e136c662804109aa380c201880f10720364252859107de20641548413082a004433185850b1603f46128567011e46bc235c8131102205442e846b0aaa154c0fa872309f111ae1008fcf09f1104e04080c502ae37e42618deb011236bc26d8cc50082100c407883901b212942c5881b08a2104a154c2a9082711a46ee44098dba228443a42a9811236bc062808102ae37e426d8cc50082135470184c31bd6036429684a1030f20fc3244157818a03f404081571c06138466281511af60aa440788390616031404081571c06138466284c91bd603646af81870ec50aa60448daf018a0204270880d1989061e04080c502ae380c2648deb1abe199c10b84e103d207b407a80fd198a053c62f8045011236bc02083ef09e22abc6e48e0d07f2019c2df9037200e16942eb880f005a21bc04b86051a91055e0c380fd02ae20643dd85490a1602246d780810ae615c466284e7008205441fe90311af6357c06b82a914f63642154c3150189061e04080c501fa050c0f6876103c21dbc18c8311062e1a746bd83e7067e22ea0abc0891b5e11ac2014089881602060448d91010236bc3b4876103c207a423b847b08f2380c64981d11c1a1d344854149811a15cc5ee850f17d502362b9808b8a262b1a044c0c501120c646624089810236bc07e80891bf2053c21c8c5e811302046d780c501fa050c2b9843d0a56317c378814d1af50206044846b010102262e38cf6810303148d08deb010203640708cc50622357a040c473200e203c209842d1b9203142b991a11bd60fd42b88081178225c45eb80c1082a1e64044808d011e0aa2044c5710ae62f5c07e8201184a06c43c58be2810311cc803880f085a372406291a11bd6022404580fd082608040628573028614ac3788d7b0a1646846f58c250ace0204296848f0af2110c4308c5f02921e92040c0fd040220e43cd80c5234237ac1fa8c250ace377430e8d49042a030404084a30b1210740ab866300ba3f8a0abc0c50ae6152c34b8bde81030fd424d8080811311cc07e80c50ae6050c29586f11af602242488cc4811303148d08deb0ae62efc07e812b08e6401c4078413085a3724100850b184a159c07b808900b6015c0ab87bd0f4a022e29884091c05022607b80fd0ae62efc095895d08e6401c4078413040203140a1852b0de2142c8d08deb07ea30942b38799030e11d40ab87bd0f4a022c04482a98552377223ad02f1af5113e02f85df0835104e062857301fa050c29586f11af646846f583f50ae22f845ec8bc312ea127424d80811b92424c2198d2f0496317a040c571082a104c3cc886f0102113c30084611bb911ce80380c5234237ac07e85731bf211cc5ec84f11b9211d4662814f0862317a23ac76f0ec211cc2b980fd1bf22b1c5f586ff062e0312239cdf9101e03148d08deb01fa30943b085730ace1dbc2b8850f0a262efc4b58bd717ba1bfc2398bdf0a96380c2048475062e33123b1c667094511d610083f501b2051c06087d510da45f2239c0fd0a1e15cc2898bdd0d2e0312148c51317990316062829108f636ba062c2911b5e324c062843d0ec611cc2318ddc88e711cc23b8e0288e7021c2158dc907e2) (ReplayFast.packedGroup 6 0x15cc2b3857119720ff48188ca301ba069c3568686834f13f442388430faa21d40d385750aa913ee27a85b7007a401c40a8889101e1e6c1f98c170ae6159c2b8852d0a6632e41fe90311946085c32f91950d921b3c4378607089a21ec422859109f613f402e841a8b2315cc5e4854d15c113d62b985dd0bb632748498cb0889f332c66080810ec21dbc2b88cbd0dee13bc369844f17c9045666580810ec21dbc21a8cbd0dee1b4c08a840b089f2fac2a68aee822b15c427a40118112004408a844f086a1d843b786f708161da43b0857117ca2fac2a58bf308f21d1a27ac40b17c9113e0088089022a113c3d68435081615cc2b8859109ea37fa2c8c0810ed21d842b886d31bca14b423c8747181637f2279c4f30daa1b4c6b944f39bfe1b6c6c0444f8102378c279844f0daa1b4c6b68dd502de136483944f38ec21dbc21a86f6889f113c21a8dd4889f1eb46e88573084e36e4278840b17b9045600880890102045447e844f07de16e401e84f30b2237446f1865d200e203c3b1886f0422339a3b1c5730bba176c68e90931b71164604085b90ec609842c84763807a2d5c3acc825200d164647e86dc89e7045404088fd0b2213cc36ec44318a119263de815a89e723f42794591810216443248c4d04b6339a324c4430229183e2c585870fd51646044811501021644680825b0886319a2c8c58b00220454227803d010216e4803880f107214b424f88151112164422186870daa183c0b7825b1879183e36a850b0ae2183c2fb8c028c1f15c48c185f715551646008844f0b1600f404085b9200e203c41c909f01021b542398cd306123362297c5730bba176c24ecd172126366a227c08103cf095466f41158022022404087610ede1bdc0f38d9f1b6a369c369844f093a345c08a8d171b4e07b42b9876f0ae22f945fb8c05131e13942879031155a35441a1816b16d20ca46b341158bba084c36985b707e614b46d191a5092a045432d852e893b36d46d386d30b6e0fcc2b985712126366c2ed849d0a5a368c1fe9031234a12546a881150cb6085c297c86f215d12760f685730ede15c45f28bf7180a263c272850f2062125455685a102d60cfc838444f810215cc622824f1a2e424c22441e78ede02243b086f70022020422781e70daa1b4c6b9849d09ef090c676449d8ae63494849857883cf00f42dc900710221e7424e81e6892315cc69290931b81113e040844f0bba176c24b444f810237fc01e85b9200e203c40d8de3092220443ce879b07de1dbc3b086f70ae615c40f386db1b0213dc29783fd206210446b0821710de113c69b8579889214c60b5907c889f10442b88f87089e1434288844d155205ac224452f8102125c6e78431049e319a27bcdff0ae615c427284f59bde14b45f0850d17ad12762dc85890bba176c24b803d213d125e2b98d372126373a0f3c03d0b720fbc2b9857103ce378c6ff90070bf2203c40d8491092e0ff481891a51ac2085c437811505da28aa08ac573089a2f4c5e6854d0a1e2b9408a8a8c892f15c42728def0a5a2f9224ac5730ae246b2248c5730ae2162c32d8b57235a37ba0f3c03d0b7215c48038815111203042728be517d6152c34540c18b7215cc2b880e916ba12fa008c089010215cc2b88e090b6e0044060840b1b56079c6f383fd206223f46ae8df30cbe1b4c84f41e781120044205849909ca110c36e8080818303f40008005007a00c46d58c590f5a13642158de71be6371432e84f10f410046008803d006236ac21c8c58802338248d28de70cba020407e85b71bb2021c1f980a70ec215cc3b7857103ce122c7038603086a1bdc6f986d317ba2f944c0849d09e21f64060801083cf079c23c8daa83cf12548d28de70cba03f42db8dd9010e0fcc2b89007101e20643f1886f03ce33c42488299164d1246142849083cf46946f383f30ae613d42268bbe81fb15cc2ee85db1a52424c6e240c1892e3712044c0fd010216440f380c1011236ac01e85b92342379c0439007101e20e42978ccd09ed14be24a91a11bce0fcc27a852f01c213da297c8392342379c251866709ef0c446ae44f5893a1e6424b8dc509e2015c6f9844318b1125e2b990931a5210c402a8c58892b08446784493807a02b43d891048113029c24580c1010e4684044852d1b4616e401e900710321ec424980ad033a06bc2a78d8d0e822542068c6170c7502260608087234203446d185b9007a401c407881910361ec422b8089015a124e14c8ce881a3029c0f081e90ae2034418c81d11b0a06bc57440d18ae2029c06081e103d216e401e9007101e206c5ab80890eb22ba2044c0c10c1a15c45f080a7091646840ce81af0c9215444a8874119b6022469d40c1a34237446cf85b9007a401c4078839092e03046668578818337648d08dd11bc200f42dc9007101e0fd42b985310a5e13dc5ec8bc312ea126c24e80c101a237542168db90bb6105443787990c8a021424a88350c1d03465e1857317b230842b384f509e236e42498431106e286c62680d10fa913de6ec80a703c207a42a5854d09ee2bc43acc31903a113de05381e103d218e43a081d11b16339c1518abe892f029c86e41e7a34202043b487610ae615c423c84350872109c24b8dd11baa37646f081e71b7213c45ec8bd7164a152c2a691bd236a2b9a24bd1a10dba125c62884f384b6)))) (q (q (q (ReplayFast.packedGroup 6 0x14d63e88d170b721ee468e852f0ae615c429a8c7308fe34a4200881511121f6c69084f10a5a2f5a3edc5730ae21f6a29ac7d11a2e16e429785f10f72347460d80fd0ae6159c2b880070072401c40788150f3620e444485351a421f6e1fe9031234234241578d368a6b03642788bd917ae2efc20e84a30a6e14d4247848d00ba198450b8bdb040a1e2c82347d18fa211ec63947d18a1607b40f081e90be2029c00380f708ee34a40e68439035630dc0bb814f081629023dcc4650f71164e2c984a28f7317c42348c73000e34a43d7c61d1a0a118c68b85b90082401c234881918e61ec40d5828b234d1eb669b86d31a491eae23c8e068a5f14bc06e41a190be427c203868905ee06840d280590aa21f423b1c5f1089103762b980dc8a5f14bc3b147a18d8e41ca366c47b08911a0e30086030b1a347224ec5730939176623f8d288b13130c8d0452f886208ea248c1c3221d10ce06c8b4c847709546714145881613aa08ac751047503f62ed85dd01fa12443d781150bb6177407e84910f420d142ec85810b1215cc29784970de21a0c84984330f5a05141858d088d07045402085810f42176c2ee80fd092214bc24b86f1200e203c3f683450bb216242eb8d190d0641c43d68145061635520a2c041200e203c41c87ed092215cc06b840705ee050c0a2832d0a561fd426188450fb613fc2514683864e0cbc6aa80d705ed14be08a80410b02162429741158bb6177407e84910f4216042c485f10aea04543058043092e14be2f9909e89eb1da43b08571062604843a58a4481fb176c2ee84f5092e03f42978683022903f63d585db0bba13d424b86d30a161dbc2f887610dee1e843668575022a03f40b5876384b61eb207eca9b09be03f2366c7ab0bb6177427a84970da6142c3b785f10ec21bdc3d085d701ee1d8c3dc80fd098e2a6a07ec571155a2acc07e86cd14c91ee60f681e102ee0d7421590711a311d8e3d585db0bba13d424b86d30b02162434388990f721f6c08a80d90ec51eae2ee85db0ede142c2f8876109ea1bdc0a48497022a1f7c341c6d30b0216243d544f58bb617742c085890bae15cc2b886830fb60ff481885912342133433684f50a5e12fc02080d5003e401c2039037101e053c68c8c491aaa1fb43f54763807e040a341c68309321e842ed85dd0b0216242eb81ed03d20c5c1858315022a13d407a803f01b21d8c08187b30fda096c3d6842b1a3235543f5d0f320e11d8e01f83f70ee607bc0a787ad0856012468c8d8904320194864882f005a1d8c04b87508d071e842ed85dd0b0216242b9852f0fd6209427084f501b201042039007101e206441c87bb094604142878511062a1a74350811518221a0c1cc8d8921263442412c7eb0932142c3d0831709cd1fae29787a10b0217c441280fd0fd616042c480d90082101c8038149101e206441c87bb09461294082850f0d2e4572412c5710fd603640208407200e052440c87bb020a06743f7c6970ac91fae18b85748fbf102c29747db8ae634848498dbc8fb30c442ba47af886a14ba3d6c5731892424c61b47a18bba176c3d0825902291eae021909e8f4315cc6b590931a191d8e2b98c808d93090c12d8c368c5b0c242ba41158ae60452305c6f102de136c839459189a246922c6c571013211822bac011193114ce65c9157194513ee10a85b50fbd126e7098e090e5a365a236cde10a5a37b2044c08916150fd600384812289001e003846707e902b60d780ac880b13248d043f5802232641fa8011000e18740408cd108ca33c4202846319bd10162028d01007a181414a80850b6a15c47f99007101e206441c87b1062202b4669854f0aa233345f084d119d110161f7846d1ffa10121fac01119f90226604854d181d001e0408255000d004612a8080800f004404483f508fa001c0404009887a30ca003c03d025a13ec00384771b45001e23b85b5007a002400180070ae6367c29786030caa0a84805887f103621bc22b865d093636d42708bda89f711dc6d9447581c20be21fac01107ea11f467e43f58112004404083f508ea137c2708de31b6a1954150909c88eb195430f80a71a020a840e382bb16550fd6008808907ea0a8467380810b6a04b423a84770c060fcc04085b5200e368c297865d0caa402c43f897b10dd11d630180870ae2206440987b108e90fd604080110112137c26b84fb05420fd227dc5b50b0e16343018d9f1baa195420286d305530aa440843f58022022426f80810b6a04b427d8dd11b3e0fd432a8c1d080913ee3b7867d0ec2004404484d70dee137c040812d07e613ec2da8da30a5e369c32e86d32016195443f899710dd13ee32a909c88eb2204056862d089f067438f8564838f071c2b884e1147510561e586af10e5069e30b8280825b132c8d241158bba176c06ecccf2126338a055c16f0fad02260088cb508ee32b401e80810b72401c409888108fa33243018b768023029c040857303c207a40448011198232d40e68115089e02ac6589093086632741278c2c8157332c6608cad0b6e00f4803880f1036021c05381e103d2073428584fb08ae182c303858f0b16114c27a879b07e6123c05580dd083a015c2218c2c81bb16dc01e9007101e105406e87988157330405381e103d207342b8849909da2ba423a80aa81bb04b42db803d200e205442e8889182e) (ReplayFast.packedGroup 6 0x9b6042860504d91b762e1900684f7436413d46d98b5e16b47e6802d0846141a341c6c5224d198e2f085e30ef119862a890b28ca7082c8bd46458d5e0caa316c2712171183e04b80930ea117667d78fb30a5a3ec22c9c1e303b60732035c06b03e1163612e91648b130d7c11a453786120c1c0e74535817e090c11f8d7689f723fc48085b089eb19bc35244d9812e0a02269c571223112de3ca8a4c878b082c1f342f78a461a7437e421783f606ca0f3c20522f9030632f82f6811b1e1c100910122e10026004808d229e03040f38c8b1bca11dc2f8840b000e37cc4b684631ba9079e046914f03ce085c23b8de6842f079c060808d0be2085c07b800708ee323a10bc5f10a5e0234278857501b211dc2f88575011a03040f3857303c207a464781cd078a06a46c78cf1042e054418a8d74842f00e468d87aa83cf14bc060808d0be2085c27885490ae607840f484b7078a073407b84e3000e079c2968463190912de20584f10ae6079c2a68bd8878b102c57342178a920304046914f001207840f485f1190e001c07b81cd087203dc0f681e102ee31440a7840b14e5079e2b9857109e22f5a060c47b011b002429783f101fa17c40f385b9011a001c2ba83f50b22030410b8c8b19da37f46f28d5b0422010c333908d0c02180c2c68dd4842f03042f8808d0aea164400381e70b7214bc10b8c75190e31b433380e109e2010c5de4217818217c404685750b22002429783f503ce16e402e83f1082203f42248469042e08440219007101e14c412c8d6f1ada352c6bf86030789085e1f88cd319d233f4673821709e2199c07086030b25121e41c84a288d713c48ce444d8386025c155910e818317c43ec808d818202340f385b90012113484d8d5a889b02340f380090b7228fc8518de48827036406b8d58818302340f3852f0b720104803880f0f3603f4060841d001a101a060c0c1080a11ac29740c1811a079c00485b901ee07b40f080c102f2104c269847088270024297848701ee15cc273841309e21134573448781ee240a060c08d001214bc07b8573018211c4273846b152511c62b98571034319b425f40c1811a079c2dc84d2811b01740d085730ae2023433684bf002e0302046c009011a0954676408d8a5e0234235c4f1082502360f385b90082401c40a884d0ae6023428a85f717f102362dc8041200e20443ce80fd011a144c2fc82ed028615cc34e8626811b16e407e8573011a17e41768a168343002429784110ec5030603285d8811f4384575400981820024047846b04aa0682047c5f10aea182c047446b818211ac12a847b19bd11ae23885bb04b600fc2c4846b087a368c6c28c7d01b220ba235cc5101b211aa238c43519bd002612c82630012337a235cc41105e30a222bc841113d0306060858904c21b72226c25502de097c0d0c31519b103062f880c10c1615d406c8315034106963c390be834317c43058575008216e480388190f761bc42b98103020a050c29584d504aa05be67881ad19b5030612f808f84aa336202ec05d1a4a17c40478575000e31cc66788fd1a4216ec108852f07e203f40d08d37018219740a1816f034a345c29b909f200e1b1c40787d7107221bc69486010b1a347431684731a11069669b88fd1a421da43b0857109b211bc24284871a3a34a48bc8d3282df05bc66741a180ba34942f8808f0aea333c305816e8183017469285f1011e15d40038c73199e16ec108852f07e203f4060816f84b23432060c8fd1a4234dc32e87690ae607a42b8834502de03045499073152a2a24363831306120d7c3438d111a120e14530889114de45dc437870b06de1fcc22686830c8a21c2060c16f09ae13d4694408f834234dc0d284b71a2e14dc2dc900710321eec060805d1a4a15c420381050286067404790730fde34a20d0c1a5096e345c29b85b9200e205444481a11a42030402e8d250cba101c34381430f4106960d28d33011e11f469441a58342348429784b71a2e14dc2dc9007101e0174692808f1a52135469b865d034a34741f880fd0c0621bc1088cce834b14bc1f880fd0c3a11c468284fb1a65023e29784b71a2e14dc2dc90071026220440c87bb101e20e440d81a11a42030460d85670a6a1ebc68e852d094212942c5866308ae114404784811a6611ac07f81a509f2194c39186248a6b03048cf8c72896f017421a8d248343017469281a1086a345a0d0c57301820174692852f07e216e429b81a1234212dc69b865b213e101c36390648343401c40a888910321eec40787ed0ae615c41fe90311a12085c24c80c11836159c26084c31a5234dc32f81a0818315cc2b880d901ae34848ab8d0880bb15c402e857307fa40c468485350a5e1f4468b85b90be214dc80388151112142c0608575055e34dc33684bf003e035c2088449002e101c2ecc14300fd03062688d370f5a030229bc043199d01763e88d170b7214bc07e8d2109e2017441d883f103a205420e81a38002401a02ec52f1a4213c429a87d11a2e16e42f8850b0f72347460d80fd0ae6159c2ec8c73000e00e4043900701ee036440788191022139c25184a10f361ec43ce86610e1214dc20e841700ba016c246855f0ac211f469991c90346075c43d86d90ca617e22ecc52f0fa213c468b85b90f72347407e8401101e1e6c40d841d0c1e002c22b852d0bb1)) (q (ReplayFast.packedGroup 6 0x16ce44f85b30fca1fdc2e585cd11460d642fe885491473c6c7878e350e4e00dc78a847f1d1a034c23288a9220e3c423fbcf1904ba39123f2c72122ce195412e8e428e433c6432a8f168caf1d7c3b6869b0bfa1be2132c18f068a0c54189830711820ecc1b3835b06ca227c31e88a3088a17342f885b31302195c17689dd139a1abc3908c311c8e38e47108e330cbe01048038441085e035c40788151c7e38ec3cd87ed111214447c382f90d1209948c587e48e430bb44e686af0796195c123915b13ca1fdc0a78ecd192e21f4390833693033b2c722814f08823d02451c5d50872175445186551d92390c0a784351e7d228e4518eca92eb00cc71c496d86f2027c86c495d84720b12481c3790501228e722814f086a3d0244fc2ed133d223604b82c490ab0bb44ee47a38ebe0ba458e901d1676083452a8513228e1e8c0958b2b0a362cca2e8c35506b22c748268a5487b3423c80c87ac85bb1e3c87a87ac8587009405c426d85da17dc4ee418f84da0b0c0c782dd053e3c3414f828d1df2165c44e809704fe0b041228ee485bb1d7c13682c3031e0f943b382dd163a17441ec8f170b961d2444f8f1a8ba33ca42e58f0d0ebe0f9458e876d04ba0d4c1aa8e3714aa2d048d583248a7714ec2bf42dd831e1d7c1f288c0831f1d9c3af82dd0b963ca414f85d1031e2c741f4909903b22b1442a88a322e9063e2e58f29031e215634f8b42831f1d9c3af871f072e21540c78ac48ba30b742e885cb1e520a7c2e98f310ece1d7c19b888d0e99224617689b6911b11fc74b803d08ca240c79c45d18b963ca43968f450e3e0a7c3af876d11820fa484c820d03b2076c23f8e970ba2390c21884431e7e141c445c2ed133e276428789d48ba33ca43b380d310de091c1c388851de10b763b3875f0e92174416e48718d5e1b8a2e8c29f0ebe17445a187291e9a25c458e83e9041a2cec52a89db00ee391c1b384471682144c7a145d1853e1d9c3af83370e5a1ca47a48f4d0ba20fa484c81d908fe111474d8e4701a621bc1238387110a3bd22e8c29f11810b763b3875f0e923ca479685d1113a0a3477c8597012e09fc1608ee50ebe0b7484c90830cb3091c71b42dd85c2196416e8bba8cb31c9c23f8f268ba3174419b8b428ba31d7c2e88971163a0fa41068a5513b601dc2228e368ba31c9c793875f0eda23041f4820d06ce076c23f84451d1e11042178e371e4a141c0698627133e144c4ec433785da277a161c26d1e5619642e88f1905860a2477f8885048a3bca161cf191e9e0f643af83e50ece1d243b9876d163a2c7c3958325063a097416b82451e8e39145878ef310620bec19b8b1707262af40df81b9058519662e58f4a8c0b196437188a1111517463af8f2b0ba20a2477f88851de622fc1448eff113a025c84c9083048e39122e8c7670ebe1d241368f4b0ba21814416c971163918161f4820d167629544ed80771c8a0d9c2238b410a263d022e8c2eb0ba23ccc7a58f2b0ebe1814779882d07d208341768247133e276472284471e8217f428989dc90cf219c4468658905b0bb44e846058ece1d7c442860507d207641c388708c0b221477f85970b661d9c16b8605161e00dc803880f1faa20b479d88912172343c2304891908e257458b426d84da25b4448829f04be3c32448c65512ea1d7c12f8f0d0be21d9c3b9824922ca3b8c41885970ebe1a7c42a82fb112125d632a875f07ca2c742f887670eda1d2437c8b43168225d41ec87291e3525d679686d51e1925c617489da92db09b412f8f1892d70b04327495d86de3c2a485c0410cbe40ea480c12b21b5063e0c788a386160e12416c2bd05821ebc77f426d84da20b444ec89d053e0a7474c489d9d1e0a8479548858b2e165444e482d8b2e20b414f82891dfe025c13f82c1120120b6795828d1df2025c13f82c111f909b63b3875f114609b441682491d123bcc442871f0e921d342e984651dce3bac01e89038c06221a442c6550b662d0c394872d1dea3bbc2e984651dce3bac30191a923462212416c8fd04db1d9c3af826d1a26165c3b387730ebe09843028655168621543948891065e20c41858e468c0b165c2ca875f1c8a01948648d2b058222447858eff10aa21c41b782eb162d09b645185951e563a3c1308e3721920af41608ef90c0a09b441691a88183035c06048a38ece1d7c23f874d114623f44808655168609243968eee9203092477948fd84923b92451c7670ebe11fc3a6847b0be2165c45188fd112223fe18585d491fb215443888c185da0bac4e848a38ece1d7c3b98f2b0caa098471b804500ca20c403f89db06c20ba458e485596862c6442a838d21322c7244fc729168522761608237003a09fa448c76707060e14160809f04fd21fe160827c90e3426442a82ed10df26dc4e7839313bd215e1f481d90709215656291751685211e2cc8595065e34ac00f8304908b44345b7415d840205720d8c2010361210614a8ff88db31af436c4837a2b22ce241ac1fb22e520ce1ae91489063463c7eb408d8a1a0232417c5b9215120968df91bc8feb16fc07247ef8a4e46423f5c54d22b91f7e10691428fb703247db47d98f0e2302136c29504d91f5e0218d068fa30e4c8bf47b983f643aa3d7c21511391eb63c788548f5713448c947a18f2641823b1c05d1a5d1c8e2dc88a88e134594128825f1c85) (ReplayFast.packedGroup 6 0x1934026864f05da248449290588c9f234446685b084db193c325864d009a080442a8b3d10ca2284289878706b22abc5f282ed04da275435686e2955f21542898201167a21943c383591646146c5e982ed155d2f4e46888cd17a627325ffc51b095614025f2c9db166601dc8a64aaf924224945578bd38b622f362558fea8c9f193c52a498f931e2cea42ac85516812f061d98bbd8d421d2a384c58d0e111fde3fb8b2a96df07ec4df4ae7826e445a537c50715ce14023e7cb6f14dd06ce38281850e661f3c0d947fb8ff61f4a5bbd0e716e921d6383887496df0a1c14d8f7c96d3095411e8e5096bb098412382531de12d5e1438e56914f3a8c4534b4da176055259ec5130f0e15fa59cc1410685219e1298ec8809b1d7c416889f10ce013452a8b3585be26c2433c82d0ebe219c44fc3652099219e026864f85c2227a323c12f09f901362cb85950c9e219c58b8867009a173c2e4882d163e050c2cb864716632abc580835916592c8e09487c111422c8c0ad4b2d84021e1c289857f10ca228416f89f722a22c8e1308870955f276c5898b4110ff01dc8a846478ebe0d6c1f2901d073a0ec4447887f0c8e2c8c16f8aae964712045794647923e191a433c04d0b9e17244168867163f1d7c3b683670df1219e30f863d10ce2c4258ecac505be271258bca2f05be2cea433c2e105da17dc4ec851310cd2c461708854961f408c2bd4b0185be28d2579caf31d1a0a1c7504af385320a2c77b4ae9a026056a1ecc551072e0f62433c20110cd18163c2860495cf04ec25e4ae58252436a570cf3104a639ba322c1290c891eb63c790bd0f591f763c387dc89ff1ab427f47dd84021f72563c12902b122ae45587bc8fbb456c28987dc809b16740264abd8a1e2f6a55bc6af06a21b8a433c78b10ce15fa546c5131659296e8888158881f1a8c20745df9fb6056a20fc5df083d2606289878702b63f6c370495d82820d02460c981114522ae3f8832c910b07e419bc397115d08462b090c2831f0ddc190404d831e013411e821105363a8c14c88851d3d084619b882d04221d7c45583e5203a2cec1058647958a0e24491839d07662c645a186470f7122ae19b823d04aa20b41b2836706b629545a08b130fb22cea19bc7e5057a20b43af82e105da2304448895d07ca40744ec81f307120e741d989cf066e060c38385510f72431c43088630ff21f241ba88ab1069257617082ed047a09541b2836706b6227c42a89cd0fb22762460c82d0ebe10361d89098809b063c416875f009a0f9455e840d04a2094c73188c11cb51dd61e88e5a809b1654416835b0fca1dd40098239009a011411e82531ca6392c460c29b07a1224617088908fcb0b343f289db05aa2c423bac5970b2a1dd41d88a7f01720074063895c8eeb1dd43af83e92132077437980b9058a0074164482d917e23044164745981a2adc2878bfe8ba30b941738a0484cb0a3477b418f8ba209940c788a7151a22141228a5a831f1d142e88265031e1d7c45f8abd808a4074106904110d52ace12f82451de11d162e882650e8a387c12e8a8c955f28d4556c359136125c64b88ea505163de2546cfc31e3125c6150828d1d411d162e88265031e2a343af901d041608340ed876d12e2172c2e6847f085e11042838745012e443c2778a4d85c229323a2c5fd14de0b8416f8a350e8a26c24b8c59712e22aa61ce84d8952b0d645414a6180da08e24e5c25d048a38ba453c8a714c117462e8844513952a3645f8264881f103c2ea4a87812a3fea53fc4d907421bca52dcef305423a22166c2e10599295e3d18bee92e325c41308a5b1e9501c603882368e4338bc1248e428ba3099416f82e1145e063c13289cb05be0b8452b88bf059a17f451a83dd0eda29fc5448513136228742e8850d150d1746390859b0b2a1dd42e8842310ee461c0639134951338fc1238eec94ff1db4317888514fe141c537850d14492a1e8928a2494ff22fc4428fc914de0d8453dc5131361272e4e5818e94df3d041468efa94cb3cfc32a8f4094c33bfc1458e9894b70a3477e4a57862a10d422085d4911b031c4464a4d85be28724b8ce4512db0a3471848a785420a34745487d87b6229c37147a39532144c5f4472183ca25b416242cd85be0b344f546578aae12a427245d18eea1dcc212902b003a1c82132c26510fa25c403a875f13b6195c5a085d10f4525c63af8971163a407410689db14aa01dc71a87090ba217f45a0487d90fa11140c78265149a21f2529c513167529365268b41105a1d9c3b9875f0eda294c1b0816302e620c45208b3b0a1a2ccc218850694a7276c59180bd0ade29345a0882d0c7a29540fe839d07660ec41ad8b1916862b1458983c903061c1c3be8a518d5e04a48234a4d86ce20b2520cf3f04923bb2515c06500c60d0a4e5c315139521f6132818f14560e741d983b106ce0d6c1b28b1916862b145a08b1314aa0f243be870703ea060c357812913b618f403b8c3110fa1f5405e8b2294771e1c10085130afd12ee00984ba9457099458e826512e1272e20685d4932f294c2868a50931f0bb44ec49818a26144459848a394ae2cf42878b348fef0bb44e947e585ae0bb44e5472180de436480082c48b67144486242dd840e0b72132c18f0ebe099446083b3203a083419b889f0b6611143af876d0e420d6422186ff10a9))) (q (q (ReplayFast.packedGroup 6 0x40447f08d3089ff04ac28884fe99ab17ec2fe870e8a6b0f4c1b688bb0a6a3352701c6b90a0d0e9e1d391409bf34434016909100ca0b2a6f9c23d04a23d6a58dc3fb07ee122a0d0c4ef0342139a2e8cb1b0ba237b617782e316552c6e5028a1d05ca274a2e8cb1b0ba22e826f5c5950b3e18ea6f3c6130c7537861b383e49bbb1a846ecc55f0e9d374605b81d29b9f0ef43a7410780120202080c107000a04025b8c38d16152b465688b709adb0b046b64bb795b62edc2a78bae9b9b300c607854f160525ae30c896a9aeb171c6ba4b0f8c3e2c3a596c7851659302e35f8c0a8c8b0d443224bff8d7a2ffa6e4c0370db9302635f8c0892bb1b144ae40718bda01c227cc56f09f13716890911c932f157c350811b09dd230618d87410641228e45188c1132d15ee3c3857a9b7b3ff42004db9848a097c7b64db3849a09647774daf9ebe090c78d4dab9eb23e441218f14951f2a3c5f5414182823faa6cfc16303e12d3e52e850f169d2af655e8be89b232e7c56b854d173935b60328d6c976b401c2a9885b90b6204a302c6af0bee18125b4cf8d04923d5a55ecabd15312a6e54d8bb492d717a44b54b5d84ae09047af472196ba2da43904d779aee0db26c7c889102a326a54bc325152e0c726c4c3251aef0cbc1914d5f9aee357c7218e2f049a38d26afcd5f04b208fc7284d5f9abe39826bbcd7704c6092c12b8ef09af7007c11c4d779aee3b8c1278f169aef096c1208f5a9aeb16fc2dc8f4a8b8316ec2e085c71f5135b62f482369abf090c7244d5d806e40ea262c4c51669355e32e86889a930c5c0bb4aab85822aaa6a3cec5029a3c4a6a1cfcb02f929a6020903a8cf319e45344d41807e389a587c5bf1f592c1e453826c947b2c1c51e8b0e97bb03b425c4217830a153410b4a9b974e14445404a9781ce049237cc6970df12a3e5ee850f1535022e0458a8f152d2e461fc83f708912c1e51e81ff03f2291a568cb07071a0e5c5684b0797220e2c5834d3f8e0a06142a785389a7709c41d282b2989b03a433d464f8c9e147c6264d39937a2842699c3750ffa21a43dc4d2fa1da1ee2694c3bd0575347e88588608bbf04ac2ef91529a3b04840e94d1b8242323a689c77d0a26403a688c51101ee05624dec9bd137e0e4c4fd484390860dd24dec38d072e26f256cc54b15b1343e103857e9a0f0edc31c90449a0b0edc31c855f2089333628d8fea8a771e1c356850d0a7529a607984bc883f0bec534838480bf017c20f4cc18aae12fc2754c7382863f9a610c0e909c92dde2a88b76980b0eec15d4bf9840226025d8c78907b52dc656d8b7107262eda59ac0e902491d163a28b57166a2ac25abc5130a222fe259ac50d15452cb63c38789176521f63c4887c947b081c0fd8201147913a68ab84e8963b2eec56e839316e52b7e56f854d17612abe60d8aae961f2a040fa8ada927f19bc49f489f812a024c0f84027804e09b43af889f117d2c065ab8e449557186413f4a8f8a1a2a4a534c1e3067d24fe60b84ea8283050460b8342911f009409248758aae14fa421cfc516e91e8e75d828d1d95191e2a88b0f1069009e01387e48c7b007406490d8804f24fc0138b1689fb0a6c14c8e86896b0b04447444b9f863ad2195c29b050e3b420d2c50d14c5009e136893f160224fc58e802704da1d9c3af863d0eda1e1c27e832b136229a454782e30d5e2a0c80e83e503b2076c1058389149202a43d18ccd22520694432844b1556210c2a38499096a191c55147a38a1614343d18cc115450cae13688bf0a2613f43c3893f163a009c2b4826d0ebe18f41f282df13ee0f2c3578351025228741ce83b3065627fc43a8a3689fb09b445f8b1d004e1d7c3b68c7286571abc3f984fd065630845124b1d868a09b45888b1d127e2cd4596826c927f0b841364027809a09b45888787180a24fc01390591a0e2cf61a88b3c804f20b4136804d0ebe006410d8219004e0b140ee83e907620ecc05c8c93114d30163c3876d1a0a343c82c8d071a220d646024d1191ca0b9c4c34d0f8436086410e912e9a0f0b844844b1d86b620b2448c89116392c465888b00927f24fc82c82e1128124fe170893e9a0b1db40a08d051a160fe482c8219043a0d0a682c64b0c9a1db41fe8c1720b208641a14cfd85fe04f267bc11b02ed33ce290905098130d746044ccd840a15fa664c2531c9933168099170827b0cfc19e813d046d30861788c20998312ac2824cb983b20fa2527ca4f165132d634e86fa9947046c8844c9fa15a15ea64bc40b09dd324e308863a991f15840e94c858432087419e4c818bc217fa63ac7d10726060c889426d84da1f92639d01d03b6302a327c51f0c9d317e1818384989b306c2d84c259f96409227ec8a109fa19f48a94c218ece1db425586930cf5307e257867a983b012c0924c1b87fa0fe42804c17843a0ff433c85b0951b148c37f4a4f951a293a605c2ff067d09b6136882c89fb1acc09787670eda210c3f984fc98130bfc8684c058d5a04ac28782010afe436c432826121292cf61008513167a2c8c4324be5a0123e325e9cecf047a3b22520c2531e7d263e4c78a40979b146c5e64aaf9f9a141a4c7c255131d13f627e911f09320bc433d498f847a3db2136c26d0ebe227a327c4ab20a109b6327875f0eda1fdc13685230d1a0d9c37d426d8fee09b44c7464f8c96) (ReplayFast.packedGroup 6 0x148446b9151119110261fd83fd0a1a1ab42ec8df50812262c47340298a4a146c46488e504020d6429d401b91be00a400d46b98d72264c3c589988d731e143c389908ceb264c4c88905130a17dc33a451d816e0aea206c51d0d710ee610583b920cd00a610580230b4600a411c83ed87623bc2014c3ed041600a42d4840d203a0f8c3af83a1122d10361f680291f8e079410585a9081a0ec429b875f1f72245e14082c6918f0b7c13643ed816e194c3af820b076a0f8c01185a31f763e3200dc8df0052006c1f680a70172439458d88c7122e341c85446138f2a184a683c0230b461e4c6838efd076e0fa43b381dd1f1b3e3416550a985da266a834c52307ee0ff434e84e4922f245c85448c7a0d20aac46350a983ee42a442890ab85da2532854c7c910c61ee4853c2ed13210fb61f68b1b85da246a4c5c7030a7d0fb64c58b1b0b3616a431d90e507d9231e1fd83fd224214fc0f287670ea10fb614282ed07da266c463894d21de2642834c3fb07fa448429f81d918371d6c1f4498b87662c6c31c879307d2077460d898b0e95306e01485a90ece1c4c1408750931738bc4c5830b1231262e3c983e903ba38bc01180290b463e3486c49198f260e8c65c9068922f245c2a785511315245e48c854b122d1ae635c8c1a92b309c4158452187f20ff409b85210a05237e4ac82ed11bd260e1c98b7492df144c28790a713061ae44b7493d87f20ff4094812b1279429e285850f183625ba852c2090226073a49ec93d1a1625ba850c36307c9427e1b186bb067e076c1f5418b831604340e7509b84160ec40e750958402344c8b18644831f063c192480786ea201c4424ff38b9e40da5c9cb93181a304c6998b0891fb23f479443ab8756428274ecab302e6263a714c3611c5137ce2a881fb218d2ace6f98ab31fe52d2e74e823d16953a7674e82551d1137162ab8dc48c270ebc6f046118c22184c3bc50938a2604a41a89154a11f0d948c2508d8cda0c8a832cffd07d141860ed81eb21ee0fa2828c75f058d050621086c50281413617682eb134d2c4631b86330b6121565888854a08f28dc1748bba9ebf09c47af483386ba20cc106875d203941161758a04a07f28bc1748bb2a06f41642d886170ea12e561dd81d296e30c4c1584b1d8eb619ea569cb1d16e22b4c1cb8b9496e30e2c5b8503186f60f7c3bc502f84ea0aca6bac9b105d22a0a37fc76d0ebe1bfa2e0c5c11aea3ccc2da8f30a0570ed482e5025875e0aea7a1cf3f0daa3d0a80cc60f21053b3e3ca8ece94a7294c52a4a0fa0320bb41758a0ea03328d41748bb8a02728741748ba0a01f0f5406380a103e1349e3c98d26a0170edc8745009a012092412a8ef2a0133d2c11e8f709ff70d947fd5001859601360268c9284fb185c13e4f6b9ed63b9c1248f309ed7095411e8f689dd73bac12a823d1ed53bae79c82491dd52f362e1909a9697092474b48b987f210845e685b085a722e41698b4a92ab255417688da9ffb077416542d385aa0b4c5064b4b93d60ba45a54ffb875e46127fcc3b120b929ee53d8a2e9fe737cc77182491e2d330666084ee9be709546f94fe79e2e1b4c78d44f58b9e13d27f1c2bb012e0aca13ec1a704fa026c1654fd78082429a7e7c25f04a23cfa419c35b041a20cc8c24ae98a2204ac57484fe8a73061429c4fc583f615342be4fc38bce04d45304101a14a040259cc6c51671394672888209f6f08e483180690ea121460c1839303690dae3ca836a8a7307ec2a6903f10a214e21a4c34921f93ec617582ed142102b604380ac85470a8c1e84faf8ae643e27c6c35b04713df605b8c049edb19cc1824f5f874a0ac27adc3a50c591cbe1e581290fa9188634086210e5d3d6635f82ff06853d5e3ca8de08dc7092c12786e29e772a6417689a898bf1c5c62f4efd876e38ba77dcdeb20b53bc61ad83e29da30d9c34b86fc9d9f0d8c35d86fe9d9b16bc18e4a9586aa2a5275dc59f0b2e17fa678c5a30b3617fa2d2c5a50b3a17fa4aec68300e225720e5d0ff039521d60ff8203135d085634b8874810b0854042879898b310dc040401199e20044129844518b13ad62a881fb21553a960ed901c8d1b1ae428041978d321a342d84195832e0652751c31107092ec688a87328e371ccc86f8bb08333066438d838486d70dac10683e68b5f16742d786a49d43172c3524195832a00b2447c36902f521d63c883690df5116e22d88748d63066435847158e2a1c642d8487d835a21f2015c01900560492415c015111d1d662f186bd0b61000e2b7856b0005155672681ab105621742aa460d903a0f0a22cc03d0eb23932048c56f0ad6024430684589d3f15bc2b58569179d216672988591cad3a1e00f81249cc315bc2b685691791000e40f879b1052203c2298003200d39362b7856b1c99395e2b585690e4e154a729c56f0ad6180c22843c38ade15b41e14e51909a145a726c08708a538ee2b5856d01b2128242cc81b10b138ce02b84189c5f1e4c1f247ad840e1eb2713c3d30d761de21a5c1fd00ee0d2a70ec6c10a0d384e1fe84ad21210dee1bd912c96b717148cd467583fa01dc5ad40c9858e1d4406482388ce319d433887789c23179c11c4d738efa1c1c1ba8fc50e6519ae33586690ef1085e1cb82169ae335cc6b881f08d6f1adc35a85b09c1b1e541b390809c131ab428886e29c0f)) (q (ReplayFast.packedGroup 6 0x5561c480fb1252087418e831b02aa24ec1c989111c1a04842d741558d420ee43d0802a819f087433e80cf07120c741a280cf071219f410e832306ce0d941ad80f7124e23d4094893901f624a4010821b0032234c03f807702aa1ef43f8864522b60dbc11e8e3082ab07f403b8154819f033c488867d043a0ec419181211259033e33e821d036a24ec14a88f507660c74191834506b603dc493812911ea03ec49480210032234c03f8077187e033a19bc939126a16942fb8f28852b06d43d0893a836b19f407d8929043a06d419b88f503ea1acc07b8367063a0ebc48e81b30a8e1f3445a829512691ace33e83670c0f08741904337896e06d214ac77f0d6506d633e821d125a056447a811b06ca0c820acc15903671544499415983ea24e43be80fb1252087410c835902b20ebc48e81b50366249c59c835b125e0c840958d10836703ec49489390efa07d40ac83af123a06d40d98336836b1c1c0c187bd0f7e1fe43e4889706ea06d414a8734866f424c49941d783ea2d342a341b380ee234a0acc359043a0c741918159126503ee10e821b073a03e61c081d918360e0a041c12903ea1abc3be83cb0e0a153c0c2856b0e6606cc5d888b3116a22b407d80f90fe6228440181d710e619148ad86df205a42dc04186070cce17d411442179eca3cb41208e6882b315440fd80f704360c4c0ac886d0f8a24ac19b88090f9a151c10b8929217224c23e2c1fb06ce0d9449c8d1311e905660fd880b0f8a2214495835b06ce0d94493893911ea04a4289815890e307ec2a8857a88131d943ae839d08120e123ffc78710e11fa61dd83248dc31abc09487c10fe622840ac86450dc203dc8b744ff8bce41c222bce0908ae13fa3eac76d0ebe1bda3e3c1fb03f207dc505470ba0261c0e17690448df341346ba46b985560dea358c7910df119d63ca83af07c9191e3b3874a8bb30e841e245ad88fa1d222d4c7650e95168e41c919c8b370e9417d831a8aef0d541ec435786ae22122a3c3932111148673683d11c8113ee05b8b94894f046c1b2831a88e71e9488d440d85320f421fec151080d0fe602185c71a0611ca122c251048a3bb2137c0e106de0be43f4826e87db15b42b584a6864f0ebc1f442b78f02191a0f3c79507c906c62df88a8803706c40f3801b056d0b9e544823d19910ade47682d711a9079e0d882eb11d906c617482ed05aa006c49b40cda01a401a014c7650eb61bea011c7650e91006e46f801b019a00a41f681b116360fb41d88e0d02860c9c01185a307f20ff482e90990d720d143ae823920c2142433a82ed10fe26620d8c3ed036206041768908836323cc48d8ffb05ce243a014c0cd11be006c1f6802907f20ff40d88d0b06b60bb448d89871c1a420403b812b13321dec288835921b626420d8c2ed128100a646f80cd0052244c47b818187620d9482e402991be033400d83ed163600a446f412f866a08e2066c8df00360fb42a4857703ce04bc06690e507f20ff40c08969129e250c4ca80bd0792060c685898913361e2c0d8418183020ebc85383930e0e07dc6f987b91a66187c43182670f920adc1fdc0a710a1060687290aa819b04bc0f390e507da07dc2a480230b460fec1fe8327079604a41d784fb019a25144a5856f017a1ee443087a5030206144a485470eb61d9c1f482391ff9033609483cb03ee15240c183930a4225943c0840d1fd20334323440d8a26143c4b3895f081a2582290c393030604a41e581f70ade02f439787a503ae22dc3e387fd10a20dd40538267056e187c5ba877f0f02264227dc1f712d2253c4ca856f017a060c397886d2162266a097c1e707da04bc05e8ffb11f504be27d81e721ca0fb40fb8549025e3fec48688f711f21c1c1c98183075e0d6c1f2890512121d7468f90b0825f13ec872812f03063fec47c44fb8ad215bc4b2412f825e21b47fd890d0f722412097c3cb064e43940fb85ad0046166c2d485a307f20ff43ff87d5024e04bc11c85211ff623e427d83750a12099c3b682c68a432434290898883cf079c2ec83ec873304ac28790da83cf0fb42a482e701520fec1fe899b0732079c4c686b1129a26443838df3051a34ca0f3c1f7030a06d43e4886303ce26422bbc8df003615dc1f683f70f26008c2d183b306b60fa411c81dd118e0b2a2ecc2ed124915de46f900b21ca006c1f685490abe257c4bc8947017a0f240c1897f1e7624f43c5896f1fd10fb647488ed07da232c0fd88e10a9219043c5857d10c621a444b857711de1e542ec88d10e16236438183891bc11c0e1fe83fb0d62239c89e87028e171e2c2a4838f0d661c0e478855f11c51ace3118b748bb31e54470856f07f20ff487288d90792176443d86a7075e42841f488d703b61acc28488e48aef1e2c2a483ed119607ec470857d10d219042b783f907fa15dc46c83c905c223442ec887b0d5e1ab446b8d0b11c917661fd83fd0e061c1c38588f111ce1e4c1db8cb90a8d15de87282e111a110260ec83e687db23842b7854907f60ff401488d70796383447787870d5e23b432083ed10c221cc3818fe511ce1c142b188f087db1e1c51d85771192143429088e48053082c1f6401b803600a483488e2805333c447788ed0bee23bc01488e287ef0ecc717402991da1e1447086410ade0fdc1fc83fd11d200a42728b910cfa01d420488e51a16) (ReplayFast.packedGroup 6 0x15243b487610ae20a3c4a8874b0c720b8c5768abf05ca0ecc6c842e383120a3c4a886390ae20b8c2a68b2717c615c446142e38ed21d842a48189051e25443a5863917d22ca41d982e5173d0a3e0c48571051e435c575428f8ae215442a78be0831306241d8828f0ae214b429b8b9d05c62862296c18907620efc147852d144114de0c483b1051e152c50d82e3173d12e60f681e10dda41cc223817488db01ec01643c58ae615c406a84b908250e9e37d88c8851f06242b8828f07762c9a147c189051e0e9c1dd8b2e874f0efc0c4428f8312152c1dd8b28839f35642788d54831315240f081e90ae2074405b88d7051e0624597854b164d06260f4854903c207440e780b711ae0a3c41283a708da152c5108bc5017a08143b08189078a14b61718ba4831307a48528a9d0256409c0f081cf01ee1da42b383450a6e23441c287531706062452d446d8ed21d840f4857117ce0e541c88b9d11b62dea1d3d1a50ae2363423484811b1636542968be7164e188c5f1428f83d215240f081d1016e15c42368b29074e11a41478d8a874f235c2368bed0a9207840f481cf0ed20e541c888df0a5a17645be861d074d237e3b4876103d215c45d78b8911b74204184838488db235c2a481e103d2073c8d281d1016e363446d8469090211b43968b3f054a33a246dc7610ae22cdc60383950e562ebc6f7831721012366393872b1b2917660f4854903c2074405b8b29039e1d846c5872b07220e546f18b7d173e0c5c2ec48d78a9207840f481d10ed21d84240874c851f14b45f0426f851e09ba46ac7690ec22ef2469c12121350fe66768da71ab637941fc8dd491a304ac8c0452f89de1254272405580aa015c29748cd84aa232e1308c32911f35141438cec8e1b197432f8da3147e354220fc4bd0cda1c343a544098e6221ea110c35b0812107c19f875b0441064e03d807d02e2058c0c9802c8d37005400e809f00fe05c46cf458d808a41e22afc11b111d12c634d868f0b610a461488a910a1a2a2a148c50f05210b662af88c883830aac0e086f285a3036425142118b8e010c62d41b5816e0842015c1b5019e00ac16c80cf05a21634466402b805606d2167c40b091506d64758021019e06d416783af1241043e258810f09cd23260458a8e80d701bc03548c78bfa17ec2d848c58f262f0245bc22520de179c08348b586220cfa459c1e107d1208e000800d0205106e411841a86ff1c541bf819a9163179c10c85cb0dd63f7c335861b0b61006e00d9036915b006c7f948a980362c4243dc01b2245065e00d81968e2b006c38a475980361d620cac01b0329072e00d81ca90eb006c6fc4845803643fa401c01b19a91ade00d86b68fe3006c86947c58036350a3dfc01b10891e3e00d915e823f006c08f477f8036405a398c01b20b11c3e00d8fd88dc3006c45846b9803640e2359c01b0e1d04e600d81388cc3006c7e5460780363f32016c01b005916c600d85b08b4b16947e045af80360f543078c25210516ae16082b5160d169614c829b1d6d167632f8b5a8b1b00841d788da894f16fc7da42f583f60bd2179c59905e50ade0fd82b687971e1c59e43b980ea16321dbc78f1a1d0dbe1038874867b025c35c433b80360af4067909080b315ac02c433787962942193c34d16450bd63c08b7685e7168449f42db855629fa14ac1f51a250a2e2898a3b04d70d443708864836b06d44aa4021836a00844aa4269832215648614229867a0cec3ae822183b60f9a015c2db019d008601082190056169439041d7841643ea010c0210032075c03f421f82561e041ac86ad130245543958c9e83af0dac0eb402b9c1a00aa0ebc21d06ca1e842538ecc805708741b3836b06360c7434e802a819f06d44aa80cf0452087c11081d705be24820ebc0cf0432086c0eb82c484530bb410f42218432086c828421f836a236c10f88cd05c223aa10fc0cf0432086c88682c50ebe075e0ee8326836b0ba417588ea8367216c20041599eba3e4c1218f1882ab25dc48a854d12e503ee747828b1df1033e067892b126a0bbc46940cf82b22474067893b076e086c31c82b2819f05540ac891d036624441da89350efe033c07d89290e0e075c39888b3044223d446981fd036a08a44938e0d12721b84289893283af086c30f80b7057106ce0ac891d075e06ca0dac229124e08841a688f4836703ec494870702b224740aa821b0566234c30f89330cc224d20acc22111ea08a4493812902aa033c07d8929118a08641a68159043e06d41d98e0d1276244413582690c0e2d7407b81b303ad09ae0678f1b04d31a74496421f86ce05660aa8159066e05640aa821904360a1c11e8f50836b087410c821b1e1a3dfc7ba81b51ea505660ac8315043d056611088f502aa0ecc1d8893b02b22442114c35b043a086419e833b0eba3a92110c21d043208847148926844312dc7fd83650452244407d89290f4224ec3838939126a1e140aa80cf0b3a16ac10c891d0c76188c39888ad0ff21f441108ef306523c62110c15512720d9449a8785019e03ec49487a112761c1c48e86230e6222b43fc82210453087408983b10635088648e80fb125224441438374843f08642d28ab2836b09ac13482f505e6088410f822882ab05541b288f506ce24e407d8929043a008410d801911a601fc49a85a500ee17dc72a836f1cb1))))) (q (q (q (ReplayFast.packedGroup 6 0x9e60128280848b26bc4d5850d1365069613c8386831333a427880dc82df1c0411c41038206020412a816f19b2040c12f8080830f172412090871a1905560aa8041006e30b20aaccad00663112081c441020505266748b491931040e21781550292102c2a485730ae213a408183c102de07b43b7833f19c608fc12b8d1909fe31220aac1030782052420585490ae615c40d080d5003e05546cd8cb1048a37020aac57308e1040e1e08149081605bc2a481ed0ae607843b78571030e28fc19f818902f2068400f810302aa32b46a88151034a0ca47088d1682ab040c2b98149081615242b88189034203541e08155048a32620d2c57314ce0d1c0d28a6a848b05440e7c0412395055608185730292102c2a485710312068406a81ed02de1dbc0c38a3f067e0f042e3823f04ae0ff464e84ff1859040e2b98149081615242b88189034203540b781ed0ede061c51f833f0782369c65e8041080620643dd810302aa13fc1224189830e12542d0876f02de1d842c886a2830f0f040a4840b031205bc2a481ed0ede15c427281cf030e33b46928da70432179c1fa82930b621184337801d067e08e2149c61d1a8a18541498dfc87eb05242a484e509ce0c441fc41878292152420584e709ca05bc0f6876f116a05242a4840b09ce13941e081cf07ea0c4427f849b19d2337c6698c3308d600dc0c3449b8936095c628449b8936095c622449b9936203c41c846b04ae30ea1fac149081634846678d170622326c684880f107211aa0e7c1490816073c24d860b07e9126e11f8cec839f05242a484e509ce1e6c40781cf1b4e326c67641cf8f36203c410883f0622104424d81cf1aa2356420084030b0a0014251449b904220fc23583f5847e33a21e0c16f03de07b40f081e91ae2126c2978d4b0a6e34341fa83c11add0fd60b783f50b2212542d0876f0ec21a8e37d81890bfd14de0b7852f1a9607b43b7833f09360fd40a4840b1ace07a40f781e11ae206243b084ff187a00dc201880f107211ac6b785910df6421a297c3f50292102c2a485730ae213a68ab831109c9126e0b7842f1ad511c62f2842487eb05bc0a4840b1ace329c40688190f7615242b9857103420354020844502de07a40f781ed03c235c42968102878313c4305876b23390d1e0b781490ec21dbc65a415583de07b40f081e902a906262e581490a9216642e6852e82df0d1c0b786c9031208940a4854908160f0427781070d46421a1e0c14908161b240c4854901ee0c5c189852f08e2166484383f482df0d1c38f816f0d9205242a487610ede1b1c34e86f70816325c2fe852f0626196c2d38471090218ec1428536868f1b240a48549068e0c541898c96868f06241128149068e03dc3a64347829206241a3849b09d215d21a3c7630a92052446a816f0d921da40f48571062e046c0908309148a0e1456a83470eee1dcc6ff8da71ab6363c1e047778ec222ca3b9c57315a2143c57d838b17591d8e0b78763062e0c246cb8d4d0b8a0f0444c881717160d1c6c24763831208940a4874d8936041c274c6a30d3a421a24dc6c9029215242b9857109d20c8a0b7c14902de102c66f44718a92236424d416f82de1b240a4854907fe13bc297865b1a02170c200881511121a24395831319b505be0a4854908161d3466f859108e2326406a816e8ea703f4836474d8d92062411281490a92139408387478b961bbc843474181ae06ac7eb46c9888611044668080818b0104062416f8082203440c87bb062a05bc082460b89e23e1a0abc61702ad14de1e88db518fa12e601d8b5a8313062422284b9186608f461b44b9848e094c66743c18b8a0f0221ec11100590f1632e865f078a33a2214c42f19c50f9e344858b1fa50f1651f8cd2831306243b14347881605221a0c9c91382152c4e142e58a4614941b642e381ae3582147c52509dd05261718149020e0626124808082ab35c462a814d1979052617181ed03c2111417281490dde0c2c18b8155088205da0aac15505c646842b9852b1192119c1fc414985c60a3c34b857103121d840f0828f05c60b943a083e71b220524112876f03da0d042228347187a090466c434786aa0d1a172c44502920894171828f0a921da40f687610ede1d3417283410d2e0c641d983c520fe22ec61e42e5862a0b8a0a4c445029230dc17185cb05ca421a0a4c2e3051e1a5c0a482e30b96421c6868257199d0f1617181ef03da15cc0f081e920fe12e421e88c9197a05346b8414985c61bbc14787690ec2152418a874d062e1ddc82d88b7193a333c01f842902920f12214c03308520f1617185cb0dde0c2c1e2815502061edc40a8403210e345a214c2e30dde0c2c0aa91a10ae6050c29583f91b4e33b430e888f07a1055617181ef03da07840f485d302aa10a421c8177087a176429b8c55197a05346b886ef19da09048438d248bb3020412781068a6f15cc46486ef0a5a329c0a98c2c8a5b053c0a88c3c887b0624539424f844a1b241278c3288530b8c14785490ed21d8418c84790e990556171843d0876041c11281550c16357a0aac2e308521dcc21d876f020e08942f785d3051e15c40c481550a921da43b0852d0e9a18c434885b08a5b0b8c21e81e103da0b94839831502e90b961718697051d09be333826e85c71d843b48549051e0b8c3a3428f83120a3c4a842e38312) (q (ReplayFast.packedGroup 6 0x1b5c26f8d5d19bd00ce0438c3319da040c00880f7015600cc2028a3f09123402019cc3300aa021c67681530156337c01980f719d2052406c90a304961ecc2c28189090d02ae6198033010e33b402a8153068a07b40f0817d020600442b983a719d210cc3d987b50f3620e43d3884b0496036c0c48d0109ba2a4a045c3c514d1021e46581c680ab0694045805519be10ec465808080ab0694619808b030e015436386f11a020f146ae4055834a30cc045818707fa31b40e380ab19320ffc1f780311832040c008857300aa16e40aa8143029614ac26a84c1200e3404674880f103220541e280d9103620e43dd888914d20b442528689020a021436781850e0a334430e8ce7010e1e642c7821308aa13e406e41a581160a8c0d241ef8206119400841a58206004421483fd081a30a20aac1030022337c2dc90a319d2101451f8d01179a334a055c10301560042045c08b18aa094c676408b830e06940458c6702aa07bc37785d883df07b42b981e11a922322045c155186607b42b981e103de30b40bb803f01162af4108865f0cba0fd2108cc3305c22d6a0f7cc330b8a19f40aa8103002204b4628865d03de1a1c44d87e3042230cc0818011090a120c6148ff718c508466198c4500860fe20f7c103002204b4628865d0cfa30cc3b487610ae615c404583130226159438f87490422120c62241559866040c00881550b8a102c622804322d60f4440788150fda22240f7812d18a219746ab83130612310461d839108e907be619867d08163114021916b102a222440787ed1032305461684eb09320fd432f8bcd07f201643e141558206004463384e109ba30b462281551866040c0088c67080a314406c916b07a2203c40c87ed0f7604140818011080a314418a830b188230ec1c7866705f106960c381a503de08ac08180110ed207b43b0857303c215c4464817702260c4c18b85651a02096c12087490c6a02048438d368457061c0f7810300220d1c1158313062e137c6cb8d011b6a0a5c1e8422b834a0f0408180110ed215cc0f4822b154a053c64c8ccb0d420c5418584dd180232a41c28cad08e62e1a115c1a50782040c008832902aa08ac6808c9919be1014185814f052508ae3b481e90456053c2878ccb195a1a8418a830b07a23044654838507222e3a115c10300221da40f482e3080a1a8418a830b157611c41c2822b14f10ca6081832900210d1e0c381ef0206004422b83470653131c26e8def1a0213c41944347830e07bc22b8511068e0f042868103002205542358d011932337c202830b0527104c67481890292101c3d985b90f360a4c040446b820600443b481e905c61014350831506162ad4238838514ea08ae1c8824107a208aa1a3c103002204b418b8def1a0213c41a344578782040c00887690ae607a42358aa1029e12541898309062e137c0908d97070a34046da8af508ae2e1224ac10300221da42b981e91932332c3508315061613745fe8ca9070a32b45c2847387220f42235c51308160f04081801108d605542398d01080a0c2c674814919a6168c3d94473820600443b487610ae607840f482e3080a1a8418a830b154e0e145388471071a0fa453e44719b0a363465485c721450b8e6da8ccb09d6171c2038a3f05c511ae3b4857303d20c4c18483170242365c1c28d011b6a290c5388457871e0f421e0c1ed03c233da115cda309e212720f7c67d030e040c00887690ec215c41e0831303de044c08d85ad0ac907be0c383c106120c4c07b81ef034a040c00885731192137c090825308e2334c66f8cdb01c200dc6e4903b0b86203c40a86d30da21fb441c888905f211ac8ce822b08ae143452343c188e619f40d281ed0ae607840bb83c0891312246694473820600442b981a503da078409681771192131c23982530913326466f814f179911ce51f825319a5093e2cc85fe83df0694081801103da15cc0f085710b0a196c1e2865f0cba11cc0bb84891192053c12081ef097e131c06a84070e1907be6ac8d21060e0cbc3b081e107d20db20d2c7690ec207a43b7835f049e19f40f786f70cb60f1432f865d0bf6090424a8d591a4208741838d2b0b12231c00f81a5060912562b98571147e12fc6bd8d08891315cc2b8853288e7040c008812d06123562127c24f0dde094c680424f8ec21dbc04086f7049e00220f7c6c70ec21dbc33e86f7086e07ba238c103002233a40968c9883df35741298cde830f061c61e8cd908e614b423881e903de07b40f084411ae111ce23984891acd0e9e08180110ec215cc3b78405098e0e9a244c25b18b111ce08180110b8e428c6b78405147e36045e68d4a830f336461e81ef03da07840f48ca7030e0a8c6b8447184b60202151c25b038f110404041878206004466c81ed0ec215cc0f0876f0a1605f40c388c90df6071c6b183871ace040c00883d105460a9463c84891afd061e0f681e10a1605f40818011025a35bc66c8c3d0ec215cc3b784e109be360437d8d670cba0f44108825b0102061c6bf86230e8910a623b8c4487fb040c23f8010818b035c06243f9988a40ec63343f58ae615c461d915718a10f060a288c8870f040c23b8010868f319c194c241092d055e20588c881bf173c0ab40db98321974081856701ba062402b90570946106428b80790da2036c06f80bd040a11ca149c60b0851) (ReplayFast.packedGroup 6 0xa1407680450de60b340108065057e0b0407dc045050a22fc03f820b031103b606e80ed053a0a5c2228e1701ba03b414e80fb048e3a2207dc28501ba227414b85c901f6185c31d82cd07aa0b042f381ed070d0a5e06e80ed053a3a5c14b82611c2d064e1ea8192852f03b414e8b4b0872110c21880dd01da0a7474b889d050a097c746847d0af23a040e98e95035a22420c9c5cf115a0e3c31d40ed832603740768ee5088a19620c9c0dd11fa03b606e80fb059a0b0444e861707aa0a1407685c90bce07b41c3863a81db03740768e3704c23ca2076c0dd113a03b423c8f1c81db0374794828501ba03ec44e82cd057e0f5412f8f0d034a069c2188f1f05c20b7c747803d0b72008422181931e4a401c408879d14f608ea06ec29b052e0a1c1bb8f7b05323aac166828501ba08f47b140dd812e008415f82c11cce0114032908300fe08240c4406d812e03740de806d01d90e46349832481171adc045438f8e7604521c3c8bf20b602ac717437789020a6414b8377088a094c70c4377852e0a6412a8ea886af2d442898a5c81f703ec144829d1d150d1e0b88163028d0cde04d81a4866b039c016432983ca07ac07a40b9805602e43309004863f1ce408142f98e2a14fa0cbc6070a05028642685148067065c019409d8142027408242e38e5a18aa16cc11b063d0b4638a8544854743048ab4293860e0aea148c1dd21a9092e1e9813500a909060848117067508ae3ac8aae84430bec1ce8220833f12a422d40c184a6095473f408580da01a402a405b8b8600f432f83f101ae3fbc5e6822b101e20540fa903b033e1fb444480c105f21a2409487070efa1cd44218897010a016c3e9423b8b72176c17085f88457217c82586dc842b1c4c1d1874a84271a4c45642118a261e1c55b8fdb2125056e1e783350666056c0f8c09f00a907be38383931d6907b62e486e11bcd07a621884430a0d01ae03581e902a6053c75e41e99c6a0544710406b9a8e38fa003c00700d50786003858c838f001c4584193800e064a0d2c0070d35062600385ae830f001c8074185800e18420adc0072061055600386e68297001c7b64149800e2f720a3c007113d04b60038670822b001c3354107800e389a082c0071fe1040e003866281fb001c33940ed800e1dfa071c00701d903760038ffe81b7001c83740d9800e20c2055c0072069022e00386b8810f001c7ef4081800e038a02cc0070ef1015600381f080671adc37d4011800e086439b873b0c6241bc2d8400986ee0bec08a4007801200cc3648445010201646f28007002213dc083401180aa37fa003c1030022001c23f8c8a80ab01542dc882f103220543dd88890115016601980090d9211140408c2300aa01d408180110ae615c424c8405025a28fc6ff8cbd1ab6010441780870cbe203c40c881514d21fb43dd88890daa0164060885f22a204a40fa8bf5198a056a045c055008203dc1ff8103002215c424c8fed1aae13ac227408780aa040c0088405147e37fc5e68d5a801300cc2228103002211fc043800909e2040c008808b0aea001c0968c8681170154043800909e202ac04082551a021b4c04540ab8102040c0088405020e090c6744087810e00cc218823b010100260558009010e02040f7825519cd02ae28587610ae61dbc0558bbf0d3a1bec1b38bcb05d62e5a055c5730a1607b40f080ab177e284c08d817906ca0ba45cb4009820600442b985670ae2123c24680d90012232416c856101b604143c0814701ba1ee4430886d0ff205245528a9f0e0a03f40f685730ede0cfc17882fb0fa229c20a4c1fb03da15cc2b3876f0ae2144c5fb81850e5e2d9c19f82f105f61f445c3414795f2144c52141059802144c55340dd868a15cc2b385710f021ee4430886d1016221406e8aa5153e29f4382835b01fb105453140dd83f615cc2b385710a262fdc5d5818506b61cbc5b340db820607b42b985670ede15c45fd8aa117ea2ff457a87050efa06140fa833716c6036c19f834506b62e9c1e38357072e1c6c40286cb10e5036e0fa85730ae22fd40c281030ace0bc417d8b85079231d43e881470ff501761cb87ac8013050c02a84110a160ffc0198445010203f42dc8401101e206440a879b0f7621347c3841d0a32002402e882309e61b4c2bc8cca81b3142c08280d90a1600cc3b085730ede03745498bd90402036c2b98bd9020600443b481e103d215c433e86970aca2f7c706917d0f021c145cd8863112e1ccc1c48395071a2c945bc80b71d460eaa06ec0330ec21dbc06e41058a1600cc3b085730ede15c45eb80dd8d3a036a06cc103002207b40f0876f0ae21fbc10a83690aca044c0bc40ab8ae603645e44055870e01543648da680ab015428580330ec21dbc05580db888a1bda055c033088a02aa06cc573052102ae02a8db50e1a02042db86d30d0e224c3ce8753015601546da80810da615cc1768626815701546da86d30156142c0f681e1023605e41b28a0e815701542858db50e1a1d842b9876f010e020437b85b70da61a1c449879d1f7e0bb43a940558066111402a4087888a00ca02ac3870102041c1218cde806700cc1288054806701541a28103002207b40f08c33010e05f467681530066326405584e11e7502ae0198c99010e30cc6768055068a07b40f0817d020600443b085730ede1bec68088c9078a))) (q (q (ReplayFast.packedGroup 6 0x144c429404d8cc200b40408178804f19dc18e4009850a01b40048027117e0c7c1b380d1050a01b40048027063e22fc1668795203a07743a883b300990346142806d0012009c45f85c907660342063c39d034d02e609481df22b5027e02290410825009e0048441018e22fc1b2802701723ac414280c7117e12dc42a806d081a112a013c28500da002406388bf096e3aec05c88a7013e009c166802b06ca083480e817b02f21f6c03e8131026a041205cc009018e22fc25b8ebb050a009c10682cd00da183c24880b9088e0d9408381751f860b2a05cc60f0922083405c8361029a05dc02284ff05b60b1a0a6c1eb0c5e0b2a04fc09f1205041e2238290817302e4022817a818f22fc0838367018d0416708887a818f002422088bf020e1e5480e81dd00120b34063844b065600ac758815302a2387c0828a4d20fa17f42fd80330c960b2a083c0090882031c1428eb1065621542898285020d031e063814d06ce22fa0a6c2cd07aa031c142800900da22fc3ca901d03ba0cac0c484910826056c0a681ed073a09ea0c4c06d018e0b3445f8795203a0cac0ee83d5003a025c44681c105920c3484f415b80da0b3419583d5050a12442098188818f0a14004806d004e22fc1e782cd018e0f740dd82c702b60d6c70840c7850a01b401382cd0c1e124400480c7088e06ec0a6832a8377002420e88be818f0a14013806d082a22fc1e783dd03760b343078491065610a406387cf029e0a72214c009083b3aec1428aa900d91056142802700da0b341ea860f0922104c0c4832a882721ac0dd440d86321b5c2d24407885e141a202c9b5133a26bc69989a4872b04541ca431f9df61cf441683cf063d0fae2568502863f0c7c77d43c784a6091c777431f863e416a0e0c009053a07040a68151088e1f3a19ec7870efa303a14dc5c30b8e2c3c7a741ed867a025c5558154831301ac14d818903d9053606381c1029a0a72044c0890aa2152c57f43a18eda1d7c37d429f8d6e1bda143c55115b109960c2863a83c32254276400980120b320e0c1c11ef20a1c78c41c1853609920ddc045150e07820adc013150e0212063cb01053625b2004c8bf07420a1400488bf018e070401340c7801206ec45f80c7050a01b414f88a6818f0a1400481bb117e1d440ee80c907d621540638079057a033c03683b106b6406480e8af30eba1e3c03e815a87430ecc03641bb83760f1c45f41bb850a01b40dd8009117e12dc0138751018e07ac1d088a709221f7a1d0c06d050a03243c9873905c30f54163875100d20a22064cdeb009a032216fc069047106ee00488bf0376070615e80cf22d2077416287510bd2192c2588b1e837700241428027058e215411282df05c20a32004c8bf00da0ec4004410785c22c5a004c285020e06ec45f84b7004e40640048855106e0d9422586db03810cae16f82e1136106ee03681bb076222fa03cc01d00f106ee0dd8107117e00241d0836706550e860dd8009106e01b41d085a5062a097c22543a1850a00240dd8855106e041c36981c188863ac20ddc107050a025c841415b85be0b8455641078012041c70f800904c220da083c8bf00da0cf40dd815b0f2a0fac1b184b5020d056e0ad82bf0e41056e14288bf004e06ec03682cb0e120f740ad41bb8e4201b445f83d5050a0afc0dd80130472167c55441bb8de607041d081bb09b201542cf8a608203010408043fd89621f521fcc0650c790fd68a590488513036c11c41a590e20c9c4324009850a01b414483d5117e0ecc1ce81a7002a0074063900105820fd40d2807f041a092c6f5800887eb01b445f83b3050a0e740d380c72002007403683b3050a37ac11c83c786b61c22199c20f06da0ccc02a4079802601e21e2cfaf0d8216c21e0c4210bdd0eae23e84ee875328642a58a20874f08044d34395825a13b21c7c5230df906260c48e2d02a239e21c3cbeb17e6154457743799352287c2898a1a86ef1b0c35f85b08657112c03682f708861bf47588319020a054479d42a1938e28045188d3314710a7e1d89018848b31cc122429d86561e8a0c9c47f09dd041627e8e8105423b2a004c00907521cf41ea8289057e069c082802502962302004c2bd019e0f5430b8289057e03440c981050b320c840048305004a069a13ec27d058d0a6630b85b0852f110c64b40f581ea0cea146c9f713621f74517428986f2027c0d3423b87c60f940ee90f683db3b5c731814f1f1d06c607d87650d6104be2f5812e8117022c31d418982a6053476f40fd844a02fc07e8339030a16c207dc69701db1e443a440dd8e4e3cb203cc01f10e901b6036807901f60374076829f1c6e091c77240ed9c8a091c7794079890203b2036c0ed08f603ec07680dd059a0f54142848103120a2414f8eff1c8a3ccc15f803700da3b2c0d88403088210bc40c8f411e6e1ea40a7805705be01e20d8c2611e9501b604b806d221d0626076847f08d2120407d80dd1c6e3cac78e8f211e4e180c0d88813110209847948441085e3c9478f805705be0b3406e828d1df20afc2df80ed07aa0a1425382e1162e053c31285511d7e01b444840fb83120a7c14480ed01ba0b340108285088a10e421884811e9617047998eff1e6e1004408879d04761b1c0139009012e011443a801f050a1bcc15f80fa8313037422280ed09023cac1468ef911fa) (ReplayFast.packedGroup 6 0xbec1ad83af073a09b41fc8333088609b442a83df0012107403a812f06f603644c7842b08e30bb42fb899f13b208444e6412f88860bfc1638751025e41c40f585a103d233043fb43339d7613fc48b42fb88620bfc20e802b062a0044507836d105a1be41dd83bd056a09d422284430baa1a0c3cb83770906263c1b683d50b5608bc15f805906fe0cca17cc2ff083a01fc43a876d1455093e2d0824e852f066c25782f88023004417d844505ee0a5c33a870a85f700441b382fb08971a7438543c785a61cc41c8c41d05fe21d416942fb88860bea1c6c2eb14150bee17d804700220d9c20e82ff05a621d422287d485f700441b382150e150a7e3c8829e853b2b3c578838d15ad0a5e0088443088a20b41b391691da21bf40ee8deb0fca1a3c238410786ce20b206fc5990c75020e7d183d11e79004622280110106037c1d7902b07ee041c83b8296846f36e45b441078862004404180df075e0f943af875d05fe107401582b1046e185c192831b0722173c2d881070bde2b342cd918c852f0c9427a831a820f439411d8107060908de06f8011075e020c1f181d907ca1d7c3ae82ff083a00ac023907d00fe11ac0338acd0bde317c45440df8022020c1fb8efb01be002452784430929037e008808307ee37ac17f841d0fca09b443a8047046e085416380df047508de2188467088611f420582ff005641f40329071046e085427386830b9e1a4c10984bf03ca0b4210fc21f05ae0bb44f7421f946e0b545aa421588fa0a5a063ca4916162bdc10f8b02810700441ad807505f6085422284430106112c31c863708621074063835b05fe00ac872848d053a22a41e388c9131d0f1e35e86d90a02011c61a83c6891b41c46b685a10d4a128a041c443088a00441ad80750106112e8c68405884a0d5c4c740838022107417d80c708ce11e4221844508fa085413390e51a3618e4218835b0056020c14e898f11522ffc24b4083880a10c4004834520fa019409781e10cfa0c2c041848f04aa17d47498f2f1d8a3cf43a08f06880b0a841768b928107002422585f705da12342028c7307e6144c8a589fd13ea270c5148a330726020a225c745229612945c68c0f1606300c2a7844a894b144c55c8a771a662922251d0e510ea0c140238322884b109416b82ed13d910965a982d514690d5e1ab82d705da27a44f0915113410d5e53d82d506ad0a7632685ef0eba419210ac41d018e185c1ad82ff2272069c136842509460a7477d844304290a7620e80c70f260a74832421588fa0852251c5cf0616246431d42158012085464b8deb149e41c44c7449d8e620b2a212c047061221d43af876710ad031e1d780c685f700441ad82fb0fca09b4064875107661e4c881429d8f26107406c829d0f260ebc17f83cf20fa46346b680d921ca052c39b832285f70ebc1584141a26e1efa008c4430021041e11781408023111400840db845e16c2008c0db020e0bec29a8ab305fe41f48c6907106360c942ca859f0b420c1400889590c750bee55983d3083a00ac83e8d89084a0c6c2e7801105f60ce43cb81850b6218ec1178acc81b700ac0838431105a0b4c37c8a0f077a18cc31b82ad074a1e5c24a84830e162ffc454845b0bd6036c8a5871c892b3f3c5f2448396ae0bb46394107888a041a214c5f715d90bfe00b9074820f0db441684a3020e0bfc18b82b10c721e5c31c82d3131e173c01083d31ada10a408a42ff89460084416863306da18dc1bb841d090612746c482fb05fe2b342d8864d086217ba083c82d06da041c25182b10c7200842e78617092e1a0c7f588b91869050615f8470820f128c41686330c6e00841b683770906041c6c4832302820bfc24a88c8894720b41b68315060e0c4c3198637093b00ac1bb8a2b00fe012423e849b89de1c2a24bc74505da091224ac32305fa3302215ca531681041e21581068923180c0dd4483a0fa120a247cf3f07a23e92246cfa107a23ce2244c889055d121e1d7836c89071074023807f07060c24515447580120f42008c635002111ce28788d0803700ac00d4471805622b20e5c02103950c7e3ae831e821f1564087446ba21a21ea179c5a705e5116e015870e86071c5c181433d8f0a0cf222bc1fb203d067e38c819e842b1e4c10a40db844a036a10fc50d043d11563c2875682830504341444f8f0a1882225c3931ae510ce642878e84db002413644299b120afc1178212884b0bfc18d441d802a410220ac89509d5104e1ae90ca881b290473b4383990a1fc207dc3bd01f503be077805486070c0c1c141e183c20c8a1f5c6070a090f7627380e303410f1e44a8322878b094c7a243c1878a016217ac39305e90d861958e35048e3b8a195c23d04a60944724431f84321d941bb80d8853f1adc14f873700b10b6e73a82531e790b361e38e4f047a3902154c26104aa38fa14ec713034d0a4672e827b84a63c4a0f6c71100b10476086811d0059077e71b83d11cc906260c48f0d1dca093479441898312096411f8f608383045c084802c837716fc6de862881b702fc06d41899ea6090c7c241779cbe3e4412d8f14822b045435241758b720aa4200415b80823a0209dc13b07d5055e5ff85b10d820f020a8cf551e1e090c7c44135849a09647734131847e3dca037c06f026e1092083c68302ad04162ca85a10d490346211802c80db)) (q (ReplayFast.packedGroup 6 0x27944fa40d389d214840698e9504aa3aca274c2a1051a17dc26fc3c51cf5137616a8ac889b30bb416a8b50899727a416b8a2e8983270c4ce83cb13750e5613082551c710b9601b80411c410236169808d05ca0b0439042e585a613042168639011a185c10d83d504e618dc23e870b05ca148c89b83770f2e0e441ca88a901b217ba1fec1df07fa034c1e88e8e89830b4c046827308920ab43858721043640a438085ed057e0e441098322837306e4201408d8902023438543aba0d646642d082d085bb2b4c7d882ed1379023604683150561023615883bb07561494291851b06260e24285861f08fa13b424c8a3d068a283c37c8b2d011a056e0ad903e811b0b742bf808d08aa2ea2255d085095622a207ac2c503ca07ac07a44bd858e0b4a1d5c70b05622dc418a83aa89770b1c22d82c50eda1d9c19d80e718990d8619d8750835f06bc3958360896b3ca479286d31e5912be6ae8f1d1f021f5c2ce40c583be03141e8825b1f3111ce257820108e628ec145845516c912be18f857f0a76115455144a7867a1e043c58c12894b1d7c32342f386120bca251d1c5064506fe3ae85a8837306fc0dc805486fb0df4721449593ea1814518413982720d0a0abc75d02ad122679383d11f2d11562fb84548807004c74341578eca1db41e0410786d20042056c15707a2041c20188190f6212247618e81015a3b1a247c7650eda1dc41e0448d8cf2423425e4489835206b474a437d87a239ba131c25704c63d1213cc61b06fa09e40a54483942215444df443d81a6381a1fece6501a63a9a0f8c66100e5026e04d81f08587005c16143a9816602bc33043619d360f447574027804e0a42195c3a914350c7e10281fb13390b8601b80431c690b3e5538ab50a1a2aea148c31d144e0c92140c0b500a1097600f83fc831f046c0bd4185826e1a0c70e82388267077485a4071905a1c24038820d02fa04cc0ea8e1104c901c60388708811743b422b4071805620b40c780710b920f3c0c283f70116324c2158264831f01c4819826480e301c409fc291027e09741484071863e01c42178e0303b645a441640719d76002452788a304ca10f42f3908700e2172c21786831fba298400e85070eba1d943b682e10502063c0908683069a12a4167426586c20cac4e5408b84ca0e8410d8617011510f62e690868857179c7db440589d613bc2ab915687fb00740cd8084827b04f483142658b961b94375869704c90fe62e585fe810f231c30c861b010d0fd640a86d301410b3e1a68e110996007425d8461059d0f4e608851117f902060408c1c878f07dc4d743978d1616143424391824610f21c6c1db21090d8e2a78a28869b3fac7e485010a0617ac530413f84a238fa038c95d046601c411a813f1c39031e06389c503fa292217fce8903523ae207dc697091a03ea06fc5a701bd0a7617f829d174a0e4c5b642ff853a0e5c1c58b828513285c4d48511143d01961de8064846f2e6c5d185111e75022e2e485fb011507a62fb8b8082af055c75681ad1d09055e0d781a91db503167478f031d7e3c740628f26813f29f42868a8480cb18e46ee4011888a110c04f801100ca19d4008836700c90046008806481df1a74277401180560044022839105a6193432583fc813f0194416841d0022420c1e787950416027c1f4406588720192075c0eb01dd019e1a68b6a80cb0a24008804500fe019403182ff083a110c0ab83af00ce0f943ae81e9092e08da033c28908860d6c008804500fe01840328067083a01d40158405131e0b2c1b1849682af01140ab42f99f363e743938f9685130a24008804500fe01945594289802201141b68481051223fc17c43638eda2aba18fc0091116002458b8a550a1e2cca062c1ab018907b63c981ec852f155c8984293a0361e4c39b8102830b1aec3ca8363213e061437d866f118d06161e986bb03090a2603f806500c600ac1b68f59078d00ee021803a837723f412a823d1ec1036e53788c881b309d406d40798d7610ca017cd1d052d0046221802f00f2111400886ff0f2a45a433a8ecf20aa03640ee82cb0fc9055e13688750fc90046008802f025f111424a401180f210c40088075204a0024451842b0d060fe442a407980f21114136802f00220ad46b68ab280f300bc222807905ee1c2a03cc0790df20d645074079888a00bc5f28445105a00ac218801105760ad4694853506660e9403c82750f2e1be450784830e161a0c207815720e20a2418f83f4805f110c0978367002200bc18a81ba805f04bc1b38011005e0c4c0ddc2bb105905d61768a0a82b70bb41c6402f825e0d9c017843f0faa01241c8410787a2016e01e815a807700ec01f8e84805f1114097810700220aec1b3833307120a4c1af86c70faa01e42e08431001201fc3858c97005e152402d8175037611d47648f4d12163c220ddcf311f0616747d541758862002432a81750b0e175c2ee85db037641c47b3417584aa05d42fc8f351e5e3c14244887880b7002402d83d104aa3ea202dcf3319f23cdc7858cfb1e9e3a6402d8eca891b1d943ad86f6825f04bc00882bb09190be617c82d2891b01d4004882d06b621541fc847196262cec52a887f13b50fe6004847086f71abc0948bf8825f04bc199c7e505f70ebc169412f860e107417f812f009221d417c848704d904be20e8313062a) (ReplayFast.packedGroup 6 0xac07886931152102c31980c903be173c18d84e701e606bc169873104e222541bb822f0282104c0088280835f0f941f1875b03b2076c2a284ab22ad062e0ef870881e303c4015818b0c6618dc0f3840b0a4a006c16c811b080a422c0d741e788f203c40c5801b230a1c2a078c1e70a4603c42e485fb0c66102c00d847d09ca305c18e40f183ce148c37e840b01e1084e12a82611c41079e0ef81e70e1507ce0ee81eb048205e20f6c2631cf6096472040338d6e148c54685fb006506be17e864e80f30d7c03c406980d206ba0e8c6c1043106fe1e781ec831b0e8c693416f843a0cd20aec21b053104b61f8841a81fb087407e40c78056084a062c5110bbd01662408479018a05741e78073002211f4063818b005605bc31a8793037e12940f683e900b2076c3599085119200245938b29157e153416d40c582ba0f3c039847d005613940f8816f0c6218d43c981bf094a07b41f4812d018a12fa0b7c0730022062c038815d1bd63bec1ad816f0e4105760c5882c818f062c416820b21321d7c23e8fbb02ba031a0c5c479002218dc00d826482bb417c0e8818d034d043659f8b370a9e2b0a062c38d0b6102e605b8c1c815b3f243904073802204341e780730a16187c015847d086a10b42208481015a1c241a2835b018a18d43c984a5037e1d2c1f486b303e607742f78225001221540ae80f701720bb4238415d864609e4063c7510fc903161ad834500121c84150815d044a215419e80c7018a062a056c481088210d400880ad0e11075e4db82ed158905760ae833d051a0c7c2bf845514920a2c565418b967e29644ef887f1629043641680c983be110c220870880e7120411883570a5604347fc835b041600ac23e8443085a44ec82f81d31f763ef40c5833b03ae007403986c1037e069c064823483af11f421681d71f7a0d0c2844231821a0d5c2e840b9933e273405c89dc821b077c7fc83570a5618cc31b802b0c721e5c247847d09f6043405b8fbd1f7644ec0ef831d00220ac41698273005a108c03985090462305a1abc4811a350d0e83d80df0f26107a19dc84503a10c7e100831e866f0cec3988750865744dc116876d0705072e03d81ca860701f423642fd8eba123a179d087049e116a151c0110e110996384908704c908ce1028b6e8433108428042179a7226f4501838b139108567d8904683bf11e400d41af857e08ca0cbc0e9032d006e00d844501e303c400d80f59ff60042078c2d30036077c0b5863701e200ac39880f50cda05cc23e84e70e1503d600d81df02e611f40b5849a81e3006c22181af01ea120423e801b005618e427d8215062a0c2c15881df02e201ec03e8ffb06ba1c2c34984e71152085c2f787650ee20cdc01680f1070a0b740dd4217a31e08cc15f80e30f7d085600d81af042a077c7fd870a83bf004400d41af8036048e0b5801081eb10c400d408d899230d2017c75f07d1006e240808d0036184c01783af0c723fec220905b0bc6179468d824f0b923204819835b08fa0b9c1668123062e014427380f500561274709849682470b3417384ef03e2048c23580f5817e452c522842506ae144c03b84ca817f0a8c122402f811a110400d8367011a006c819905b049e17942f1847d08ce3fec1d782e71192036c84281e303b6306c2a2401b811a110417e8369003600bc1568313060e014404685c905a603d40d7870a805f023431c82fd003618cc01782b1050a02fc13882d2817f00ac463865b0dde1b1c16e81df042e1c2c17984ae80370bf404686ef08fa006c189849a8037006c017cd1b0e15006e2e48225017e119c1af90630bce08e4034801b003e00743178219041e01541958303005e1c2a195c225017e179c10c896b06fe02aa17ec08d0b92320481982fd05a60b2e165824121990bf6046905b0b92178c640903306da0b4c0a6834306120bf4028846a85470b541768b4f09b107c661084ee83c307c401640c181823d341308e46811b02341d781e0851b270c1768b0283c312040468365015906be22d84b306760b120aec9c705da2c22069c2ed09b9031e1468455092a07ec2bf40ad815a1c82062c1af07f902b6046835b0c2618dc31c8285068a3f24224850b08fa119c0698dd1018e05741c3851b03c20c2c06280ad138e292c5868b0515f201dc392890083c3078486084a2818f0d6c7e48449044a184c14282a306160cac28d80c5015a130417680c700ee2922195cfc9020a1a942958c3514c219a428442a386460cac0f084ed0a360a8a195cf3b094e01dc1fe8e1508520df20aec2850541034e046835b1f9211f4224850b0c2618e4142834501ee034c3298d1b03ae1dec0ae82a106560bb45f7415d85423cec0ae832a81a703dc7e4847d0892142c11286130c720a1430f80d30466004c00e8403098a2b3428d8543084a0cf423982a081a703dc7e4846708fa112428582250562099c30986370c720084142861f21ca09cc06988a904620e44275833d09d113ae1c382a089d33cec253815d80ee0df40ae85f717d1129e4f987dd1435125650a864109290a8615083c584c2095472042a1878a0df2069c0f71f92112428582250042168411c8013003e100c2628bff005e150406984e9067a129c15082ed181913a65228473054201dc176815d181911ce522847300ee0df40ae85f71b9911ce14685f708e6)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc2b68e32849f094c6328255088a383a124c3af06d505461d78324826b18e46e740ff82a204d407f423f849208fc12c8f7084933d2c1268ef2836309f48aa409d83620272040c1b10101026e0d8809a82af06c40ab41b9836206e210dc1b104b903ae0d880ea83ff06c41ee41dd83620a7a026c1b1009902160d8808482ab06c40aa414b8362052a0a4c1b10291051e0d88146836f06c4269411d836221da081c1b10205038e0d880e2815706c4055405583620152003c1b1036e04740de8006810f1a3c04341c783620b040e341cb849e3a82043c1b10436021a047c08f0fd62f9c2a88be0837703dc191418783fe0d220bfc1f5158d05ce348869f0b6105ae06482b282031aac420405d874a0ab201dc55100b900764338e2a801f1c840088ab30246003c004814302023dac00e85c117a6010401d900705da20643d8817316960ca4808816a82e706c4559872102023dac008800f02462f4c00e85c10082401c4098881039600ec38182eb05da40240b9807d00f6002401582a908d200b477587f50e3e11fc14b817f03b900ee01d8ab30202007480481bb1ed500ee0e58ab30e420404008801d201205cc03e807b1ed6058c0b88123001200ac01d8c2f05a618043018eeb030e00b423082970e15072e55980ad0e4106ee004846909223baa0b5ceeb08ca0772080c4390e4101267fc882c801f2acc0248249001e0954744865509023bca024c72108721c84124800f04aa3a240918eb900123dac02084691dd6427400e8ef2801f0abc053824904aa0124158800e80931c84008816b1565003e390825f04aa092405382af0202003c00480111dc60aec0b881ca801f040415780a70492095439080090022050c02380491d720ac42e0800f1ed5040615780a70492095412f87210022050c77181bb02463ae417f833500923dac2dc8100866b029c12a8249055e06ec390825f1dc6048c17f801102e2002406481cb8396075a157c2af04aa092412f82791dc50abe124825504be1c8421880111dc6402474e8ee90caa16d42ed83351dea1b4c2fc887911120abc1838ee0866b092412a825f062a3b8a194c1ab001d0c6e75f831b04aa3b6218dc31b088a389218dc2531d7d0bee76586551d910796138838103ca0ab2179c1c51e863c4a00dc01b05750b7e56e82e9138904f62f3813c85b70bf41f542cd80820812072c5bd01c90b2e165836c8317062c16682d713d20f2c4f042cd93ee0f2c517418b89b20b54176818a84671ca42de83e6840b081436e418b87962d1201dc3ff00750146028818a834f07ec0d3410587e60412103c2070465036e28580da81b3086c06c40d18aa21ee40688d3310c6187c13387c907f60ad2086c10d0599087634c85fd071d03fe10e8f30801f00e480388190f76124c00780fe83d707ac19f82de8463181c11840898112373216cc55106c50b26057802c80cf0b240338aba85930d641a78a6c858b00ac03d81c083630f540d840d781ae06b47eb4135826a0542158c2ff1dc905760ae8bb6855b433c45e41b1879e0b4a076c0c90d2e03b40d8415782ae1402154c34708390a863c9882c8537110403840d18e0e0e4c6f940c7955e031c06840238eba008a076c02101d90a6606482ba852718e405b9014851b216c80341af9b5636cc0d7428b80121fda0e2cfe70db61b5c7a64081838a0202143c51b06b601c2076c80301d9016e1d08c80807700ec02d42818ac6074a13ed12b0c8909e623c801c81cb1c9c1cb888301c9098e3ae8b1c847b0ed415d42358ebe1d9c3a441ed85363eb20bbc1ed02ed08c617e8508845f1a546ec421d847e3da210cc01b056908162e1879e835f06bc6d541fd878a137a0f9c2a90819077e0ef8f4b0b7a3d320efc5bb0b6e16d47a741dd83ba3d1411e8f6e83bb09541248eee835f3d1411f8f6e821b2b04086405186de01420c5c36f031607f450541a783ea0f1a0c5c36f00a22a020bfca091416152c508415d850e2b7a08ac31f0cc903c60bf8e39047a392a06fc39515c1032e59d8b4114aa2c4c529878715c9031e01284ad07d5014610283a6803b00741b38050815b0d9400840738126032a00ec01d00a30324416401d86ca032402883b306b6004400e8efb00b101461b280c900a201cc00e801106b60162039c3cf05263bea02cc0ad089101461b28058803b1204064882d003a0ecc3c9909700e61cdc39f85cf079e032401588c50a5618c413683c0803b032441680c904da062c00e83df0192037c6f5844300560d9403985cf0d4a0c2c18b815d09860144078401d831603246f58443018e0c4c1ce835b00a209f411c801d003e069c1b040c7879e03246f5909707d201cc0ee85cf018e04520c5c0c90fc905061b2882c820b0fbc1f88f9e81e3173c0638329066d0296827813301490326082818b0bf603240ef80f1055a0ebc2e4802b0c6622a435b84b1074212f40a0842b0ea207ac605418b820a03c42e482ad05e60bea0a0ccfd20c5041607881050316110c008807b03be0ab4015863705a60f540f98751058a1cc460482c8820b0ebc078c639028203c4309870a81e300ac07881410c6608640ef85cf0d4a04140d78c09156641c413241af83be03c42e781ae8433086434788c68433041482d41e78c260b4a0a0c0f10d3a077c2e7848108ce11f40a0811b035f004413241418562) (ReplayFast.packedGroup 6 0x2c0cf8de9198619b4268906b0d06000c02f8419082e34b402985d70471067e1e180038356000a005c0030002033400581b31bed002e0018001036633d400185c70562050c00840038002068c6d681d3078500060d18001039a209c40e819e800300e4234829700021e6c407800b103e20a42b7856b0006160c228400b96c2377a000c03908d215bc2b5856d04ba106420b800b00021604803880f1036114c2228c4a819b068c06681c9188609740e9c81f1052073601c848108d20a346d841c9819a068c01c848108d236c46ce8e53104e20741e184471b59033606681ab903e1e6c414880f19360a5c67d8e53193633940d4c4690071068e23d803882af11fc01c400582ae20ec40e8005007211ec0cfc3c305fe36b20abc0051c76038401c805702ae0c4423d8d4e82af00e4006c47b195500162b7856b0ada055c250849f000a00320abc56f0ada20ec41f881d102a105c20c8581034503362218441049d00360068585019a106201cc56b0ad215bc5e780390aae067a01cce6102ae00e41ff856f0ad20cdc5e1851b09cd055e0ab819f8ad215bc5e141579d3e055c02b84e109a2136c29f85410eca078c3e58e6082db3f4407041578ad215bc5e1846700ae134426d8e610ade15ac2b48bcf12c6067c0d4816d02ad06a602b85cb081d05b62b4856f1cc215ac5e7845d12c6108c1c8403982da090c01c81a90ade15ac2b48bcf032228542ae81cd17a2082c1778b98835332ac2b7856915c6015c0d481ab0ade15a46d48d830e862f5423e8db117a2285415682ef16420ebc5cc40398486097c01c85490b26074c02b8427086a39842e985031c0613341df8c348073090c23b825f033a05b465f8cef007211e42318e051bae0a9c7268fe10391097e0b6856f08f2118c23b827d00620abc19d81ab1c0a097c6eb433b8ade15a457142af84fa118c6598e4d104e207412e8427195d09f613e8439185509f623b846308720aba121c16d048602862138431014209f2121c243066b366421b84391b8e311c154c25b19c1090e154824285ff097419a42a985520bfc19ac44518850bfe15482fe84870aa419a8dad19ba090c68a82590a62359219ac335055315bc2b4847908c610dc21c8bd1049e207c4148e4d1bb619546ef424f8786097462e416d82da31ec23c8c9508c6109c21b8c8318fe324419d8e5282db093c634805718d60c5c63b816d18fe095c1a1416d82da1e6c19f416d82da093c634805f04ba31c483e8c2682db05b40a1856d0ad2145c42688150679038633380e107d905b6644824f18d20aa4613816d00210aa6644844119221c8c407879b04ba10b463f429f8b72401a127c29f0552093a1a3c56b0ad201042df8bb485530aa463f8347036631ea1a3c56f0872309c23c84631a6a3254641881f1052394a154c42d053f15b42b48c89055231ec020829f192216e480381b3102a31fc4268517029e0d0e2188c26853f3224222842f184e0a7c63f42a98872309c14f842718fd093e2208c9083670aa441740578366015c14b8343192a093c23b8463191a2164641434388f606ca14fc56d0ad2053c728825c851b394c6ce41b386860a7c0d9803706d60d241be829708d2095c1468e05068e375a146c24f0b86401c40a885d052e15ac2b4828d0aa635f439583131b250d261a1829f036600dc1b5824f06ee0d241b7837f08d210b41ab437f852e093c6e1828d1b950df614b824f19de0a3467d4377852e093c65f828d198d0a7e1a18057052e0a7c12741b38686015c14b824f03660a7e63d8db11b5221642348d9c83670df41a18297036638146778043068e0dda0d9c1b3053e33ac2218c30853f0a5c1278043051a31842218dfa83670a5c12781b318c233ec021829f088a382a0d9c24f0b8606ca1bec24f0b860d0c02b8297192a32340d9c1b31cad0dde2348dd6851b170c146436f84ba40347f7436b849e170c02b8297192a3234146c28d1cad024604c809701210d8e01b804118550ac62b7856d0ad2145c424884d0f3620541584357852e37ec65d8dd300820d1a1a4c56d0ad237240a791b8868f20f4729434380ae0a5c23f8465192a31ec6418e5310360cfe407833d993631aa19dc60d104d0cde2b785691cc212a45e1405f8ade15b402f42ad8c4602a45174057855a015c21a844108860cd66d680a184c2310a02bc2ad052e015c6d884370872382c630825b19f5015e156856f0ada028413e8335086e10e46e38c5d00ae106440f88291a62118c6ed43359b5a111462182ff84a6337213ec427085e36b2050c0a1084e09f2050c24f055a0bfc369856f0ada15a40508d990a2a212440d8d3108c636da050c2ff0da615b42b483c30142208217fcda50872098462942ad866a0bfc127803d052e0cdc1568dca866f170c22c803d207a203c40a879b10ba0f0c6db84651cae370a19ac2ff007a0a5c19a84410886371c7058c5d207a403412e433587fe09f62b7856b0ad22f3c13e8e6085ff093c2e18459007a0a5c217842d0dba0bfc40a8e0b1bb6217472b84651c010bfe12785c308b200f414b86dd053e20546fd8dd310ba395c2328df0812334f40488d9c8563068c20c429f8ada15a414f42af8ad615a4625855518ad0ab636e82a9a01a0f0a14fc3f50db90a5e2b7856900120324590427d8cae2f0a12fc0090879093e1278cfe84bb)) (q (ReplayFast.packedGroup 6 0xe60898209005600e20cec26104aa39120cbc0b7000505660128196823300ac08c908b05a104861a8837a80bf1d7402f401380260caa021c78d024100d60218034829f149c2af4091829e0242098c23f02b103b61de80ec8067087401940c380561022057c0c302620964057413182623d320c8c279016e08f20c3c0b7053105e61928015152d012e33e86a70dbd006630c861b015500560098019002a0e44001804b0192409438540558a7a122a01bc16102ce0152018c0370fae38e40188e90813b02740e0416d8eea38d20abc0c903ba18ea0a9c09b0571052e21b86fc8283081c3e38ada825f09ec0978e5c827710fc21d8070826f014c3a8404180860b9201fc041007e25d2094c1370a3e43c2081d049020504863c487831825047615d800281d70c9419180eb06620c1208cc3ab0a8104061158aaf0dd23aea016c02d0e8a0bbc12240e1843608e2065c0cb00923b5a065c1011c463af40708e83054e04640658ed2823310dc12d8ed482033af422282551da9038623d8ed30012032e1e88ebc80930324001c82d007a01243f282bd10aa20b4136800905da2764001850b0a1a144c4ea899f051604dc419811b02761f7a001c5f705da002406589cd069e000c3ff83650f4222947fc89df10d2115c0eb40cb8012233c3c2835b01fa08847fc89df139e21bc0eb818308ae07bc17a82b710c219fc3408651000204046994049905a01241ce882d007a00245a080cb162603848c28e2f20ba2d0c0eb8009167607ec3c38a5514a60692070c82d06ca0024416803d0196038459d40cb905a0884024c82d0012032c0eb804913b604641a2803d00122d041b2835b14aa2c4c03b86af02522fe459d4119868a002401e8b410cfa2cac090836506b60ec452a8b13064601dc0948b3b14a60bc40d840498012032c02481d681c32cc452a40cb833a20b401e80090fca215458c80cb14aa2cec08e882d041a09b4004850b0a1a2cac599840b01c204ec8c38119021611ac1a68fdd0952086a09dc1370862297c03e813b08d503860ea843101c10476416820d0012248c48f8b3b02824074150808b1685032e00489db105a00f442a835900ee032a006c00d0c9103f61ad83f68197050c0088855105a002459d80cb0f0e0e645998287165503a67e486cc81c31b14573403d86ce038201bc03d006e010c70b40e1896e0044309829b0e110076109801c819f179c2e480fc819b0d6435790930252089c45540c39b5e3e52057c24d1de9028606482b8813f08b403c4099890e0aca04ac7270e5a3e7201ac0351a81024e1a082d9145a1534519409184a6091c75c4085905a0b4c13882b280bf0ce42f5823900af007c0a54053857a033c3984039875205e2016ca9b013e143c2898baa800300048c5400d80021e92005c00110e5001e0428238800b00ac1644003933e144c1008003000a21942bd8549000e277c82181d70a9a274c4eb87111189001e2bd854908ae152c4e981d713ae064446940058d5e0d4409487870a261f043f988a1000a4552001c6af06a204a43c3851313a2000c3e087f31142061c002c6e30659000e4e8851310ca0eda000c007085e00046708001007200140008039000e11ec6cc8043000636fc14b8dcb00ae1bb40058dbb0cda06a42618ea11b6e1c7c1a380c3195e0a9418c8d868017000401c847b1b32015c64d880f107238ec0708caf0622354a003c0010016371c15480068017001c001842d1bee096c675400780060004005800718a5002e0018001088610c46df4007885a311a001c02d000633d4217800a8007002c016800d000610bc62e40038006001c0a78052805b0034001802d029e0954618402d8006001c020856d0ad246e414f400d8862002e000800b188e338422282551b8d002e0008003000e010401c856d0ad2053c28b884d102a401c2df84811b95001e00080390142017a001c039000600340018039019a001c0de800b034605940b3842719ba310c12b8d64801700e40ec804b0056055c005802d01d2024c23781528017033421380cd00ae024c33684d1084641aa003c003000e00ac01c804b012219840668057012a002c04940958a162bf402b4093833e015a048c03900ae024c04c8095023a0c4451180af090a02446d0816d1a9d02be2b7856b0ada15045e340078072001c05781a38072025c04c804b00ae20ac0d184e306220c646d08d9d1a7a353c66e826f1b05001e0668007084e015c01c804b0346067e6d08311033e353a0d1c4d11669067e0b681cc800f033401c81c30042001a0a9c5411d3d0336000833480bf11ec6cc400b866e1eaa002c47f1b85000e74f83370002000c6578431000600046578005085e330a002c00318560d8c65b80050016054c652400b80ae1c8c407883901c20c2c65040038006002c02f8153000203342178d68819b0c5c02b40038016017c0a9800300ae0c5c6bc405f8006000402f80cd0862371a066c44500bf000c0008c5d085e311a005c00b00a715b42b491b9193500162b68569000a145a005c003000233d42178ce0800b15ac2b68849109a20e440a8c6f093d000e000800304aa10c4670400380ae000c6278c311936203c41c80e1062230e2001c5b90ada15a401b9007102a213428b815304b6015c18b8cd6800300040028003049d001600080cd000a104402b856f0ada) (ReplayFast.packedGroup 6 0x374795401f886e001c1b4803d086a1be4008842708f6001c13c80db03e6000c07d821505760c54060872703fa1c2c263868d02b6143c02a4007800e1a740d240138a460692003c0070dfa14a415180078006001c00f830d02d6001c00f830d01ce0c4400a80030c2609cc138809700262254013829908f60094160815508fe0432012c27508d61d7c1d080330a5202e200fc003003e00941558087064900960038003004a172c375868f061e014c22d82b3019e10aa012c003003e11041d0860f058e10ac05a809e803f007c22280030c26053200fc0030c26007c19283bd042a0e243f48f5f000e0bc451e86f901920ad4133802500520ba45b98add0c2603440ad402993fe2834383837106a6348a012c2ed05d626fc4fd8d3302b5007e0018007061e0a62003c0030c26001c2258320800f000c3098015000e172c34780a902a6030a003c007002a0c74226801f0212053c1b0401f8006001c18e844d077600540148025003e01e470885fd097500a600a8361024a1d7c3258032800f000c00a861300920ad415d800704ea0c642e6843b009e016c014815308d6179c05f819f0101054e088870a800f000c15a8273000e0b14008400780060aec18c80150c26001c385811108d6148c1d0414f8a520e82003c00305760c6415a8273180a3d7c00a8613013e001c0a6c14f0e15015602a8a0705d6289202ac2e905da2ea2003ce110b56000c15a82750806083c70885e7000e086c02a802902561ad460f405582aa135c02a40a1814202ea020c3d11e5900de10189c2806b010401a8036805700ac18140c78056031a0a5c02b02a505260158158827b00ac0f0409d8056027209dc02b05b504e60158230826f00ac0e04133805604e2019c02b006504b60158390809b00ac026412b8056231a094c02b0329047e0158844823b00ac08f411980563712040c02b0b6100c60188e1b1ce612e471c4031806240ec04040ed846e0a24177800c817702ec04782551c6d02ee21b8e6508ea38da054c0bb0bce02a205dc0bb027903162ab8128814b16ec2da8f2a814710e471b843701430984047c08f014e02847c282790239023e754847b011e3e62050c2511e51023e00483d11e5101c627081b880df18fc420404f809e082403884e30ba605940b381d908ee03b421b8463023201bc0bb4071809e05a40b3814a809f0da4027406f8816023a027c529025614a4015804f00de11bc05286fd00e201ec04e407180561f140518319014201c2052c06f009e14a4062802b0b9a17ec21f813320421f140a7845d08be052435b88c70962098c37d406f886e013c294802b0dfa04b42588439005605f43e2806f0d9a029413b8070825b14a437e804f063200ac37f85d30b3e055c21c87c51fc601c2062c0c5061a0c441b485290dfa04ec23d8298818b14a40968369018a05ea096c30b025710e40bd412184f21472086c4e50e15040613c8d2881f30b3c8b083d281b7067473e40c5887e1bf205fc04f099e3df459a40a98dca1a3c0e381eb026d015e19780571a55025e00a816e811b00d4111408187a2391a016c11b0e15008618b802d0042110422287e7011a092c37785cb210e0d94040408d8042110422286ef0b96421c106835d0103320416582d2805b008422084452199008637780110882172c010908705cd00863a3802106b600b2010c315004200be14c800280430c2c04683150dde0db407c844107f23aec054840b03320c5c040847f012e008413f82c3005e42140d040218616023418a86ef06da03e404b844107f2179401085cb21ca02d408080be817b26d451985131471023637785cb210e1bbc75d802d062a1bbc0548497062a00842e586930b6217942f186a101021bbc13c8441210a07448a5808d002200bc08e895b00120acc08640a98042172c46482fd039605cc34880a8805b0c2c377836d167200b2054c5e50bc206fc06d402f83b600bc0a6408b84f23012040c197062a0c5c3778c8f0502072a01fc315053100de01f8ec080470ef42e4874f004608d405e85990b2e179c14982bb05663f8c4ad82bf1bb2156c045862f108e0c8c0408109033600da040c1b9010208e407e80a881170a4489b808b002a10ca05ec3ad0b9246243a740bb8d76418a045c3bd1b11003600681bd153100360d58ba1143a01dc0a1800d03522fc40d28bef02fe2bb45f4808b0cfa0482006c1a917e206945f7817f15da28744bd8b5f037a2a640d58ba106b608845bf839303061c1c0068bdb1fea0bc41b987fd10d206ea006c18307920d6403b877d03ee1ab409585110b660d2c57480c5001a1ef42f985f50cfe02ec05e87f9000204b43048374837b1c2c0048ffb165506a60d487a10e1506a60d28a9903562e840d48b5f17de0f2c5f441a986b606a20ddc29517d105fe0de8a99037605fa0decbe9037a3fe47068bef07960d6c5af41bd974206ee50e8ded030303247be417f83022e82045ca9917de28744bd897d17d2295c045829516fe2194110839d0f822d7c84a835102fe0bc40dd41b3801234ba0d8c279056906ae1748a1c835306a41fb8ba083530f5c38541a5807a1c2a076c52906d203b4038408b83ee115c811808a83471df40fa82950a2609aa0a9c0c900f605940af81c1028e054a0cfc6b50cf502a60b3820e8117154404580a910a1044e13981470141))) (q (q (ReplayFast.packedGroup 6 0x1d6c0554073803e0024037c3d101bd01b6292870a80bf03cc246862d1129016e197800e80ab172c0039086809f0c1c026c01f04a60944027401f809a016c13380550002007c001801305d20bac1388279068a34a4045804080b710e400f82190005015602a83af000501568478010803f1114007825100ea014c008807b0246110c00182550862061407a805500621ab4000800308fe02dc0ad8045003e143476e887d1f650146872801280970ebc11d8012808327144ff8a37100e2832016c02d0e4e1cb40208094805b12243948f4907a23e9a012c003004a3fec016802500920ebc159801304ea43947fd8011088200dc00a8197098a3f8c23d8613062e175423f84691b9e10b409c852b022204b402583e903b2150402d81fc80971d6c3af83e10a7e086c235402d88820a8a012c02d088200443848001009200c4285831706260aec0cb804508fe04d410a857702b5008e01885130df100060038001140a0bb4012400180021be40128001006205d42fb80510a260d6417683cb0a7627c4503851b0d0610c421781f28003000401840058046421a000c0010a4a102c4cb4001804a05d40128005009601f403d805f02ba2cb400f857d05ae218c44b87c910c20124001801305da34ec000405f823e06d40014005809601ec03e8025001204a4292840b0aae04640ba805f04d2043c002405f85da120c503850d0105012e0ad804b023a0112025c0251f621f1c59680250bee149408d818f0fce0d1429d87b9023621844278865114201542fb8525018a017c69f849919e6012c0a2405f85da2822012c013004a2b7402f800d0a4a0024001895712a62ecc024840b132e34ec5dd8d2f16e5017e0068bb9165a2ecc5068a951506144c03b914707960e640938b5900222ea4362851b080e07ca000c9fb137e28343c588dd1422120c10b8000800b02cc002405b81120bb4049400b8df226a4004899f00de016c4da89af136200244cf806f21ca268432183cd073e017c4d6870500da26c43c5899d1f8a14e44308499001601cc7ab89b280e71abc35689a3199a26aa037c06d133a069c4d2806f136a0024036899d133e26c403989ae80df0024032899e80bf017c037801280e71ee443188970f9221843fc85510e0e0e4c3e8854720a60bc407b867d075e0c8a037c06f136a01944d4406f935e01b418f899d1eb603444d2406d801206044cf405f8012267a02dc7131a090006383800110a2260c69990030d561aa442040018ff21e2c42887070fa2260c00083931a66113c829865f00dd014e01c804e809b094401cc07500a611d403a805300923c642df804d019600440a1844500723c5c74680090652195478a846509223c42026c01100ea014c024807b02be0594026805b1e310136004805f0632013202fc06d00ea014c2df84011026220402f807b0fea0274788406d80ea014c2df8401102a222402f8f1b088604bc3948f0d088a07148ca830d1e01017e024807500a601ec0af816500b704dc1e88147013625c2026c14b0005011616f82ed05d626fa00cc0191e46428c18d4039809e00440278045088600e2022c14308d2013c02d80530886017c015908301aa0114155918500e6042c3854045808a3c4412a8f8a808b014c1ff80490b8210044078fd5009e017c84182850056035403d8143008a01b4026816500e7073c065406d809e01ec03982bd0f5e3bdc12a8f7680bf02c4001405b888a013a029c04f088a014c7c482551e1d014e21c804f809e396c21b8708809f0ffc004816c807f1954006403d8a36031a01bc0492049008e2e58022802f005c0a440338eda017a018c007141d00a60ed80ea804f09e404c402580923df4001401f8f8e081c01b81408033028c78e4013804a007c00c800705a6109400982d705aa003c51789b1044a0d6c4fb87d904c20332012c33305a6001c75d8425004a007c01082790032000c1ad8ffb05663f8c141818d043e0b5c16a8a2f138a26c40d189f6804b000c1998121003f006416a82d300320b5c01285f10666001c001902b230a007c5178425138a29ec4d8855106b201b409786ad001a146c5124025800e1094012877d00320ccc00182d705a640ac8c28a2f138a0c7c0088a7b13620a54050886507260c9c4ff822113ed009619982d3003f38bc10f4019803213644f44019800e1094009801905da29740c582d3003e03f410f401f8666004c008801905da297403b80bb05a6000c1ad822120562d1c1c980d28033004c003842505a6000c4f589a10036278400c835b20550066003842513d6004c4d0801b13c20b4c0018019043e0d6c77e401b8bee084412387dc803326e400989a10402001c212851306b227ac2fb878705a60a542a8886510c2045419387f90eaa1ab44f089e706b608847fa89e305e2060c1c9837280270b4c7fd8002800f000c0f38003000e09e47be80070006009401f8019003e004c003835f020e016200cc025000e000c00d827900320ad200dc007003e004c01e801b09361c2c0018557004a09e415a803d000e009c001827106d21be41af801f0026006c01284450dea1b1c0048103041e04ac070865b006202441734027804a001c13c8d290005009600d803d0026007c23f80ef0e15006e01e870b000e007c0018313003609e418b8d3b007a0024117821505ba11fc17c83d10912) (ReplayFast.packedGroup 5 0x62004c011001e002400c836704920bdc83b40118012003c00c80c9075e052c0918039008e41f403f907702620624031806100220c443508071045206bc3968066802304c42218093012a02bc39483971132205c21c840101fd003e00c86130e1200641d7800901920d6c1b28037004a3f8c00781f31f92013405c80171191002600480191ff60a8a004c009019200641b283af006e004406d80a1003a004c185847b0b8211fc06f803f0091004e00c835b0192003c7e4836706ca009c034801101b600dc1d7805100120c8c060803300261ca4366847b0a56037c28482cd0cb600a2004c0c900320f5c142835b06ca0ebc008800f01b602847e4840b0b82037c01a8449200e206440a881310022224440802b09aa07f439682e3073606b4004402b814208cc0604019800e006200fc00106a61be200cc01900020d540184019803e0064064802b004a005418b831305763f8c05b804d166a11ec2ea800d012e022409d88c8809b0094096840b0e02003a015c70b00320324207802b062a1a4c159836d0122003a015c01900560134191402b80560eec1de802f8002085402283d902b500ae015840b005d013602d836c805f142c0c9402b8202022c01d40198302006400fc3b900a5006603680c90286017c04d847b1fc60d7414280590246058c0b8802b08d211fc017830b001e03242e0804d056601a452f81b701c601740ff801f003100be3a7832303e20c0414e802e8137017c18a847f062611ec147870a80bf0324694803b8002011410a803b02b5004e02f80128133044c0094097a05e004a02ec05d0025002600482fa812b002417940938012077a048c0d90025023e120801280d70024035408d9a76004a044c00914c9021e89b801281070024787408180123c3203ec0091c7101ee0048f1880f3002471e407580123c6a039c0091c8901be0048f4680af00247a7404f80123caa026c0091e6201260048ec9011e3c2406b8f448033002404780a50031010620a8322805f002425a8f2b1e5a3c840728f26803f07a40064009809201340018009005e007c02082bb016e015c01283170026001c12981e50176013c7fd835b00de10dc1e88e731cd603c47388729000a384407c80bd080611fc32b82ed01121482037c025003e03a4007405780820aec004802f003e0c8c010847b00dd013e000804505d20bac1c589fe80830e241a283bb075e0e941de8001008a085417482eb03f222bc4ff80411012060c13387cd0362029c41a815a805f015c23d804f005d015e0018073009e004c026830b0612007c004827903da02343f08817056634ec64d80f10bce211c1608057210e)) (q (ReplayFast.packedGroup 4 0x6407c400b80020544002c005088a0022002c00b000a007a005c009001600040648007086e0a1400685cb04c9003604182e1010201ec03a8729110e162c102400b800a007c005802500020044097400580020012005c3bb077a000400286f9003e01ac285802e800b328c3854001800a02b4000400580020d9c0048441000200dc1b2835b001210dc00281970016100c7ee80130019002e00080c9001210dc01083af00a200dc0cb836506b60a14032842f08d211fc082800b001e005c00cc02d00ae013c395806e802f27e451b8a33003628e2007c2ed00ee01cc03e849100f1002e00582ed1492241c53b8ab903662ac2002c00106ca0024002800d001e004e17382ed06f1003e01083af0646421c0288846800b00041ad83af0012008421b80c9011a0102000c009088a001c00280010612003c0648fe3002a0094009836d05ce2ce4099876d010e04b40764005801200140078299032e0d1401d4013801205840b38109022e023c04c842f0279003e1898001801e061c000400f8776000600380090882003c0048021000235dc17380118046056a000c00f147a00041a28389077a010c1ed880910d21be40188215008a0bac1748295145d003e0048021086e03241ae800f0e160214020400f868a0ef401d40098032002481580090322) (ReplayFast.packedGroup 1 0xc004844500020014004800700aa012a003c001000a0ebc1f2875d1ff6002c00a802520563bf40048007086e03241428179006e3f8c09f803d08fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27765 : (runProg 6 (evenMask 217) (s27765,get4 s27765 0) p27765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h100 h102 h104
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4847 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5862,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2700,Z6691,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1074,(R Z5008 u112 112),Z1074,Z1074⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6068,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2976,(R Z6884 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4100,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1267 90),Z5185,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2236,(R Z6232 u82 82),Z2236,Z2236⟩,⟨Z3123,(R Z7215 u82 82),Z3123,Z3123⟩⟩,⟨⟨Z618,(R Z4665 u42 42),Z618,Z618⟩,⟨Z1494,(R Z5691 u42 42),Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6492,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7578,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R (R Z4888 u42 42) u72 72),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1799 100),Z5922,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2764,(R Z6731 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1092 24),(R Z5043 u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2105 u42 42),Z6119,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u90 Z3010 90),Z6934,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4302 u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5393 u103 103) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u100 Z2277 100),Z6272,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3182,(R Z7240 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z678,(R Z4736 u72 72),Z678,Z678⟩,⟨Z1529,(R (R Z5735 u42 42) u120 120),Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7745,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z4914 u42 42),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5988,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2814 63),(R Z6760 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,Z5083,Z1168,Z1168⟩,⟨Z2163,Z6156,Z2163,Z2163⟩,⟨(R u127 Z3061 127),(R Z7043 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4460 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R Z5415 u120 120),Z1392,Z1392⟩,⟨Z2343,Z6320,Z2343,Z2343⟩,⟨Z3221,(R Z7285 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z711,(R Z4763 u72 72),Z711,Z711⟩,⟨Z1546,(R (R Z5818 u42 42) u103 103),Z1546,Z1546⟩,⟨(R u49 Z2548 49),Z6584,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z4984 u42 42),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R Z1923 u103 103),Z6023,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2926 49),Z6826,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4020 u72 72) u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 (R u20 Z1195 20) 24),(R Z5166 u103 103),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2181,(R Z6199 u82 82),Z2181,Z2181⟩,⟨Z3094,(R Z7175 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z594,(R Z4628 u103 103),Z594,Z594⟩,⟨Z1426,(R Z5636 u42 42),Z1426,Z1426⟩,⟨(R u102 Z2392 102),Z6448,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3251 127),Z7350,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4800 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1651,(R (R Z5843 u42 42) u112 112),Z1651,Z1651⟩,⟨(R u113 Z2621 113),Z6624,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),(R Z4854 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5867 u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2713 49),Z6700,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1078 24),(R (R Z5029 u42 42) u103 103),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1970 102),Z6083,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6901 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4112 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1317 90),(R Z5190 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R Z7224 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5698 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6500,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7649,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z925 20),(R (R Z4894 u72 72) u112 112),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u100 Z1846 100),Z5956,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2776 u38 38),Z6744,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z1096,(R Z5047 u112 112),Z1096,Z1096⟩,⟨Z2110,Z6128,Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z6989,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4322,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1343,(R (R Z5399 u42 42) u112 112),Z1343,Z1343⟩,⟨(R u100 Z2288 100),Z6280,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3195,(R Z7245 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z688,(R (R Z4744 u42 42) u72 72),Z688,Z688⟩,⟨(R u90 Z1533 90),(R Z5740 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),Z6555,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7766,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z4918 u120 120),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u100 Z1868 100),Z5996,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3976 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z5099 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z6164,Z2168,Z2168⟩,⟨Z3073,(R Z7050 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z573,Z4496,Z573,Z573⟩,⟨Z1400,(R Z5457 u42 42),Z1400,Z1400⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨Z3225,(R Z7289 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z717,(R Z4767 u72 72),Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5824 u103 103) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6592,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R Z4988 u120 120),Z1031,Z1031⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6031,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2940 113),Z6838,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4036 u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R Z5173 u42 42),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2185,(R Z6212 u82 82),Z2185,Z2185⟩,⟨Z3106,(R Z7179 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z604,(R Z4648 u103 103),Z604,Z604⟩,⟨(R u90 Z1436 90),Z5645,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6459,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z7359,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4809 u72 72) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5847 u42 42) u112 112) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6663,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5871 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6708,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,(R Z5034 u103 103),Z1082,Z1082⟩,⟨Z1993,Z6091,Z1993,Z1993⟩,⟨(R u90 Z2998 90),(R Z6907 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4130,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1324 90),(R Z5324 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2252,Z6252,Z2252,Z2252⟩,⟨(R u127 Z3153 127),(R Z7230 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4712 u112 112) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,(R Z5704 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2522 49),Z6524,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),Z7682,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,(R (R Z4899 u72 72) u112 112),Z962,Z962⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5963 u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u102 Z2787 102),(R Z6749 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5051 u112 112) u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨(R u63 Z3036 63),Z7029,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4350,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,(R Z5404 u112 112),Z1370,Z1370⟩,⟨Z2302,Z6286,Z2302,Z2302⟩,⟨Z3199,(R Z7254 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z692,(R (R Z4748 u72 72) u120 120),Z692,Z692⟩,⟨(R u90 Z1538 90),Z5746,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),Z6563,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,Z7834,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 (R u20 Z981 20) 24),Z4946,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1892 u38 38),Z6008,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2863 24),Z6776,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z364,(R Z3988 u72 72),Z364,Z364⟩,⟨(R u24 Z1186 24),(R Z5134 u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2172,(R Z6176 u82 82),Z2172,Z2172⟩,⟨Z3083,Z7080,Z3083,Z3083⟩⟩,⟨⟨Z581,(R Z4527 u42 42),Z581,Z581⟩,⟨Z1404,(R (R Z5503 u112 112) u120 120),Z1404,Z1404⟩,⟨Z2364,Z6412,Z2364,Z2364⟩,⟨Z3229,Z7296,Z3229,Z3229⟩⟩,⟨⟨Z721,(R Z4788 u72 72),Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6608,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,Z4996,Z1051,Z1051⟩,⟨(R u102 Z1958 102),Z6039,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2952 113),Z6846,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,(R Z5177 u42 42),Z1235,Z1235⟩,⟨Z2191,(R Z6220 u82 82),Z2191,Z2191⟩,⟨Z3113,(R Z7185 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z608,(R Z4653 u42 42),Z608,Z608⟩,⟨Z1469,(R Z5659 u112 112),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6474,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7395,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4827 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5851 u42 42) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6675,Z2647,Z2647⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4884 u42 42) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5886 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6720,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),(R (R Z5039 u42 42) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,(R Z6104 u82 82),Z2083,Z2083⟩,⟨Z3005,(R Z6915 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z500,(R Z4176 u112 112),Z500,Z500⟩,⟨(R u90 Z1333 90),(R Z5360 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6260,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z7236 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4724 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R (R Z5728 u103 103) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7694,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4903 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5979,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u102 Z2799 102),(R Z6754 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1127 u82 82),(R Z5055 u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2131,Z6148,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R Z7037 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z5411,Z1382,Z1382⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨Z3212,(R Z7269 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z704,(R Z4753 u72 72),Z704,Z704⟩,⟨Z1542,(R Z5750 u120 120),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6572,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z985 20),Z4951,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R Z2880 u40 40),Z6815,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4004 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1191 24),Z5143,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2177,(R Z6188 u82 82),Z2177,Z2177⟩,⟨Z3088,Z7125,Z3088,Z3088⟩⟩,⟨⟨Z588,(R Z4544 u120 120),Z588,Z588⟩,⟨(R u20 Z1414 20),(R Z5605 u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2381,Z6428,Z2381,Z2381⟩,⟨(R u63 Z3247 63),Z7339,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4795 u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),(R (R Z5839 u42 42) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2596 49),Z6616,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3467⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3797,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1064,Z5000,Z1064,Z1064⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6056,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2958 113),Z6876,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,⟨(R Z1260 u26 26),Z5181,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2204,(R Z6225 u82 82),Z2204,Z2204⟩,⟨Z3119,(R Z7191 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z614,(R (R Z4660 u42 42) u112 112),Z614,Z614⟩,⟨Z1481,(R Z5687 u42 42),Z1481,Z1481⟩,⟨(R Z2476 u40 40),Z6483,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),Z7432,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4837 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5857 u112 112) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),Z6680,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R Z4848 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5863 u112 112) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6692,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1075,(R Z5009 u120 120),Z1075,Z1075⟩,⟨(R u102 Z1967 102),Z6071,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2987 u26 26),Z6889,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4104,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1268 90),(R (R Z5187 u112 112) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2237,Z6234,Z2237,Z2237⟩,⟨Z3124,(R Z7216 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R Z4668 u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R Z5692 u42 42),Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6495,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z7594,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),(R (R Z4890 u72 72) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1800 100),Z5934,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R Z5044 u120 120),Z1093,Z1093⟩,⟨(R Z2107 u42 42),Z6120,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z3011 90),Z6944,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4303 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5394 u103 103) u120 120),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u100 Z2282 100),Z6274,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3191,(R Z7242 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z682,(R Z4738 u72 72),Z682,Z682⟩,⟨Z1530,(R Z5736 u42 42),Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z7759,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),Z4915,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5991,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3886,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1174,(R Z5084 u112 112),Z1174,Z1174⟩,⟨Z2165,Z6159,Z2165,Z2165⟩,⟨(R u127 Z3062 127),(R Z7045 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z565,Z4468,Z565,Z565⟩,⟨Z1393,(R Z5416 u120 120),Z1393,Z1393⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨Z3222,(R Z7286 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z714,(R (R Z4764 u72 72) u112 112),Z714,Z714⟩,⟨Z1550,(R (R (R Z5819 u42 42) u103 103) u112 112),Z1550,Z1550⟩,⟨(R u49 Z2549 49),Z6587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z4985,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6024,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2929 49),Z6827,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4024 u42 42) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1196 24),(R (R Z5168 u103 103) u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2182,(R Z6200 u82 82),Z2182,Z2182⟩,⟨Z3096,(R Z7176 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z599,(R (R Z4634 u103 103) u112 112),Z599,Z599⟩,⟨Z1427,(R Z5639 u112 112),Z1427,Z1427⟩,⟨(R u102 Z2394 102),Z6452,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),Z7351,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4801 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),(R (R Z5844 u42 42) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2622 113),Z6628,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R (R Z4855 u72 72) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5868,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2717 49),Z6703,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3828,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1079 24),(R Z5030 u103 103),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1975 102),Z6084,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6902 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,⟨(R u90 Z1318 90),(R Z5191 u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R Z7225 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4696 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5701,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6504,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7664,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R Z4896 u72 72),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1848 100),Z5959,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2777 u38 38),Z6745,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R Z5048 u120 120),Z1110,Z1110⟩,⟨Z2112,Z6131,Z2112,Z2112⟩,⟨(R u63 Z3023 63),Z6990,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4326,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5400 u42 42) u120 120),Z1364,Z1364⟩,⟨(R Z2291 u112 112),Z6282,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3196,(R Z7246 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4745 u72 72),Z689,Z689⟩,⟨Z1534,Z5741,Z1534,Z1534⟩,⟨(R u113 Z2536 113),Z6556,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z7767,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z978 20),Z4919,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1871,Z5999,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6769,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3980 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1180 u88 88),(R Z5124 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,Z6168,Z2169,Z2169⟩,⟨Z3074,(R Z7051 u82 82),Z3074,Z3074⟩⟩,⟨⟨Z576,(R Z4500 u112 112),Z576,Z576⟩,⟨Z1401,(R Z5461 u120 120),Z1401,Z1401⟩,⟨Z2351,Z6404,Z2351,Z2351⟩,⟨Z3226,(R Z7290 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z718,(R Z4784 u72 72),Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5825 u103 103) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6595,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨(R u102 Z1955 102),(R Z6035 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),Z6843,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4038 u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R (R Z5174 u42 42) u112 112),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2186,(R Z6215 u82 82),Z2186,Z2186⟩,⟨Z3108,(R Z7180 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z605,(R Z4649 u42 42),Z605,Z605⟩,⟨Z1439,Z5652,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7374,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4810 u72 72) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R (R Z5848 u42 42) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z6664,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4877 u72 72) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R Z5872 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2731 113),Z6712,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1083,(R Z5036 u42 42),Z1083,Z1083⟩,⟨(R Z1999 u40 40),Z6092,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u90 Z3001 90),(R Z6912 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4140,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1326 90),(R Z5349 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2261,Z6254,Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R Z7233 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4716 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5705 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6527,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z7685,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R (R Z4900 u72 72) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1853 100),(R Z5964 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2789 102),(R Z6751 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3876,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5052 u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2119,Z6139,Z2119,Z2119⟩,⟨(R u63 Z3037 63),Z7031,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4354 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1375,(R Z5405 u120 120),Z1375,Z1375⟩,⟨Z2303,Z6288,Z2303,Z2303⟩,⟨Z3200,(R Z7255 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z694,(R Z4749 u72 72),Z694,Z694⟩,⟨(R u90 Z1539 90),(R (R Z5747 u112 112) u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,Z6564,Z2541,Z2541⟩,⟨Z3412,Z7843,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4948 u112 112),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z1893 u38 38),Z6011,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,Z6777,Z2870,Z2870⟩⟩,⟨⟨(R u24 Z365 24),(R Z3990 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R Z5135 u120 120),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2173,(R Z6184 u82 82),Z2173,Z2173⟩,⟨Z3085,Z7108,Z3085,Z3085⟩⟩,⟨⟨Z585,(R Z4541 u120 120),Z585,Z585⟩,⟨(R u20 Z1411 20),(R Z5506 u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6415,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3236 63),Z7332,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z722,(R (R Z4792 u42 42) u72 72),Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5833 u103 103) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6611,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z1052,Z4997,Z1052,Z1052⟩,⟨(R u102 Z1959 102),Z6040,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4052,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1247,Z5178,Z1247,Z1247⟩,⟨Z2192,(R Z6222 u82 82),Z2192,Z2192⟩,⟨Z3114,(R Z7186 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z611,(R Z4654 u42 42),Z611,Z611⟩,⟨Z1470,(R Z5660 u120 120),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6476,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7396,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,(R (R Z4831 u42 42) u72 72),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5852 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2656 20),Z6676,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4885 u42 42) u72 72) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5890,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6721,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1089 24),(R Z5040 u42 42),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2095,Z6106,Z2095,Z2095⟩,⟨(R u90 Z3006 90),(R Z6916 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4180 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5366 u42 42),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u100 Z2270 100),Z6262,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u127 Z3166 127),(R Z7237 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4728 u120 120),Z669,Z669⟩,⟨(R Z1526 u26 26),(R Z5732 u42 42),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7695,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4909,Z969,Z969⟩,⟨(R u100 Z1858 100),Z5980,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2801 u120 120),(R Z6755 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5056,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2133,Z6151,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z7038 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R (R Z5412 u112 112) u120 120),Z1388,Z1388⟩,⟨Z2319,Z6308,Z2319,Z2319⟩,⟨Z3214,(R Z7270 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z705,(R Z4755 u72 72),Z705,Z705⟩,⟨(R u90 Z1543 90),(R Z5751 u120 120),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2545 49),Z6579,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z986 20),(R Z4959 u42 42),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1905 102),Z6018,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6819,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),(R Z4006 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u24 Z1192 24),(R Z5144 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2178,(R Z6192 u82 82),Z2178,Z2178⟩,⟨Z3091,Z7133,Z3091,Z3091⟩⟩,⟨⟨Z590,Z4551,Z590,Z590⟩,⟨(R u90 Z1421 90),Z5606,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2382 102),Z6432,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),Z7340,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4796 u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R (R Z5840 u42 42) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6619,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3805,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1070,(R Z5005 u42 42),Z1070,Z1070⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6063,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2961,Z6878,Z2961,Z2961⟩⟩,⟨⟨Z470,(R Z4092 u103 103),Z470,Z470⟩,⟨(R u90 Z1262 90),Z5182,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2210,(R Z6227 u82 82),Z2210,Z2210⟩,⟨Z3120,(R Z7197 u82 82),Z3120,Z3120⟩⟩,⟨⟨Z615,(R (R Z4661 u42 42) u120 120),Z615,Z615⟩,⟨Z1482,(R Z5688 u42 42),Z1482,Z1482⟩,⟨Z2477,Z6484,Z2477,Z2477⟩,⟨Z3264,Z7442,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),(R Z4838 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5858 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6683,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z4852 u42 42) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5864 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6695,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨(R u102 Z1968 102),Z6072,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6891,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4108 u112 112),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1287,(R Z5188 u112 112),Z1287,Z1287⟩,⟨Z2238,Z6236,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z7217 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4680 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z5694 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6496,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7640,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4891 u72 72) u120 120),Z917,Z917⟩,⟨(R Z1817 u103 103),Z5942,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2774 u38 38),Z6737,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1094,Z5045,Z1094,Z1094⟩,⟨(R Z2108 u42 42),Z6123,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3012,Z6980,Z3012,Z3012⟩⟩,⟨⟨Z507,(R Z4304 u120 120),Z507,Z507⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5397 u42 42),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u100 Z2283 100),Z6276,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3193,(R Z7243 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z684,(R Z4739 u72 72),Z684,Z684⟩,⟨(R u90 Z1531 90),(R Z5737 u42 42),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2533 113),Z6551,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,Z7760,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z975 20) 24),Z4916,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5992,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2820 63),(R Z6762 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3915,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),(R Z5085 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,Z6160,Z2166,Z2166⟩,⟨(R u127 Z3063 127),(R Z7048 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,(R Z4484 u103 103),Z567,Z567⟩,⟨Z1394,(R Z5440 u120 120),Z1394,Z1394⟩,⟨Z2345,Z6332,Z2345,Z2345⟩,⟨Z3223,(R Z7287 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z715,(R (R Z4765 u72 72) u120 120),Z715,Z715⟩,⟨Z1553,(R (R Z5822 u42 42) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6588,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z994 20),Z4986,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6027,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2930 49),Z6829,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4028 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1197 24),(R Z5170 u103 103),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2183,(R Z6203 u82 82),Z2183,Z2183⟩,⟨Z3099,(R Z7177 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z602,(R (R Z4636 u103 103) u112 112),Z602,Z602⟩,⟨(R u90 Z1432 90),(R Z5640 u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2397 u112 112),Z6455,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3253 127),Z7352,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4802 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),(R Z5845 u42 42),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2623 113),Z6656,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z790 79),(R (R Z4856 u72 72) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5869 u112 112) u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2719 49),Z6704,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1080 24),(R (R Z5032 u103 103) u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1989,Z6087,Z1989,Z1989⟩,⟨Z2994,(R Z6905 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u90 Z491 90),Z4120,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1320 90),Z5192,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨(R u127 Z3151 127),(R Z7227 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4700 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5702 u112 112) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2519 49),Z6512,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3273 63),Z7679,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z4897 u72 72),Z960,Z960⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5960,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2778 u38 38),Z6746,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,Z5049,Z1111,Z1111⟩,⟨Z2113,Z6132,Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6997,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4342 u42 42),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1366,(R Z5401 u42 42),Z1366,Z1366⟩,⟨Z2300,Z6283,Z2300,Z2300⟩,⟨Z3197,(R Z7247 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4746 u72 72),Z690,Z690⟩,⟨Z1535,Z5742,Z1535,Z1535⟩,⟨(R u113 Z2537 113),Z6559,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z7768,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z979 20),Z4920,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6774,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z356 24),(R Z3986 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z5127,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2170,(R Z6170 u82 82),Z2170,Z2170⟩,⟨Z3075,(R Z7052 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z579,(R Z4504 u120 120),Z579,Z579⟩,⟨(R u20 Z1402 20),Z5463,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2352,Z6408,Z2352,Z2352⟩,⟨Z3227,(R Z7291 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z719,(R Z4786 u72 72),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5826 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6596,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨(R u102 Z1956 102),(R Z6036 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2946 113),Z6844,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4040 u72 72) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R (R Z5175 u42 42) u120 120),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2187,(R Z6216 u82 82),Z2187,Z2187⟩,⟨Z3111,(R Z7183 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z606,(R Z4651 u42 42),Z606,Z606⟩,⟨(R Z1445 u84 84),(R Z5656 u42 42),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7389,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4811 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R (R Z5849 u42 42) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6668,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,Z5874,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6713,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3845,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R Z5037 u42 42),Z1086,Z1086⟩,⟨(R Z2001 u40 40),Z6095,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3003,(R Z6913 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z498,(R Z4162 u42 42),Z498,Z498⟩,⟨(R u90 Z1327 90),Z5351,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6255,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z7234 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4720 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z5706 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2525 113),Z6528,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7686,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),(R (R Z4901 u72 72) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5966,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u102 Z2796 102),(R Z6752 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3878,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5053 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z7034,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4358 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1376,Z5406,Z1376,Z1376⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨Z3201,(R Z7256 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z695,(R Z4750 u72 72),Z695,Z695⟩,⟨Z1540,(R Z5748 u112 112),Z1540,Z1540⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4949 u120 120),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z1894 u38 38),Z6012,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2872 24),Z6790,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z406,(R Z3992 u72 72),Z406,Z406⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5137,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2174,(R Z6186 u82 82),Z2174,Z2174⟩,⟨Z3086,Z7115,Z3086,Z3086⟩⟩,⟨⟨Z586,(R Z4542 u120 120),Z586,Z586⟩,⟨(R u20 Z1412 20),(R Z5507 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6416,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),Z7333,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,(R Z4793 u72 72),Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5834 u103 103) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u82 82),Z6612,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z1053,(R Z4998 u112 112),Z1053,Z1053⟩,⟨(R u102 Z1960 102),Z6052,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2955 113),Z6874,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,⟨Z1248,(R Z5179 u112 112),Z1248,Z1248⟩,⟨Z2193,(R Z6223 u82 82),Z2193,Z2193⟩,⟨Z3115,(R Z7187 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z612,(R (R Z4657 u42 42) u112 112),Z612,Z612⟩,⟨Z1471,Z5661,Z1471,Z1471⟩,⟨Z2470,Z6480,Z2470,Z2470⟩,⟨(R u127 Z3261 127),Z7423,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4834 u72 72) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2662 20),Z6677,(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4886 u42 42) u72 72) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5891,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6727,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1090 24),(R Z5041 u42 42),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2096,Z6108,Z2096,Z2096⟩,⟨(R u90 Z3007 90),Z6929,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4254,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5370 u120 120),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2271,Z6264,Z2271,Z2271⟩,⟨Z3175,(R Z7238 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4733 u72 72),Z671,Z671⟩,⟨(R u90 Z1527 90),(R Z5733 u42 42),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7696,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z971 20) 24),Z4910,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u100 Z1859 100),Z5984,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2806,(R Z6756 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,Z5077,Z1129,Z1129⟩,⟨Z2134,Z6152,Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R Z7041 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u42 42),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5413 u112 112),Z1389,Z1389⟩,⟨Z2341,Z6311,Z2341,Z2341⟩,⟨Z3218,(R Z7283 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z708,(R Z4756 u72 72),Z708,Z708⟩,⟨(R u90 Z1544 90),Z5752,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z4963 u120 120),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u102 Z1906 102),Z6019,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),Z6824,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4007 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z5145 u120 120),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2179,(R Z6195 u82 82),Z2179,Z2179⟩,⟨Z3092,Z7164,Z3092,Z3092⟩⟩,⟨⟨Z591,(R (R Z4621 u42 42) u103 103),Z591,Z591⟩,⟨(R u90 Z1423 90),Z5607,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u102 Z2383 102),Z6436,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z7341,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4797 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R Z5841 u42 42),Z1644,Z1644⟩,⟨(R u49 Z2598 49),Z6620,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3808,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1071,Z5006,Z1071,Z1071⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6064,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2965,Z6881,Z2965,Z2965⟩⟩,⟨⟨(R Z480 u26 26),(R Z4093 u42 42),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),(R Z5183 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2212,(R Z6228 u82 82),Z2212,Z2212⟩,⟨Z3121,(R Z7199 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z616,(R (R Z4663 u42 42) u120 120),Z616,Z616⟩,⟨Z1491,(R (R Z5689 u42 42) u112 112),Z1491,Z1491⟩,⟨(R Z2478 u40 40),Z6487,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),Z7481,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4845 u72 72) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5859 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2687 100),Z6684,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R Z4853 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5865 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2712 49),Z6696,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1077 24),Z5011,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1969 102),Z6080,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6899,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4109 u120 120),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1315 90),(R Z5189 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7222 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4684 u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1497,Z5696,Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6499,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7647,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z922 20),(R Z4892 u72 72),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5955,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2775,Z6738,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨Z2109,Z6124,Z2109,Z2109⟩,⟨Z3018,Z6982,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1341,(R Z5398 u42 42),Z1341,Z1341⟩,⟨Z2284,Z6278,Z2284,Z2284⟩,⟨Z3194,(R Z7244 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z686,(R Z4740 u72 72),Z686,Z686⟩,⟨(R u90 Z1532 90),(R Z5739 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z6552,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7765,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z4917 u112 112),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u100 Z1864 100),Z5995,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2824 63),(R Z6763 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3962 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5087,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,Z6163,Z2167,Z2167⟩,⟨Z3071,(R Z7049 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z569,(R Z4488 u42 42),Z569,Z569⟩,⟨(R u20 Z1399 20),(R Z5451 u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3224,(R Z7288 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z716,(R Z4766 u72 72),Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5823 u103 103),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6591,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z4987 u112 112),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6028,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2932 49),Z6837,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1198 24),(R Z5172 u42 42),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2184,(R Z6204 u82 82),Z2184,Z2184⟩,⟨Z3105,(R Z7178 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z603,(R Z4644 u103 103),Z603,Z603⟩,⟨(R u90 Z1433 90),Z5641,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2401,Z6456,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7353,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4807 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5846 u42 42),Z1655,Z1655⟩,⟨(R u113 Z2624 113),Z6660,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4857 u72 72),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u102 Z1755 102),(R (R Z5870 u112 112) u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2724,Z6707,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1081,(R (R Z5033 u103 103) u120 120),Z1081,Z1081⟩,⟨Z1990,Z6088,Z1990,Z1990⟩,⟨(R u90 Z2995 90),(R Z6906 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,⟨(R u90 Z1321 90),Z5316,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2249,Z6250,Z2249,Z2249⟩,⟨(R u127 Z3152 127),(R Z7228 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,(R Z5703 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2520 49),Z6520,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3274 63),Z7680,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z961,(R (R (R Z4898 u72 72) u112 112) u120 120),Z961,Z961⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5962 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2779 u38 38),(R Z6748 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1112,Z5050,Z1112,Z1112⟩,⟨Z2115,Z6135,Z2115,Z2115⟩,⟨(R u63 Z3025 63),Z7000,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4346,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,(R Z5402 u42 42),Z1369,Z1369⟩,⟨Z2301,Z6284,Z2301,Z2301⟩,⟨Z3198,(R Z7252 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z691,(R (R Z4747 u72 72) u112 112),Z691,Z691⟩,⟨(R u90 Z1537 90),(R Z5743 u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2538 113),Z6560,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7809,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),(R Z4945 u42 42),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1886,Z6007,Z1886,Z1886⟩,⟨(R (R Z2855 u103 103) u120 120),Z6775,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z3987 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1185 24),(R Z5131 u42 42),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2171,(R Z6172 u82 82),Z2171,Z2171⟩,⟨Z3082,Z7065,Z3082,Z3082⟩⟩,⟨⟨Z580,Z4512,Z580,Z580⟩,⟨(R u20 Z1403 20),(R Z5496 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,Z6411,Z2358,Z2358⟩,⟨Z3228,(R Z7292 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z720,(R Z4787 u72 72),Z720,Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5828 u103 103) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z6600,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R Z4995 u42 42),Z1048,Z1048⟩,⟨(R u102 Z1957 102),Z6038,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),Z6845,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4044 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1202 24),(R Z5176 u42 42),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2188,(R Z6219 u82 82),Z2188,Z2188⟩,⟨Z3112,(R Z7184 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z607,(R Z4652 u42 42),Z607,Z607⟩,⟨Z1452,Z5658,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6472,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z7392,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4812 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5850 u42 42) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6672,Z2645,Z2645⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4883 u42 42) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),Z5882,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6714 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1087 24),(R (R Z5038 u42 42) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2002 u40 40),(R Z6103 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z3004 90),(R Z6914 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4172,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1330 90),Z5352,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6256,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z7235 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4721 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z5726 u103 103),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6532,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7693,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z4902 u72 72) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5968,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 Z2798 102),(R Z6753 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3879,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1126 u88 88),(R Z5054 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2130,Z6147,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z7036,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4360 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R Z5408 u112 112),Z1381,Z1381⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3208,(R Z7263 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z702,(R Z4752 u72 72),Z702,Z702⟩,⟨Z1541,(R Z5749 u112 112),Z1541,Z1541⟩,⟨(R u49 Z2543 49),Z6571,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z984 20),Z4950,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1896 u38 38),Z6015,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2874 24),Z6791,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4000 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5141 u42 42),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2175,(R Z6187 u82 82),Z2175,Z2175⟩,⟨Z3087,Z7116,Z3087,Z3087⟩⟩,⟨⟨Z587,(R Z4543 u120 120),Z587,Z587⟩,⟨Z1413,(R Z5601 u42 42),Z1413,Z1413⟩,⟨(R u102 Z2379 102),Z6420,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3241 63),Z7338,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4794 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,(R Z5838 u42 42),Z1606,Z1606⟩,⟨Z2594,Z6615,Z2594,Z2594⟩,Z3465⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3794,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1059,(R Z4999 u120 120),Z1059,Z1059⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6055,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2956 113),Z6875,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨(R Z1259 u26 26),(R Z5180 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2203,(R Z6224 u82 82),Z2203,Z2203⟩,⟨Z3118,(R Z7190 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z613,(R (R Z4658 u42 42) u112 112),Z613,Z613⟩,⟨Z1478,Z5662,Z1478,Z1478⟩,⟨(R Z2475 u40 40),Z6482,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3262 127),Z7431,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4835 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2665 20),Z6679,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z876 20),(R (R Z4887 u42 42) u72 72),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1791,Z5918,Z1791,Z1791⟩,⟨Z2753,Z6729,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),Z5042,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2104 u42 42),Z6112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u90 Z3009 90),Z6930,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z503,(R Z4301 u120 120),Z503,Z503⟩,⟨(R u90 Z1337 90),Z5372,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2272,Z6270,Z2272,Z2272⟩,⟨Z3177,(R Z7239 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z676,(R Z4735 u72 72),Z676,Z676⟩,⟨Z1528,(R (R Z5734 u42 42) u112 112),Z1528,Z1528⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7733,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z972 20),(R Z4913 u103 103),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1860 100),Z5987,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2811 63),(R Z6759 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,(R Z5081 u42 42),Z1167,Z1167⟩,⟨Z2135,Z6155,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7042 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4458 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5414 u112 112),Z1390,Z1390⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨Z3220,(R Z7284 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z710,(R Z4757 u72 72),Z710,Z710⟩,⟨(R u90 Z1545 90),(R (R Z5817 u42 42) u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2547 49),Z6583,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z988 20) 24),Z4980,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u102 Z1907 102),Z6020,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2921 49),Z6825,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4008 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z5147,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2180,(R Z6196 u82 82),Z2180,Z2180⟩,⟨Z3093,Z7165,Z3093,Z3093⟩⟩,⟨⟨Z593,(R (R Z4624 u42 42) u103 103),Z593,Z593⟩,⟨(R u90 Z1424 90),(R (R Z5635 u42 42) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u102 Z2391 102),Z6440,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3250 127),Z7342,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4798 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,(R Z5842 u42 42),Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6623,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3810,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1072,Z5007,Z1072,Z1072⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6067,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2966,Z6882,Z2966,Z2966⟩⟩,⟨⟨(R Z481 u42 42),Z4098,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u90 Z1265 90),(R Z5184 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2214,(R Z6231 u82 82),Z2214,Z2214⟩,⟨Z3122,(R Z7200 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z617,(R (R Z4664 u42 42) u120 120),Z617,Z617⟩,⟨Z1493,(R (R Z5690 u42 42) u120 120),Z1493,Z1493⟩,⟨(R Z2479 u40 40),Z6488,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),Z7567,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4846 u72 72) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R Z5860 u120 120),Z1712,Z1712⟩,⟨(R (R Z2695 u84 84) u120 120),Z6688,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27765 ok27765)
