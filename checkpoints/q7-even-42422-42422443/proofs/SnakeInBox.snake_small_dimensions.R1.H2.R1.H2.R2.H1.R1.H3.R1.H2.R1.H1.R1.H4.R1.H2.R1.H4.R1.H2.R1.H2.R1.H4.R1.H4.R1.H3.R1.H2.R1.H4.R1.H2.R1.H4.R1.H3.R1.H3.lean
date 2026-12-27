import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s32903 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8657838145) (lf 9002920916466635718676) (lf 155653)) (node (lf 2214830105) (lf 13691543628) (lf 2214830105) (lf 2214830105)) (node (lf 103916399665309) (lf 117661435084876) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564517) (lf 909832140437930040) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3309863) (lf 7231925411090868355114) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 1080983770423492698) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 581701) (lf 7527136373262611120182) (lf 581701) (lf 581701)) (node (lf 139104396091597) (lf 909804095508938760) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013707411) (lf 3211609) (lf 8560172059089269456956) (lf 12013707411)) (node (lf 33538930286613) (lf 117657945423896) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101190289) (lf 122606552645640) (lf 15101190289) (lf 15101190289)) (node (lf 66528306044981) (lf 1044942872669356040) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269787) (lf 878297594512916496) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 8264952078723155656732) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846119067) (lf 1044916484390510612) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 7453376395475658784780) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7748434241857140441124) (lf 1597579)) (node (lf 15100813457) (lf 1008913530592428078) (lf 15100813457) (lf 15100813457)) (node (lf 516143) (lf 131956025983066) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 891820491177246788) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 3326259) (lf 8560118010396182773810) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 6862891436130552741904) (lf 16040452267) (lf 16040452267)) (node (lf 99740291233317385788735498) (lf 7896125303430559924288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1062930883167813640) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 3162467) (lf 9002902928456405270596) (lf 99516071190675)) (node (lf 134702859460787) (lf 7084369463003828371480) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698602707) (lf 115455096930312) (lf 14698602707) (lf 14698602707)) (node (lf 136905641205941) (lf 1099008059235991560) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 33537051025429) (lf 878297595049787416) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622839) (lf 9298239962830412316700) (lf 16711622839) (lf 16711622839)) (node (lf 16980385949) (lf 909832139095752740) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025498824900668) (lf 7231862348601457147924) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 7748515306650433257508) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 1135014320695902262) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559289) (lf 9150503890549486485550) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 1044957722384859206) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956871) (lf 3375425) (lf 8560181060790966075442) (lf 9731956871)) (node (lf 32439284441139) (lf 138548129792016) (lf 32439284441139) (lf 32439284441139)) (node (lf 1495237412451287052) (lf 8265105227498765598796) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194345) (lf 828755793682972680) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910023) (lf 3539313) (lf 9003074066341757288518) (lf 1677910023)) (node (lf 9002839869819446395028) (lf 8043708241229526974488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667603) (lf 860285394758287372) (lf 7986667603) (lf 7986667603)) (node (lf 16577880279) (lf 7305649320498383061004) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638229) (lf 1134990677302861848) (lf 103914654638229) (lf 103914654638229)) (node (lf 67623924949035) (lf 112162266251316) (lf 67623924949035) (lf 67623924949035)) (node (lf 2105569) (lf 882796792805621798) (lf 2105569) (lf 2105569)) (node (lf 1056863) (lf 7305712375291212873748) (lf 1056863) (lf 1056863)))) (node (node (node (lf 891803995751956615) (lf 3522845) (lf 9003074047650059616292) (lf 891803995751956615)) (node (lf 15503646887) (lf 1080976073842098252) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 8043645206227906461748) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1098993765584724050) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956877) (lf 3293515) (lf 7748515317645549535288) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 8265123208911926280208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130305886822541) (lf 9298167937122211463254) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255332435) (lf 882806686598234120) (lf 8255332435) (lf 8255332435))) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 1098955282677751820) (lf 712729) (lf 712729)) (node (lf 141303956283625) (lf 8560117989505461846028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778263) (lf 1080971123422527516) (lf 778263) (lf 778263)) (node (lf 9224227823600260169882) (lf 105565599039546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 882810542271004722) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 7748479269057321205780) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050817) (lf 9003074038853966594068) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 14362894422) (lf 2214797329) (lf 2214797329)) (node (lf 139101174472861) (lf 136353133035596) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 1044957721445335096) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3260715) (lf 8560118005998136262698) (lf 1155085)) (node (lf 1053944579064422562) (lf 1117015865977405536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 581641) (lf 9298023804341949300790) (lf 581641) (lf 581641)) (node (lf 1080994218402152652) (lf 1098955282677071880) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161240211) (lf 3359067) (lf 8560181066288524214332) (lf 14161240211)) (node (lf 64325255864341) (lf 136349643374616) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429406412) (lf 105015708942344) (lf 131956429406412) (lf 131956429406412)) (node (lf 13724936103172250681396) (lf 1044943972181000200) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3959644179) (lf 927831143100301328) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023577) (lf 8264979100320919928860) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101288653) (lf 1098983322371915796) (lf 15101288653) (lf 15101288653)) (node (lf 16846250203) (lf 9002902897670079692812) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3350935) (lf 7231952429390097743908) (lf 1089541)) (node (lf 319523) (lf 963877534721294388) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 909834883244310596) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095555379332) (lf 3424567) (lf 7453331380370105925682) (lf 918820095555379332)) (node (lf 96218744414351) (lf 9297861653864642740240) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410416439435) (lf 9150503900445091135552) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 801730896981164040) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 3342691) (lf 8560235113882099269700) (lf 86321931657349)) (node (lf 103916265447573) (lf 8855256894083166552088) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728709) (lf 129755190755336) (lf 1728709) (lf 1728709)) (node (lf 9298276040563618513076) (lf 6936642381429482881036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85835946946058649289785356) (lf 864780748853870616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136902151184565) (lf 102266258800686) (lf 136902151184565) (lf 136902151184565)) (node (lf 1135030266031079580) (lf 1044940127917113380) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980598973) (lf 9002749779680795328532) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 7453376408669798318116) (lf 13221798021)) (node (lf 1368103) (lf 1008908582051905594) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 945866978798223434) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222791) (lf 3506497) (lf 9002920932959310135346) (lf 11745222791)) (node (lf 63225878470707) (lf 7527082309176361648144) (lf 63225878470707) (lf 63225878470707)) (node (lf 13758980237) (lf 8265123241897275113548) (lf 13758980237) (lf 13758980237)) (node (lf 16175177961) (lf 1062942977795899400) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838921751) (lf 3228021) (lf 8707908148962381332554) (lf 5838921751)) (node (lf 31339772796967) (lf 8265105198911463276568) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 882810539720867852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894365) (lf 10940022812) (lf 12684894365) (lf 12684894365)) (node (lf 103916399648923) (lf 123157382692916) (lf 103916399648923) (lf 103916399648923)) (node (lf 827459) (lf 1044957720237375526) (lf 827459) (lf 827459)) (node (lf 974943) (lf 9002812830075578630164) (lf 974943) (lf 974943)))) (node (node (node (lf 1138699) (lf 3473695) (lf 7231925408891845099558) (lf 1138699)) (node (lf 1515687) (lf 1135019264605519939) (lf 1515687) (lf 1515687)) (node (lf 6912925767) (lf 9298023803242437673012) (lf 6912925767) (lf 6912925767)) (node (lf 1941613) (lf 1099005865245966440) (lf 1941613) (lf 1941613))) (node (node (lf 1187981) (lf 3408207) (lf 7453376419664914595896) (lf 1187981)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 12322920488879339913230) (lf 105014501302310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 1044936275599491080) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893641) (lf 3539325) (lf 1677893641) (lf 1677893641)) (node (lf 135801968320663) (lf 113260167282716) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967193) (lf 860280997248581652) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284712) (lf 7305757406889440149516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319063) (lf 11678277678) (lf 1319063) (lf 1319063)) (node (lf 68723839311931) (lf 131953878499386) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 7305793440084505690132) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 6789167521225479897124) (lf 1335429)) (node (lf 6509830161) (lf 16107462768) (lf 6509830161) (lf 6509830161)) (node (lf 9298023808194401697948) (lf 123159127523406) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676901) (lf 882808887433527356) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3408175) (lf 9002893906963499352106) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 5756068777307456864272) (lf 1433647) (lf 1433647)) (node (lf 7046995977) (lf 9150666024534118629430) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 801722100888010760) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3539291) (lf 8560199080687033729084) (lf 29139004497941)) (node (lf 64324987297813) (lf 6715425574329711493144) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429389968) (lf 107758515421192) (lf 131956429389968) (lf 131956429389968)) (node (lf 139104933028083) (lf 1044946171204288520) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550643867) (lf 981891930814890000) (lf 12550643867) (lf 12550643867)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072795) (lf 860288694903832612) (lf 2072795) (lf 2072795)) (node (lf 2072701) (lf 8560235083095773691916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8707691955289546227748) (lf 4630585349)) (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 138555109113976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1044942872669577284) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3359035) (lf 7305793456577180106802) (lf 3154255887)) (node (lf 1974447) (lf 102264245534736) (lf 1974447) (lf 1974447)) (node (lf 8634004080183119200394) (lf 9150593972437638709312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 891802890870751240) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3309933) (lf 9003056050843736145988) (lf 10268876933)) (node (lf 134702591025301) (lf 8265006119719660945432) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400341) (lf 134148203995144) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 7748299120674179547148) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478020865789331144716) (lf 927848735823216664) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526425) (lf 117659421818926) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 1062939679261450276) (lf 778327) (lf 778327)) (node (lf 17249050813) (lf 6789167512429386874900) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 8560199067492894195748) (lf 4764803079)) (node (lf 56628540137479) (lf 1116999922857476160) (lf 56628540137479) (lf 56628540137479)) (node (lf 1630403) (lf 9150404814656219037748) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1062960569982378058) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3227973) (lf 9003056040948131495986) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 7527136352371890192400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1679557) (lf 9150593979034708475980) (lf 1679557) (lf 1679557)) (node (lf 17248952553) (lf 882803388063301640) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429659287) (lf 3252619) (lf 9003074085033454960744) (lf 14429659287)) (node (lf 30239992635415) (lf 9150566928849641881624) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 945860934504169484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 6789203536828359393292) (lf 8121131113) (lf 8121131113))) (node (node (lf 12684861581) (lf 878300893853155356) (lf 12684861581) (lf 12684861581)) (node (lf 138001394393243) (lf 102266795671606) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 7453313349478921994260) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2885902347) (lf 3195173) (lf 8707709970787567370278) (lf 2885902347)) (node (lf 1908901) (lf 1117005970372755534) (lf 1908901) (lf 1908901)) (node (lf 127008023109831) (lf 9298077846437966217268) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 1099008059235991647) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1812111379) (lf 3162451) (lf 8707773031077955321912) (lf 1812111379)) (node (lf 64325255864371) (lf 9297861658262689251352) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040714439) (lf 105012755791880) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 891816085010481160) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 131951865233436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 882810540257738772) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153058410315186360) (lf 8707709956493916209164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269911) (lf 13087703092) (lf 1269911) (lf 1269911)) (node (lf 35738221977629) (lf 113262583201856) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 1062954527366152242) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 8707745989688981749780) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 6936777502612443775012) (lf 1335431)) (node (lf 12953329821) (lf 16912769148) (lf 12953329821) (lf 12953329821)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1044957721713770556) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3162419) (lf 6936804531906789441586) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 7084234350616960499728) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99740291233317385855918146) (lf 9298122885732774887482) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 891794094777597960) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3473761) (lf 9003056046445689634876) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 8043591147639215128600) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512453668972421186) (lf 122608834625544) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028069) (lf 1062964968028782600) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698373275) (lf 878287699444989976) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 2072801) (lf 882795693293994020) (lf 2072801) (lf 2072801)) (node (lf 14020102025499227619436) (lf 9003074034455920082956) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 8560136017098110894116) (lf 2483200005)) (node (lf 1315079680977813508) (lf 981891933365026870) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 106115557171361) (lf 8043591159733843034158) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 1098986074036666436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239495) (lf 3506491) (lf 8707746006181656166450) (lf 3154239495)) (node (lf 1974417) (lf 119856431841296) (lf 1974417) (lf 1974417)) (node (lf 59928551710789) (lf 9298276011418640646208) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 1098968476816801800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12147925125) (lf 3408241) (lf 9002920943954426413126) (lf 12147925125)) (node (lf 134702322458773) (lf 8043699234030272217112) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 860277698176778252) (lf 16443285653) (lf 16443285653)) (node (lf 16712130803) (lf 6567779557548658819084) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186381) (lf 1008913529116033048) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405433594008) (lf 138550143057966) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 16980484285) (lf 8560054943508725055508) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 8707809048879858073636) (lf 13355835527)) (node (lf 12282355879) (lf 981896879892283468) (lf 12282355879) (lf 12282355879)) (node (lf 11953940561512599404548) (lf 8264979113515059462196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726091) (lf 1044957723190165586) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691971784716) (lf 3211591) (lf 8560136028093227171896) (lf 1224996691971784716)) (node (lf 133603213615283) (lf 8265060158517142978576) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679501) (lf 8043744299713359953998) (lf 1679501) (lf 1679501)) (node (lf 8255348851) (lf 1044932977064558600) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 9298167903037351002136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 1044957718492545036) (lf 794711) (lf 794711)) (node (lf 113643749955258445950943288) (lf 9002812825677532119052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778273) (lf 927848736091652124) (lf 778273) (lf 778273)) (node (lf 7010609527555859234970) (lf 123157516910646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1098983323848310826) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 9002839851673342902292) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11476770955) (lf 3326245) (lf 8707745999584586399782) (lf 11476770955)) (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 963883583311200390) (lf 8855446060660679245876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788191944845590604) (lf 828739301008310280) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570256915) (lf 3293523) (lf 9003074058645175894072) (lf 5570256915)) (node (lf 29140480991253) (lf 102264782405656) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101190349) (lf 81370235961352) (lf 15101190349) (lf 15101190349)) (node (lf 2007157) (lf 1062952873400696840) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 1335363) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339772813337) (lf 8264925057125391384604) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569931) (lf 909808494965243924) (lf 14698569931) (lf 14698569931)) (node (lf 8389615675) (lf 7748515293456293724172) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 12482797626) (lf 1237135) (lf 1237135)) (node (lf 11658900736126696718364) (lf 131954281152576) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 860290895269298232) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155655) (lf 17249050873) (lf 8560235087493820203028) (lf 155655)) (node (lf 2214830097) (lf 13690830915) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021045) (lf 119860458373196) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778560549) (lf 909828286174543928) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624369291) (lf 3326247) (lf 9002812842170206535722) (lf 13624369291)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047012421) (lf 8265006136212335362102) (lf 7047012421) (lf 7047012421)) (node (lf 139104127590605) (lf 945832893064773640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3277145) (lf 8707746011679214305340) (lf 12013723795)) (node (lf 64325524332597) (lf 119856968712216) (lf 64325524332597) (lf 64325524332597)) (node (lf 16175079629) (lf 105014500835336) (lf 16175079629) (lf 16175079629)) (node (lf 68727329300533) (lf 1062957271447273480) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1946378251) (lf 878301992559493136) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542169) (lf 8855247889082935050268) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 1044957719029415956) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 7748524300655548481548) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3293443) (lf 8560090981101837107236) (lf 1335443)) (node (lf 15101075617) (lf 1116999921649516590) (lf 15101075617) (lf 15101075617)) (node (lf 1581247) (lf 136354072559706) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 891820484734795844) (lf 7986798631) (lf 7986798631))) (node (node (lf 918813498284261508) (lf 3424565) (lf 8707691962986127622194) (lf 918813498284261508)) (node (lf 11745419407) (lf 7084252365015470014480) (lf 11745419407) (lf 11745419407)) (node (lf 129206509478091) (lf 8043699256020504772672) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 1098959680723648520) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 3228003) (lf 7748542345840383574084) (lf 10268876947)) (node (lf 99517816152213) (lf 7527091320773662916632) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 127556167467016) (lf 16309215443) (lf 16309215443)) (node (lf 16712114357) (lf 6051198665889813790732) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888187405) (lf 878300893584719896) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297241) (lf 9298275991627431346204) (lf 136901614297241) (lf 136901614297241)) (node (lf 2072781) (lf 909817291058266148) (lf 2072781) (lf 2072781)) (node (lf 16980599029) (lf 7305649324896429572116) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 12148056197) (lf 918841538850160698) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 9150593962542034059310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803303) (lf 1062958370959122502) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892722831) (lf 3408193) (lf 9002902918560800620594) (lf 13892722831)) (node (lf 30240126951443) (lf 6641611572038928285712) (lf 30240126951443) (lf 30240126951443)) (node (lf 13758980293) (lf 8855401037858544992332) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 882798990016725000) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691192343) (lf 3424627) (lf 8560235117180634153034) (lf 3691192343)) (node (lf 9002857884217955877012) (lf 8265069170114444247064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151127) (lf 860288693293219852) (lf 5839151127) (lf 5839151127)) (node (lf 16577880247) (lf 7453223273088327909388) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813397) (lf 1134996726496591896) (lf 10805813397) (lf 10805813397)) (node (lf 94905178124558541550665754) (lf 113261777895476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843361) (lf 909832139229970470) (lf 1843361) (lf 1843361)) (node (lf 1007735) (lf 7453286327881157722132) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13745036271623) (lf 3359007) (lf 7231889380094826070054) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1117004870861127756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839118407) (lf 8265006135112823734324) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 1062977068226936936) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187983) (lf 3342667) (lf 8560172056890246201400) (lf 1187983)) (node (lf 8929043885775664726162) (lf 8855419019271705673744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906480269) (lf 8855446081551400173658) (lf 15906480269) (lf 15906480269)) (node (lf 8255332403) (lf 891813885987192840) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669491) (lf 102265050841116) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885273) (lf 860277698713649172) (lf 8120885273) (lf 8120885273)) (node (lf 141303956283577) (lf 8707691942095406694412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778255) (lf 1116982328255512604) (lf 778255) (lf 778255)) (node (lf 1548349) (lf 112162668904506) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 882803389875388466) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 8560136008302017871892) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1106053) (lf 17249018097) (lf 6789149506826970382372) (lf 1106053)) (node (lf 4362346521) (lf 14631067738) (lf 4362346521) (lf 4362346521)) (node (lf 139100905971869) (lf 138552156323916) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638241445) (lf 1062954527768805432) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 3309867) (lf 9002839863767970807850) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 1135030264486920288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7047012361) (lf 7896125297933001785398) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416012) (lf 738671705165299720) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14161436819) (lf 3391835) (lf 8707755018878469062716) (lf 14161436819)) (node (lf 33538661720085) (lf 138548666662936) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159128408208) (lf 101161445556232) (lf 123159128408208) (lf 123159128408208)) (node (lf 13724918087124272316468) (lf 1062958370958917640) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107389979) (lf 927848735286345744) (lf 6107389979) (lf 6107389979)) (node (lf 11511056563710617616408) (lf 9150422815860589019164) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980386011) (lf 860278799299035172) (lf 16980386011) (lf 16980386011)) (node (lf 16846250171) (lf 7748542315054057996300) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3408135) (lf 7305739405685070168100) (lf 872488965)) (node (lf 352291) (lf 1008913530995081268) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3506487) (lf 8560136024794692288562) (lf 1171471)) (node (lf 8781505959233624260750) (lf 95667175669776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129206509461643) (lf 9298077853035035983936) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 828752495148040200) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 3211625) (lf 8707809066472044118084) (lf 99516339658901)) (node (lf 134702859493557) (lf 9150404799263056248856) (lf 134702859493557) (lf 134702859493557)) (node (lf 2007251) (lf 129749620613128) (lf 2007251) (lf 2007251)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 878307490654584856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 105564793733166) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1044925280483532836) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 6936723450620822208532) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 882795696851353733) (lf 3522833) (lf 8560181053094384680996) (lf 882795696851353733)) (node (lf 30239724199943) (lf 1008913531397734458) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 8043600170231632674868) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1044946177043005514) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3522881) (lf 8560235103986494619698) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 8855247882485865283600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758980293) (lf 8855419052257054507084) (lf 13758980293) (lf 13758980293)) (node (lf 16175177961) (lf 1098971775351734280) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893331) (lf 3277173) (lf 9003056054142271029322) (lf 10268893331)) (node (lf 65424767508531) (lf 9150548914451132366872) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164759) (lf 882782499154460684) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 9002749775282748817420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386137229) (lf 10469531676) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393267) (lf 131953475846196) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 1062954526560845862) (lf 876647) (lf 876647)) (node (lf 909407) (lf 6936804515414115024916) (lf 909407) (lf 909407)))) (node (node (node (lf 2885787659) (lf 3490079) (lf 9002812839971183280166) (lf 2885787659)) (node (lf 1908903) (lf 1135019269370642508) (lf 1908903) (lf 1908903)) (node (lf 56630151012359) (lf 7896125296833490157620) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129722712141) (lf 1099005860212703327) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1319057) (lf 3457359) (lf 8560181064089500958776) (lf 1319057)) (node (lf 33538930286643) (lf 7895909108658213191704) (lf 33538930286643) (lf 33538930286643)) (node (lf 13893198023) (lf 107764958093380) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 1062950674377408520) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991257) (lf 860285395295158292) (lf 991257) (lf 991257)) (node (lf 9445854497302812360888) (lf 7453331359479384997900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319055) (lf 11677491246) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 945860937054306354) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 7453367392674450538516) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 7305676355290286866468) (lf 1597573)) (node (lf 6510092321) (lf 16644333688) (lf 6510092321) (lf 6510092321)) (node (lf 1135012671898730652) (lf 136353267253326) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 909830485197799484) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3440943) (lf 8560181056392919564330) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 83572547584016) (lf 25841409253391) (lf 25841409253391)) (node (lf 860169) (lf 9298276005921082507318) (lf 860169) (lf 860169)) (node (lf 7584211051) (lf 828743699054886920) (lf 7584211051) (lf 7584211051))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 8707773033276978577468) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 122608700391432) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 1062960569982205960) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550627475) (lf 1008913528579162128) (lf 12550627475) (lf 12550627475)) (node (lf 12416639157) (lf 9150449837458353291292) (lf 12416639157) (lf 12416639157)) (node (lf 1794205) (lf 828752497765449764) (lf 1794205) (lf 1794205)) (node (lf 68727732084845) (lf 9002956940865608237068) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 9002839860469435924516) (lf 1409392645)) (node (lf 1400995) (lf 878307492667850806) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601568) (lf 6862999539014284247086) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1044957722250641476) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3391803) (lf 7453367409167124955186) (lf 5301739535)) (node (lf 16174669969) (lf 105562780467216) (lf 16174669969) (lf 16174669969)) (node (lf 8634058123378647646346) (lf 9298167925027583557696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 909817289648668680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12147957909) (lf 3342701) (lf 9003074065242245660740) (lf 12147957909)) (node (lf 103915996881045) (lf 8855301930079440338968) (lf 103915996881045) (lf 103915996881045)) (node (lf 2007237) (lf 134155384815624) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799912972) (lf 963859940656201752) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 1098983323445657636) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 7231889370199221420052) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 8707773020082839044132) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 927853686511222860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 9297978767246163886132) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1098989367538212938) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 3260741) (lf 9003074055346641010738) (lf 9346855575561)) (node (lf 102816619602099) (lf 8265006115321614434320) (lf 102816619602099) (lf 102816619602099)) (node (lf 15906480325) (lf 9298167931624653324364) (lf 15906480325) (lf 15906480325)) (node (lf 1974505) (lf 891810587452260360) (lf 1974505) (lf 1974505))) (node (node (lf 12282159251) (lf 3424633) (lf 12282159251) (lf 12282159251)) (node (lf 65424633258023) (lf 9298140881439586730008) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 945832893937762316) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 6936777489418304241676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6936696433977169445004) (lf 878301993364799516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 882798991828877354) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 7748461254658811691028) (lf 2105583) (lf 2105583)))) (node (node (node (lf 5033517067) (lf 3227941) (lf 7305793449980110340134) (lf 5033517067)) (node (lf 15637880997) (lf 981902379597906006) (lf 15637880997) (lf 15637880997)) (node (lf 118211393151111) (lf 8265105214304626065460) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 666609712007053320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3195219) (lf 9002956965054864048184) (lf 3422724115)) (node (lf 33538661834789) (lf 95667712540696) (lf 33538661834789) (lf 33538661834789)) (node (lf 13893165199) (lf 76972189384712) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 909830483788398600) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715631349909) (lf 3473791) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 136349911810076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 882786897200971796) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058410180968632) (lf 9002857861673805905932) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1269903) (lf 12215148598) (lf 1269903) (lf 1269903)) (node (lf 68723839311925) (lf 117660629778496) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 1098976173398417458) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 9002893894868871446548) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 7231925407792333471780) (lf 1597575)) (node (lf 10805780625) (lf 918841538044854318) (lf 10805780625) (lf 10805780625)) (node (lf 532543) (lf 131955757547606) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3227955) (lf 7231952437086679138354) (lf 112710479126669)) (node (lf 11142328850567594819598) (lf 8043465042451602014224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99739700883462732043010058) (lf 9150566947541339553850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 909808493555515400) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931262867980292) (lf 3490145) (lf 7453376426261984362564) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 8264952076524132401176) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470404365078690807826) (lf 111063492804616) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980582645) (lf 1098993765584617480) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618171440365453450) (lf 10939990040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288719513) (lf 8855419025868775440412) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843357) (lf 891817740586237988) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227619388) (lf 6567779561946705330196) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 9002857874867945439268) (lf 4630683653)) (node (lf 1315106070263537698) (lf 1008913531129298998) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 141300197728441) (lf 8264952088618760306734) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 1098986069003329604) (lf 1908841) (lf 1908841))) (node (node (lf 5301723143) (lf 3522875) (lf 9002893911361545863218) (lf 5301723143)) (node (lf 16174817425) (lf 123154966773776) (lf 16174817425) (lf 16174817425)) (node (lf 42336231399437) (lf 7896134317226884448332) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 882796790993436680) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 8560235114981610897478) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 8265060162915189489688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154513055892) (lf 738667311078342668) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361549) (lf 1080971123154092056) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 100067638165556) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 6789203541226405904404) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 9002956954059747770404) (lf 11208417415)) (node (lf 11745419399) (lf 981896882039767116) (lf 11745419399) (lf 11745419399)) (node (lf 13758931077) (lf 9297996781644673400884) (lf 13758931077) (lf 13758931077)) (node (lf 15906726059) (lf 1062964973599031378) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784712) (lf 3162443) (lf 9002857885863061717048) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 9150503874056812068880) (lf 102816619585683) (lf 102816619585683)) (node (lf 15906480269) (lf 8855419053356566134862) (lf 15906480269) (lf 15906480269)) (node (lf 7852679251) (lf 1062947375842476040) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 3219847) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967255) (lf 1062954524816015372) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554793) (lf 7231952416195958210572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 221207) (lf 963877533110681628) (lf 221207) (lf 221207)) (node (lf 9224227824150620029098) (lf 131953610063926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1098971775352168490) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 7231970434992514236436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13624254603) (lf 3162407) (lf 9002893904764476096550) (lf 13624254603)) (node (lf 58827831894059) (lf 1135024764781297750) (lf 58827831894059) (lf 58827831894059)) (node (lf 1035941177349128326) (lf 9298167918430513791028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314358860) (lf 846753699786227720) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570453523) (lf 3342675) (lf 7305793462074738245692) (lf 5570453523)) (node (lf 64324987412517) (lf 105563317338136) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174932173) (lf 122605478772744) (lf 16174932173) (lf 16174932173)) (node (lf 66528306159669) (lf 1098981670956531720) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 101165338640532) (lf 878285499884830736) (lf 101165338640532) (lf 101165338640532)) (node (lf 66524279136309) (lf 6715425576528734748700) (lf 66524279136309) (lf 66524279136309)) (node (lf 16846119123) (lf 945860935041040404) (lf 16846119123) (lf 16846119123)) (node (lf 8255332411) (lf 8560172032700990390284) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564823) (lf 12886237248) (lf 1564823) (lf 1564823)) (node (lf 106115557187765) (lf 136352327729216) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693637) (lf 882810542673657912) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 7748542319452104507412) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155659) (lf 17249050865) (lf 8707908119275567382548) (lf 155659)) (node (lf 4362346525) (lf 13825761358) (lf 4362346525) (lf 4362346525)) (node (lf 106115557138589) (lf 123158993305676) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906709733) (lf 945860937456959544) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3162411) (lf 7231952432688632627242) (lf 13624500363)) (node (lf 129205167022219) (lf 1135026965952036954) (lf 129205167022219) (lf 129205167022219)) (node (lf 4765294601) (lf 8855301946572114755638) (lf 4765294601) (lf 4765294601)) (node (lf 9298240007368016167116) (lf 1044912086343319560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3293529) (lf 9002893916859104002108) (lf 14161207443)) (node (lf 31339638464533) (lf 123155503644696) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101173905) (lf 105014769303560) (lf 15101173905) (lf 15101173905)) (node (lf 13724936103172250681444) (lf 1098986069003108360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959660571) (lf 918823943845543952) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023605) (lf 7084369465202851627036) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 8560181039900245147660) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 3318163) (lf 9002812838871671652388) (lf 1597587)) (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095555379338) (lf 3359031) (lf 9002839868166017318962) (lf 918820095555379338)) (node (lf 16040452263) (lf 8264843985735028801552) (lf 16040452263) (lf 16040452263)) (node (lf 113813212455051) (lf 8265060184905422045248) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 747687700647411720) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 3260771) (lf 8560199085085080240196) (lf 10537312403)) (node (lf 134702322573477) (lf 7600878297068635340824) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 127550328922120) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 6567707499954620760076) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 878301993096364056) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 98967723868206) (lf 12953526453) (lf 12953526453)) (node (lf 1679517) (lf 945860936114782244) (lf 1679517) (lf 1679517)) (node (lf 16980599021) (lf 8560027921910960783380) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 15369412773) (lf 963877535123947578) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 6863008549512073887796) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 1098987173548294214) (lf 16712016103) (lf 16712016103))) (node (node (lf 11745222795) (lf 3440961) (lf 7748542335944778924082) (lf 11745222795)) (node (lf 32439150206995) (lf 6715425569931664982032) (lf 32439150206995) (lf 32439150206995)) (node (lf 1679563) (lf 9150548943038434689100) (lf 1679563) (lf 1679563)) (node (lf 1974511) (lf 891806189405683720) (lf 1974511) (lf 1974511))) (node (node (lf 5838675991) (lf 3178869) (lf 8707809069770579001418) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 9150512885654113337368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 828739303625916428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 7748371178268217606156) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 1134990677303123992) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550600218) (lf 117659824472116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 945860936248999974) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 7748434233061047418900) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1677860873) (lf 3408159) (lf 6789203551122010554406) (lf 1677860873)) (node (lf 1368229) (lf 1135019264605519907) (lf 1368229) (lf 1368229)) (node (lf 6912860231) (lf 8855301945472603127860) (lf 6912860231) (lf 6912860231)) (node (lf 15772246187) (lf 1062977062656868447) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715085) (lf 3457357) (lf 8707746009480191049784) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 9298167898639304491024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 909828284765110280) (lf 7718199347) (lf 7718199347))) (node (node (lf 31338296188949) (lf 3473789) (lf 31338296188949) (lf 31338296188949)) (node (lf 100617327796375) (lf 105563585773596) (lf 100617327796375) (lf 100617327796375)) (node (lf 991329) (lf 738671709124853780) (lf 991329) (lf 991329)) (node (lf 136905641238713) (lf 9002839847275296391180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614215221262) (lf 1116999920441557020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738222026805) (lf 113262180548666) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 8707709960891962720276) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138821) (lf 17249018081) (lf 6936723459416915230756) (lf 1138821)) (node (lf 6509830169) (lf 15033720928) (lf 6509830169) (lf 6509830169)) (node (lf 864795044787683484) (lf 117661569302606) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16443613413) (lf 1098983324787834936) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3326251) (lf 7305793452179133595690) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 1117024662070427760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 860229) (lf 9150503894947532996662) (lf 860229) (lf 860229)) (node (lf 1135037413930598604) (lf 747678904554258440) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 9002902924058358759484) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 6715398552731947221016) (lf 64325524299813) (lf 64325524299813)) (node (lf 131955221430416) (lf 105015977410568) (lf 131955221430416) (lf 131955221430416)) (node (lf 13724936101522781798452) (lf 1098987168514752520) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537361555) (lf 963877532305375248) (lf 10537361555) (lf 10537361555)) (node (lf 11511308765289750364184) (lf 7527136358968959959068) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101288605) (lf 860280998322323492) (lf 15101288605) (lf 15101288605)) (node (lf 16846119099) (lf 8560199054298754662412) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3424519) (lf 7453313358275015016484) (lf 1409359877)) (node (lf 417827) (lf 1135014320561684532) (lf 417827) (lf 417827)) (node (lf 11806208975238779568160) (lf 136355548954736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 945863680263340100) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973579) (lf 3211577) (lf 8707709977384637136946) (lf 1140973579)) (node (lf 1581231) (lf 98965710602256) (lf 1581231) (lf 1581231)) (node (lf 8634058124478226456770) (lf 9150548936441364922432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 846766893925957640) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3178861) (lf 9002956971651933814852) (lf 10537345173)) (node (lf 101716973625493) (lf 9297978751853001097240) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728661) (lf 134148203733000) (lf 1728661) (lf 1728661)) (node (lf 8121147507) (lf 7305577262904345001996) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478020867438799962132) (lf 918823944382414872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16711622837) (lf 112161863598126) (lf 16711622837) (lf 16711622837)) (node (lf 794719) (lf 1044957720103157796) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 7231871355800711905300) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1105927) (lf 3178773) (lf 8707755005684329529380) (lf 1105927)) (node (lf 56628540203047) (lf 1116999922454822970) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1044946171204460618) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 3547567) (lf 9002956961756329164850) (lf 13892968591)) (node (lf 92487031319406406334308386) (lf 9297969740255699828752) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758980237) (lf 9150566957436944203852) (lf 13758980237) (lf 13758980237)) (node (lf 17248952557) (lf 828760191729549320) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893319) (lf 3309941) (lf 9003074068540780544074) (lf 10268893319)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 891817738975625228) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 6936723446222775697420) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 13087506460) (lf 10537312397) (lf 10537312397)) (node (lf 103916399583387) (lf 136351522422836) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 7231952420594004721684) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 5033271307) (lf 3522847) (lf 7231952430489609371686) (lf 5033271307)) (node (lf 15637880999) (lf 963883583041880142) (lf 15637880999) (lf 15637880999)) (node (lf 56630687883271) (lf 8265060178308352278580) (lf 56630687883271) (lf 56630687883271)) (node (lf 68726792478797) (lf 1099005867393450088) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 3490127) (lf 8707755016679445807160) (lf 1204243)) (node (lf 31339638579237) (lf 8043483061248158040088) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040714443) (lf 127558314950719) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 1098979471933243400) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 119857237147676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956272664) (lf 860288693830090772) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153058410315284664) (lf 7748479264659274694668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564833) (lf 12080930868) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1044940128856637490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 7748515297854340235284) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138823) (lf 9482761497348356702400) (lf 7748398213060121411620) (lf 1138823)) (node (lf 10805813401) (lf 16643981379) (lf 10805813401) (lf 10805813401)) (node (lf 1135011022429913244) (lf 138552290541646) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547813) (lf 945860937725395004) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474035109892) (lf 3457327) (lf 9002902914162754109482) (lf 9887797112474035109892)) (node (lf 61026049810471) (lf 6641512492847125954576) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 846758097832804360) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3375457) (lf 9002920938456868274236) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 7527082313574408159256) (lf 103916265447603) (lf 103916265447603)) (node (lf 63228026216531) (lf 108864469516296) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641320629) (lf 1098989367538040840) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14698111123) (lf 1116999919636250640) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 9298077833243826683932) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980336797) (lf 860290893927120932) (lf 16980336797) (lf 16980336797)) (node (lf 70926889558125) (lf 8707908114877520871436) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 7231970443788607258660) (lf 2483134469)) (node (lf 1466531) (lf 918841538581725238) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568800) (lf 7084360467899201519662) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 3440955) (lf 7748515314347014651954) (lf 3154239499)) (node (lf 1581201) (lf 112159850332176) (lf 1581201) (lf 1581201)) (node (lf 8634058124478159274122) (lf 9150666030031676768320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 1044925280483049480) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312389) (lf 3285391) (lf 8560199086184591867974) (lf 10537312389)) (node (lf 134702859460773) (lf 9150449835259330035736) (lf 134702859460773) (lf 134702859460773)) (node (lf 1613973) (lf 860268902083624972) (lf 1613973) (lf 1613973)) (node (lf 7986798679) (lf 8707529812508821061644) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 963877532842246168) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184537) (lf 131953073193006) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 1098968476817285156) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 7305676346494193844244) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79187223900077411688054791) (lf 3424537) (lf 9002920925262728740900) (lf 79187223900077411688054791)) (node (lf 10847144907794593103878) (lf 963882476215304227) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 7084387492795500675124) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1044950575089516626) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 3293509) (lf 7231970454783723536440) (lf 18143082815497)) (node (lf 100617462112403) (lf 7896125277042280857616) (lf 100617462112403) (lf 100617462112403)) (node (lf 13758931085) (lf 9150666036628746534988) (lf 13758931085) (lf 13758931085)) (node (lf 2105585) (lf 909824986230177800) (lf 2105585) (lf 2105585))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258007) (lf 8855446045267516456984) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 7231925394598193938444) (lf 8121131065) (lf 8121131065))) (node (node (lf 270363) (lf 918823944650850332) (lf 270363) (lf 270363)) (node (lf 138001260109995) (lf 112162400469046) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1044940128319766570) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 8560117993903508357140) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9597722763) (lf 3260709) (lf 7453367402570055188518) (lf 9597722763)) (node (lf 1908921) (lf 1008923977362178134) (lf 1908921) (lf 1908921)) (node (lf 127008023044231) (lf 9150548929844295155764) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429734148749317144652) (lf 738667307118723080) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 3227987) (lf 8707908139066776682552) (lf 5570207763)) (node (lf 33538661834773) (lf 98966247473176) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532717199) (lf 81368088477704) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 945859281344233480) (lf 16846315699) (lf 16846315699))) (node (node (lf 828750302635278484) (lf 3506559) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 891817739512496148) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 7305793435686459179020) (lf 2056315) (lf 2056315))) (node (node (lf 1564827) (lf 12214362166) (lf 1564827) (lf 1564827)) (node (lf 68723839311901) (lf 119859653066816) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1098983324385181746) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 7453376399873705295892) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 7305712384087305895972) (lf 1204363)) (node (lf 12953329817) (lf 963877534318641198) (lf 12953329817) (lf 12953329817)) (node (lf 516155) (lf 136353804124246) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1098983325056270396) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3277107) (lf 7305739413381651562546) (lf 112710479093893)) (node (lf 11745452199) (lf 85771570872336) (lf 11745452199) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 9298167921729048674362) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 945837291111350280) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 3514795) (lf 8560181070686570725444) (lf 10182836931263069331460)) (node (lf 103915996995749) (lf 8855247886883911794712) (lf 103915996995749) (lf 103915996995749)) (node (lf 12470512451469747699730) (lf 111057050353672) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028021) (lf 1062977062656868360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 10201096216) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980385997) (lf 891802892548751396) (lf 16980385997) (lf 16980385997)) (node (lf 14020102025499227553852) (lf 6789140490831622602772) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 1315106069256880132) (lf 1116992774085738550) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953559201) (lf 9297978763947629002798) (lf 12953559201) (lf 12953559201)) (node (lf 8121032807) (lf 945864786217418822) (lf 8121032807) (lf 8121032807))) (node (node (lf 5301985295) (lf 3277117) (lf 7453376416366379712562) (lf 5301985295)) (node (lf 131954281660560) (lf 131951059927056) (lf 131954281660560) (lf 131954281660560)) (node (lf 59928551710733) (lf 8043708269816829296716) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 1044926379994693640) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3482023) (lf 8707908146763358076998) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9150503878454858579992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 860278797688422412) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684861595) (lf 1116982327987077144) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487979) (lf 102266661453876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 860290894061338662) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 6936777493816350752788) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 8707908128071660404772) (lf 13355901063)) (node (lf 15503581351) (lf 1008918479804039244) (lf 15503581351) (lf 15503581351)) (node (lf 15369543813) (lf 7527136372163099492404) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 1062964968028889170) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971768328) (lf 3244363) (lf 7305793459875714990136) (lf 1224996691971768328)) (node (lf 133603213631667) (lf 9298077826646756917264) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906480325) (lf 9298140915524447191126) (lf 15906480325) (lf 15906480325)) (node (lf 7852679219) (lf 1098976173398310920) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 95667980976156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272537) (lf 1062926485121916940) (lf 6510272537) (lf 6510272537)) (node (lf 136905775554745) (lf 7305739392490930634764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 981891931620196380) (lf 221199) (lf 221199)) (node (lf 9224227824150620029082) (lf 136351656640566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 860288695843356722) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 7305757411287486660628) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11476787339) (lf 3211559) (lf 6789203553321033809962) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 1135024766928781398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1035945575395639430) (lf 7084387493895012302902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 882782497342062600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3424599) (lf 7453367414664683094076) (lf 10134659219)) (node (lf 64324987412501) (lf 112160387203096) (lf 64324987412501) (lf 64324987412501)) (node (lf 13893214353) (lf 105014366601224) (lf 13893214353) (lf 13893214353)) (node (lf 68727329415221) (lf 891820483057057800) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101165808427158) (lf 734172510832263184) (lf 101165808427158) (lf 101165808427158)) (node (lf 35737953558553) (lf 7084360458003596869660) (lf 35737953558553) (lf 35737953558553)) (node (lf 16846119115) (lf 945837291984273428) (lf 16846119115) (lf 16846119115)) (node (lf 8255135803) (lf 8707745985290935238668) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 12885450816) (lf 1826967) (lf 1826967)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 882806688410271800) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 8560199058696801173524) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 286739) (lf 17249050849) (lf 9003056024455457079316) (lf 286739)) (node (lf 6509830173) (lf 14362632278) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472885) (lf 131955086458956) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443580645) (lf 1044940129259290680) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 7305739408983605051434) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 1080987068958376032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 860231) (lf 9150449851752004452406) (lf 860231) (lf 860231)) (node (lf 1135039063399416036) (lf 1062926485121237000) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013756563) (lf 3342681) (lf 7453376421863937851452) (lf 12013756563)) (node (lf 64325255864357) (lf 131951596797976) (lf 64325255864357) (lf 64325255864357)) (node (lf 16175079569) (lf 105015306240008) (lf 16175079569) (lf 16175079569)) (node (lf 112434676557187077582389300) (lf 909835981346619400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107144219) (lf 918841536031588368) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119897) (lf 9297978754052024352796) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843419) (lf 1062930883168428052) (lf 1843419) (lf 1843419)) (node (lf 16846315707) (lf 8707754992490189996044) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 6936804524210208047140) (lf 7158066364012550996100)) (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 909834889686761540) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3408183) (lf 7231970451485188653106) (lf 918820095354028164)) (node (lf 16040452239) (lf 9150287701274697891856) (lf 16040452239) (lf 16040452239)) (node (lf 129207314800843) (lf 8855355995265201438784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 765702099425329160) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147925139) (lf 3309923) (lf 9002920942854914785348) (lf 12147925139)) (node (lf 134702322573461) (lf 8264961083723387158552) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929206034056095482002) (lf 127558314950664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 6789068428839538032652) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 878304192119652376) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703129) (lf 100067235512366) (lf 106115288703129) (lf 106115288703129)) (node (lf 2072733) (lf 945846088077295652) (lf 2072733) (lf 2072733)) (node (lf 139105067180221) (lf 8707601874500905631764) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 9002893903664964468772) (lf 13221666949)) (node (lf 1026919682161262724) (lf 981891933633462330) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 1098987168514957382) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892706443) (lf 3473729) (lf 8560199075189475590194) (lf 13892706443)) (node (lf 32439284424723) (lf 7084360451406527102992) (lf 32439284424723) (lf 32439284424723)) (node (lf 15906480331) (lf 9298122895628379537484) (lf 15906480331) (lf 15906480331)) (node (lf 141303419347177) (lf 1044928579017981960) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838659591) (lf 3195253) (lf 9002956974950468698186) (lf 5838659591)) (node (lf 1499191) (lf 9298086838244058185752) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 860290892316508172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805813389) (lf 1135014318682636312) (lf 10805813389) (lf 10805813389)) (node (lf 103916399648939) (lf 119858847760436) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 1044940128051331110) (lf 942181) (lf 942181)) (node (lf 974959) (lf 8560090972305744085012) (lf 974959) (lf 974959)))) (node (node (node (lf 9739988966106397196292) (lf 3440927) (lf 6936777503711955402790) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 1135019267223158860) (lf 15637733541) (lf 15637733541)) (node (lf 5302181895) (lf 9150449850652492824628) (lf 5302181895) (lf 5302181895)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805715085) (lf 3359055) (lf 9002893914660080746552) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 85772107743256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12322920488879339945998) (lf 9150666047623862812768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 945857082320945160) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759285257) (lf 3506557) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 112160655638556) (lf 135801968418983) (lf 135801968418983)) (node (lf 794649) (lf 860278798225293332) (lf 794649) (lf 794649)) (node (lf 141303956185273) (lf 7231970430594467725324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319067) (lf 1135014318951071772) (lf 1319067) (lf 1319067)) (node (lf 35738222026781) (lf 123157785346106) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 9002857866071852417044) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 6567806592340562624548) (lf 1204357)) (node (lf 4362346513) (lf 15033983072) (lf 4362346513) (lf 4362346513)) (node (lf 1135012671898730676) (lf 119860592590926) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15906676933) (lf 882810542942093372) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3359023) (lf 8560172049193664806954) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1135043458626453624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 565257) (lf 9150593966940080570422) (lf 565257) (lf 565257)) (node (lf 1135039063399366860) (lf 765693303332175880) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1220629) (lf 3490139) (lf 7748542341442337062972) (lf 1220629)) (node (lf 64325524299797) (lf 8264925054926368129048) (lf 64325524299797) (lf 64325524299797)) (node (lf 131956429406352) (lf 107764957872136) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936103172250566708) (lf 945866977925742600) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361547) (lf 981874338628845584) (lf 10537361547) (lf 10537361547)) (node (lf 11511308769138242387992) (lf 8265006121918684200988) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1794253) (lf 860285396368900132) (lf 1794253) (lf 1794253)) (node (lf 9298289549712696230074) (lf 9002920912068589207564) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3457287) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 1351843) (lf 878304194132918326) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 138554572243056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 1044942878508122180) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973575) (lf 3277113) (lf 9002857882564526833714) (lf 1140973575)) (node (lf 1433745) (lf 100065222246416) (lf 1433745) (lf 1433745)) (node (lf 8043708269824413548682) (lf 9298122889031309770816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 882795691481792520) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 3244397) (lf 8707908145663846449220) (lf 99516071190661)) (node (lf 134702591025317) (lf 7527136356769936703512) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 134153237331976) (lf 16443400389) (lf 16443400389)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799962124) (lf 918841536568459288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 136901614280857) (lf 113261375242286) (lf 136901614280857) (lf 136901614280857)) (node (lf 778331) (lf 1062954526426628132) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 8560036929110215540756) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 56628003266567) (lf 1116998271643877440) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1044957722653294666) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 8707908135768241799218) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 7527091316375616405520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871693) (lf 9298140910026889052236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974509) (lf 846774590507466760) (lf 1974509) (lf 1974509))) (node (node (lf 12282175639) (lf 3342709) (lf 9003056058540317540434) (lf 12282175639)) (node (lf 65424767508519) (lf 8265123213309972791320) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 909804096918732812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122617) (lf 7231871351402665394188) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12684861589) (lf 878297595318222876) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393259) (lf 138550545711156) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 860288695306485802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 7305739396888977145876) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2885804043) (lf 3178789) (lf 9002839861568947552294) (lf 2885804043)) (node (lf 1515685) (lf 1008919579315667022) (lf 1515685) (lf 1515685)) (node (lf 98531217821735768159698950) (lf 8855355988668131672116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930637) (lf 1099008064269221996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3539279) (lf 8560199078488010473528) (lf 1543675923)) (node (lf 31339638579221) (lf 8264843990133075312664) (lf 31339638579221) (lf 31339638579221)) (node (lf 13893197967) (lf 134153237332063) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 882808885621522440) (lf 16577880275) (lf 16577880275))) (node (node (lf 84626873552489231146975240) (lf 3408255) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 860290892853379092) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 8560136003903971360780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1826977) (lf 12080144436) (lf 1826977) (lf 1826977)) (node (lf 68723570860061) (lf 112163071557696) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1044957721042681906) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 8560172037099036901396) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 6789203550022498926628) (lf 1204359)) (node (lf 10805813393) (lf 16644595832) (lf 10805813393) (lf 10805813393)) (node (lf 1135012671898681500) (lf 119861129461846) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15369543845) (lf 1044940129527726140) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474236461060) (lf 3506479) (lf 9002956957358282653738) (lf 9887797112474236461060)) (node (lf 11142112669538808283150) (lf 6715299469142098378768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033081294923) (lf 9150548933142830039098) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 882786895388639240) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836931263069331474) (lf 3408225) (lf 8560235109484052758588) (lf 10182836931263069331474)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618214931) (lf 108858027065352) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 1044950569250865160) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 1134996725959720976) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297269) (lf 8043744272225569259548) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843405) (lf 882810541331480612) (lf 1843405) (lf 1843405)) (node (lf 68727329366077) (lf 9003056020057410568204) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 7453331372673524531236) (lf 4630618117)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 7527082325669036064814) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 1062957271447494724) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3473723) (lf 8560172053591711318066) (lf 5301723147)) (node (lf 1974465) (lf 113259361976336) (lf 1974465) (lf 1974465)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723052) (lf 1062939679260966920) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12147990677) (lf 3375473) (lf 8707773038774536716358) (lf 12147990677)) (node (lf 134702859460757) (lf 9298023787849274884120) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007189) (lf 666609717040283660) (lf 2007189) (lf 2007189)) (node (lf 7986667575) (lf 9002677717688710758412) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186389) (lf 981891931351760920) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622809) (lf 136351119769646) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 860280998456541222) (lf 1827035) (lf 1827035)) (node (lf 16980549821) (lf 7748398204264028389396) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 8560235096289913225252) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 963882483530252364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1044950569250971730) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224988445433233416) (lf 3342661) (lf 7453331383668640809016) (lf 1224988445433233416)) (node (lf 133602945179827) (lf 8043699229632225706000) (lf 133602945179827) (lf 133602945179827)) (node (lf 1941709) (lf 9298239989218691383372) (lf 1941709) (lf 1941709)) (node (lf 1990771) (lf 945853783786012680) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 3539321) (lf 12282159239) (lf 12282159239)) (node (lf 65424633159703) (lf 9150593950447406153752) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 7305712370893166362636) (lf 8121032761) (lf 8121032761))) (node (node (lf 270351) (lf 918841536836894748) (lf 270351) (lf 270351)) (node (lf 138001260109979) (lf 113261912113206) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1044928579018416170) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 8707691946493453205524) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10403029131) (lf 3309861) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 127555698213028) (lf 1080981571400237142) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035945575865442498) (lf 8855419039062914973748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408012) (lf 801717702841434120) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3422740499) (lf 3277139) (lf 9003056044246666379320) (lf 3422740499)) (node (lf 64325524299827) (lf 100065759117336) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092016033906830) (lf 105013292728328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 1044938474622779400) (lf 16309182643) (lf 16309182643))) (node (node (lf 87971199107220) (lf 3539327) (lf 87971199107220) (lf 87971199107220)) (node (lf 35737953558581) (lf 6641611578635998052380) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844702937114) (lf 909832138022010900) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 7453367388276404027404) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 12483584058) (lf 1826971) (lf 1826971)) (node (lf 68723570810909) (lf 123158187999296) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 1098976173398679602) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 8560181044298291658772) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335435) (lf 3260675) (lf 7453286336677250744356) (lf 1335435)) (node (lf 15100813465) (lf 981891932828155950) (lf 15100813465) (lf 15100813465)) (node (lf 516151) (lf 123159932829786) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1098981670956818492) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3309875) (lf 7748461271151486107698) (lf 702640716170477700)) (node (lf 11745452175) (lf 6641530507245635469328) (lf 11745452175) (lf 11745452175)) (node (lf 99740291233316286277107722) (lf 9298276008120105762874) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 1044916484389896200) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3539297) (lf 8707755023276515573828) (lf 86321931657363)) (node (lf 103915996995733) (lf 9150395792063801491480) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668770955282) (lf 115461539381256) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 1099005860212703240) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 13087473688) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 9298167905236374257692) (lf 12416639129) (lf 12416639129)) (node (lf 15101173917) (lf 1004411579561197604) (lf 15101173917) (lf 15101173917)) (node (lf 14020088513050675347516) (lf 6936714443421567451156) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1116999922186387510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559293) (lf 9298023799943902789678) (lf 17248559293) (lf 17248559293)) (node (lf 8121098345) (lf 1044943978019749958) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731956875) (lf 3350935) (lf 7748524321546269409330) (lf 9731956875)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 8043744298613848326220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 1098969576328445960) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677910035) (lf 3506545) (lf 9003056051943247773766) (lf 1677910035)) (node (lf 9002857885867424759956) (lf 9298077831044803428376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151175) (lf 765688908842614796) (lf 5839151175) (lf 5839151175)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 1116999920173121560) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 105565196386356) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337444088922144) (lf 882810541465698342) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 7231925398996240449556) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 9003056033251550101540) (lf 13356032135)) (node (lf 12282290311) (lf 1080976071694614604) (lf 12282290311) (lf 12282290311)) (node (lf 1026932878448541828) (lf 7896071253637961613364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3260747) (lf 7453367412465659838520) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 8265105194513416765456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13758931085) (lf 8855446079352376918102) (lf 13758931085) (lf 13758931085)) (node (lf 7986896947) (lf 846777889042399240) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 98966515908636) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 1098983321835044876) (lf 991319) (lf 991319)) (node (lf 136905775456441) (lf 7453313345080875483148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778267) (lf 1008913529384468508) (lf 778267) (lf 778267)) (node (lf 9224227824150619963546) (lf 138550679928886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 860290894866645042) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 7453331363877431509012) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13624270987) (lf 3260711) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 1008926176385433690) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 891789696731021320) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3539287) (lf 7748515319844572790844) (lf 10403094675)) (node (lf 33538930286629) (lf 113259898847256) (lf 33538930286629) (lf 33538930286629)) (node (lf 16175079631) (lf 90166329114632) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867061) (lf 909834881834975240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165808427156) (lf 10939924496) (lf 101165808427156) (lf 101165808427156)) (node (lf 66524816023607) (lf 7527082315773431414812) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698504347) (lf 1044940126843371540) (lf 14698504347) (lf 14698504347)) (node (lf 16980599027) (lf 9002893890470824935436) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627507527822) (lf 13087801408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 113263388508236) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 891817741928415288) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 8707773011286746021908) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p32903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2caa1b6c42706d90dc6213837086e7109c1b943e1884a0f821edc42507b50f6621283d884c708c4131428d84660a32154c07d05510b7e11a82de85c708d4171452788aa149a23ec45108f9155e2dc85568aab16e42aa45538b72154a1b5c42706d50dbe213836e85cf08d417342e1846a0b82172c23505c90a3e119828e88ff114423f447b88a211ea23bc45108ed11e622884788963114c25844b388a612ca2a7c5b90a9d15462dc85508887108c22145858b6e1612064c4510191496e1d1925aa47308cc91c519d8b7246728e9c23523a546b621391aca2d7010c8b552658c0e1ca2931c2cf2412046a42ac95510a94986096817690cb21940f248a992aa22a292fc70b11aa253292ec29f00fa0a2a33fc851129919f633e867f0bd9032602f863708fd031606480c5004d496e213873f029e0dba92cc20507ce495e0c281aca4ab081c48f81ad10c323344305253843605d2928c78307b5493e213814f06d5254e4aa89529f1f12e425f8f8ea49b1154227853aa49749145b94c97995a0f9c64b524994a20f9c526524788a619942f6524597f60f9c5f55243807e463a1eec42507b949060f3888d83e205d231ac8bf111918c631a86310fd50b3e11682cea47f1e0c1ee523d9012110a41bc913106d48ee10d817ca2fb108c10e84070885223e8be888e905302c414d46df8c461b7c1a985cf04ae20a449443df884a0f7a91cc665010a0a327d8c7ef0dfe1e6a123c22f0c2a0c941234ec1845601ac13f4c6798ce2c242af8b0098cf15842b58c1c98a305b40b48f26963f3b040b48fb096232c845888b1f188e0e246284b1f86fa0e046334b1196422c7c588837f162548de022813aa46b1f643e78770a4671fc43cd523182a2154a917c03708b148b60f381f102ed48ae115807304fd4886117922088b317ec22c4819897e17ec3288447045601ac01b881891ab244c46a522983ce07c40be52278c2a1ca2912c0f500720c448cf9223a32e0462428c91310a11b4636886c30fd548860208246a43f235c429c8bf10a548762ed85dd0f1d486e2e985d50f1d486621188130446110a90bc699084202c414c52158fe21ddc337879d0d6e257c4b08938a4271fd421852118b5a1ff42df520f8bf200bc8e0520d8bf21e5c33c520b8bfa1944115806b238a09f48bb886ea413226442652078efe200c3f5520588a216ec2dc847ea40705b40b48fcca4031d7c3b387eaa3ff05a408c51fd80e609f244cc959113147ee602866f185505fe0bf86010bfa44ca0bfd0450bf2411a0bdc17b03d205fa8fcc10b0a4d0d6620f8358a3bb106c8ee51f788a20164066847ea3eb01ec25751f392da223a0d5c5ad0b7e06ac8f8c91723df258442c51ed843a47ae0a8817ca3d345f4473477f8f021dfc2f640a98cba1aba052c0a5001a02a28f3c1dd01b147960c38576a3c71a6435c51e180f612ca8efc5ad042647742df88c91237247448d51dd842610d28edc14f043a0e6c0be51d98efa062c1e151d7884a1e2c34f87eaa3ab011c22f51d38dee042c17151c78b9e471c33c51d185fa03cc08d423f8bee08fa8e7c8711067256c41951cd81d2028a3b9c7830fd51dbe3b987d10edd472e0e880a6a39324bc43951c7925a256449051c5844e00d412051c38c9e19d28e0c227237f0c3412051bd888e11628ddc6510ce946e63cb8676a36f08740bc51b58cf246ce468892f92a224ba8d8c30d235f1e5c386482591aa2094442c87722b52086410894b0e19206613f88851032233c22c51ad8e92056c1b748db91b6256446751ab8a1a165c28751a991b62564437423d806e08ac301823ca34f17fc01d8458a34b1b1c35e87eaa3471bd43c682e4a34303d408d519f8c020c44120519d8e92056c2a9519b889a1b6c07a851ea333046c8cbc875109f24d4427483991b6256441c51958eb61d843f551938086117a8c7c079013d19ee229918e8cef19ec2e28676a323461c0ff81710275463e33280850961463622784d308bd462e3c583daa31304ec00e918701ca027a8c3c0ff01fa07fa8c2c6cf2307169c3455181889e13ac22f85d3096145762dd86ad09ed220e11a832722b920a64148882a2ff1f3435c896b22fb25b449b517b92b2236a8bcc3390c2a45a2472c93d11c945de4ac8884925705440ff48f7904223da40ec81d125545ae304916aa0ef099483b489d9042227246cc81d11b145d646e895111e945ce470888aa2e319e48b7c8db12b224b28b6c7f10d7121f64ad887ca2d7113c26a845e91c32094470487b92b221ea44dc89b110f25444435169845e091a8b3c919108f24f4423468f82aa0564013468b8d1e174c345516582ae054c0135163829a052c0134c878162036a219c41b08652cae18c810105c52c865958c87070e0dec5904c879656321c1bc8b3496570e141bb838316550aa611882a9050d457608086ed05c5331659e8cd10aba3312878d15d21e212fc86f515d897a12ec87250fd897e43f28adc227047945668ad915d22b145867a98f3d05f63dca8aed15d20760bb4857515ba2b60c0c17582ff2049457e3eb87cf03220f728aec2f1060e40628acd15922b7456c17b830d202d456e81982f321494566813909905f6436a02bc05700b607fa8abc39f029e05ea8aad15522ae00ac0178f22a2af455474580351ce545560168033007239d28a9c2130861) (ReplayFast.packedGroup 6 0x2c2c3378b06a67b14842a7533b826e074a99cc1910802074a99bc20b07e61fd41c18430a58f1fd43bb92c6a66b10940c881fea66706441ef530d82924c32998c32325ad4cbe3258276a65b0ba498b9158a65722cc461532980f24c9e32d828aa507084c941525d83e649741ef52ef84061fc404792eea313080c424885f2311459e8b380d8a64b048c0988026a5d74bac06c53238a42154a990c04f04ad4c7e088820103594c763bb879ca63723ac48c53198582476298bc10105bd4c5645891d8a627056c2aa531182a215528fed1fd0f35484e3f99212a61f47f42df530d8e6e0d62985c17d02f604c48b15309802e04ea983c86311dd4c160a4873723014c0e93880daa6031de43bb8c9aa54b06143bc92a5035d4bfe01f809ea5fb14848ce52fb8c6611f297cc8bf030e1ddc0f285430ae94bde0a78178922f242c48b52f5886606bc979c85f11914bc605980d8a5df19bc96852ed8efa25520c7c18d031e009a93ad2750d6d4bae4238866a5d347a427348e9921623a2973c3b124314b960968178a5c70854096922d03a54b8641f8932a5bf1d043f552dd892e4b6e34e84e6a5b31bc43f542998d3a0a6296bc04522d14b563c583dea5a7205c4378240a5a302c434c9152a53b0fd494e52cf81620362966c7f30b7d4ade1fa92b6a597196c144492b8b7224aa964c7f5258f10cc3ce81299296230a08fc129023e009a962c06501b54b0e096817aa5571a643ff92aaa55b077495652c1848221e446b52bfa3e6210295ec1f902e94aee3be84970aed4ae605e84e8a56f08148ef52b58f1a1612959c14f06dd4ac605984e909161ae2957c03f01414ab6219928701b14aae94592a9a4ee1ada94ac66f0fe2061c3bb84970f3a4a542bb52a7a3de2192952c79d254721844b4526b835e49ac06c52a183d607e40bb529f829e0dc2909d2130b7d4a763fa8432a5371a5c27352998c6e11f294bc7770aed4a5645f8966a52717f4948d1c5251f472433c46bb90a6241a35ac6bb0f7e1ad2946c2070b7d4a2e10292898ffe10ca943c84911914a1610991dea50720042195281902e213408c51df9002477a93fc015051949f642380daa4f724ec35c51f1835e47c42df52798d2e118c27452779196250293ac5bf24e7246c49f484b9096036a938c8e7108149be34e829aa4db036c42586b8a4d7211c42e526991ee234a930c7770ae948be26c80a4a44b07e40be52138f3a47f64a58916a3cf48448b380daa3cb10dc20b51dfa38210ca8e8c4312383232448d85bea36318d4435519f904621a28c4d1e7035d46060f28926a2a7036435b884b90962502643c21524c125de3bb895492eb02cc06d49738f3617e43ce4971807e462236fc2290dbd06ae10381aa92df00b48ff496d8c0246c24b5c41b23bd258625f922e90531084414495f8836484a4adc22724491166223845892b3194c8fe49558b5e47924a8c039233d24f630091c0847f089c11f491d80764742489c4c323010b2e11682ca8473089c11c4435883610d214cc421053109fe115827e850308ac140427d845609f2250c44b0941243e1078c868b7f16b42df435b883e0d6a12bc22904ad0956114825484a708a4129429b88420a6a14bc421052d1276225849c86bb107c1ae423b844e08ea120c22704810b4611682d0859b08b416648cd8836454a218c41b086110be20d842e885b106c216451d889a1472237c44908dd146622685188a37113428d45738b5e15ca2bbc5af0aed139e2d984e68ae316bc2b84863919a218a465c8cd119522ee46688ba9097233442541e5923a079242fc91d10bd23b648e88ec917f24744874849923a2122004c8bf001121e645f8878907f22fc41f48a1917e2282411c913104524164898904907b244c41e48f9922623e2413c93d104d24ee49e893a91d724f44754895927a2252373c9550dcd20b64aa882c9147255445148fd92aa23f24a5c96112bd242e4b0890a91672584459492392da248a415c96d105524264b6890891cf25b447348b192da22c2452c96d114924d649a894a920724d448148bd926a22f2457c935115d23764a888dc9077254441d490192b62402456c95b115921b64ac886c902f256440b48f192b223c23e6c9730f99250e4bb87cc925325bc3e6492792ea1f32492c9710f99248e4b587cc8dcf250c37345cf924a173a490c9230b9d21b649085ce90d724a42e74869924e173a0f2c86b03c9219e43481e490c721b40f2482f90ce0792415c86303c901564158054905b20b402a4827905e0152004c8270011208e4118008903f207c004481b9036002240bc8170011216610385ad0b7e245c4b08859030a06b44af87790f3624544b688b105fa0f0a8dfc2270bf246fa1e1c41d07850f1620e83c48aeb16bc2ba45458b621512274c5b309d1126e225849a893f112c24f44998896126228fc44d0a3d4976119925ca4a31094928523d884648f2918c5b92461491e1199246a47f109491f517d874e45f2908c2112421477640091dca457194c91551f588a647d28fcc6f723f1478622991e0a34f111c8d351c58bfa47128d1c2352345476620e91d8a3ab113c8ea5193889e464a933c6092319462e212918a855710a415544f78b7613da143c233050d0a2e119828a851308cc144445f889e117a25ac453096912be22984ae895b114c2564b2b846a)) (q (ReplayFast.packedGroup 6 0x4f06017823e96972d2c0b582691a112d2e69181ed03f605dc3eb87e50a6614a469787691a3e1d4429f8b4aa77f14a468f53bd8b6602f40f253bb906621c48ad51ff9aea366c6f385f701e60be48ad887710a247fa9c0c4e501a21ac4286537b8dba4e5a9a3c4931b514b063008e689b9b208c43b4dc7884e10a46e2c63700be098a6e1c5db002a098a6dec65923c136ee00a80a09b7310a421186cf01d20af26dbc2e91b174b048de4d6790f2090233dd2f30359025e04b8d670a6a4e0219cc6d30a1106c6275867a812f36dc6e3886f113221d449a937b05d20ce46c5803910ee214408d81191b86025c6e28dcc812f025c102937b05d206c4386870b07ea1fd41c48dbd086236ec4628315115236e49a382ce9b8b0ce46c580391b6e4dec1748dc710ee214408c811b10de226404b816b1b760cac18d8dbd1b720f9c16886e50a5637126e1c3391b86362a6e5c1d10825371e19c8d8b26f60ba49b24dbf8d961a2a681c1d1084a108c3db8412812f025c6e38dcb1b7e12446814dcb8a6637340d883391b16025c6e385f726f60ba46e58039276b090443a8935272f1d44385474f833a1d3a6e5c0971b8e4dec6b39397066237343a883391b164dec17480971b8e17dc11d8875126a359c9cb83311b9637329d7c875126a1c1a9cbcdbb012e371c3ab9397012e4df29cbc42317f5372e0d8870a812f0ce46c580971b8718046e686030a6636fa69ec3ef17c1025e19c8d8b26f60ba404b8039048221dc4288db71a7906c636e81b11b7136de07a80f31b8a33a46dc4d3d8672362c01c937b05d204640b48d0299d3109421386f782161bdc173474f8f22104a0d8c425084e1b5c36d82e70216371204bcd67275e372c19c8d8b26f6025c19b8dcd0c021d3c0d893971a791d3e21284230f22073c20941b19ace4ebc6e58dc326f6025c18f8db9066e373436e83391b160ca46dd83e305d233a421287d70832109c3f28429084602240e5938d1b6e2eac4fe8be117a62d941e083bf069606c442b874f0eda2fea3a7c601044e1d3c491823b0d364d2a9d7d3af012e4dec19b8dcd0672362c30082e9048221d449a831f1b721b7421284230e1a1e4409b8412812f0ce46c5937b05d2109421380971b720c6419381011b76373417386010dae4ed49d793b9848221d449a93b78eaa1c2a9d7c3391b1600a401a803d1a7a4ebc6df53b5812e36e4212842702020b9c36b83391b164dec1938dcd0c0236f41748dcb0f2e4ed44108874a76b0ce46c58dcd0c024dec174823aa72f370c19c8d8b26f60ba48e29397251d370e3288dc31b6d4ece4978672a76308e441dc83b01254ebe30284e189c2117a9b9c7910d09025e6de93731a0610942118d3d17c20ce46c5802f1b7a0ef46db93ad01a2025c9d38dca812f0ce46c5937b05d217f48e28dc310ee21cc41e892f272e025c1f78678a75b10a421193a58da60af29b9c42508462f849c69372867309c49d2938d1b6e09bc6dd937b084a1f5c21387e50846371c9d68d6706720c8c1998dcd0ed636e46de875324960ef463f812b192a0df458453ada74a4e346db826f1b764dec0fd842503da043c9d68325066a36e46de83bd1a0605d40b38af8a75b043c6e3826f1b7607ec3eb81ed0fca37343b587531a0605d49d5c16716114e36212842927194e961378dbb26f607ec3eb81ed0fca108c9d58333066a359c6e693a504e2371c3b587531a0605d40b38b34a74b4e941388dc6a74b34f49bd93ab0666359c01983351b9a0c746dc826f1b760ba42f993a4a75734f41378dbb26f610940f681f5084e108c6de93ab0672359c0e981a716c22d8c5b2837f07d2492c38e8b74a75734f46de826f1b7610943eb81ed03ea109c3f284232756359c0e981a716c22d941bf924b04e21daa9d5cdcd04de36ec9bd87d70fca09c46e3876b0ea61094211924b275604ac58453ab884e108c9d4cbfb06fa2f729d3c42508524b2a9d2c6dd01e64e8c167889f113221444a2811907121c2a9d1c37f06fa046433f870aa743072c206539f8c2e48829cec42508460744206539b8dda0b829ccc61124414e5e25f85351b7d4e5603580949b871094214864d0c9e0a3c0428dc2a7270ef49c7c6511d8120ee41d8872a6f74dec13a938ea7231d445e6538f9a06124c6e3538d80f20a1a9c5c03902324e268cb8240a6f74e0c9bd53878c5611f29c2c6e501f614729c1c1fb03da05f29bdd37b0a664e066df848f1a054dfe0b58118a6fb1f5c3f28770a6f7109c2118dbb16221f5c3f2876ca6f309049bbc70b26eb24d443a5373877a36da9b8c7b5081d4dbe1d7936d826605e29b5c6990d6d4da61f9895ea6cf10743bc8922a5b31bd496c5365807208e29b1c08f040606ba9b0c61323254b6e05e92daa6bf05440bb530fa61e1e629aec91b117e16fc0ea8576a3fb1ddc3f98207259a0fdc8fe51cfa39e09029adc8030e361db29acc80d0ed94d5e05f80c1004d4a1e9438434830702340c181aea6ab06149a9c77907854d463a38372a69f165c286534d89b61a2a9a5c87910d54a961f792a4a6931a5c35b51fba3f6309a9a3c38102861ccc1ad5345a68a43d43aa9150a68b1d443ab90f8a68730a4909c56b160906362b3818c8aaf056c2ab4b5b8eee484a0c6c5650ab22d2a084c18d03a50416084810503fd2d365ad855b16994d063378c30a67f) (ReplayFast.packedGroup 6 0x1b6c07a8c3f271a09c43b58dd51c2e1e5c8d78c3d128a30c4a05837f17bd30fe07a803b1a8e46bc6a8894c987b109c2148423187e4e8c61e494784e23952335c7d70cd21f7c3dd82e9012e08a43f2863b0c3e1d4c3b5866b0db638543cb8c308cd7111c3858945129a251c43688d5103a469c33586409c0f356c0b28e0704e239a42488d2e9aab356c6aa8d5f1b7239ba6adc425084e1bb419282e09aab4eac2e48ce9084a1f5c3f284230df238346aa8d851ab6396c01d80f50db609bc7058309281e0c7470d82710ed64914731540f884a109c17085d5244135569d58db91aaa09bc6a1540390f609529d5c425084e0c8c98b4d55884a108c6aa831d0f72103a6aac1ed03ea351c0e983750df210943eb87e5084609c46aa876b0ea6492a922c753248a1c2c33f811a9c1b1be40fd87d703da1f946a48e350c224e6499883171ae237ec1388e2f0ed6343c0ba8753275517260b285c90be617fc71782711b2d17260b28ce9084a109c70385f51c1a1bb417382e1064a0c9c0768da50b92358a706cdb304e239a22e4c03b0bea17ec2e385c9012e08a421284270dda504c17382e1002e0ba41928da91a7236bc6c893d11b1a4dfc42688f10a3a147c29e856f099e3684039881700a64e1c6cd4e07857e365c9ee83251c71059615f81650c0618049ee8e3905d20c6c1938dfb1ae200e472f93651b7b21dc6a8c85126fd05966748dbd2806503c01e81651c0e354469a80f52836357ca098d431c1a090443b88510232059c678541ba81e500c6de81651c0e34d4674941b1aa1381e6748c7d284e3954703941b807a506a703cce91caa03d401e8e692826381c706824110ee214408c81671a4550ae007801d0145509e01e8ce904ea509c188824110ee214446a91a7284206748d0811d1c0a059c68f5429802a028aa13c03d1cbe3834120887710a2235408d91bd033a508625b80a4a83f003c00e80a09c1b109421382e9060a0b843768e0ca36746f48d98674a82309d46b64c7d891e33da41bc1d101490596a01816501d234d20b2c097283e0344a07803d060a090443b887510a220dc49a94112842059404b803d01a20c141208877106e504446a885118fa46f272fc0ed1cbd31f625b8305007a33a421284271a3e34bc07a86ed02360b9c0ce8e2082cb33a421284270846347c07a86db23420464385870d02ca0e041c4942307de31f2a12c7b90d19508e15f8425084e108c1c0838918fa06140d7885711620f0c9aa86d90e19508604b803d01a20c141208877106e5044678541fa81e00f4a018ce901d2354469a8d432836504c6af541d8b621472a0dc31128354fc630293f0a827109421386ed06360b82a07d4031b7a33a415f8e2f1c5635c401c940f275a504ca0dc24128331b6c07a941790de21dc43a88f110a224d428e8119282b158c385541381a20afca078039012e4f7471c831b1bf6090443b88371a1e5046027816700cd503e174940d86224f728d7c6db235d502e04b8229084a109c2118bd317c25026126827b10d9501e2ea85e30d194f6e212842927b5500e2138425262e0c649f185d50bba220ca01540589b21442a01c7d70fca1db411b8097049209dca00c6d30c9536f62468dbc9c43003c00e80e9014136f615f8425084e36f4174931727ba0c446b84dbd99d238ac2268d49012e187c1148425084e10a471082df262e0b84076801d1ae21b5c2f18039051e08fc6e8886f11e221b428f86510ca615bc71a8e27099f133c6de4e21847635247108db91c694f4621284290cb64f6a710c0970c3e21c440e8875126a352471086410d6238fe0748d149c4318ec11b80970492388471c831b04ed38866748e2b0ea61b6c6fd831512da383a6e3c23b0bdf472433a4097812e13442f74d158852108c15e4097a7a2025c6e38d151c7e388268ad3d11a2a025a9e8d3d11a4617bc2688e3f1c5d4ffe2fe802f22b5392e328864f1baa391472553fda7fa00c40158d48a7fb343c01b8cf09c43343c2458e209c7f4f4471f8096a79700e49e58cf6a7f70df455745ef812e09ac2f74e5f81ea10942138ce905ce1bb472f53f981e603d46c78ce91b494fde3a6870aa7eb01ac0368dd11c8a389a9f9c30704814fc6364864a811b023440b53efa2ee09fa9f6c38127d70e245e94dc38512370c14353e9a7d217dc2fa8d96a7d338bc3018da8a7ab22a441745ef812e17bc9ea53e78ba2176c34453e5903a19029f1c425084e4f8608082e69c7f12146e384911c7d4f7e2f18728a7bb10942138e39273637829eacdc727aa38bc71f84851a454f6e03c828ea7b301ac04953d5a7aa345668a8d0ea7af4f4c4354d159b8e120c68a53d59b8e122c2488e20a7a721e48ad4e45884a10a45a5c665010a0a3a2f7c097169617bc30b86090c2610a421385d104c610942ea801705ce371c7228d15090e348a722cdc7091239129dac65110d9391671f8d9b1bce391401791ff8dba0bec9da4b4b812e371c0fd87e523fe15549e891d51a2a2d2c67b53d184d6025a9e7c85102354f36329849ca3ff47fc04b4b3d967a4f169e28c8ca79700bc0168d62a7931d341dc8ddca3ff371c21284270852475422f800b001e00a402482630bba18b4173848923fe38fa662c53d198a156c2b18b3aa78f176c25853c586fa0e0465453c381e60bf49bd867f12dd4dee2f982fd26f5))) (q (q (ReplayFast.packedGroup 6 0x5940378d411a6a03cc17c81831abe4e246c641838dba0be40798d6c80df0c5c3a781651b724e34301803d088e025c11481fb0fca255c69c806f1ad635a46c28d890ca21b74120886f10ee21b446a861b0c4a46f46ba84b7097235dc03d84eb095e4c8c23b406f92ae34e49c683e30c0600f42238097045210646c780f31b223764677824110de21dc42888d5023604648de82011a5e013c0b0881700de01c495381829b2303cc6d04d8f9a72180c01e8097045237c46fa8951283221dc6f588d5237a12dc25c8de90af247d427584811bcd34e669c8d6b062237d24abc32b12ad36361958425084e108c08d8119033a057c6d2474f862e059404b8425084e108c6f08d7100720be40798d8d069237ec6c78d91048221dc428811b023206740af874f1c720cac6d2c4110e360ee23a7c03902ca378407982f904821b743a74da18dba35b26c8c425084618042fe8e391c6a0cac9b84d8f9bc2025c6b88d8d069237ec17c93651bc235c407982f90072109c211886f10ee21d44788851126a04640af8d8f068638e41dc86010dba4fda6c7c0f30a5638ac37285610a39363607982f90072363471c823901e621bc44c82cf0dca14ac7154d8d8c021b7412082cf1af722644374d6d807218043a782409ac74a7441588c09aab081497a4d5181d202923a7c425084621dc43a8851126a046c3a7870c9a730bec17c8d8898ff180c01e84470452092c969486b81f621aa61ec603007a456a412c8252379255e212842303a21edc208486b8dca147a034c097045210942148068851f025c11484250852108c16483e7186a01a6126824b10d6205c3268069051d25261a4838c92631d942468dec91a70014168489f87d22efa339c8cb12ad0c5e0b28d97062e36446cb82751b52124467e466b919610d22e4c7fb0869138e1fa8bec899f10942138423188a311c1f38b7a862f363c04b83491a720c5c2e385fb0bfe36bc6d984cf09c6172433585371ac519ae079803b0232482416745c9812e0d24213842327d5133e17784cf1ac5138e9e88d8d084a108c27183bd1b2a1ed42078413066e06746b180f30076498a271c425084e31143918c7e862f363c18b8d391ac6133c29b8db309c614b46d244e38dba025c1a480fb059e22644a293b6899f109421182e905d64e846ca43179b1e025c1a480f300760bbc18b8da502d604644268899059e1b742958db2862f0bbc01d80f3012e0d2437282cf113e214408c816719f90596212842702ca172418b8d971a7219ac17484cf1b660c9c37683211ac60b9c72f800f003a36e46b18d95271a36346d7865109c612dc8e644e38076109421191bd11ae2344429892f023619e41fa8d3c899f059418b8d39099e4e346c644cf82ca0c5c6cb85c91a7219ac33993e31ac600ec212842705ce0074076800f19d2369436d82e912621c2c26784b709c6469c6d788d7235e214c6ca811b02320c5410094231b21133e0b28ce9062e369436d85c91a7219ac1748d970ce64f8c6b18425084e0b9c00780ed003a00ec012823511a630f46d784cf0ade147c47d8853129130f60b28ce9062e369436d85c91a7219ac1748d970ce64f8c6b18425084e0b9c00780ed003a24c43868791084646bc6a848d39b4a1b6c498870b0e9a09e4223809704521f7c3f48da10ca630f42e788d30c36187c33393f11b5130f601d884f1293046c0ce80a691a7111c04b822911a6173c8d3861b0c3e12e42f68da90c0a36ba498c03b129a214446a811b234e067425b80a68ce733a46d286db05d2111c2f185d527b636343398daf1292138c61e870d128a23c428f856f23c236843298930929319cc6d78ce91b4a1b6c174800127f2358c4a488d3126a1c3461ec791187925262f185d51b4a1b6c1748447237a12dc4a4870d0f22501a4a4c945007e4f6c6c689310ca636844a3c07b039a029a498c097045221b430f8da90d961a22339c5e327b636342ea85dd19d2369436d82e9088e025c1148651128e00049fc8d63063e36543cb870d126225144a488d510da24bc8de86250ce612dc25c8d9b0d6236840748c3f89d614324a3c5e327b6363432885d50bba33a46d286db05d230fc6b1831f1b2a1e5c3868931129223e4497851f241a15bc25b8946987f178c6748da50db60ba461f894d0e1a1e446aa4c3f8db630fa6aac42508461e5c6a8cdcb1b2919ae6748425084e0b7c98b82e1001e03b400e86ed273a19aa61fc8d5187e12dc8d34931888e025c1148931129a21a433987050c3e1ac43a6864b1b5130fe47c88d50a3e469c2b78947897247846d0466b9b6636946cb8d6300761b5c6ca830f128e19ac6d78c3d89c6501a4a3c7df0fae1e443dd870d09c625340538851033a468218bc425084e0c5c16f82e1001e17548b4466b80761094211830f0f2e46bc62d8c69129a0f9c9e743179aaa4eac2e48ce9012e08a4174831d062e381c3358dfb1ada38146a18df9088e1b6c07a938d235e373c4a2894d0ca223c443688d50a3a186c31291a70a7a37fc25c847709d63802335ce07062e0c741748d551ab64eac2e48ce9012e08a43358d491c56383c9c6844d0db646bc6e889450ca221b430f82711c5d19ae17480970452111c3358d7b1a6a35bc36d938d0f2e35a43868651128a21b4138861f1afd19ae22387d70cd21f7c3dd82e9084e1f9401d866b128e) (ReplayFast.packedGroup 6 0x11b440b48878016003c01480470092171433286590bb6193436d844d1d163adc7538ea901ea17e4115806b10d609f414886e10a3a23ec47b88a10012173c167824f068e098c75246e18a7a14fc370486b8bb61934226888b110e23e441189210a3a14f423686e08b8b1714416c82d05f60bf4745482d9d220c4475445c585d2199432c85e30bb61b6c22682e505c60eec2e28e8b1d6e3a9c07a8309045601ac9c78eab11160d7c47c88231d4a1474029853d0dc311f475845c58cca196418886011d423a3c9c791770c39068e02480291d72171479085fd03461876437915a834700a40238ea301ea012475c85c51e4217f46818efb0c3a3c5422d800f001a45dc47881a305d20be476e86e1096615bc28f86d71b491b862f1866505ca3b2c1dd938e834723c48bb8029008e3a8c07a80491d72171479085fd1a06187478a82271a5a34c422d800d089a36343a781a3033e058c41684b30cca3b2c035938f2416205c05c81e510c622e448886e125da147a416c56f0ac2146a2e2c61d1e2a012475c8227008e3a8c07a8d2d1a62116c22e80290022003c006844f089a1964259856f0b8a45dc478851f10d6146c2e685c70dae3b7468185ed1df6351c765806b1d8209f440b83bb0172372c0a382e51e3e0ba469a887710a2046c0d1819f03ca22e437045c588b6003430e8f150cb212cc2b780491d72089c0238ea301ea34bc699845d00520044007844f089a21bc41682e905f20c2c1828edd1df63bb48d18d471a6a456c7658f1f0b8a171c035851f11f618d40048ec11b960eec2f682df0de246941d0864a905b21bc11c461d808e3a8c07a8d2f1a66012475c845b08ba00a40058dbd1e42377430e8f1f105a213408d8119034e05ac77d8eed105f1ee46e7482d80da089c07a844d11e2205c6e5882d0b8e30ca416c0f51a5e34cc68182411df621dc3dc8851023205ac6e78eec8c3b03d42fb8d031df601b41138d2d1a6211346a38d351d9621bc43b865322ee205c4288ec112b2046c08c80b90346067c0a081e5105e22e4370886d1b1e187441646e18dc21b941e14ddd9b7a3c8403680491d72089c0238ea301ea34bc699845b08ba00a4007844d05d20be418583051dba3bec77687b91a8e3b2c3298dcf1e3e17dc69a886f22ee3b041dd82e505be1b5c1af8d8f1d7d373e36486850bb6195c32a920127e130ce28e853d0a7e30ca6dec0491d72116c01485fd1b7a373c437887322f637564978c989b9f17f48ad4dcb8c5a18ac75f80531e1936f62fe8885907a22126d2c2e507760f1c6d24daf8c5611ea6d2d38f1d9536861728d918bc60a326c7c65322ee205c436824f12b136368cc91c49b0b468428f88f1109935ee23c8eb098b717e417482fd1d520b941dd83c71d4e08ac62d4d6f88f63ac26b6c3bb078e3aa417e82d09ad711f474c4d478f72351a6b4c30f034e46826a3c65b0d1934e632d86889a6b17dc8ad4d038616069c677d199048132be33284b29933193c25e8931192e4e0433a4c9780da12f40494c7f8c3e013c12a493180da193c4984c7d862a0b941dd83c7271e3a3a62dc65123624e3a62bc3bb078e4e3c7534c55861e46bc0d3894d10a24682622c7830f7521f630f9320903721f440d4c3388fa3c32498c4bd0939247647d885302311d3e91191c48aaf1d242ab43178ba61744275847b051f005425841a580da193c25e91710939068601a802f1cf9060e07d82f305a235ec120406f862e05943a7806f030606940d082f305f235ba0d0c1a1091e34320d0c1a50c0600f404b84270846090443b8851051e06841a48c7d01e604640af8d6d07721d94267c48d091e348a147c03d0c06090443b8851034a31f4079811b02321c8c0fd87e50a56154c21284230ad6158464b41a58c0600f40fd87e5084635ac6ef830b048221dc42881a50e461c9c14784cf07de0f9c65c852b0aa6157c65744cf899e35aa147cddf1ad60a3c267c11b01ea14ac6f5428f83f610943f284230a562f846f5855307ea03d42678c98834b07ec21287e5084606942958deb0aa603d41478c57099f158408c428f87de0f9c63485990e36318c2b28bcc834b109c211811d1b0a057c6ee8931077106862128427084606920c1c603007a10942138423068634e448e81831bbe37d4120887710ea214449a81a1034b133c6228c470b4e0fa462941a1834a377c21181a107de0f9c3878c690b32159463141a19bbe35ac211811d03422df42cd856718c506860af842708460fa40d041a5884a2ef20d0c37d27921c3a0c1c603007a111c04b8425083210a421181831b12387467780f3048221bc43b887910a2046c0ce81a50342133c1a8828f18aa30cc1fa8c7f18b602d42cc886318b2247c4abc8010b7d0a3e0ce84cf077a0a3c6ec4183812e109421381831ade4e346b4848d077a35fc62283492821060e36e8603007a025c213842301e6060c120886f10ee21d444c8851126a0b3c08c870b0692057c3a683b91bf1060e07986dd0c0600f40c18240923b34e4301803d1a8234d46a38d5f01e6090436e818390de21dc43a889910a224d4168891d07de1c32037c74f062e059403789571a06350469a81831abd340e4ab83412739255e301803d1a06255a6c2c16b023935de301803d048135b62478d0892af350469a8d4301e60be46de824080df0c5c3a78603007a)) (q (ReplayFast.packedGroup 6 0x11b619992d688d716dc2dd8659095911a604782030fe20fd4233d2ad25e9116e3c6819907bd10ee32785fb236510e602f9298849f100c91f41a390161dc20a3c8050ee503e61cf837080ab4824168400780aa01240238e8b0346001c07c83091d560c3c756882d05d203d467e8d010db6116c22e800f001a051c75984b1096615bc2bf85930afa164428f88fb0c6a093c62b868d1d6d093e16f841106c60d8421c843b03fe13d43f541478092011c74580f906123aac1878ead105a0ba407a86db08b61174014800f00161134036814711f623d447b88a111ba509475b85f90c9e24c4127822904563a94753835f1ada0b7a127c4e50012119c2e741478092011c74580f9061e3ab407a86db08b61174007844d028e177430d8c5b284a3ada07cc049008e3a2c07a86db08b6003400580f91d6e093c47c88e10a3e14742b7853d09663acc498853f09ca35ea127c04901f23adc2fc80471d1603d436d8029129a1c2c2328eb5049e14740a3853f0c563ac2233c61b08d635ba127c8fb10a615ac08c40f981f2253402480471d1603d436d8029049e3ab46b4884d11e214740a3853f1d6218ac75a84658be64e5a07cc049008e3a2c22d845d005221446b494251d59015601480f90346180402a8311044e1b6ca0b895084db214447c81190ac61472128c05304a9015607c81a30c021b6c02480470052002c02a882d048221bc43a88f1126a1474385853d0a7e1d4474c93871d3d01560d186010db6011c01480551d260c1c9dc4055808e001c07c81a30c021b6c22d845d0052003c005915b10de21d4438917711e224d440e851d0a7a14fc74c847d0bba186c31580551d3e3a843a886410e0a1ac49b940f983461804014861d001a011c00380f501f63a440d18601044e1b6c22d800f001611348bb917b11e203e418683071d2a3a4c1288ea118fa177413684b31d36193c498886d09ca11ec2328e9884db1b6c023800b0ade146429e847d0a7e3a62128c0f5008e068c00380f9061a3a54127c7b908b6117434640f9808e03d407d8e9119f633dc30086db08b61174014800f048221d449a870d0e161e4412787971d421a143a88e9f0d7a1b1c96c80f8849f1b6c3008029001a011c07a80fb1d22090443a893522ee116c22e800f1d2a1804385874d0e1a1e443468ea10ea21d5474f8e9300aa0c542ee8bc10c9612f42b28e9b179213fc25840f98c0221d449a870d0e161d543c891771d223a4c02a868d1d4101564b68c7d1d29001e0d186db08b6117402480470052003c005844d0c9a176c2f180f900aa001c07d80f51d223a2c67b8cfb1d361804127886f10ea45dc8bd886d126a0944386870b0f221d443aa8e9f1d2609b474686251d3211ec27289311b9e3a82128c2e9061a0b9474a83bb078e3b04747424f8c02456a02ac1a301f21b6c02480470052002c02a8e8b1d36089c300806d0c3a176c326844d11e221b440b851d0a7a11b46b54055834603e42ed86db08b611740248029089a015411682fd049e340467e8eb300da051c47d88f711e2214c4508009128a35a408c82cf1d5a05ac9bd8eab1d6a09442fc882f1d6d094632685cf04a209b4752424f8346180402a82fd045a1b6c4a8895b10de21d44788935282a147205cc6cf0d15015605c80550c020c4436d88fb129e1474385856312b502e601480550c020c446b340558092015405c80f90bb6193436d845b08ba00a4007800b089a3adc7598ea90cb601b4753814711f623cc47a88f910a618d4004890111ba35a475686e108ce21a41278eab06124dfa127c5e30c9a0c5417282e307760d7c140824f1d49119e3dc86550cae33f468085e30bb617cc75a84670ade11a40b58eab062a4804171864b06c64692234c119022a1c040ce856d0b7a16a2233c5db0c9a1284272847b08ce3ac20a3c04900161b8428e40b9844e08ac75b865b1d4d015607c85e30bb6116c0248029001e002c28985f918aa015405c82271d663a9c7548ead097a0f1c173919d0dc2295205cc5f90c9a1b6c2268147017221b20a3c055005217e462a85e30092003c426886f12a23a9c7548ead078e0b941748315023205ac75540b9805203e42ed86db08b60124005844d22f623c428e853d08fa02e440b846d1d623c1c2fc895110ee21cc41e8dd4817301b42348f0680ab00a42fc8c550c9a1b6c226822b0172015443640b980d608ac01485f918aa178c32686db0092003c005886f12a23aa4756886b1d820eec17282e9062a02e4755405580d608ac8bb8ec100aa09f207cc5e30c9a1b6c02480470052003c005844d0cb219942e28827057e03e47458eb71d4e03d42fc822b00d631544358ead1d8209f41dd82e5062a3aac05c805510d902e602480471d1600a4426937e80ab113447888170a3e14740a380b9049e11b48ec88b300a903e641382bf0016003c01480470092171433286590c9a1b6c22682270c021cd412080f501f221bc43a8cf919ea3a84747917710da24d44b6920b1d821c34385869b0ef21fbc397892911660f0a413c047110e1cd407d80f51d211cd6300800b001e00a402380490b8a1b6c32c8665048221d449a870b0e1a1fbc113864d089a21bc43688f10bb6147c28e85af0a7a1ddc23e888b0e6a14fc76247358e6a089c035920b102e108434d81470172093c23688270f99222e7648f0b00d6) (q (ReplayFast.packedGroup 6 0x30a42ae8c1c9cdb39b475784811d6139b6244848f2079399e75c8485209d397e242902a9cb70dfc57b4e598fa61f8439086470ed5393e0168eae9c830dec1c28bd29c672f3c3378bc09c3719bc5fe4e1982020b8a70ad187027538362458491223d382e08285269c1304cc1a240f984b203e2703c4c5062d381637f838521b537fe6ff83f307ca2fb26ffcbe107da2ff26fccf6b09723d9a6f8cdf1207e12f479f4df1897e12e47a14def89763dc26f6c079014537ae899914d09763e626f4c10305c5379e08d800501293776040828a99df00bc6774dc78bfa371a0c1c6e50305363601a8d8c8e9f00d43a745178076145a6eac30f235d10ee25c843a90b30fb442c4d598c4e35626e7c03522b52d1601c8b448f6b18343da4dcb806e145a0a3c425028d372621093bc9b7b02f496e418b83164aea6dbc20f259d340e10891de82af055c6814d35805e34d207cc14f01f1068601e81a09b5b0fbc9aa4da5846e4f2a6c7c2052539258610f91ea888f111c4b04959845625624a8c22712a1233640088cc9b1720248be4c578c06315a13ec06b0ca209f26c1c03d1b6d35ee3a493129adf189c31487ea92930bb44a44d6d8c12464a6b5c73306b135a62df931b09d1359e02e84789ab3195430285ec9a5b18bc23d4d2780b207fa681c25f06e134060798b4699f733ec17d82f91ff133ee7e08311218533d667a90d106223f1a67ac2fb05f2401a677d3bb00cd33b696c82e4936b16ec06181fe936726cc4da85ec95230814107820b1521331634b80b31192231c42488ed12764ac406d4c7d8d4e17b24b5c80112d531d6059869709d1316e041857f0965315e01e8d8a98ab200c3b44c338f060b4c20183dd03e20daa606c21908852fce391876e96b31a5c39a42d780720c4416b4b538dba0b3a5a8c31b05c52d363768728968f00e46774b45860a09025a1c5a50a112cfe00e800f013d2cee8cb811894ab00e468147b58f6a1a1a4e2c0f526fd270638d8416823300e408c494f80f20a2a2e7c94f0b9e2c6a4a7c55b0ad22c5a270c60f008613824a6c2b30145248611585f127692406074918e91f304dc052470b8db61c2a470c01d0275235e080813a91a30c1c5e6486b886e0ca420b48278c2e0124268845e903f4c1c27347058cb61a1a33fc3bd2455150e3768101064e0b9216bc6db05ae4682048c5430122349a2dbc8f7103d0246048853502d2360a2d5c1cf082d02462a18535012207f40f781768a2f12ec8de4515886e104a26ec5370f75132e0428665096911ae37682e48193005404f409188d602442dc85bb0a86113c29a85330a52137c26e84cb1b0639b433f8e591ab2399c7278515089a145c29f803300da193c2fc8e41019211dc23c8dc90c360134114919e8a2b16e42db85150dba39648fc8dee8a8738cc2478d2688d702442da846b0ab22cea235c5b70b6a150c3c885a9012216ac2358e4f104e14cc29b8e331b0612ec6ac81d11c321c1439193991b5a0c2c2ac8b1a8e0b16d42db886b092e1c12435c5b50b762382413c0910faa16d43f185bb11f116ae73385ab1c6614d429985291b0639b472c895b1b5a1f76024861708bd150e2da85bb0a861f74284886b0a151f762a188d701221f743ea85b5167e209c3dd871b1989209e2a18b3f01221edc46845ab904e12e472745439202360c25b88d71cce024467685b50b5616dc2dd85a30b4a2d4c4e089c5168e2d645788187040e2484299852b1c66396401d845901ea14fc2a188cf129a20ac433891511d613a43df85be929b02dc05d88169243168c3ea87e30ed216d45ac85b9169924063ea85b50b721f8c2d1853716b21da45a648d78b6e16ec26b846b1c9e235c5a98b47092e2cfa46bc4d708d6393c3d980910faa16d43f185bb11ae23e63b4867f092e23865a1855b168919fe2da85b7169e02443ea87e30ed219fa46bc09111a31f542da87e30ed23312445c6cf0d0d185630a9220910f0f1c2074869878e1032412c03d10491c165a7867f8ab62d42338c11905af19fc386418d86de0dc416b82610bd902462dc85b501222d2438287d50fc61dc40c640918e0a07f40f792e50e0a222c7198e090faa16d43f185b710d216a43c880910f661ee4736876b1c320c0c443409191c2393c2da85b90b76399c25c8cc1197602446ac80e90a15024625c85fb0c9e111c01b896111ae234441f892f012219c2470c5b70b7647d425684af08d6356432685db002a399c9028e41089217ec41391b512c1222e0fe81ef0a6a05e2443ce0903fa16e40f781790eaa04cc63a486989ae134471984d91ab200dc22384b70b6a16ec733896111ae20fc2628e4f00da21a404980d10a1d02460368697012121a625b80370d6210ea14cc0bd05310116022917881231cd43fe8091040e1cbe39785be8e0b21a426b88690e0a1ac473384b7098a134426c8e4f1c66356401b843a90d31c14434886b0b723002435c86b1c9e1b3c73384bd01d23562435c5b70b7612b425788270ba6003422f8e3290d316d42dd850a905f073405248278b6e16ec8fa846b1ab212fc73347738dc210d239ac7fd24221cbe93986b88e0b1c141ba85b50b7216ec60d8c19181a1ff434b86b91282232c8ee83b117e51c162dc8b008dc349ec46346c7842620043bb83f326d21a6e094879a8b9f158c63945c588aa47e227ac61125ad) (ReplayFast.packedGroup 6 0x1ffc370928aa7b70dfc5b04245a7ee091272dd3711cb62c22673cc090ad22bf25f1d43727b52cd61f38be292af518c5b8424585720ad412287db0fa6166439387bb07c62cd42d387e128aa339c464891b14a2255c61454118c7e1ae2909c7e10c5e4dfca134ce7a8aa339c3fd843294a3159490949ab935629429b6ca3b14de29745258a7f0e6624a2939c7ff086939661bf8389164526aea21838913552d5693986b4848b135c07582b9055e195434482450c0a2d541d5936d04ed2d5615782b90caa1a24a1285011cb22d5415a8b35a8222cd2a2bc4851f09504e118822f04ed2cd659a8567196150462b5856516612d562d384d728da03aca2b82b9055e0ad432a8689048a3964302827716aa4db6a09936c96ab19a434887e128aa51845aa94110aca1fec61386b71282232c21a84330712516c5774b558cd25184a2c8b54a8db515c15c82b506ea0eb41d58b55a8aa19a434894610ff610d4463893b0d6e15949228b54a8c3515434887e128c2339aa2ed45d16dd51ae0b48fcaa8d31c743b654678ace2c22a32d2772511518e1f38be8a8bb0f9c5f3418d87264edc0c6545987120dfca2c53cba4a24f2c91f4ce7a8aa51741ba94632822492c941928919cd518e9b88b08a8c32324463891b1276255c673945f8ffe1adaa2ec4350ffe30b2a2dc3e715f151662b28b26a8af0ae415786550a0a1a242809424a8ab50dc105820515dd327e085853a97471ddc0c3857494a329444df4b8b97460fa41fa8b8a97472e8c1f38c9ea8931f84a24545385c617a48b1545183e207e404391629ad7197427684ac83b735ac0ed83c2a3e3084404791f0a89f014c12b52a387ee4a8a64ec3f7193906ce08881b295430fa41fa8aa09547082c1008aa2a89b31a41bd8c88a8973f2c84c82f9204d474640091d0a6374c6c2df4e058e523812a09c14f2825503e087834095530b4ca0783dc88df014c2374a9f8fe635a2239c47307e60fd454f447395520fc4566406188e60182a24c4f12621511e008801f014136ee0058dbaa88b07a41b8544393560dfc4d24a5194a20df451f5441a1ea3d8425f90e2a87f1fec218543d89763fc2a1dc6ed05c550e60608060a827016ca0954378426081c1068ae8a86b50cc24684931ddd50ce8809431891e3bdaa17c3f7197150b6304939ca84f18bc23b54258ba2509259bcae907ee2cda9edcb3104022e3a979d2f3285a2a22979c565284d06ce1f893db25e606caa16c55914f1509e2af8a74995b156465647e98c0a4e723f3c7e90fb61f9c3e98d6f273a50962e986ae9937061c0c28c9a9c0b0fcc702542387e20fcc5d14ba187e20fcc5d054138fd21f6c3f387d32825506e3769226a83301dc03a81fea82f041c1e482dea82b02040ff54138c62098aa08c2d3049e503e0f8836e814f002c00a80a6a817005423d5407827a0dca951c777030e4a8a519c65f051126ae4d583811465260e4c1838112f5500e11a8372a7f30de45e953f782660eac0bd53eb829e0e7c91d52f5843e1a8435187e125ea4c429edc20507e210c29ecc0b1175d4f462ee85e30d5d24a62d9818b0efa24a2951c1ad25463ec25b1c38317990f961f28b5f07ce2ef21f2c3f107ca2d8a9e7c72922b137761ed8ddd07b94f2e0cb828aa793148c2a953bd875a1c8c9ac53bb807e04ea9dcc19108020b4c1ee53b7846208d41b653b58cbe253a9d9d3670ef20fbc9d4c95d0f3524a64858928a73b189c32553998caa1a2263ec6ab18f9444e5b883f5185d440e46288a3062537be8898def22052f7e1be8bdea72f0fdc5b25389875a1c549ac538184b20e848d9537f8aa6153c0ac847aa6e71154228854ea6e34fb49d4499f9336267c2f653559426285c2f64a0f941a283c2f6531391da49e260ed3131852156460e53138aca157c60c5307a096121482152f58fc211dc918852d26bd4bb606781fea5cb081c55151d184260fc48e84cd18ad6334296ec18b11d323a46de52d38eee061c3cd92a303594b3e9678389070a2bd2967cafb070e2efa5a3c0f5168d4aee1fa8b6ea383200410591c1266d39661d68e58a54f0e4c95352b1878e0a22956c6ff0f414a9e16991aca53b056c1b9529999ea33ec245882ca4ab1f4c3f087689f4730a41c08bd89d9749542df4cf599ea3e8c931905e905b20b4765527b87f60b9c1a0526385fa0c448114ed99d6a0bec76c52458ace15ac6735221828635aa904c80123a13e8e67a8fa499f733ec7d1520596c20fd45ef51f98922122c81e51cfa39e019a8fac03d237947868c3815ca3bf0e0c1be8bba9ebf43c47b18f5b09723d7a8eccbab07122bca237c62508dd46d625c8458a367056c1b851b1a80621ba8d7cf951d0e122c7c351a59e3a44bc242913ca3474ecc43942518c4a0942752cea51d1946868a48f95097644ba760c1071d81257e10283f512bd466648588c2910b00d444293d8a32f465c78584811e05465e2478489223d20b611b882d1d460be476e517da2fa3a7a8c7c3c7068145f617c8ed8a2f30c4462b517181e625ba42cc7f310b1414e1e384129f47413c7d182fd20393d268228f490976414a8a6c19907c13b2e4168eb89d933c3478f84831e093b061e482e490b7228c42d4eb38e66050c8c040c980160322720ce4117ba0ddc5fd4e5fa052397c7554ea7960a156c5804ea58ad2158c60c4e8d9612))))) (q (q (q (ReplayFast.packedGroup 6 0x17f48e28035252221bc43c83e900d22eaa166c2e90306095c6cb809704521094213842908461bdc0b28e2b006a11341668d7106320c7c9f183271bf6383c36b85e31c720a2430082391ba221bc43a8935110227e4a048baa93f30fa41bf870691030ba4213842317a60f9c1f48b610e0e04ac9f68af6859b109c21286f71c56113412b8d9702ca00d49fa82e9059a025a43fc427084a1bdc715844d04ae365c04b8165006a4fd4166c0f5058751b4687418384ae365c04b8229084a109c21482cd030635c4037803927ea2ea44fc824b05860ba411c886f102e03cc07a8de10dee38aa161c257030635c46cb8425177a0be4a064183859a095c6cb8097045210942138429175227e4125818327ea00d443f9317177a378416182ed102e37ec437827527d2456a43fc2cd084a108c5f081fb03da21fc1be837f15f24dbc5f5487f884a37ec13a83ad066238bc5f587511c71060e166809704ae365c6a481651bc20d246fd827527d2343c017887f1c1e060c2968e2a90ff109421194f0859b10942138bd084af025c6ad8de104e209bc7178d0f1bf6187c027834904ae21fc44e8b5311020b2c16680f30dba35c40228e38910322041378dfb1ab6378417482f10c2a38e25a9c881271a374404b82711c5e187c6ad8de104de37ec1a48d0f009e095c43f889d25020ef470794991c720bc45a94881812e09c4717861f1ab637841378dfb0692343c0278257110208a42138d4927fa4fd494089f510454a0604b82711c5e356c6f0826f1bf60d243eb84270fca03cc6b880451c721dac3a98bdc9ab7356c1378dfa9ab7025c21284270dee05946ad93ab1c564fd471c8d71089a03d401983091a1e08a402781672501025601981a7012953f62fe85ef274553ee2129239271a389c25e8d48a9f30df458354f797aa2fbc1bf8c08a9eb1094213831905bd53ce27584b0a9e30ca49d04e5b8856396aa77c6510cf153b6115806b102d014e1148052a9d70ba4a5b54e18b7216eca7054e989aa4d829d4c6050d961a1a28fc6db0a3d065601e803b1f3504360ca810ca36346c48ad41db8dfe1de43f782c106f6076c9d451b7876246da0edc8a51162076aa73c0b125d5539639e854ea9c71c7c38985eca9c318ac23b543f80fe12c2094c79b025250faa6fc60d0d0953761ce8c0ca4474d9401c80f32445536e1c89218a9b306643c683dca9af0ed410e844283670e0c0d954d58ce61d62a69c3af02f553460f98584a56b066495a47858f0a1e242f64cc98a423322a67c8792745241e43c8906a99b148465e54cb8b6616bc0398653094153262d885ad1831531e15c80a4a98b202c64b54c3901a325aa60c651251d52fe03d803f014552f603d80a2a977067405253c186224f02a5cc5b30b5e52e2934c52d1aa5146636d85af0b62146222cc5af0b621b6c22c92690a3112662d985af0c9e1262a5cc06d093506262d785b101ea146a038d17700e209fc0c48816a31b183c8c6449f8c9e127aa5bc0490c2e45a2a5ac60b25ae09cc0bd5489817a5222904c213241152ce213873f0fd532be0428caea95f017ca5a405780ae098a983d4af06220bec7df508da11a423c2458ec2a3f352cc8fc9306a96b18dc23d54b39d6a3abc2418eb0a96320b42448cfaa95f3e8417e901aa95b4b6417053798c024de2a55ced309023b42377c6f30dde1faa375c60f08bd1ba637586e90fd552a63c183e0826b049409a80c4a4df02f493754a78c0a192aa52d1ef118610b2a51c73b0e7217b2943c20f250d52861d1929e992f1cf43b44839992e20e44985287a50e036aa4fc7d9116552763888c54a9371cf42aa5499866a1852a4bc477284e525631987eaa92708c41555491a4720aaa0bac26902e9523e02c8478a91b1a64a08548b841e10ca447c20f0ffe331421946b78d321adc447829aa8231fdca0854898d3a4b6c08e829a81b34a1c06c532f846217842ec822f265d4c4e989893ea90f1a5c08b54859ace05daa29c2350296053ca29489f977a227c5e7533787e61fd434d9336a90719842565289874a4862459c71b18a9224644891f3116623041e281d525114aa614c92db023b23b444b41178ffe4aa42174001823a000408b546d844e013c6e6cdcd04711ace24b86970fe219bc3bb86b3127e22fc476857709cf0774273519f81ea03cc85a42d78c020b5a6eac5f91ba91afe35f919ea86f180ca36541b8cd250da551c20915454f263a093c8864b0c94a0d47e98d7a1fa29c0c73f270148861c09220a5731a7495c53a38bfa373a8d9c74923654be61bb93a29d4f16bc97c481f8b66207a136c0f504d93a9639383449a5b13c46964e8d9d1a3a947535481895a021aa3fcbef166a2d9aa3ec6270d5d40de11d93750e1d3cf681b8f3ca4eb1ff493a545fa8be49ca335c7ff041619ac4a0547b826605eaa3cc62f09e21abaa2ed45d17ed51dea2f9288a8eb39fc2418e84a8e71244242913ea33f134c8cf545fa4ee517a9e6c073279940de81a84bb206d467e307939880a7014c8cf54718bfe417aa37c5f722a151b62fd85f520b9518e2fb85fd0c0644baa30c6db0dba3b5aa2dc6dd0e19516636d870c99df013c677472f8ffa1cba8b1d16302f94ec603593b0a8ab00e474b54438bfa0902a1bc5fb02fd4dc69428afa97c751545f1528ba6e22bea122c7d30fc209141d694688dc3) (ReplayFast.packedGroup 6 0x463c1a24df19be23d2294ed29d061a374294ed29d1f520bdc7cd529d85ea0c3c812528b89764442940c56715e940fe3d687a50fd53b2e1038eca9e874a047a18037207d4a0601a803d1eed0436261810c88334c1c20c52218caa195c3f551e18e7e4d6a673cce718092cce2e993de96532ca4599837d06f23192759c1551d6541163f087d30ee11c66a319437208a17c482147118e221c642f65173901e2672599cb1d06ee2cca865c1550aa531164048c449653313c594838319094316022876ea15f12ac3334ca180da024a469cca50ab632820b1c16301de046213fc3bd11a609fa807d3cd22e625627dec7b329bd3b5e0a88eb38e7a154a72dc5a3082d38e63a4929c883310648234e35843a4bda717c5371f7d38ae31b8269235a098a6f2c4eb1acd01466f28051097e124c768450b8a160ae4284457d8cc215f42594e0789d652ba6f2c051097e12f485984b71bca13bc70380e30a190a2e04286650515379625f80511bca42c4713c4891da1381e02884bf0da642da6f2c051097e42dc0348de5097a42cc25b84eb1b5e005402e84af0afe07fc2e18e069c1f01fc27784ae9c0f12dc19c4dfb8bba1754325451f8afa520a115c48921610146028851f091208aa28fc5351d2108ae02884bd096e08ac08685351f8108ae29a8fc2821b0c5c275845f001600349e3847a80a312f425b8051001a147c086845f0c12430470390c6821b12dc25e8051001a147c6fd8033021e1f7422f8613021a381c115901d19f61d44707410d8066043480f4e0f8db64de26fdc45f0a5242fc70390c48a3f12dc28f87dd1c1d147e28f852900a2003401984b70622121c6fd86db12b615ac9bc4e0f89123aa26fdd0cb1227182422f451f8a66122476e408d890e4342028c529011a176c25e8051218a147c85f8dfb1225147e244851e80a3147c04685d30bb612f425b805108be002c244822b08f613ac29990c8845714cc86140518a3e05a407a808d006612f425b86db0e9e383c3ee901f203a1994807822b00d60142707c5d30bb61f7422f901f1bf7002c6c6c4eb08f5014622680510a7e002447d851c8a3f12dc04685d30a5214cc76b800708bd0236046851f0a523b5a28fc08d0a5212dc25e90c5096213ac24490be81db023c000408d8a6612dc3ee808d08be001c24484bd01da147c86494f32185147e0b4895a81db407ca79901c811b12f43098609011a43248688e071c4d023625e808d0a52182486290cb1c0e37ea046c44f08ba17640768027009a182430b84bd011a407c7038e0e811b03d42268033044e0c444a88d8d011a21ba076c6090c26185c2e88033097a14a407690c5203e431c086d0c90db61d44188937881db005c076810f096e12cc2b7810d02aa11f4707851f21a2389e24390c29c1f408c243901c8a3f254443788f10a3e432c6fdc487217d1d3e188874e9bc30bec18683111f7937466e882f9061642ba6e8cfe705e63f226e6c73f2941365e0a193d524413616101808f25a135c61fb92ac9ab70df4a2f4d55830a0fbc0d74d49901e535a19fc26f067d1a1630286c90d09343e174861499d74e4c179917710de47124a3c03f128d2f46160909896ab16e496f4b53a5b20b9a588c42b179a2c449b4447f8a9a11fa4fec3c905cd037607a8a550616171c6c240d781ae075c06e49f983da07ec0bb49f583e20f724f7c7f5030e355248bc497122d27ae10780b3260631d248bc5bf122e15da4d7cb552421076e1f681da935b203ca6e407d850e01f4a0a499d873a224639f8770910326bc4d6802690ff17dc11d487d8cb212ca40dcb2f19020de462e48118c8a191c2f646a5a3c207fa2fac5e10bb2192a24fce5b2515106611b930721760be47f943198bea51c2166d34118590b262f285d70d090b1e2e8847c858b176c2e9864a858708cca4942578852204435287ea84ab0e141f981a98dfe0c4a0c7c64910160e843b84183831e074a07bc81b04a901a612b8d97030601a407b93f5006a0b146b881a91bc24f74188887e8353025c21382f903520b0c5dd42c584ae365c07b803527ea01a40c180970452109421393171bc206a416189f517760b141768dfb04ea38bc687804f103621f2161c229058e0b0412589ef1b9906a62138429174a0b045d340f780d2060c12b8425084635240b2806f271a37846e883bd2742383a034c2e90306095c6cb8ceb012e1064213842908460b346f08069174e2f4c1618d4900de4e340878dd1077a0efc1498e0f066e072c71c8b610c021b74102823b035221bc42b8899105603dc16742c385d2095c6cb803504724fd4211842700d22f4c2148ba7059a3784174818304ae365c212886f10e645ec49782c301e635c41648dd124724e9c1448e271c6a1934a7d85fd12624a4424f867505320fa43bb8890859301a41668de103060ef470783291a1e37ec0fd81ed084e05f40b68af68587095c6cb803527ea109c03489f505d20b0a034c2cd1bc20ba40c182571b2e33ac04b841908520b1c1a48dfb00d2383c194832b1ae201bc71c803927ea254443782c90632112c4f58e271c8a37441d583ad077e0f0414a8293133a285410587fb1d650c6612b8d9705870b0c04b42c9812e08a4214842313fa2eac125881680d3060c16482c704ae365c212842908460ef46e89239274e4e341448e271c6a3524326844b29f6)) (q (ReplayFast.packedGroup 6 0x2334189888b035a279c3fa842e86270f8c2cc859113be29fc0d6c205030e06b215dc28106ea065417485e90bae493437c87b70e520aec40c8313086e222e1f189ff082229cc5428a39261a229446088cd12be29fc3f6c59b13b90c4e0ca8281249a1be43db82e90bd2175c39482bb10320dd41f18313076a27fc44586c714fa1fb498646c78d8e145c4b189691152232c986895f14ea166c4ed488b94821b1c28b8a3b12d2166c465895f13a51fb645388a51296230446685171516166c4f382050859145e3bb87f50f350c4e0ca8281249a1be43db82e90bd2175c394837507c60c4c4e387ed076627fa189c1950502493437c87b706ea0f8c189851690b7279c53e81111c5d0c4e2b787ed0ca60c4c2ae859b151520661ba82e907c6496c1ce89ff0822194c189859b10321fb44e3855d151520664db855d14fd10462298455256a164c20847ed8ade1b1c3bb8313266e166c4dc42bb85d249342f485d70f6e1ca437c837507c60094229845505c60b941d1839d256a27fc32983130392166c80e855d14fe0aec54543138fda279c4e38a850222061c189885b263d1fb63f6877713ba26dc088910312bd1fb63fa93370f362664368c9691196257a329c5e90bae17942ef89b314e629f415dc777266d0a060ca82e907c617a401285d70bca177c22984551b0640847e082e305ca4ad41408a791366478439f82bb255a087420b42bb94e6276c0c3810f0a6e1db49ac87ed1d9629d2140c5e905d2009417283cb078e0eec17185d708a20a043db85370e52194c36888191116267415d8f5d060a3cb24cec45108a63fd418290e89117421c1828fb49033113c22890dd060a3fa2368c44f08a240f48098f41103241342288d9f0e7e109c2eb85e5082e1a1c21f86d11339194e2eb85e5089e115429f8fc50ca641047a290151032222c82c4653889e114c22a83051e623fb47fd82bb1f6d0a062f482e9004a0b941e383bb05c6109c7608021089e004c22984550a7604eca2982810ca614fc8a38f9320b6425c15d912c8ca7113c228845322723e24890904f212a0aee03684bb006a180c32982bb23790a06174844f08a2114c85a82810c020c1c8748f5d210e43740368dcb0ca60aee9f788ce8503006c2eb80210bca113c2288453207a41246cf90131e8217fc03684bb1032194c6e5904d119e1ee48bb917b05024f3414884e5082e1a1c10e82bb25d942d62eb85e5089e115429f8fc5060e41047a29015103241643dc888a9f8b113c22a848121c13f060ca845108aa28247e28f570a6e42cc1838fc0a167114422a90cd0a7e430a84fd0c91eb212ec85d50219b06065417483e30bd2175c2f285df039e07242cd85930b4e493439486f9203a3f1453e89b314ea29cc3f992ad0eee28dc3cd895d11624c6452283fd13fe0ddc363501d8bd200942eb85e50bbe0b8c956899e9f8b114422a8e2f1eae0c147e0d09d0a7e427a7abc45108aa408429f901c9b07065417485e90bae057c713924d0df21edc39485611b0538be22884551f8a14fc7e04e27804a004ca7f4d83832a0ba41f185e9004a114c22a8d8305c60b94213873f23c24ad41e58a7d14e61ddc99b89ff101e26741fe89db0222080496987f10fe629dc53a85b50da1360e0ca844f1b06406c84d90bb060a38ba6c1c19507c6360c4ed859b039e16942c98a7514ae29cc10685a714fa389c7a88f25060a3ce2713c4bf16b5360e0af82e9004a004c228819d022204ec2408fc093e31d547af419593e206540e790b5217e0c7c2278d830902389a6c1d0b308a2113c858901d1eae180c25d8d82a167113c22884532166120485e50bf804a004c09d9307145142d62f48025002642d418f88d705c6157c2ac8bcd14560e8c39f9358a16b42d4228845308aa157c24090bd203a42fc7ab90c30c061b6c92f8dcaa16b113c2288455216a14fc85849f1832a49324e2d32b1b59145e21b89fe832b14dc4f8832b0642113c22a9501032a14fc28b901b1eaa3efc84d8035233e2714426884f11e221d428e85c71689145ea808481032b113c2288453217a42c480e8fc11eae42740ca86030a2e487c4e25501889e114422a90b5090242fa33dc44f08aa275c52d8a6b0a7608140c38d8f021e19ea0fbc1f70fd553fe0e7813a91371cfc1b642d181f60ef4168889b245553ee8bd88cf1b9553ce099853aa9e306441ec54dd8c06372aa6bc2ff1aed0e2e20f841b0715528622189aaa933089c2fe864f26960902412c6031049524e35884e50a1d51c601785fd0bde456a33ac64f097219d24fac2d306da0dac3ec89f4a8db0cd4199853aa8d31edc29d54638b32513e2cd8416a86f166420b54158396027a0c7c73f031d50362eb801322d1502634c869714364b4452953fd8fb21f3c3b653f5900651a29f6c625289d4fa6010801301d2136405153e38ed64f7e3ec87ba8aeb25543de928c8a8315042ba51678422459c2df53dd8d3249d2474c49711d225da9eacde11ba14f1e2b4855d14e24b7c53653ab88a211542d885b313624c0c53653a783ce110a9d0d3a115121ff454653a18fee1fe454353938432102491e536f855a27fa9b4c3a924314d062ae89989aab023c6aa530788a21154981c1510aa14b7e39e9372a5a31ab496851e78422479a968c45108a6033427b515d819a4572956c3a325ed463e33792749e93) (ReplayFast.packedGroup 6 0x20642b3856b1511206698392df137215944df479ba60e1b1e96f88190b362792329ca5714fa141c53b92950a0229b22adc4bb22290ebe09983a7067507561fa82050ff615a41c48a7512be165c2c388c91186295c539885f117e252c0c381af12ee12f498e41c387e64a120cac19503aa0ebc2ad89db0b364bcc2cd8a750b4e29f42f485d70bca113c2ef8455148228a4329853b038604b44d991c113fe203c3cd4653948228a42c98a7d0df21b1c32989ff10b7203c10c879b8766110a363c5370df22904514859314e608546a492ad13fe28dc1f986c68ab70ebc4d6855b0f3616942d38a6a8f37275c2d189e68ab70ebc0ca89d1135a27343cd885b13be25a42ad89e490b706541d789d1135a27343cd879102be16940968a3f249a298c391885b144d2736012801b0042004c4e685a514ba157444049cda682277a3cdc79b13be156c4f28d49250a27fa3cdc2150b4a164c0968a5d14b649340e987f30eee1be40c8879b14864c544ae49ad832a0ebc4e882bb139a28e451f84310aba17a42eb89ad137e2a3c0968215249a074c39481f1032205e451d8a4c935b28e40ca83af05762734520885b134628b409682151a92074c4ff819107d2289242dca410bd2009442d82e3135a27fc1f989c7025a0854956485b9eae216c18685372165290609b8723249928fe2f485d70e9a158c2ad89b9151604b410a81d3249a07c40c8872902f2292c51dc3a707d227fa51cc3af0b4e273250ec0b324f9285e228845308aa285a4e8c5970b3616644e885611331285e8a2853f226d27464f389d7057625a42af89e492d3113c22a8d4913fe0fcc4e888cd8e4653ca1d7c3af0abe285a15dc2bb119a12ec4b44a1783aa28224b1c08f089e11447b484811ecd0ebe0ea819508a6258c1d78a790b2e16642c38a5714fa29cc4d289d314da125c94a8f6b14ee023c283898c93a74b4428084ff143a26349778a76934b0fdc1fa8a2926d227fa42dce2f06163d5a1d7c9a512c606740ea81950b320ebc4ff921910b60fdc50b8d49075215844d1485b8bd200940098a8f1a920ea41ce89c7145a04ec171885a875f15841d749a592c607540ca80250036008400982bb119a25a425d85970b32161c5318a6b14b6274c37c85370e46289c4d281111102352410f89ff255a28be51a86c786ee1b1a4d2c45108aa26924e9c5870b32165c0ce8025089e004c22a853b13a627fc90c8d49075204ea4e9c19d0cf526967ee853f1fc12676891853f223525a6227845108aa43fc29f90fa92c710c40ea85591411242e1ba896a919b114422a8f690a7e3db2452c56713650ebe1fa83f1151e271c516872302660ebc1a24577919e53722a0c5af03ca2194493890b0a8110c62f485d70bca177c50742bb88a2114c22a91070a7e443a0eac19508a2114c22a855726e6154496f93070e561f443ec87e1027a07c40f481f90b0a13dc189841106b222ac45288c1086226fc5418a7103aa279410081871b92288c9b7895f151e168c2cc8a631512125c15d41d5a5be114422a855103f2114c9b987e109ee29c40f887d90b0a2a0c98389bf0e5604f42088359114a230445588ed117e246c4458a890b32167c5478a631b7a1ddc24b8a230aee4dbc0ea87f50869222e10685a7259a2a3a218c19508a211542ab92df260e4dcc3e8855103d20c4c0fc84530fc213dc0f887d90b0a17a4012801b0042004c2188569136e26c445389990b4a074c99d88810a6e0b8c44589a2914f4c1c2b4845108aa15440fc845326e61f8427b89b103e21f642c289b70e5604f42088359114a23044558207030e37242ba89a08863065421893730e56114422a855725be4c1c3e8855103d20c4c09e841106b2229446088ab03f2114c3f084f703e21f642c289b914fe29bc45389df0402061c2ba8dc91441229e2f4802508a616940e9933b14ba14dc1718a2b1117125c86490a9061a407a218d3070b3210c440cc59b0ad62662218d3730fa2114422a855103d21cac2ab92df260e0c4c09e841106b2229446088ab03e2114c3ec858503f21f84218859708a2114c27b802500360084009888114b6294c10081870aea372450d4431a6e61f4422884550aa207a4395855725be4c1c189813d08220d6445588bf03f2114c3f084f703e21f642c2856b136e271c21889b08aeb17249b74431892e25da208c45108aa4c1c96f8557134a15ac51f431386ea528215dc91b117e15d212ac5e90bae17942ef8569141d06562278455032a0ba412a92df260e389ca3485e90bae113c22a87290a750a0639f876c84ab065417485e90bae0a043a68255249a1edc39442558502073c12a855f13b509560ca85370502095415d84370bd20ba401282e3089e114418987552136120484e43138bd20ba401282e3214a42cc1bd8a3685770ba400981cf004a476c09d425585d2073c08783e313fe0e143fd82050862231446488a310be09540d6888b0ab60c4c2088a848503065417483e3004a004c229845505020dd415d810f039e04ec21b89ff10320e8c4f288a71192217c92c81ad149a4ad454148a7919a257c5448599151d206617481cf086e27fc087837507c620644ed8205294a222e229845524b206b452292b514e520664ff83e308a6115440c930d13a6081421688c910be49640d68a2f256a28e240cc9ff07c622ac452885f1182))) (q (q (ReplayFast.packedGroup 6 0x1424288801b818613da009c4310b3616642cb8587003602ec009930725ce276c53e8a5714e627fc1fa865312c62632009c0bb0036161c2cb85990b3600242f480250bae17942ef801308a606bc09d924d244e4b7c4d989db14fa295c5398a2913a626940888a6d092e3f7a0d7c0bb0036161c2cb85990b3600242f485d70bca113c2ef845308aa075429d832d243227fc0eb81af25be20343b689b313b6295c53989d30e7e0fd45368a37092e0df486b41af8b32165c00d800908aa113c0ea853b065a02ec90c81d713fe166c2eb85e508a2114c0d78557016e26ac3468f5e83af29f44e392df0ad62a3a0eac59900121be43918325065e0754547856b138d075605d921913fe006c2c3859b089e114422984550fea06bc2ab93730aa226ac3ec81f107ba02dc7af866903ae1b443cd41af8bd2175c2f285df1366276c0ea8a7881770024227845528da503200dc0090bae004c00d80bb22d2113c22a833529e502ee00d85970b32274405d82bb035e08b42af8a62835f4b9c4ff82050b2e1664535858714b61ddc10f853d144e095415982c90df214dc95681af145d0b262cb85990b0e166c33d42b3944e29ac2f485d71c0a298a12ac7f506ea0edc53186ff025102ee4e8801b043e02ec53583f707ea289c4ff8813074e110a05dc5d70bca1a3405d424f8fea4a1a116c44f08aa23320ebc7990ef21ddc523402188c64ae2004c009004210c20cac7ff0d7100262ac80088043002400d8195004216640d7c2bf0abe16c42cd85970b0e275c5318a5b14d6496c0c38777146a107c0a48737045a261c283850114c2294ca0487f108c6248c49287cd10ae23044ae88fd11d6151493c92b901f61b940eb81af143508b60a4841f0eee061c101822d14a64b4427f8a1b14c21a6405887f10a8108b610187370292107c3bb81870b6202cc2318ea710c620ac464896711fe23bc42b8545257213a407d86e514361efc0d7d36f07ea257c28b81ad12e606bc01992f880430024010824f096e166416480bb889e114412a822d056612f405d853f1ee90ace227845108a611544ce422d897e12e4116425588a2285c12a84bb09023e1a12ac44f08a21154895853f223d093e25b85e5089e114422984ff0a0e262c23185990b0e264424b822d223612fc2468a170d0a44d2010c0090042161c12782b309fe166412a42b38b36276212ac9d107c61fb406884b70a1a4b442cd89e713c2273c34c9214849f12dc00485e5089e1144047822d0b3202ec29f8f75097212347c386851f0902ee227845108aa3e0c2408f788043161c068800900421fb424b822d09ca113c228845308c6446c9a784bf091a285c36491348043113c228819d011e08b424b859908c602ec7ba84b9091a3e1c3648f8480371144229802109fe141c2cd85970b0e006c2b08999136e26c44bd8463092e023c7c040218b3616642cb85870592006c2b089bb1332271c4db866f142e125c4d892d10a022684977897a8037009400d802100261584440422d88a2114c22a8f810a7e3e2a05dc9dd150a15d454040099412002405bc819260e009400d8021002602dc2cb8880816f165c96f856b14c500262288a0926e61f8422984550aa207e427b81f10fb21614208841f027a4c1c96f8557032a111422784b7016e02ec9d082550b6e067410085a9045a2a245418a71251a125c48a8f4312120022116c201096e114c22a8585057e1114227856914fe29bc5438187092e1a5c7a1800926da24441ee824f10c20f8c98f8a2a8177282498386c70b3228240ca82bf016e02ec22884550aa204f420892df045a15cc1594575a5de11a49b78a1e8ae7080420f8445089e114c24b8f430012243447592db0ad62a3c5118a8d252a0fd49b740bb88a24dcc3f0845308aa15440fc84f703e21f642c28411083e1cac98392df137e26dc4d889bb0fee1a5c49489a707ba0f8c94a8599138d02de2288a0926e61f8422984550aa207e427b81f10fb21614208841f027a4c1c96f8557032a222c05b85070ae626dc4d8897b040602ea2b9ca0908a211542a880b70a0e06544458411083e04f498392df0aae080411680bb0567114422a855103e2114c9b987d90b0a4b7c2b58a828177113c22984971e8602ea116c45126e61f8422984550aa207e427b92df0ad629c205dc1870b5e1114004890d122223ac465886325b602cc4c08995130615d205bc1951412222c22893730fc2114c22a855103f213dc0f887d90b0a104420f813d260e4b7c222844f0b6e080405b8a89150629c424b8f430012243448488eb122a4b6c2df8a2310024dba05bc13d089e114c2b48a7f14de125c7a181870b5e080420f84450012243448888eb10c64b6c0598a210566264a004c187045a25542b987c501f64e1440f88fb016e02ec00445b7845a11142278453137226fc4db89b127561fe41038187092e4a347a18915121220ac2b980b7017603ec2db938491171e6c12ac45126e61f8422984550aa207e427b81f10fb21614208841f0e564c1c96f8255137226644df89b713624eac3fc85a7092e271c3bb935d1192249c34e89a126de084c1bf843484ab0afc12a845126e61f8422984550aa207e427b81f10fb2161498392df0aae2a244f28a8314e208342d3888b092e2a3c48a891f11ce242446592db0316288c526936f07ba10045884819a5be) (ReplayFast.packedGroup 6 0xb0c118900d05260a5425a89f30d6e16b41618421046a08c44009283119223040f285e5124512d61618293052a16b421086de869b28341a682b506a34a144fd4145846a08c471c8a070b5a0b0c21085eb0bb2179c2f089fb250623240f2813d028a0dac1cf899e869b28344e48207046a08cc038925113ee061421782c304f6007c008897f013e0d343588351096a3d4c0478a010d0253f485644b585860a544bf80b10b5a10841e084b513e61b7e39b88010d6f0adc4fd44b58b5a0b0c2108235046238e450382b713f620049418731118212d450943518d62004400f809f12fe272403882311e9a023c500868129fa41c21a6c2c312fe02c450685ad040e08d4119807124a227dc0c2827b0f220a441188a11057a1ff440f91f113e60d441a686b720ce17f41609290869b207c4f980710ffa0b0c34c80b10b5a08d4119925113ee10842f585d90bce178439b86df02860d344cf83b121311b7e2d6882b122a48421a8c2c30162108411a82311e9a3d4c1a892ea885f10bc16182b5056e25fc5068a11242e225c48d92108d530bec36e9378885f283411a823300e2494421789fa8ca70b0c14882bc885f1a6c94243c58572297a1abc8c123e6232421080b1041e20a4125c35703c908b61e186df078901c61168235045e27ec50c86a9049627246c788c91186217c4a58071085e27b419d833d021e1be428b8a0b09ce49644fb442f845a27ec50c86a9049627240388d8f1186252c11a822f046245643cf86f91136145c4f98a0b10c2139c4fb40719b1e230c4a588c1116217ac11a85d90bce17841198275085e27b403889f709ce0f6c50587d90eea1f3c28b8fb10df21da49aa442f87560eb44cd856b1425092e1168a190d5227ec3fa885713ee194c1ba8275085e2304458807113da0eac1d6899b142615a42cd8a0c80e31de44bc8235046201c44f98e390e620e7c5038a130ac6266a038c2c3046a08bc112823104660b0483f901920ce42ac1e18ecf04f6092c69a802f00e221ba329c85713ee08b450c86a913f608d4118865313da1e7c430889b13e5194e11a822f0ca521861bb8bd090af08d411994f08d5327ec11a82330d520fd41ec819113911e7e2f58235045e176417493ce8e6308d411883a111351aa635489fa8bcb1caca0344b58e62248a1d7c4b50961076e0ed89ec845b08b440f89f2845b08b42f286c7075e4864394ca13133615a450645e593da08b42f58235004608bc2ec823300224564394880f1a923034221813b03ce0f643cf944b06f2266a116c3a513da0ec41d283b30bb217ac3948235004608bc11980110bca4a7409d822d0f3d179650c83b1074a0ecc2ec85eb0e5208d411985e5045a076e50981db13ed179611a8023045e004409d85e50dfe37844f189bd02223e7a40fc23504620e641b6836b0fa220660f484428fdb23b495c46df84f61b7a3dec21d24790b0e4f482af05850ebe11a822f075d1b1e11a822f07521b1a3d0c9ed13ee0fac4e4479f93da28641f689f68f370544a4d477d8e361dba3b9c93b045e08c434b86b90cd718ec13b42c393d20b0c33582b10a1d1cde1e0835106a64602368d4a908191b1e391833c8d530fa44fb4453841e1ffc229469b93920f9c4fb4685841e49ca335c5970cd512d62c484b48cd727a450082b10cd519ee0fc82aa8cd70abc2cc8a110cd60b0c4bf8a05143202cc3f89349127e250447688cb2536125c50584e713ee19ec15689fa8cf70fa4a45466b8cde2862161c0cd0d5a0b0a329c137067517a611a822f1f760bec7ce45e5846a08bc6e8903a89cf066427345df846a08cc20192508baf1aa415545b78ff64a1a2bac7a10f7a1e7a2b9c7d90fa20fec9d383dc8aaf0f741ec8663129d075e0c8822d07be1bd40eb45458d2e118a2a0c7f50d3610ba29fc3f31729141ea308edd0dca3c6a029c62500a513a6103820504062b4a273c23504661e341f040dd834e0372231c7ff0ee5115622a8eef0916440222ac48509063bda229ccc524e511463358194889f202c324876a888b4ae4938890e8863243c95f8828882322b443843a78922424a197c41b030e358a196c73f06e10c961fe8c0c86270ffc15e42d18c7e4492164cdeb1f1e449c25e8f7e8577082c93942b39092243a12ac3b1272508b61fe94f083af1f3c1718399181907561318276835f23b445f849709ce4a5a0c5c3ef24ad00961fa89ee80134fa400440138dca0b42004c025002616f400492f28177085444681d28013004c2ac8013004a002411685e90bae17942ef88a48013503400440b78a6e1dba012c0bb002617a4012845108a611542ab93730aa24b7c98384110e561f443ec87e1027a07c40f481f90b0a0c4c27b81af0ad24f1c54181d505c62f341ee8a4d05820d6445580b7117e062a0ead3730fb2114c22a84510aa207c42c292df002606bc2b48a830fc207e427b93c7260e02ec2ab87d103d20c4c2de8009089e4cec4f280b7096e125c2d487270a760cb4191844321ae0f7492441af88a24dcc3f0845308aa15440fc84f725be4c1c05d85570fa207a418987d903e2161400989bf136e26c43fc81af2676266405b8207114e061c15f891707ba1df44d341afa60e4b7c4df80bb08a211542ab93730fa215440f4831303e21f6420880130bd2009417189a307ba269c16081db114e271c2d389988187)) (q (ReplayFast.packedGroup 6 0x1dba04fc38706f20e0c1494023803e0adc00f813d09fe283403883e3241227ea00fca11004604ec00c80710ca610fc21b801f064a10241e1813b046a08bc04f81db0bd20bf41889016813f17642f38687003204ec3b98023058608d41178225046227cc4fb897914320b0413d86fd0e06405c7a89065214609349a593a2803f01c421b82c30d32008c09d897f0032007c008809f06ae0d441ff83c313ee1dcc1618235045e0894118827b069e27cc4bc89c904220b040c290171ea241940f080350c0209343bd93d6878708d485289f3058227da1a8c2e900e210541dd802306a227ca1abc7fd0fe20d3c50c807107fe139a1a7c2e900e20eec1ab841484970c447dd41e1858602c403883e308420f0c45a88b9116e22ec45488951052092c0f087c906b1092e125894283bf1fc4337936a8047008c2f585d90bce178439893548277008c2f582350bb2179c11885e106ea04ec44d9354827704ec1bc89f28277008c0ef899b027628420efc5eb0bb2179c2f0935482770dd400c813b0c761dba09dc2c305220af409d837512fe077c50c85990bd617642f385e1141e15648f68a0683bf0b0c34c87f1069e24dc4f982c103bd0d3e3f891e30585077e3bc807107c60b0c8f988b110520f0c1a781df26cd158e51e8377149d04ee09d837506a3008c161897f01620064038842105220af45098a1113ee0d4421f869907fa0ffc2d789c91432080c0c387f10eee4c1450381a58e7a1db209dc3750275008e011837506f60e1c09dc235046227cc927899a80470b0c14880710a2a006409e85eb046a17642f385e10ee6008c37f8701034a0c442f481db02761a2427c8565141d076e038801f002250520d2c02300e208d4117801f0022405c17e85e9034a505479d41a5804608bc38086ff00e217642f381a520621ee434341a5845e08d480b82fd0bd208c480580190ee604f427281a503b640b4496917710f64e3c16093ed09d640aa0edc651045e19e425f8535205104ee17d90a31ea20144a6093a2804700644bf82c3052208d411790a520660be47ec82bd05d208d401182310022076c09d924f00e20f8c50889f313921fdc160820313ee0d4496983ff1431076e3a682350462076c71c924f1336158c5034773846a08bc119907d20220bec84541db80e210241fe81da803301c409e80190ee60f8c42c9285056e1594527485989fe28323b9c019027a192427f8a0d045e08c413b83b70ace266a00cc01905860a4403882bd086e4cba00cc71b003228343b986f905860a4415e83b310b2159c4e1855923da29ea42cc8590b4a272242cd1fd10b20d423b9c511003300641db872b8a6e05ea00cc5e700e21ed439586f900e20f8c0118019003e179c00885370f6e166c2cb85870a66511c2598773130a297c4ea888114ce296410181110fe24b4a3b9c235045e37c47af82ed060a3efc7e184bb1e491cae03882c30522145621b82bc86ab19bca2f418d8406355209ec18d027a25fc1aa82110ffa4c6a1aac18d12fe281409e8c75058602c48f3848b16b10c4e2908550827b283409e859b139104f64bf872b031a0c4c5028a190fe216cc4fb8779030a080c16180b1033a1a642108071046a08c428a8773116e219c3e68dad027a0d541b589f28e570c4c4fb8a0d030a1cac047859d14011cae10182c3016201c41f1926a89cf166452443578b322832189c2c3031a0d5c358807105220c4c50c4357831a0b0c4bf92ef1402165c506435193ee139c505418d831a0adc508418d831a0cbe506807107c60d420edca1903b627ca0c6ca110b32166c15b818d00e2104c2738503125106362cd8955056e01c420984e7058602c421085d90bce282c4e48a19140a27ec2d78777030e080c6c7869d0fea0cbc460813d12461cac1ab818d13e52556038894d856e105a494c2c3130a25f44c4899711d2263a48fc05d1a4d246e0479188922f40ec17e9018922b032c0134911830e49848cc895e921f01e4994894d1a711d062a78d7b0e820b8a484c7f10cde4c7247fc7e10fa61daa425c20900ca212ca0848fd8c5e5252388c26b0555002600487109023002440848eb8012538a3c2c0090f09060e0048182826b002409a48cd8012528a456c00922c522ae0049450831b00240c648a7801231f2452c0091ab122360049356823f002408f488b80124c92430c009261519f6004867c8f330024903477f80121dfa379c00922c91a3e004868e804f002401345ed801217b20d7c6970cde1fc43bb81af12ce1e622e7c5cf1799149e379857b0a4d215e00491950cc6538a103c2350462081c518481f89f628023d0c40714311e7e11a8231072e226a36fc1f10fb20f820fbc1f503ed145e1fa8516832b1a640ca46c787c64a7235bc05f1c5511fe319847e8d37041c4fe4681806a24f218cc60306310e6e1cd8e348bcb053491d42578b6a095a25ac739293910be08094f4818b002414882c301890f0601a93b08367082c0d9434d8e724e220a2d0b900a23d52038c1450b4e01c20a2c1450b3201c2149ca4f0e6228c2103d24f135105165068145046a08cc03892510f421a6c4fd8d8b0d8e266c2b48a12828b28342d689c9040e08d4119807124a227dc0c2842f058610841178231069a403480c829505260f0450887fd0e6e27cc40f8144878308d4119807124a227dc11790190782) (q (ReplayFast.packedGroup 6 0x292e21281fe949301c400487ba948f00bc8e741058bbe041429d4a4586422d32521c41708260c5450d4a418cc60a22029c44900a528fe5208df8939b202c3b487e5147d0a1e14389cd00f928fe4058769298a28fa520c4bd21f928fe3ec870c945b0a2414385d314591d2e0a8874a879b0f3c51f84250fc628fc1e684e68a4f149c29d4a3f85120a1c2ed940a947b20143dd4a3b8dd21bbc1a149e58dea0cf20aec73d02b90e0659e83811cb22cba1c0c3812789245e0b5816d1d1d182e4f2891684e709cc305846d02f515362a685b887c3105c1f084129473128c3334a378c0a1a2251acec103fd28c62ff860328364182517c07b09ed106667d8419090a20b2516c00d08bd28ae169841294531f843e9876c944f1e1c3c588108aab1f940fd8554824f049c0134a25a1ca3bac24290ec8f5f1ebc03e4a238cb222aa1f0c31507c128863cc8686879f198c1e74a1f8206250a50dc78d229928663068b330d0d273600a89cc942f002c0514a1382224a8a1e7c3cf051128463749226941f124c67a49e3812211f2318c63100ad1ea63d489e2872f0e5c09d876a941740cc80b82fd1f39280650094750922515a504c09108f1281e4018702940b38849dd4395872a4aca500cf751ef6122c73e4023a3a6008a160cc6305822cc24ffcb550e8a17b24c7c98f196127f65638a9506fa2b124fbc0411bd927ce00488fe93df1e2c2f649ed88521f8c8fb49e99f123dfc2428e8893cf05b40b58ea093cb31440b58e7293c71ec42dc491798a239e21c0c91707012786a1e8ffe93bf3cac79a84b91e5d0e061c08c8093bb1f8c23d47478e8e3fbc74f84851fed1d1e3a3849109063a623a3ce9709163fa23a1c7470e8617b24edc5e305cd276633085b893af0cac20b49d58a661dba4e9c75d0ec616e24e8c493090e39fa4e7c419105a124467a49cd803a05724e3c7b9082d270e3778b2a8f5f0f340ff47a78f4e1ebc2dc499d9ede26747b349c1a95e26824dfc97f03fd26b60b689ac937b39e47ad84851eb9248602e892093773b7c24790d4937326e43ab8755223126868d28e0d1e06120c78543a7a11a26841d38ec49343120c2428ec688ab11544d090fa9373436c3a890d8936f1d4477d49b38f321dcc34649b180f2155c14349ad82d63a524d5d46b1dbd26a640187ba934f1f643e7876a934b071c0dd81fe93470c149c549a1a2121244778499fa1b60c447e5499d892239ea4ccc60f09a61a224cbc30920752656324880b246a063c318826293270404013446b81ca037c0ff415388d60b840a9897c93231c8c4e0498f86f6320a4c6ce4117762efc4c5c37f1799262659d9364930f2acc557837f157d261620b90530681260e9888c1c930300cc428883d1bcd25fe081815c92fb0cb41b886290c9525ee29a85291fa525e6347855092e300d465049698e7a4dfa4b1c64f29f924b64968bcc92bb23ac2b1495591d64d624a1c6ef05c50a4e0368292925b15942af8c7292531db439c82e29247156462f49218a9a4bea48fc0830965245e1be8389191923f60f592bc9177109c0a781fe916f085c33c48b5a7aa245c7cf4789894e1e24a6884f683670b4c1fd81b2913316e40488d2c912b087c440c15102f1216630191f4818b031415548579c3a0bec6ef483b875a1dba414c3b702f5207e39e87709033065c0ff47eb8fd605b40b48f9c8fd73aac0b58e8a8123024448f47e3812223f23eac09110ad1f2604894ac8f43024470a4799812248823b9c091207d1a9604886a480fb024403e474181222d4a390c09119d91c5604894188dd30244374470d8122525a02bc09100ad1c0e04894b28dfb02446b741478122051a377c09125b119e60489334820b02440824631812218c2329c0912401189604887988bd702448ca45e98122475a2f0c0912321177e04891868b7702444b845b981221faa0ffc09103fd16d604886ef1c1515ce3dc83388ac723343b644e78122247c23d419f806a00cc7ce40f181e2067c08d433989ae1a2a149d1c503fb00d441d41ef8c4a21b2048c09109ce1be40fe87d50b7207bc3f182931a2614d40bb8c6706721da2149c4570525139e69985331a260a4e24082928813061c76543c381e64e2a1c8c4df23250ce62da85bb067102462da85bb0926122404882930673134419c43578db624821a8c5a323c90a4e149809129c234642478e2485271234149428d803a0a321a7c00b26110d1e54b837715310cbe14183de85870d249f642c186f2320a149c4931a2509fe25b8c5684f700d49bc424d8c020beca2d4225876e1dc2103c0e9285507862f185d50d11076e005942883670e442b98aa906de1f3c40c41558266534a09ec7f5011e06ca09dc7210e2a17b204fc6dd0bf21e5c328870d128a45dc44c827e80471d040aa8550803f06643c6845b07ba0a2c8e992b4803325fc00c89ed00e2027c20589c90032007c04f80230bbe27dc0c28071080e0b0c09e8291057a01c41f185eb0bb2179c2f084ff141e20048f8881e813f007c50c402380e227b43d089fa803f04f400f897f004613fc15b832e8047284400c807100462724329840513d9008e16192ef1401007e09e84f9003217ac2ec85e70bc227b4507856727ee266a00cc01f003208d4118802306ea0adc04f813b03b6081c1c289bd249e28f20edc34706f6158a09dc3750c92) (ReplayFast.packedGroup 6 0x263c5e68c6306fe3132647c77f0f75263e4c78377070a323a7a0c2b713193cd6604856518093cc65e08c09070a2fba785c71525fd38be50d828b2569063e7858f250da638bc7988277056e140c15c818f03461dbc797873b0e7a011427f84770e8e05ac57e8e8115f6023c2cd8eca868f0d1c4fe467b8cf60cb2798cf25056e3cc2147c47708f2176c1474f31893e46cc6334f2f9e5e3a142468e7c9e5f123c796c4931ef53c963698e209e1738bc7858f13857237e2785c5031c5d360e776848f21cd27ce39d8d828d4313bc0ff469f8572006434f86a113e52f7e5858bdf17f93b2e573837d16c13a067408a929d8f2bf4762cbef06fa2f52759c2b105153a3e7478b049d4f25d49ec80da9d1f2fdc1be8bd89d034fec559406182b2018271acd0d1a5e1e5c69449e593ca34622f7c6510bdd28be03a8a2e99632bdc584837b15e9032e18690e680c3032c0304aaf955e39e25abcab3157e0e24549407f80fe07fa598ce3519622d5c5984cb1870e0e0c6584e5996ca023c5594e35979a318c1c48b1a96af0e145ab4125824a06d404880269c5f1b4c52881a31c571cf45364a8395060d12713d41f2775389638b87250bd90b9e17386f72195388671090e309263b82710c48d091e3ba270ac715014117be2fe85ef04813836706830705e23aa2706cedd05da3ae2705d09b20520bec8734d19867a4f841a24ad39a322b4c77045238a4614ea5c9d1a322b52e2e5c58b929c0b1ecc19c45478a42151c2564df98b360292468c75511a137ae6f092189bcf03a4208c1cd245d0e3e1c7841104813786367857286e352bc1b84ddf8b321a2a6e8c10305c5372e2498efc9243248427b4285850a10526e4c2e9082d1f5611987d49b8710fc1e785b883d707ac9124d9f8c56278a434c31f10d1365e356915d019a52426c5c2d306d9349e6938aba86e346cc23b8d670c660dc26b7c6ad1add285e23e8015142d360e39e847c86d70db4490836a9ae30ae406480a509f611ea6b7c0cd0555285e15c847708fa13ec50b4d638992028a3a1c74306d9356e0e88d5989b235426aac65f0cc617aa699c4db1aa134b60e58d5086d307cc15542a9887e10f41e78dc314660aa42dc83690f5d1c3e26d80a481cb066c04840df81be03942ef470989a61a2a2e3c0e9106d04e638785c70e11049e09c81269a4f2afc2b48a928b77037c2dd4d19891e12047714d138ab2159c58b4c8d991a29b2083c10707bd267e4cf902699eb040c1724c9585c6474c7594b93972632541f78cb893a71d8c37489d28d0f178c3434c7199ea11f25bfc60122a114fe29f8c5d16fe0fd463849d38f1e274a5c6c361079207fa539d04705ee406a45acc2b14e62fda363c6c7116914fe29f8cab07ee2e3229fc3f10a7d33ee811938520ad2e4e5c58b9299eb48743f141d383e2074a0e4c1c9037a07fa189c31318cd33b63f287d70ed106e60e281b903fd2b1617293d10e41040e0818ac4998b43dc17d90a09123203444849df9be20c144ef49e19faa40bc17c90a093bf277c4f084bd097e3faa650c799194112b632e84ac996750ec3768a4b820e040c52582e099531974259476b90061daa650c71b29bd27669e886e88cbb19744ec47a78c4a1e9c0384c9f8202327a646c80f034928663d98a18990714a42a84c819902438c24090ea9903121c24690dc98bf00f462f4c7d8f8a4b22639c80d0ed128ae1a28a2b0681293601b8a4c98bf00d401c8f2a98a32fbc4b58c0497a31f643e787688997132c5a54b958a1213dc65794d91695132ea6c84ca8d0f17543434b638f321a220e9c1e903a5027e17b809e96a7082c5a9418380e2060a50fc1fb143d03c601980f096b317f4a7747118d5a1c42042c66501092a0637a8a808f131a9c3c44b518dda2d42266c4cd297d11fe02e847e81ef08a407b4b55883e365a5a9c6991ab5075e1fe81d681bb00e406e4b3b8fde35c2593c30b061a3f62469c67d17f50ebe4698ca8810b02141d7469b86821a6c1a24a138402284a379cb2716760fcc1fa8b8086df0dbc9db86f2967b50bc5c94b3b98c60fdc5c74b27973e32cc1f88c7a82531bfc3f78128962314a42c24b01870a0dec6404ad389124372160c2c115a62c6c1bb8b2695a70df41c18c4c958b041c0ff40538dba014a0c9c19308d52abe77084bf1dd52aa63f786ff0eb12a5e2c085a8952b1a3c2a94293897a0a4a547ca8f1d0212e47434a8f897e12ec78947f38fe64c3a546d2cf16122d8c5fd49ff93fe16e2545c595183d29f65e78a7d177d2a266ff889e94ef29dc57d4a6f94de4e5c5fe4a87919a22ca53aca7517ed2a168fc874706161152541c34108060b9a540c3cb05c129fe04184ae94e329c457d48b7882e22dc2074a799af629b65368a79160919f65b983f51861138e1f384e2896b12d438d88b30fb21cec33e8a3c94fb0fd45af4a7b8f0628f253cca6d0ac2306253bcb0b07d22be253ad2bb185529ce1f48be694e32c2c1fa8ae694df0fcc1f88b7494db15642b38b00824304bc090802694d73bdc533c4871de1298e8f58c1c8da31b4420b4a5194a2519c9a14a618fc6278a52fc44b293129761ef819312860f6a52dc53700dd296621386f3004e07fc083837294af0d0c99c82e694a723ac3b449bf8d3626fa1cac41708260b4c1ca4a4f8b5214a495a4a4d80763c8a31cc7450c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c49af8375057218e46f28a851f1110661d5821b02ee10dc0a7922d13f24d7c0ea8417081a1664a34878323a60edc3db87b114c21064496435187560ec40ea821b02ee0d442d1935f09fa359c1ba82b9076e0abc13a8c3b08a9283e0fa81f302062d420eaca0f09a21f747c791d50bca48ec2e88609029e0abc0ea4f8f941e05ea7c5c5dd0baa192c0ea4f819b3e327e21c827693b70f1c4ed92b0941f03a464f812d0a66086c2c98f81141e27e4950935f245a4b8c45d859b062a32c42ee85e30baa086c15c850913c6117c13a800d096613dc92a8c1c941f327c096859b1f0214cc3ee827504364d7c41683b7075624b2416ca0f10593e062d28c9e9da73b4c76c84891f0131e6632896b18f13e0e9ba896c9db33b6478f4f81a09644fc17d90c09da7121c2498eb11da60bec7864c9f8a6a3e0261dca6f1f112e0661d8c6318f2327c5c04f8184de0abc1d8882907563e04299821b02ee4a8491688bb26be0dd415c8f890d8e307428085c11f053e265e58b5f177e2e945e686990c7e08142314a238d1234e45114f878d8e0f7443e4f8187563e02758c493090e3ac2638cc7117f5290e1f08a432905014e07980529f0732c49e88a1e96ff0904a218b7e9f0320a41d8821b26be105c7b4c59918393006600855f181129ae53584930912442264fc6990dc131b67078a7f125531168ce8e8c82531ddc09445838b0612ba5f3cb6f18560fbc5f34a959e063bfc25e8e7c8a4b00742928a94804735ec0114bc7993e250a5dec6cf06711e7e211879e92873da44a14ae997862f045d28bc725ba2ef2548cbbf12d62f224c9c0b1017a2ada40fca9115d1021e91481eb010d0d760a1835c825705cc01f8171025638522adcbcd0ab631749048c6c8f3f27e41dc40cb85fe032a1cbc79f072d1f0e996899e88e31aac2384737901a207a1ffc3ff18891c460668710846b08d44c943c5878a0062116c7c30459107620e873682a71bb40a94a6394c62942588c20324d51e163c28b109307260c52843978e7e0e5a524c803149112d603884b49ef31a4c34a886c9ee70c1c86a4b3f967e2c2a7b3c99f1c324562347c1f103f21a3a59fcc310ad230aa539c2691ade0af2470c00d11c1295e59f93ba820f0b8c08382e090332064013465b8cb64f2c96541098212295a146c28d0b711ef61d887bc924f249c7b38a72923f096415e487d87ca2efa03fc91f00fe21f265ccbcd15ea15a45e44b2784b246ca4cfc99f132f32e459389971f3d2c9e18183011f51267e4cf8b2720660c3c7ce4a3d8fa228f27b7c21125c932e618282ff060e3f9a63bc26b23653186455817c9897040c16f436986d24b5259ecb3d179930e621383630f312c6663b8c6118962c645a98c388c632a04a0b86309223144c488431999720c6482385f320853db601a93d29ed73f6c18891049ed3109416f4f67861a0bcc84f4f5d9fde0be485b4f578dba0bec504d3af047526d64da8a08832710940c94067805e019a241c4830926123c8924f0786221d1a241cf071e22120c77f4f53a20a44342428efa993b3c1417d8ed0824b06fc09241838432060a1f6c3ed07d6327217bd02320720bdc82f455b8ab61d447b7928b2201156e2ad91049ea31d4475c4f3d806200ec74540dfa776037c7134f25887246746e2437383e20f241b9422b891e08aa0fbc36106c60f5c0fb81fe967b508c59e49279e7a458479284bb0ab60bec85449158d32249a063c0c712293aa63cc94790b712e26453850c94e729cc5c482f7204612447544d95834218041209375049918e6455817688e311c431c44cf899e01a2350cc5b0d41045e34c811690af215c6ca4f4da19212ec7ac455b8ab63dca347c0870d1d2e265c48f4a9e8b187c8d84f418ea2385a792d035214e0bec8824ec9a62e2cac37a9332989b318c6268c3b16362d4c63c43d783fe0f5c67a4cb9863218042fb913098b3316493949ff8fa21f643f089fe99632cac171814b02ed32b675c82f71d5131ee21094e698b349dc35a4be59f4a0c3c82f47c997ca0b849e887c897cb0f7c52e81f327a2374251dd3d114752e7e26b8510971312ec82a43ed973e0fb45c44bdd8a76474c3634a4b98f62e041f78c58947b1f643f087e513fd247e32c891e930f292c1714663897612fc8a443e9982a2fc41f48be487ab32c41bc838717b90c8e76494732242122c898428d8cc60f541468740831f0c8c0c78987147a43140bd4a3d84ee261e3248322900b513465c4323831e0c8c40281cf02f520160c78805064602ee09680ba900b063c19181cd02f50c8e367818f064646cc0a7817d043e307233ed28519590c8e1918f250da6063c0bd827706663d02191c6d304ee0c8c0c7867d253e1f647a28a3c8cfb1b4c13b867d1e4a0adc19188051e86063c15c817b1e5e50d402287bb0f06261c92594f7011e4f6c5b24f45808a05ea638d285185119f62d1832281cb31c400a801701c90c8e7a186d3031e0ae47928f4d1e8a087c27f82b70646302c5b38f3129ee2fbc1fa924f25ee0dc418f8454864709dc79793f7082e0c8a239cabb011e2dba191ce5902f650d453784730cfa023c927832316bd19f633e837f24093d362818f458da6063c15b82771e8a29d455085650cf92a862b28bfa88e70f8c4c38ab315822a844fa84729e8b50d40bd8333082d3d0e15c922e931f) (ReplayFast.packedGroup 6 0xebe2cc83e30572271c209898f143638bc3d785491acd021607582af01c609bc0428807075a0e841d7806111a21b1c0118a6c8cf3074c33c43af80c20ae42808293901a0ebc36394c3052502061b0808103fd201e04282b5100e161245bca3d0a52153a403c0610b361664535837391a615ac538408581d60abc0718269056a02141c983a1100e0dca2e7ce390b9d0dce1b980611c723a321b9c36106c607fc1b981c90819201e07580e30a02114471c898a88a30ae41b08451100e22da228c36102062b1416e8a34879f018415c8bcd174a2efc5e58af50c7e1a64228408584de03ac15780e3056a02141e746df80c20ae4626896b162630d410693dc879f0f3c03088d12532505c4c381ff0baa1b7c8fc8f0706451b7e268802308be002c4bf43cf80c20ee415c8501101a0ebc94c880d00c2325c149caf50ac22f12042c26f01d20abc15a83ad079e161418a85010a0a0344149859b0b3202141a88a42879f0f3c2c2c06114a10f3e280850501d6038c4c58599062a0f8c15c86df079e0a2c3d78a2d03e210044e385290b0a263e2b5898e938f2edc5fd8c09185a2dcc16692aa931f018415c8afd15ce2c0c5858b07252a2bfa36fc59b0a52320c20986df0a9d262e0308c66925b124c244913c924f122482549238e7a315248ed11317f123469408bc88a4f0f94293887c915734f45fe489997de4824602488d95f6482458248159cee014476d47e38ad230b23d3c4e7243a22623c0c7e308f91c16247848d1d6919f62ee8ec126a1196e5478a948bcb44cc79084852281178693d834482ff28c40bf457f923a466a118c23100be009a27ad43909e9142635787a68963020c258408181020f4c6c88cf4875f040c1d7421b84de05ea030c061025a086c414859b26be307227ad40314b10f66185938a829732b4179830d1db904c65378a7c82470ddc1c28c908183262c62740bf80ae09da030c0e900c2048c038813103f202fc060888b24a504c6030821b245222ec0a580610436048c2f282b9055e0f740be817b026213d48f583d889eb01c430688831446131c455865b0e090f66038817b026204cc1ec876f0c8e135c51143d989ea14241ec43dd857207562cc85050d15052e030817b0a6e018415782b502f604cc091821b245222ec8f581d50572052c98b83dd0ede09c48ac857f0a0214142c38ae88aff018415a817b0266052c15c821b03aa048c8f5922911760abc1ee93fd13522a2498b876f04e2456431d82af056a0ae42f043dda62e3da454483dd22b226347c443dd84e250d21ecd1591259052e03082af056a048c0bd8133043605f40a5922911764e0c8f581d505720f643b793fd145218ec1388d9f13520f744a1880d0afe29f42f0cb81250a248a2bfca6f15a639b41838f5287b301840bd8133055e086c91488bb0246007c15a85e502fa47ac0ea82b90a120f7491f83d90f0e0a2c2f085010a0a359c2bf8bcd0cfa157c635467d93e20b222f0c06102f604cc15a8123043605f48f581d50b5213f46b3892d0aff3d9c537827108a9142670c85d526623e2a1d7cdd127a2250a091c06102461664a3d82b5082d048e9fb82b5082e1ee415a840d084a105c157857f07c601840ea821b0a1208bc13885e10262048c96b8045111a17442ea88bb12560b8c368828b0b461dbc4f183af1ebe0b244c787550cf90ebe64083af250a263a284c2b50afe018410d82b901c6198c28447179ebe0b244688df08a13103421281ff125622ec20b8f810a1230744c88a291006164450f84f7195e1b42331c2b51cb51786030817a8aff0184914455b81e62952030c3b100c10d462bf8a7e80c309bc03043198cc612f4892406186a201842cc81d502660dd415c83b7055e09d4435855a80c309d4030835102660ae41db8a190631149e5f083eb16c90c661a8817103aa04cc293806127d60edc15793c91656178410d82b909ae1a2c32d852d0b2248c43f2807f06320dd415c80d11f12249c38b45e18266271a030c27506a214dc1a8813102460dd40b881330a4e0edc157826927924fac595881500e2223410d80610bc21f94238c52d24610186238835106ea05c40ea81330262048c29383b7055e09a49e493eb1656205403882b90102009c03089fb0a1111c61a8813102460dd40b881d50266149c1db82af04d24f249f58b2b102a01c4446821b13f611c426785e088e34f2453081d505721864038850908e213ac27885ed0cce1e0454b49fb86ea0ae42d1855a902b04cc10d840d084a038c495881513f52986296930293f704cc20b87b713f518e631c8ec293f704cc206819705722984284806111163e244e48a0d23a227ea530c1d50e320ae406884b71f121c5e7978717091a123c76c47178e2e28fe7578493208527e617d8d94902b103421287ae8f570b241868df08e4b341c69786a919f9137645984838fa21f6426e42939e5e3b4c73691970526120a38bc885193a18e6249908e855710e41558d6f284d149e1db8c1c883328fc6f7435184de0eac1d88639043605dc13a82af076e10641a8814f029648b495089f926be0dd40ea82b90a4e16642adcc3b2869149e29385a9102a007c6258a411466156a293c509051601c41ba852716a21c5c39287a30f56229c2adca611729149e29d852717ba156c8e98f868c73086c0bb8275055e0edc0ea804b0832)) (q (ReplayFast.packedGroup 6 0xd640b7835b01ae03cc01980f683bf057c2b58b7304ae0824032844509f22d9c156806504ae2dc41048b5d0162036c424893f03be25a2222cb7101a22da428680b30d2e11145b2859d16ea1fc41d987370c7649b2222c9eb08a611846bd8eca84af15ac5b9873d101a0ae454e820900ca13fc5b4857105722a740d785b904ae108c2aa8b5d16ca118422245718572140c0528b6709fe06bc39e880d0fbe147c2b8937f0ba2190c4d98c730a66196a2b8c77505722a7427f8b690a062d9c289857b16da125c2b88a1d12190d5634b8354876b36f45b641af835e2dcc1da856b15cd0ed60d78b730aca157c5b78b6b076a4bd45b843b5835e2dcc34887e1282224fc47683b5153a1a7c573888d0abe25fc63a469f876a2a740d78b730d22504449f884900ca0824425897501621eaa1dac1af16e618fc348806115ce0ad45b2820b0712118a0d7c6910d3e2dbc3628b71035e018410f8a9d0d562da428680b30b3a2dd43f883b5208a18ec8f586b926262daa1dac061153a0dd41da879a8d571a7c5b781af0d4e1aac3f089c9076e25520d7c6c30c761b145b8869f16de06bc28085050b321acc5b441af835e28a41ba86c30c762b9c3628b710d222a74104846307662d920d7c6c30c4e1b145b8869f16de272437c88eb0e361a9c5ba81af16d11b0e3628b710d3e2dbc3e987e10d861a9c5b487690df222cc3fc46c38d861aac5b485d10d8a2dc434f8b6f0fa61f844e487690df22a1c3fcc1af16e91e6e2298b64835f161c2cb8b6d035e2d9a361c7d30fc22724529469f8b7a249c5738061153a1a4434f8b710e6a18ec1db90448d3f16f44938ae70f362dd43fc880116ca0ed4361869e8ff316f44938ae700c22a743518b690166084434887e10ab21fe24bfcb6b08c24c423cdc5bd124e2b9c0308a9d0d462da405982110d222a7c2ac84610f362daa4b4c59916e91ace2c38b6716ea1acc5b649278ace2dba446cb69111a2b9a469c56516dd2236a2488078abe2daa3fccb6b262211846b447ab96ba1ab45b440df8cb23ef204dc0610136073406f47a78f2e27e23d0c56716150b7e16f82e1003a364205ec69923c602f4974436da76e0db437685ec8f3b317c5264787938a363a0cad46503291d7e3af8bf88ecf1804504475f80c20ae4a7c8bda87ab0ba41ea470f9f462c12378c37d0706312236fc7f50f391a969c38c9e8d0f18ac6c6467d84ca063a33cc0e92809177624785dc8cc71c3c26d934d0b4214422eec4811e11173e5cf85bb8b320ce2228c04723190f5e1eb848709263c321edceb1124e3ad21ebd13f09123c7a0cbc0610b75007e04085a504ea02041eb83ad003e168c15a813109a250d200fc01f039e065a08ed2b9023a0a620cbc08107ae0eb4331408187b6020415c918281030f5c1d6801f00c20d3c47083db0572114404083a10d1607844018e19192e0abc07180eb264e177c3529251032d1146323875f0ece2d8a040c08107b709d422885a7003e0f5c15a83ad0742114407482af0b9e17742cd8bd104de0dd4a1a83db0516018454887ab0a910f6e76483db1511177629a801e8b9f11440e7801e8a932bf426ec567180911461eb83ad056a007c22884dd026214d4a1a4451803e0f5c1d6854900c20ad422884168a9301841a782b50a02530c2cc8479082e04c429a8454875f1fe41d7409b80c200fc04d80e101ce1e820eac1d51636082c63143d784ea0f5a206c52d233a319a1ebc2b507ae103400f806107720184284c52d1889103615a83d7081a007c29a85990b3613d60989434881b007c0e780e301d60f5c03082b5077209a42068b8d1c72319a1ebc01f026e0f5c23fc5990b090f5e00f8329074a14d41e7c06106e650d21d7c7fd1859007e13a801e86bf1a64a3b42c7858e117a0cbc591033504267b59034820f4dec78240859d6a05a47d2401f84de007c1d780850212041c1af836106c6038c15780e901d6135c0ff804b05721a2c0f08cf507ae065c27a87ad1d51041e08483af003e018415c82b501c60abc07583b9130e17742f185d50de21a1c0f084fd0a1102161d78085003e0ae4269860f13321a2c0f08d390cae042408387ad1871042600f83af010a042413780610d8e0f3c1d082690b9d0f3e15c866906ea0ad415786df18f10ebe08482e580c20a4e1d68a5083ab08341098b12837b0ae46ef41098572075400f4085803e020615c8572803f020404280eb01d20abc071826f0b0a0eb41d0806111a21b1c8e98c4b130e19e400f85dd0bc61e1c5248a6d12d213f42d44081810a03ac15780e304de018415c850101020eb41d08292810316642808505010a03ac15780e3056a09bc1ba806102120f3c1dc86c706c2040c1b1808118ce4c8c9e483d705ca4ccc09881bc821309bc15a82af01d203ac04285010a0a0dd403082b90726170451d810906e6161c0dec2b9131e11fa042c1bd055e0ad41ba8061010a13f42c283a1075e1146401840b992e29b21d7c3e300c20ae4446856723f6309c5fb8bb316a62f62042c1bd010a0ad42c283ad075e0ae45a143af882e10344018783192e1c320dec501010a03ac07482af01c609a415a8061037a0ebc1dc880d29862f4438643af88a238e423b8d670cfa26d20dec5010a0a0eb418a83af2672102c0de447f97f630246168c13059a521a0dec5c1039206f42c6847f0f4d) (ReplayFast.packedGroup 6 0xe42396c4931d4519f6a6788e288a724c480040c58082114c69984db0c22243c137867d27324e4c062470989a23262377c2ed00e51b9e3648d890dce134c93387dd0d7e26646df81e10016003c32b82c5140e20a432988031fb22a0c0d2816d12864e1ca588af48dcf123c7f946d1a50a31a2155c4391ade523c15546c780f6358a0face3f0da60ae40fa809704921b1c0c784d511f252da363c09706b7092413b41f58d6209bc6dc842f03ea0ca41ad8e17092634321adc7d70fbe14dc3dd87e50ed24e34212842306b604dc5c5435b86b638d42498e690f2e398a1adc6d10ea236a469186c71cc600bc1ad46d19b6639bc6ec8d2f005e19441ad41f58fae1f9429b87690fbe109421181f50f761b445e6889f1e823872368c425084637fc42b4143828634520fad38d03ea108c0e586d08d8f392c73146c38b422a2a1bfcbcd18a60dfc63446b78076046c90f91bc8d67082c0ca46ab825a20a234fc8831251190e14e82768bb31b4c6aa87d509e20a84a3e45cf83e207d43d7456f9dda0bec76641f78dde07da20dc41f08362f4a2a6ce451c0112164cf8bcc873b1f843ec87d10016003c0ae43638fa20d8c4a14281901e0e74140429593fe153a0d8c601005e4fca046c2bd086e09da039c5d9204a1aac43b88d500e642ec35980732176176481285cf21a617f43558877107a023406880e91dba3d64242805121861a7c44281b1210502362ec902500e642ec01e85cf21a617f43558873125e21dc41e886f22f602347ac8c9921923b74248848521a2430c3698c3e811b17648128073217600f42e790d30d5621dc46a808d00163b7414a91b521910a5603990bb0922121486886872185023603990bb0bb240942e790d30bfa1aac439892f10de45ec6f69083297a432425c8675279a1ac4272850c80e7176481285cf21a617f43558871103a21bc8bb864320d6089c6fb8df30d6e3d64074916b09aa010c868861f011a430c08690c90896193c43685351f9200e46f6908312b248ac3bd8073052a1ac4320835b0fde1cb49d98925106e1b9c3638b4680e70234861810d21921aac43791770d6e3d6407484d5008637b4841922b077601cc2e790d30c9e464c8bd8df50a22143427284f1094215bc2cd85990b86170490d8e150a9a0392046c6b71eb245ac04646b789a23b742ec90250d5621bc8bd803510ee20f4439892f0b9e434c2fe8c992192043424490c28b9f1aac43786b70c8641ac76e804f0bb2409401786cf09a6183c69c908309c23d642288fc90912430c08690c90896173ca7646b7a176123c76e46b3896e2162355c6ab21a2176481286b71eb24e8c8698035187a08e485d84511f920c1435946b78d5643442ec902522d630f485d46b384ea4292355c5d9204a34d476e469f9eb2176481290c91e9a25c2321c6431db91a168ed8e8c8d0709a41a046498d6e10e2321c26b092643420cbc19714ad183639f876a8bb309c48688edd0922209c85d45cf81ea14a4866457b84de19f22b8c7b90e1115569d194fd10e2172c9f2446b85721d7a229c6cf269911162228f1f091a3c12222c48f092644c2206c071100619143238c8e876b1f449ef43978ff61d621adc5fd17250d662d885af197d0d5e12d82bc85470af4151827686271e748de42858d9209169f393f081fb03f4235410383f2248205fc6cf0b9d020636784f91bbd006e36785bb0d9e006c5cf407f979a2bd45e58ba5015e2ab200dcbbd0b3202045de8683020603ac28582450d06184430282770492025c157860d0ede01842e88285017e37140f8801b062601fa142c2450c1a18143b7806118ce1d243b941038c1e183430284cf003d0206302860d09ae040c15a806106ae0202081c6cf09ae1a2c3d2857300c20a1430786110c1a18142ec85d50ba617443b782b501d2038c07582af04ee040c1a7840d04c5040e13b8249012e1dbc4cf804b179a26e443e8ddd130e040c1b2825f10310d5e2138ced07710d561f880ac817f0abc05f428589ae461212bc131137107de0fb8986818b099407482bd285603120a1c2750285077e2268356835f1b2451b415d8e0605720b7d1970cb61224247911b097a3dd2094c59b0a1502b60948b6b035e02b4573882902de02b4573812916d60edc0d7c55f16e505be0d7816f16dd06be094855916d505be0568ae7245207ac0998b5f00c206bc4e4821f0b32218445d816f16e620342cb853727fa1db43b787390c9209c44088f67269e1a2c25582850ccd05be4038129815a2b9c0308a9d27ee2d7c0948b73076e1cf44b091ed26b62dbc5b28a6f1a0504a60568ae700c22a749fb8b5f02de2dc415b8b65041e0e1446985990b0e2dd4537812916d905be31f88d30fee02b457393f716be018454e859912c22dd41ba839f07621bfc5b08b650e665354342414384d6063a07bc1312509035e5138396815b249c056856116d502be0588699109502b60568a9d056a02b454e850516ce095c5b8850116d2057c5b2820b055e2d7405783751d960dc46bd40af8ffe10d41aa88c916ea23b42c583b4815b019412b8b7102be077c5b287ff015a2d7434c80b108624a1c124837523663b2a056c25716e2077c5b287ff02be15ac5b9820900ca111427c8b6713960a442cc8b750cde4e045b08ecb02864a1c21a945f015a02bc46288c90f8e1a5442a88a91092))) (q (q (ReplayFast.packedGroup 6 0x19c04b8d23005e456c0bb806900ce14d429481431afd025e0b28177023201a4212842903ea124c6788035084e33dc4a8886f10ee21cc8bd883d125e133c69480971a0a2d2c3848d1a812f025c30f806903be4efa213c035085e47fc68341f582ca07d46d2817700ce109c676879f09261d441748cf7048209b468f8ce90e49133e8c6806882ef019c2fb92c082cb33f40339346828709b472a411980d2011c03381fb03da1f940bb8ced18ce14a42a9406782ca01a430481fb0fca1344294845f0aa6002c9c3806719e212246a6406780d21824268845f00161f940fd85290aa64e1c2998827099e019c2448d9a80cf01a40a185330a521824268845f00161f940fd8553270e133c03384891ae9019e04b806902ca4eb429985290c12134422f84cf104e050c00587e503f6154c9c38671089a013c8aa80d1045205a407a8067106220d4419881729da213c438806d023225441828dd904ea1532338c4891c79133e03480071a3d05968b58068828714d403440df8a6601a2037c7731546207a034c4cf04e201a43388cfc80d3050c0378097084e08dc0348a5b1abe05946a082fb04ea350c19e8349177501a613a86890ce201a40a18097049234340c78d0929ae0bfc43b88d518ae111ca6e84b71a52037c68d4689828609d433880690d1212fc25d8d291a3618142244689846e109c21287c318ad19c62478068828701a43388603007a456c43b88d5028601bc2238069091e33c233ac603007a456c43b88d5088d050e03481430ae6123c69441438572050a338c06904e2123c67e406f811207d4138806e8c2f1bf43b84095897a02522eac4bd238515fe2bc8cae858f05a401682c6812b193c036920d25c202521dec0f50afd046e10285c880ab069c01980f30dba0ef402a811a8893196436784c70d1107be22481ee884728cc211451d851601f45208a33020616e226fce2b14a10cce34c829a863347541a242cb89be20da07fc53301ce038418c82cb0a6a03fa165c0e10596043478442cb85960384086852922750c66086913e859703d407084b702d21d3c3ee810d209503fe0868ff681cf12dc18c80e70a6a3cca073c5331f2e254407385291f21039e2fe826c81c303fc25c84bd014e17f40708f7b0a6a14a42998f331f221c2c7cb40e181fe12e41658069014e12dc19991310a3a0ba429b8fef06160be41829101216e438c376883701ce038467a8b8d130d147607f84b905960ccc898851d0a6e3fba28ec0a701fe12e41658333226217f4780802f048221dc4288169023203d42959128866703fc25c82cb014e14747f783111e0235640ce81d12202483c43b88510665147607f84b90596029c25b852d22521b6c780802f01d220dc8808f8312790f6603c91ca8597029c2fe82cb0a6614d42948453229e14cc25b8f1f02d203a407a853307b220dc88c43db8a52445a199c16900010b2e25b85290666029c1ed8f1701d205a418882cb007246fc41b911687b717f43854333896e029c29a852920063a7c07483db241e0cca1edc6db10ea24d44b68333906e3f8a171c4891fed0b2e43b885129760002001d38b0006291a163c0f30dba19c2053c0ff097a12e405390431ef60b1c6f38fee858f03fc25c84bd1ef6356c88084b7058e27dc847826f21c60c041718333216e03cc1de922b11122274165834920ed0cce020824685c703fc25c84bd1ef6356c88084b7058e09bc89887971e020294871810f02ce169c0bd8b0a858f12e425e80e91ef5064e1999236814f12dc05387dd1d69029e29a80ff096e029c3ee8fa4814f12f433a8533096e1ee42ea861720be36a404283db209614a482b80f50326498c4b7884d014e23c429e8cfa832714cc82f852920ae1b6c07a8da9005a029c29e919d0a3a23ec429896f022a0ba40ce82e305c237a40c9941e814f010c163805d00b2269405343db8f72185c23083da8f7312f41c88675896e0c663ee8f4681ff03fc7c68669063214d407f8f8d0cd20c6416b8ffd01fe3e34334831920a217f433a853322961c2e136895085af12dc3ee40ff85ae44942478f1081fb03fc07e941e85af0b5c29a8ffc85af12dc385819d0a6614a40e8914b228644443cb82d70fba4142385c0e9284119d6294914284db21d449a887700720c4436d826d0e1517ee03082b9267d173e21789c283e707cc2e7409b83ea026a2c1c5fb0ce91496007852486c71f841b140c589c20312081c7e10205079e0f38a0e8107020c2c1419783ea065a20ec2130b7a2f8c0308f6e877f0efc20e41538c0e054a092c03f02491a8626286a08f5f109452e44238846370a3d5c6011ead1e760fa8f0a8f3704b4440441f883e1fbc39987cc8ef70edc3b747738402080c1028a988cab1954357476b8aa61544319847a8ebf1d7c3ff87f519ad1d7e65387f119551cb618891308dcf48d4822866688a7114c7f9848f1d451b1e02080e90d8d114e268872d0c12117c00587dd1ada455479b8ea308a61d7c2448ff91b5e1a1c37384e5200220e4804475f8ebe034428844538e5a182422f800b1d461d7c6c4845320121dac2448ff88ed718ac23e94a70e7a20343cc8a3688a71cb4304845f001a002c3ee8fa91ada3cdc3af8d890ed63fe4315847d1b5e192c272873d101a4e8c2c3886f195245ec229476b89123a8a3afc6d30e5b1cb480347598c2e) (ReplayFast.packedGroup 6 0x135c0198e110892069c18780551b3202b46f1922b0c220c5c1dd868b0d1a1bdc366867d0de216343a494c88ae7146c2468d4a8a3716c42d6851b1a9e355c30286c909ae06bc69c93990cae0b1469f85df0e9a532c6a288df02d6240c2b6451b8bfe393426b86c90c0a06bc9cc8657058a177c3a68e030ae60c2428d8e128bff11440368e3109ae1b2430285b30b5e36fc0d793990f22193432b82c509421d342ef88df1bfa24d4184813888a317fc2bb426d81ba08f4136817908a2043c2d886bf09a64634024800f0cd236ac36481af1b7e0b140f086570bbe200c8f081a502f61fac6c98a8306122c5a334c31112a21b3c43a893510de45ec269860f13321a2c69c879102721d341628e4d2996375a228c66908a234da334c4d30c1e16cc2d787dd23aa36046bc8d65035e01b4300864d09423db4471426d88a209b42498cf884db037411e8049231a17cc29486691a76354c1368cf28cd3124c334426d84da4f0233ec5b30b5e16b460784ff183d19a60038d208aef12eca7d94b88a3716c42d681a702d615b435d8000898f180413644499ba638a4708883312790c8e40681a4847b03a411e43178b5e16b4361423d8d9e02243348d33269a1f2c2d781d903c61f042d685a10b2a338c8a98ae081bb146c73880dd1ac2077e36781de81bb037472984c70a3639c411e86050c1e0c5c191423d81ba394c28d84491ce10376263851b1ce216bc11e8e3b08a2183c3ee84531b6a14a4730818901ba23d470f88dd1a8e20d211ec4c71a62146c73884bb2972238c3678879092239ac30282711a7236d411e8dda898f34c428d8e7109a638ec2488e6b0cfa146c73884b709a638ec2638e5309b63584a5c917b0aed20d6a658dda906746a4a65474b8b5e16b460f451b8a3636d41388e6b092634c22c1c93122de160a33ec2711b69146e28d8e3b091e34c230ec4b90931146e698802f0bfa19f46b0861d22d639ac2d985af0b6245ec478848b1c8e0434729864f0942001428d874a8cfb34c433e84891c8d19f62d9810d0cfa394a418c5b30cfb19f4498474b8a523982211c5af194616b42c38ca4829f0ae45fc407d8512108c03e85db0bc6053c3a5482986ca072240fce331795029e05391a09033399c8234807807e073448040959e1e3c6c78c8e9d1d06025477a47f98fea11dc32981912439036610780d88bbb1fe424685dc8ff31fe424484871e011fe66e5911c8feb024423c47ef9196522a3f2c51317451f7e0488dae8faf1fc495247d58ff6535408d47cd85f2488a3e4c5fd251e456a3e1c493200908fe11f8b7e8497282c125845305f201ca125c2fb04951ee62fe85f920651ea65fd856b15f5185e056820504062aca033c0670c2d1476033851c81fb019c07e45d980ce176214ac06705290aa603382a88c63019c318478180ce1e020fbc06703ed04ae033812a8f3f019c636428780ce0a1a146c0670519049603381248f33019c3e446a180ce1a82072c06701c9151e03385468ee7019c4e9474f80ce1f523a0c0671aa91c960338ca8820b019c08241c980ce07220dcc06703711976033865c895b019c256472180ce276238fc067137d1c5603387a88e1b019c4f1470b80ce2842384c06713b91bf603389948b6b019c2da44e780ce139a048c06701211bc6033879880fb019c03e46e980ce1d02344c0670e4119c603387148cc7019c374465380ce1c3202bc06700ad1896033892a8bd7019c37e45df80ce194a2dcc0670c49167e03385ea8a9b019c2ef454380ce16e20ffc06703fd032600580e90192167c6f6453d961218fc583444f85da0c147e343a3860e114a1cac4f90a0614149a742dd84124b12112d25b07460b74112854302f50b7616e8225844a352422742dda4b60b741128dcd0746018400c871f0a7a18b41ca85ed0cbe48a496a453d844a35246e683a30e7e01840d1891e872b019c31689ef0bd508961ca880f1b9a1cfc1358224872b0e8c39f86ab26b60e52227c73f1b9a0e8c030844f123d138e22d858b0b1a133e05684e3115510be2fb8f448853080c1028b2f00c22b42213cb1506ee2c8a212c6f110350dbe3b8864712b90d0e10f8860867f1cf4991401f90061c6c033873d003e1db219cc00f05b60dba147c4eb051d044e07981a70225002603386050ec21d6c322879900122882180c6cb06710bae26b87b31b7d07ee19f834282ef05dc24484811ddd05de87d848f1de105960b28fdb05d63f8c8b58f291d2a07ec7cf81771fca4e8c0b28fdb10e624bc43b883d10de45ec0bb8fe503f63e7c01a85fd09123f7408687091fbd0bae2498e9483f705947ed87dd02ca13447ed41f58ea2114a0f6c567184d05e600d844882ef05dc74a4049809246320bbc17709263f8a0bbc17702f1077e074866282f305947ed41779d2a1b2c1358fab009e09c47cf817708a6180431d866909123f74315827524ce529c7e5817b068a267c005874d02da06c458e9387148e21dc29e8905135e15b20bbc06709123f7431584d3294e1d6c3b08ca082cb123c74a414380ce007a023c04711ad046617f82eb06023e6a06fc0df0232311c1fa8c5282330fdc1f88c8881bf2e145bd83f3170d025e210891480d31b14a3c406780d214d404b806726fa025c03481fb03da1f94294855302f2319a04bc26f01be025c6978067092639a204bc16502ee)) (q (ReplayFast.packedGroup 6 0x170c246826c80670c742c3803301420f641ac831d01421f2c2d985af03b2078c3e08cbd09fe14046658ad7091a123c93643598b2e0c762d785ad183e163c18e85ad18090c761ac80330b5a0c7415c8472863b16cc2d68c110066028425f801b0846129c2758fbd0639108e01980a107b312fc25d801b1ca20bac2468e4c877b11cc60243598b261d2a18ec4811c850c5e8ba80528143008c05040098f6a179c00482c483131b4c00d86070c961d943b0875b0cba2572050c01b014238dc26b87b30d1602843678e36814300cc0508d1101ba36642498e31031220c47144189898a0d4428f850b0b86170424485eb09ce388a06ec49304e238c2050c033003616cc29b852b1ae638b40c488f511ba24c428d8e28813f14e471140838a6e006a029c6e501f65072019c083004714cc00dc023013e00cc00d85291aa5006e011809f00a634dc06e85af233623ec43c801b12a234ea00dc0dd0b5e008c04f80531a6e466c47a88dd00361f74019401b8046006c04f8d5d006612dc26184991a9d027e019852900a600cc8b580dd0b5e027c2498d811cae00b40b483bd05d20c449cf8daa813f348406e851911e2251406e86db00a600cc8b58d2519f211941748311273e33fa04dc0a102e205cc33840538a6a00ce2d785b10b5a014c019809b1ae6027c0308d1102d20c5c5a7852116910c5e03085b30b5e14042c38b40813f0c5c917809e847b01ec03c823c813714b4019c0dd0036014c71b85f9013e38b428c88f1128a0c746b980331c221e5ca2c82e901361042019c09f00a60c746b9803f01ba38b428c88f511ba00cc1ec8dd3299638a407484cc863b03740298e2d0a3223c44a288fb10a6006c71b80f51baa384418e896f1a210c76029809f006603741848dfd028620da18bc0dd0036014c71b809f03a238443cb859b0b5e16b460f8595185509b624784811a4a345c275862b06a2139a029c03300a6123c68e848d1a4a120468b84eb0d0e0d4428585c30121014e247801b1a56014c246803d04cf34941388cfe813f008c041c4a11a95014e30e88db236900ce011801b01ba12dc26c84c51aba352c6a7861d11be45ec47b88cf234e34dc28c9268804703742288023006e12fc22c8033091e3482019c0dd08a2008c2fc84bf0aee11242d784c50af2300a011c0330a52008a019c023062e03740198e490a3223ec43c84d10a6a1f746bc89511b4500ce011845101ba16c42d684c3021a00cc2c3850b0952014c66085b10b5a164c2c8808280a7142c3c494e526061ca414a845d12f100ce2d785b1182e130c08685b30b5e014c0199303168100ce2d784c3021a00cc280930316722a6c2cd808f15d9014e02987dd0a3223ec43c8535013e4e8c6b2409f8a3223ec43c89511b3a122467f40538a6a35f40b48d20806716bc2d694e519ca4c0c2b58b4e80470c5c714803301ba008c262850b09d6014c136408399c22e64337808f19be0ae456f40539c4638b428c88f311b211bc6e082671c62122c68840338b0e114406e80231c5a146447d8635062e38a42628caf1ba64e3c1dd8e0f04da00cc2e185c10b6616bc2d8853b0b361664082805319ba33645cb866f09fe14042f94053898a32bc6e98d6b233a1ba46f1809f1c22064c98184eb0f3d00ce2e180dd098a16cc2d7853b0b3616642c38cbd199e383c1ac84eb0f2e041498181931c21008e18b8e290b5e16b42bc8c1f062e38a4262857f1ba601ac22886510af235ac707826d01ba17e42e085c30b6a14b46b98033010613ac71184871c62008c1358de300a63702011cd7b00460c7413792191bfa22540d2849e8107020c256854b03fd09b618b8e2908a203746cc826d096e108c716857f0af2374c2b9886f22ee4e3c1dd858d1bc61bdc2e28d7b09d6142c2e085468b1b03746cc8451062e38a413684231c5a15cc43a89350af216cc2d785ad049a19bc2c68ce319b6166c2808b9b0be7023c571458d8af219f22b9c9510a5a35ca211c519299e23ea136c0350bf209b4716851911f623d431a883f10f224bc2628951238a1a046b982fb060e38446f18dfd039e10dc21188691ba653bc9c78787272909b6262826d0a3713ac02a8e22862f037422885b31262237c18b88f70a3238b424d84bd0b5e146c2c38c028a3716bc2d885ad1992330224dc5af0b5a163c2cb8c1e862f16cc49888df11ee14644718879274613443ee831688df16cc2d8846e88a3006c695801b08a2122472144518036114471b810d1ca234ac036801b08a238dc06e85b30b5e15cc24d88df11ee146428d45738036124c7328609005603742d784b70fba47546d88d870a5205a418883bd1cb9146e2948e5c88a3006c2478d2a862f14a46d3426d8b6616bc2d894cd197508f66e98179a99638a202ac4891a21006e00d84d702f20154136823d01ba15cc29684511c5a146447a88dd29960c5c6e9445181ba05e4228851a8ae735cc2288d368a3708f4250c48f19e505e613681791c5211262478d1c80ab09b40bc823d01ba146c02a848d1c51015606e823d02f209b428d85f30ae615dc26b805510ea237ca6584491ba501562b9851b0be615dc03685b30b5e24d402a88e3094217342c68de11c211636187846480ab17cc2bb84d710f20154224cde11c221a046cc8611062f1b3c69c40558c6a17cc2bb8de11ba616bc47b919b1c5a) (q (ReplayFast.packedGroup 6 0x18a49ce82c508be0044007800d23aa14cc23a82b5055a14441a1921910260f2c3a1807f07aa092a23ac53304ea1824a00862b273a0b1422f800d23aa11e42cc860908be09d400691d5058a4e74a00862b0a6611e424c8474822f045c5664499855e513c3ee91d50b36267c0988ba5103e2f2c5df92ab015911e63ee85110186018425985930b22105c4cf8cb888eb4e94304845f001a144428694010c560b148ae8587096511be5be8b771706083c0ca411795962b245638ac30cde045a235c59b0159025604a80071d0d0a166378c5d032a30da0f0c27508d6182422f801103c222943648dbf050a4d6c46686590b32030a235c60908be00440f088a5001618ac9c394010e7a16e46df44598622076404541e18d9207820fec1fd274500b6279802c8797150c1e5868888a30c2c1868452889b0c7c70c427b860e1bba12bc99f068a095c5e641598aa6153c0ac8dae848b02c406d927125b50456818902d097a3cea045c08b21ee124c776408b89a21f740cf85291dda43cc0b480f5011643e43649033033e15c44cf8988811703d42268eed02d245ac7b287dd206600e411387b904d641bc02793ff19de21bc43b881710a2022c08a419f88d63f340cf82451fae1b3c2b8882708a214cc229424588d63f3426882450fba3e72122c19f08d63f342688237048a3c9c29980e908a620dc22842459faa17c42358fcd09a200d474984591a69067e2358fcd09a245ac3ee85330da63c9c7ce819f1d2625ec22986db0c02373c437887710e645ec41e892f048a3f5c64c8fd1021a12247e74245848a15c43a6899f04f511ae2478e9280f701ec26a80438086473222cc86f10ee21cc8bd883d125e326422c8fd088bb0f1c1254459821a121c7e744518df2267c1a286f91faa1dbc9c84031806e00c401e8e7487cb304c57f838917e10c66107820915f5071e1bb8af682531f7418c40a9944e48d2034c7d30fc21bc451b40098012141428080a88013002405485a50251002600480710c4e1f4c3f080610d4e09d41b78a50801309d415a80691452071c00441bb97ee06545d9400980d228a400480e90c4e018428586a709da13c42a4816f122600444754069855e002407482b900c20b143f3942d00d213b427e81ba838f16944c840098fa61f8415c80090fd2050c3b641bb82de339a054c2af015104a615a86910fc218ec03082b90a0a09ac0948bf9160e309c4b5928507060dd423589571b162f2a094c0ad17c61cbc5fb8b050dc25174231837d070629d41ba8bd918662f22054c50b0b360ae43f3827501d6142c0fb80e904d60ad40948a291322189c15c86550152196c7af816d0fce0ad403081bb08322bec0e383e483ef14cc51441c78fc24ef20ddc6270d5e197ca1287e70fb61f4c3f0918b25aa07c44be93bd0f3104a615c86270d5e197c15a86910c7601840948afd015a301c5f7820b08c61b8459a838306fa462c5e082d317a904a615c82750fce0ad44c88a288147028c26c8f130a15028e36984d902520ae43518a2f0146010c2ee40d98ff603620d1c5a71ab104a626c86d302520e449b085d1298a285a094c4d9057220dc26c82b9014a164c0d1818f07661b4c40582b909b2076c1df87690e461b14052812909e612d40d1818f038e06ec0fb84510ee60ac42ab44518bd22a24a1a41a38da610e439e82690345112636285428847108c247848d1e39108e89784931e05107e3828a3e87b31e8461543bf8fb21cf43c043a38da62944405840b0a660c5a1acc9d11f0a1224742431d89a2142a18bc6d31e5d0b3e31984750a4a009a136c4d10a75099e5608aab157223a455b422b845652aa11ec1690f99026e01f809b1c4d08c643a85cd10410796017945483b30c141d14189843e22ea0bcc71124724572092d0ed09123baa04bc4f108ed004e0098096823f004c20f40fd802631ea07dc013077d03760098b54813f004c8bf409180264d9a041c01310c901de009886680eb004c0f24055802620aa029c01310c500ce4cd8567141900b63b584788047181c33185ec80372b040328b0a8027008c247801300a6099a009c0530066004c011801b0b6216b4301802d1a4a0154685816b0da6078c3a68b45120e15b202ac02d00a609d46924053891a008a019c0551a2e00b6247802380aa00cc00d802329d2388a011c0231a22008c0098033003600b42498e310c56014c6cc80750eca37f418280e903be176400c8e371ba6510c437917b031205e203ac01b0da6078a029c02301b9004e019801b0106004ca748d728027020c0198075037e014c009806109360292029c033037e006c0298033037e018403b40758106027c01980fb00c2006403a80fd036a024408f40fd810603ec030803300ea01de24d92ae80eb00cc00d807500ee22ec44185310a6608f471683171bc503ee01980fb039a004e019807900f6006c29888e10a720ba419383371c5a38a46e98de30026384207dc01b024a014e29c801b0a6209b471682e9064e0cc46f18dfd013e00cc01f80fb0dca014c47d88f51142237416781d9069203f41188dc084db00cc01f801b0a62235c5028e2d1bc60c5c0ec4125813e00cc0e580710249027e02a809f0035020e041848f19f1078e303862b0c950156240802300a9076601984b709b6132471b84991c51028604887088067028401984c5063a) (ReplayFast.packedGroup 6 0x7b41118813243210540558bdb06f2067c2c38c210a6e284c1918c2c81572f2c3a4815b236646b419c8249057e0f2c1e48691054a07fc5da80ab04d60a6c39b8893185a228c1c381a885df46743f28c20834b15ac616873d0e46203c1d4876c80d301a45e582ef10061c741848bf907520692184cbcb0e3a200c1848c2712160692184cbcb0e3a0eb419142ef8fc6166461340698b320bbc40480ad06120f8c1f58be90f06491439e871b135222cc2a185a300d10c2661381110b22308420483af0e7a0ecc9ad42ef8b32309c5fc838312d50b36322846e84e70564603424b89362f02117c43d0579064e12582ef060e0c22082c2cd1811033e90c8223019e05ec139846d0a6a17448f592290e1a1772067c2b5044648641568271045e073c0c980450a6a007400b8105084e033a117c2712432356c6f58237104e08bc19ac4b70bba0284053422f8b32166c4138271056a204c90c82b7066a0fec2608597045e143457e80ad178204442ee819f09e20de43858bd501521c0a260c271055a0ad415b84c0899b165c57e433584e20ab415a9219056e105419a84c18ede165c253c4a715f911fe101808f08fd062691481eb031105ce030817302e21e7225ac59b17ed0e163a8830d0ecd0dfe1bf880506ee0e1464944b38a523c5a256c8270af507ee29981fa8953169c7a144a7980e2ad45d680af181108a62fe91ba80cf1cec03341ef845207ba154c29d0551025e317809683cb1edc522403d807a0792034c6bd00d110a610084288673007419c431388ae0c4a0aec15d0a8504ae030812a88bb11744cf430985e20c247cd42ef88a601cc177824a8943056455f449b82b22ab224cc3fb24310f1663e947686b7002428642bb8d32082c15d846311920d0e24387ec863305a40cf42818502121479a42818da60adc35883c50572121427f87dd1bf20a042cd85990b0e0d0c00685350a66117c92088fd04ae26142e9948085031b4c27f82b705621ac42428afd18122ffc1408bef175a0c6405983890b921a7446091f306b60a6a242c01113a90286275850b06a2147c2e185c1014111fe33787d688eb0dd411b82ff03810dee18483071f4d048e34c8841109247cc49f83330d72092433540c181823214632837b1969030609180c0884f13cc2ee442590361094213447184f639b2237c73f0c8e16e21eac38317f90efe585856b18610e761d68bf2806305c40b981fe805700c40d08eaf00563cfa197c543246a1d3c3b642c58e26229c2cf40f381e61ada14fc2af17550a162d280ac8503301c15c8ab4846b1fec3fb8bf8814f196c24980a683ef37ec93241f38a6607820dfc5fd0aa906d6038924300f206d40df8235004e26c414f854c83c30d144dc876f090907060b2944b060a0bbc80c41b7a43235240db88fd043a49043128c1c836f087422187d108e248646a48c1c836330740998880833705ac4d141818c020c1c3aa93770361056604780ac824b1ecc092876f08fd053e2cc8a50825310742748b8e824b1eb43d285eb0c0a0494a0041178b321b3c26b851100c2294408b81258b32168c3d687b30eda1b2c288806109bd045e3d9876e822b130c00840eb969a4e6c3bf87b7065d038e9c38ad2819b15bc75540c3836e07040ff4095812a0ee201dc03d1e7900e601d80391c9d0256295919c8117087c9af406f8bb6174ca004029842a04b49af401f89a20046369827503c2182422f800f00161f748ea80c3003e20340bd80110a6616640fb876d05021ce41df85e1128600a4a58881f13ce2bd2014c24b103e0492008c0c3003e2034304827508be0044322895d0bc601bc135802880df182422f801100122e22014c2750fba182422f80110186007c406864512ba178c8ea817b0b360784006800b22d614cc9fe876d0e060e741df80290a1a16642c38221055e038c29484af03fe199c0f9869b133e04c440f910b09120252014c0c3003e2034304845f001609d43b683bf23aa05ec1ce93fd0e0600444ae85e30b36003c00687dd08ae18ec280806f0b32170c2c3802909ee07fc24a92470302066c34d8d6f0f5e250c1f180cd0496045c0458284819b01bca58828513fa022e2379363011e217447284c08053007c28080cd2749007e28882af0a22007c0308a6c803f030c28882b50c8a018413a81e10c12117c00887dd23aa45ac39e801f005214cc29494e50aa6467408681f10f0a16a40e983e3011604542a480eb08b207647eb411580c247ec942814f1c361522045c1d5103e2c646268b5b0da100a63048645001209d40f0916b0a521c8c09483e327fa1f748ea834105d2007c39e82b500c21d3422f80290022003ca728553233a04340f889db0f0a199c2d485ed033a1b5c3ee854901d608e49bc887708a6022c428816b000103ae08a87eb26e23a3a061c2750c12117c0069401058a37ec9ce86290c560f540ac8511018603ac07182b509664cf403085930a66117c00587dd23aa0d04094871f0e2a28aa0acc52908ea140413a860928020ad407180eb07aa18a46fd815908be004400683430a6604a43ee91d50682002c38f859b0b3228aa23cd1d9176d11d6304827507aa1f74a00862b23aa143423a8479274a05e42998f4888f311d42868609280218b46b793a488eb18241ea940125120fec40984070bd6161c90e43d584ea1f7430494010c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x105c12b415d8a0a1f7402680950a0252bc13b40d19316013404a80d1061e3202068c80d009a0254280835a817b013404a85010a0a02f4406848506d902f6282806100d90136282806102ba0134036cafd0ad63022026c15d00de1414280822100da1f7c2588daf009a02541b881af002209c419f80e9056a018406881e91be2196c590816d148d01b615c815d0a0a01bc0d780110c76025415780e9056a1404030806d03d205bc24a802508f20f9405e87ff046a2fea036c50502ba01bc0d7801104e20cfc04a82af01d21404068836f1cbe26f451281fd110a2eb45ff806d25510dbe0ae8505056a01841c080ab1801057640685050022025415a850100c2057457e832f00464ff419186531d8a2b4a0aec50501d20254406801104421404030812500464ff4191865302ba05ba1b6c7370bba0d6e91a865286a302544ea43478926122407f90f483d300440f4412585720494345433f82fe008c38c432f91221cfc0119358861f0254282848482bb161c0ae4095828609d41578221056a140415c80950b8214cc39085dd0ca611dc3fa87a30bb616043fc878f07a250d409883ad079d025604a814306560c3c13a82b50a6616642cd83ce812b0c3c0a182b500c20252187c143056a1404406875d0a660c3c2a1852b24265392187c275293e0eb413a859b082e13d20aec51f06a212bc6b58e0f03fe005400e815c85d703848d042c5861a40da150c7950f26027a14ac75502da0e32082c63f02090a3636084ed06b507a60f48f5b091e39e2119c4b721e2028451241e9896e07a425b833f21e107a608b8dbe83c70d141a083fb0ded06a625184f6832b008c6a4880f0766486426f876c82a70a8414640df81be114c1868e8a81bf0c2c1878eb8815319942eb407183a2073419d402380461b4c0f18607075217d40378c670a560a52019c587195d008e36980250e4614dc01980a90a5609d413580190c0e1d843ad80df23560b14513815304e2008c3f580710e360ea40ca8443082a166c0d4419583d2088c21e82190aa6052423a8d1307d5037e9d28711235501c613a83c8806702a40198023075e09d415782b50c761c8c03883e3082e166c5d986b317ed00ce01980a98c8a1d6c3b0827504661d041b740338e4616f41d483af056a02a420786450eb61d8413a80df00660dba06fc78b05d502a601183af04ea01c6038853701bd01c60388723056a065454480a92665065629b814881bf01c415a8275029200242678a270b3d008e1d48023032a0ad431d82af004a037c57d42eb8012167a06fc21301bd06561d48b0707522a4c01182110b7a143c0ca83a90c76037e06f8af2832b19143ad876104ea1c44356832e81bf1a6439740238752008c582859b01be165c28682b51321037e280801904ea181c3db8723058a02a420a402387da1c8c1d48af5068e181c3ad8645004603442f184250b3609ac2048741080609d490c8401075218ec1b6820f06ee0bac06f81950d2e2c343888b24884b01c42dc859d17110db61d4827524322bea1a3c07104ea19143ad876106dd0bae3ff83770d722cb44a083f30fdd008e2008275243201c4322826b0eb61d841d486070e460bac1b6802300120d1a175c723080209d490c826b04e20bac3ad87610752197420483470a0a03a421280110a6e277c57a44098e8209d4303897d113607c496a81528807100413a92190c8a09ac1d487230eb609d43038b2912fa226c1b681f102a61d0496a440187522c1c13a921900e219143ad83a90c0e1be457d84010b3e16e43ba80a9161629dc2a044018c761a44231820f00122a4a1f6c3a916090fae1f68a4a87930c6408a43af8eb609d49ad43a984ea1caa1cbc733072e19cc2e4403980723e821c3ce9705f23b4208ac11509a20e1a08ac11504e2004475588251dc104561758eeb096e004477084b9022a3b921c4c5331dc10e1e77084b704e220947554115822a0de6262833f81422b4a003c0070a523b9a19cd1c904810c262018a7a832f1b3c1844173839a05cc0cb43098b762e7c702814285df149c3c1813085c3200c20693e2854b48a43864273843a318203bc0db108e01da136cbf71b1e30aa130c87f1aee4d947f741ed979a15945e441a58bfa51ba0a4c9ad135503f668c82e081cf18ac9f840d781ce3e52034c40113ea0b4c9dc826122be1e2c06b4025804a2c1c0348561183500960128c2d00d2157c60d402580c22af40d2859b015a080c2cc8c2f00d2306c11285870b2e2f6c61082730292061c01280fd17f20ab45da41a98b4a14420d2cc2700d2156460d406980d22c1c0308abd034a309c2cd80ad0b32161c6178c2103522fe4012859704e505460a88ed70a5a46da0d2c069160e01840d285a30b7a14420d2c1a503522fe448e9284835301a4583821d076247aa0d2c069160e06941ba896b07622fe20d2c069160e08543cd406980d207b2055c27518ed01a62cd80ad040201a461780ab17f224740d28bdb06fa25ac61381a91b1e230c4a588c9117e217c0128517258e25dc5d181ad0df212f4289810f04da301a0d2c069185e02b40558bf91b1e232445f815b034a30b419f82ee834b01a461780ad01562fe42b48389184e161c8ce8911184102ae05581a5076630b20d2c1a5179607b40348c2f015a284c0d4c587184102ae05681a5179604440348c2f07ee) (ReplayFast.packedGroup 6 0x2a4a131c0091565095e0048abe848f0024558423b803217b211ac009155508ce0048ab684430024567421780122b620f9c00915b507860048ad483bf002455c41db80122a9a0dfc009154906ee004850c8337002455a417780122b920a4c00915b90066004801881eb0ce45ac40f387fa457c19240c5a0520c4487340a583e60c8a024c17702ea029477780411df2065c02484d30c1e3b7c75691d50bee05940f0819b0a5e03d477a4041814a3bbc268804101e609bc29a8149037501060528eef00821ac4268817700123ab429a85330a1a059477d895114d621bc8bd80c4808301040528eef02ee05d473d81bf097a3bcc0868a66837f0294777817702ea06fc3a885331df506fe0ed80411d5a39ec0bb81bf02e9076e0528eef09a205dc079826f0a66275414089b919a903ce05282d71ddd02fe00480be818b010473d84e509d6085a052c17703f9010605280411d5a379c0b283111df613649b080c4814b08cc07981df1df208840bb81750012029428885a1020a0092079c177044205d4004823303b603cc535861b0c7a11ec27f82b718e108ce0208ead096e135462b8eee81e71ac40bb804102ea3ab42fb823b10e2207432080c526c226da062c1772869010606284d901e61f7402040f38d8e3bcc25c87591ddd010677784d902ee05d42f8826f1dbe002411080a5033a010477d875318110106004841102ca010430a824705d203cc767422182ee05d42438ef109b2028c00494350cf214cc639859b1b7627ca062c0c51df105de0bb801f1ddd05de1108e7b00463bec22b86d304e23ab400482751dbe0c1c0bb8c57096e12ec119422180463bec1388ead0da6077c77c822108ae0024183817718ae12dc25c82338a1a13ac779422184ea3b7a10bc9311de5083629c943483fb115ca1a41f380461cda0f4c0090a21070e01182768383043c75241bd803e06d60ba84931d5905d6a189101036a05d486c9431220209bc81c8ef702d214cc88c895b07b505d60ba9432837705ec57e4175904e05d41ba81f2836b14d40b241a582d205920bac535286500fe01f81b482871fec614407d843a01f209fc321110d04963cb82c4823346cc0ad812d042a05d207bcc3d047221fc01a8f7a81d3065c08b40d1838204640cf830b05ea405a066c493250d02f622c819e80c30edc03040958c020692030c01f13a9016e09f81411045013600489312926470a010ce0b091e0332004c009037625ac00480f7012a0134602400980b606ec05e82b5024a0084026806106ea169c0de80d1250a0b04398860d00120b32068c3e305de26a204ac05b01a2050c0e18125012a0134030819f01d22abc0b48b0481a3013401081bb038603440ea805b01ee02f4092809500c2281447081e9083215f44d48a5083d30344030802111c203dc50280bd024a025402681e91ebe16443d884df0e4907a60a1805b817a1c6c02d41d586aa2f220e1c96b037506f60dd80bd056a008402680610b4e2cc49428355197103de2d180bc81a3169c05ec0bd06ea03440108061037603dc57e8af506ee07a457b40f7804202f40dd80f701a20e0c2d28bc083770ad40268061037503de15a804d00c203dc0ddc1bb17ed03de0108061009a02f407b8bc907062c1207bc021056a03da05ec1c309fa0ad401081bd0262013403082b903aa482458282af0179075610b8bf683870ad401081bd026203440268898837b034415a804d0b4a3142068c021056a013403080d103aa0ae40128bc9179e463c34c82af1749034615a804d00c20ae401281bd03fa034437c8221041a2bec0e18b04841b0e0c5fb820d0fe61f148c7422197fa0e0c58541fd857200942fd866f07a9034601082b500c206f454682b9004a034425b804d0ede142c31d81fd0d6a0c0c49c894b07b229b4484821705824bf460f42178ace4dc20fec125012a179407484eb059106f60688125012a06f407482331ec506f615c8025009a018433783d881a312dc0748125012a03440de849303e306bc32d41bd81d212dc0688125012a0bac0d7c0a10bb9057632d849305d5049626b819702490086010805b075a4fd4030804d09bd008615a804d02ba06f453a802100c22f8c5fb82af035d06f60ae802103e206f4030804d17c607f493a8699055e2ee20fec0ad07ea0f120dec061009a2f8c93a8699053d00860108061037600840ae80610ace29c494241bb8ace2bea010c1f1057201348fd84fd02ba0abc0308be3012a06f41c9837114ea02b45d9826d182206ec464863b11da11540108413254e30620dec1f1057201348fd84fd055e01840de8bb317ee2c1415d8c1083e30ae4012415d82ba013417241e9809a018427e837114f106f60308e8e835f013415c802506be2eca0aec217012a013403080e914da137c53181370e4620ec99c852304e202ac17383408013002447f40d18046050a05ec02518220aec5d9409589a202542998142814f3c942a7919d0aa21d140f88056812b0044299876f00b71614026c505055e025402680a7017a05743ee82771af6504c02d82630ba2176c45b405b80b6320a05ec505037a025402680bd01d214042ee94af04ee08dc19a40a7817a013404a80e90a02141406883dd0bba52bc1478277046e029a0b7c47929120f92068c04d06a214143ee80d1012a0ad403085330a6a127c2cc859b1456)) (q (ReplayFast.packedGroup 6 0xedc1cf80ad0076092c0ee81a706220e5c1d18220806b1b4c367842280071b4c3678f1d08461f7429980030a6a1f0a001c1690d9e1b4c82e9151012a0c444a8800310ee2144000819d011e531c7ca400d820600d4369810f01c2022400680350da61b3c03d80d6821f003408186d30d9e43d478e8f95084612249b087dd232644f48a8876f268a41742e8805f08fa52bc2798273060e2f346a8815b026e06e41a2400d82061b4c367800d1e3a108c244913d056214a4792400d8da600d408180e11c0e0454006845f0bb9003601a86d3001a043a044ce070bb90036006800b022a00d436980e10112040c3ee91d5056e05ec1e785330afa2a3424f812f06ce1a0a08ac035097a1b4c07080890206092408a87dd0c260ac415b876f0a6a05ec0b782ef151a127c27781590d0620a41a241158da600d4087c0e10206381c180408981121b3c77483472881040e36984ad04ed00d6140813d095a0adc1588bef175a00d40cd82490da61b3c35894af17fe26848fc94890d3a193ca388430806b00d427f8548806b139415b8bef056212b409e82810da61b3c35880c104e6381c02f863708fa00d408c90ef1ae2438c87a85831ec1030635186d309fe0a0436786b1134232048fc80c1025a00e43a388fd060a13dc2f7828b074d03060568d5114024e8c4398c05125e4adc33b4035856e04f4139822527ee3cc2008c311033d001e0608ee100223bac26986eb09c2001c73c401181823b8400888271d5500460608ee1006a39e40088ee90bfa14cc77687511ab60494024403580223ba42fe803527460454437887710e645ec41e892f021e326477240078206001a008c0c11dc2004408ac0c109a23b82087c0c11dc204342438ee282070e24060c0c11dd608ec2cb80c101d23baa060c10f1bce115c08180c11cf1043e22b810f020709c4081410f9d56040c08a8eed1dc2067c8bc84b906f23b92081cee9091a3b82060c6751d55026e04b80c10206026c29a819704ea057204dc12b0135040e04b81710a6a043c10f8103035e0a342ef4103835e01bc081410f843e1984081cc5b0d4250fc0ff40c18266161c2cc80c1016e166c04b8375021e2f041d880ad17de10a43af853f086a232442f814d0206332c9518cd6829b06b466641038c7e1d7c2148bef086a231c49d88c512a6504462c87c70d261a5455487d514d2299438086fb238d03061db8096816f04cc04b8535056e166c36985990a7e21aca1a4097812e258410f817d09fe14d46b38300812f04cc4b0821f02fa06240a680c10b32025c0089387016e203417e810301c7038c115802304f60bc4138881882074e1c05f8102816f4e1c05f8dfb1bd202dc081cc6f1c66465a05bc1f7270e038c1388470812f16642cd80c1015a06240998961012e379c3ee80cf016e10a408182a503ba3cba04bc0c1031204cc4b080b7012d0a965f78b010abe331c6618c8b0dfe18fc1cb40978a6a170429b8097020731ac2af8bcc812f177420f8021012e2f1a060c21f018205f40a681bb0a6e0af49ac876f0e72040c25582cc818314d42cc821f02fa05340f5854d026602fc0c48961054a03046f293871bce0572060c0bf01c6465c060866f06fd0a962e080bf0376033c90c85371ab60f146f284ed01c639b48cb894304f6207a0c7c2a50c5618cc3b8413d8502063a088c383040a1664088819d06aa165c2c3813d294a06b209ecc2503be04f460143d185c20aba1d1c15911310c7638d831d07a220ea18ec5a705c2396c18e83d515fa0b842e385990b4e07a40ac83a287ab0edc38d876f07a31b4c1ea431d8b460f442b386d30952057c2d3871b0b320c7427d836d07450c764e6831d0bb90b8638d82e1032e0ed42068c5487ab168c1e8c59903d10b8638d80bf05c10f3e15886fc83f3245c58f4069874201a2016c1f900590c263678308822b09d408a41cd898a028204dc1cd01350f2e3678a7a879337ac11d43c5817e1c5a071c0e30bb903ae2e980ea86a30f8c27142fd82021a7a02cc35125ed00b602c802c858f0bf4163416782ce268a118c5fd238a08c494943bd80521aac2cd8c1c8647169c20743018da61772097c6d5089103961fd843f087a0392094c12f009500ee16b841d007604a2160c43f0795045e0cb81170601008613d802081d303a405c423b8d9e0c8a0eec393181106ae0d581dd22cd06f60de9034835308ec16081a884e70ac46e2403d891a038462b403b841e06fa01cc03b007a00e2004c0091a4d00fe004803e803300641394069803201a2117c009045d0ebe004851487530024253439380121282094c00902510e0600c85628497002412540eb803203aa1b8c0092749099e0048266859f0064167409b8012026a00dc00900350dbe004861686db00241de42cb80120b2a1afc009123d0236004808c854700241514121803204821abc00906ad01fe004807e86b700245394351801220ba19fc00913250ce600c868e818f0064063433580322a1a191c009173d049e00c8126861f002423942f580123962177c00916ad0bae00c8e2485cf002474042e5801227da09dc01902750b5e00484e8859b006440842c9803223aa09ac01902690b1600c88ac8583006445342bd8032222a15dc0190efd0ae600482bc856b002428740278032009a157c00915810a7e0048aac851f002455d426d8012) (q (ReplayFast.packedGroup 6 0x34081824924de0d0c44b400d806e00a4158800d077a0edc05682570aca0a3c28185990b0e099c0cd400d86ea00a401b8233056208d401a826d001a082c281819b0076095c2e488c911da36f42c381de80770eb414f811108d500de01a802905620adc0018037175e02cc020837500762ecc2818bad00862bcc2b58065176e093c18e8bb880870dd401482b1175e02cc1de83b702b203645db4041800601042498006808300a408194af056200dc01a86d30082010c579856106fa2ec45d3873714f1010e02082b1006e00d41128ba706ee05545d24041856200dc0018757176d00de01a820f00520ac415b8003067e00dc0208ea7108a210442388a923e6231c02183750206092421882970f7e1f1c13c843300d21d5c609406987c600a415b831d014630541f48d8f07e602b45e180bb29e201a457f82bf06ba2f5a021c24f0b6e305418e8c128083124c00140378006124c34e8029067e00d410782b1056e3a9c12284311082211c12491f3118e040c14c837504f2477412785b7085a00dc28180411816125c1a88c2480830c742c58c09092e308a01bc035056e02242d38c2a806b00a415882b700062fc45d58263006a2fbc2818bf70422124c753884111ce121c95c4035856e00a425b850b0b7a00d425a82f4806b00a425b850b0b360adc01a8bfd005212dc285826305622eac5f880030da61b3c6a8836f015a4bc4474884110862fd48f988e723de49bc14c92b9031a092413c846109162f840818351235e01043c6819907c100d601484b70a160adc13182b117562fc436984a90b420dbc0ac92f11082239c95c846106b100a615b84ff005200d45fe826317ee0c745504035805213fc0218c2b00f6010c01b803509fe0ac415b8003063a169c5bc8159173a02c43ab80d880f7010c01b802909fe05dc2d381be808700dc36980430ace15642b2807b0182169c0ed40c18e36169c491877b15d501ee01482ae808700dc056802909fe0ac400185a7177202c401d837525860f6201dc801019900de01a802909fe0ac425682b7033a0b5c01b8801250a25ac2df83e306aa0f9c1ba8919108e00ec0478db703562ee40e08ba480770abc14f82470e4e0c2201bc4ff051e00a427f8c2b09fe0adc18e8143056e13fc0ce803707c651740ea8727079500de27d84ff033a0db415b82d708cd00d627d84ff180a13ec15b84ff005200d401d8149006e0edc2b281f280770adc27d8bef1002084c01482b10006302c01b831d06ea10d42b288c909260acc6204037806e0adc15886d309fe13ec014803517de12b436286cf02060a04060843904e618dc3a4812f0576051c30c947f0f6e50d201bc2b709fe13ec01483bd006b2bf42b3821719a60c74668402989f613fc014854900520adc27d8bef09fe0ef405692b7180900a601a802909f61b4c36780370bba05ec275812d1aa2057201bc03500521e4427d86d309fe0adc1de83ab1aa200dc0988417133900d601486d30bba00a427586d309fe1b3c52880a302b900a601a803b00521e4427d84ff056e104c01b80430da60d62021c4fb09fe13ac527403b805213ec36984ff056e00d401b835909f613ac3c884ff056e000c2d48529256a124c2678048806f02b41b692b705e900d636984ff0daa14cc1de8034805313ec27f86c5014635441c880430ba228bc50b802914a10036147856704d9000e00184fb001a040ca57803700061b4c25684d123f100de01d800d02061b3c3698037000613ec4e04037806e000c25b86b10c9e01ec6e340b790d20f1c18f832280f71b4c3588003096e003401b807b02ea258c2fe80b7060a0c1c8e1893310f230f40878f971e6614e47bd410f860a000c369810f09aa3fba087c2e9039612a44a640b78c9e51c4003407b8c9e51c46e382ff000d00de00186d30d9e00dc8a484c30da600dc367912f000612dc4124037800612dc36986b1006e01ec26480b70452194449994fd10f230f47bd40b79d66000c25b86d3104a423a01bc6d3046e000c26c84d11f1a00dc892407b8986000a006c00d00771344001400d801a1364001400d800612dc36986cf0d6200ec03d912f1ef6449432794fd001901ee01d831704de00de00184b70da61b3c3588037104a417201bc0370cea10ec828403b898a000a006c4ad2085000e36986cf00060adc01d8d5100f6038400682f501ae0734500400d8d9e1b4c001803b1aa201ec15b82b101c20dbc056800d06ea02dc08a810f11de023c465811b085a257c1c983e307a1045627f84950d9e043c047823525b608ca087c0d7035d02de01d8d510da6000c03d80e1056e0034367850b09d60224942830f01ae2802044c0ad07c60fc40448a51075a022e170813081130eac1db81ec80f700ec15b800d06ea2fbc056807b01122bf41d5889907e22f02044c4dd00f71b4c27f803b015a0adc5f782051aa20ac4006826f00061ac40cd8bad17fe01ec0328afd076e02dc0458c0080f73ad412289631d0900ee1de803b15fa166c26e403b8da6000c07083bd0b361b4c36a81af0a6600d62058a5080071b4c3678f1d000600d4244913d007613fc03d8afd00ca05a42b58561200a07cc0f08539298501ee04d821f0116521201dc6d30d9e000c00682b7006a00ec7ca80a31aa20ef4673403b9e3a09bc82e803b0a6a401201dcbef06ea05a457e83ab077a) (ReplayFast.packedGroup 6 0x68c498400582f6480c1368237007205fc1208873125e21d449a887710a221bc8bd8083000a034c06a824110ea22bc1c5887710a221bc8bd816701e22604077805300ea23bc46484890272449c3aa82311b1e0e3a09cc96318ea24c2002cf7f1eee12244b787550c9e470c002813903461272041c237007205fc1208875115e480c1c5817b04da24d443b885102b644cc0b180f10302035406987550db2020c09c838f12961b7a0edc23704ee17742118f2f098a52bc2728931092644920ebc237007205fc120886f22ee21dc0038e7d1e063a5c782816b0eaa08c44c0838f0f2206742158787130a4e3c761404d9cfa013477f41cba89e29420e4c6751ec9062e26f877082c328e4164403785fe00da0a0c237089e278206dc08d00ae046c048c025015a0efc97780778ad6095a009c189004a28545f58b0919364c04009406385060da202ac421016201da009c0b10d3210843f883ef0026036c420884323e622c4048805512960a6c0a0818a80270fbc058869908421fc40318161112e22e44b380130536062e4b9822c82c3217c03a8161031501e6305807883830ab4046c1c10b322ee40e080b30396075c015859b03b607240128235011a02b20e4c1c90381076e0e080b300522eda0ebc3fb251107561ce802a838302cc0e08bb303aa05442ac8bb083ab2ecc2b38af283832ecc2b281c1188504ce3bc81330df248ca0e5c1cb15e607540148151176215645d941d59752072c0ea81c1176600945dc82350b3602b423f81c883ab2bcc2cc82550f7a02b41f18bb3004a08d40c287fd23e2168c5d641cb8396159c5d941cb805215ac5db41c98b2e2eb20e2c405005507062b28bb6837f2fcc01541bb804a2bec0dd826c837b05b418c41bb911e2bfa0dcc275065e29e402ec27104d602ac196805d0d4906ce0d982ff0606411c2478eb88367012424781bd060e4412034c06100d106a657c83ef161505f604a915a8137026c03d40cd8352028a045d387134e1e02034c1b30a6a05f40dc81210b32166c10d853301f20eac0158b3d035a18fc066808b07ee01a20dcc53502ae05f613a827102f9055e0ab804883670ec40db41b18f2e0efa0d6c45117c906ae0d8802a817b076405e41a78222127a0d1c69718ea47a48b64199a7f22bea0c8c3a5005506362d1850a8313080c100826c82fb008c07c413f8f6e04fa0a6c14d000d05de203802a82e33a6c2488ffc82b3134402b4157892605d20a4c33d22b200aa093c19d1a010486268807a823312640154037860a0592008c0372062004487c41058b4601ea040c0810475034605983fb055102760e48416810f021c0904099867603440154027813a026401340f38682064c01540b9838a32ca03cc17b00af02e457e403f807e0ff46ac403f9ab2064401f8399074a0ab422085570b4a081c4a193b503ad00fe6ac8191064a1f3c1ef803f0b4a0b9201fcd59055a064419287cf07be253c3e880f310b6068c02b80790366055c16d802b166600fc4cb814880af35640c883250f9e0f7c156894f0bb6086402b8807038603e64cf83450055039605c85a515f9038e26680b9804a038c05c80e5160a2bec0148b0881cb039413680f90b32041207cc0e3160902e607180b90b322c1205cc0f9017203941368105815a11a458540f981c619bc5828599161502e63fb826d01ca038c57d80b915de361407c40b9896e03946a8826d02b2166405c874d020a3d8c13a81151f2904163ab87551f2a008c7cc40f9855a2c3a072c0e30b362c12071c4b70b7a01ea05dc59b020902361fb891b0cde259c59d405981ae3cba015c0590b2e02345df80bb055a00ac02c40bb811a2efc02c809b076205ea046c08d0b2e0162046c0590b322ef4215808d00b2166409884170232092c6a88f70811b166c02c407fa46a008c9fe405991a201645df8bc903da05442ac8bc480b32f2402c8af5085632e40978ba512d6477c9c0855d1789016614f842b179208ec681896b025e0f8c5d28059001a04c44c680f90906455a02cc3750856085435580bb0b4a01644c6402b816601fc014c3b3019e0ecc1569219065e00a43b7808d0a661772014c39507660cbc90c8de11ab6166400f8023005214b40f191d30326166c0b840298766088c1ca881300464d6439c80890052191c1c08a2927fa48646ad801f00560cbc6f082ad014a1d342cc853b039e11342c380e3069e03940938e6d04561aa44f44127805639b48cb822b0cea1aa489084891e09038e35280e307f6049c14390ae81c7038c0b8c1190496056a0b7c88324aa173a0aec9e50f75056e7be848f1d0d05567398e9b097a3a820a6c48f21c505260c982e908ba36820a3c72d1fdd02366e2808c82871c44059413d84ea4b0a099cdad03160afca0740158b2e00a2005c00b002a0b12097c291016504162d2807a8007000c082412b800608ba092c003075d046e00183a8804b000c01241198006207a08ac0030a790446001835e811b000c046410f80060a8a081c00306ad01fe001807e81bb000c1ad40d9800637ea066c0031741030600194248167000c15c40a380060ad2045c0031721022600181ba80f7000c0f44069800632da021c0b104120372020c66f02b20aba01dc2f300e500de0ec837b20c100d624881748053025c0bd400d87c6022a001c0290562000c01b82350466)))) (q (q (ReplayFast.packedGroup 6 0x10dc0ab400584ea00140168173004e00aa016c0050056005c13a94350056065c13a8005034205f4437887710e645ec41e892f005a00ac01381cf1cb500b60d08095000208dc769844508463cbc0448c9905f613ac86384931da9009e0008237139d005e000830d0075001613a85350056000411b882c800300c40168027000a00ac0008437002d00c62998000804f00042998027005b000400f80050a6a00ac2288156804f009c002802d07420e7ca318a50805b009c0008005005a03742688088805b0f1c16f40278002001401580178a6a02f2002c0bb0002001400b83a5003e0eac1d680ad14a21ea42cc83bf07ea055a00ec1b70165005e0008533046e0004002853501f1003e05880b5012500260d28048800b000418a8321063e05ec0028007033e05a40ac400582f6007c3b7823704ee069c2028407055a134406d400180120014000802b004609d405b80828013000413a80050002008c11b8e09001e000400482ad0046001400b849f000e26ec6c18ad3091e294407390e50b3206c200bc00104d6002401180051452005c16c80630599005e0008023000a0b843a6800f00120ab411b82e901fa1b5c1a6801714ee159c45a4017809200bc9bc848f2209003e0008005004608dc70480010156002463382d300ba0cbc0bc80a2800300b400b800100120ab40028035076e009c3768b5103ce003c00e8cb1043e1bb46f48c8723a6307498182cf01d60bac27a4027806a00b400b802b046e00040cb8719000a009c0b99317165606841dd85e30dea456c92e803107a600fa01ac02d002e000400482ad000a0ee41708035110605bc406819700220f6201ac005002e000400482ad005a0ee48e9802b004e1bb43b1875d1bd2154c0a9802b046e0aac542402d80020024156801707420e7c015800514a21664a1a859b14dd005e002800106360eac1d6819714a216641df8011a86a11143cb842280030024002823704ee09640008035110600b2000c001064e002411b827704b20ab40028e091076127c710400180120014156817b286a08dc07c82770bba381ca57808105d2098443b8851046e1c64211804300222bec00087230e4e0fd41df401185d200f400840098012065c11b82750e32005c0158005286a108c186830b088a010c01b88828087177411b803922b621dc46a80431fde124c74b4043904a46d425b80a102e100de1cc80b2804f08dc22881fd0211005e00483a50165002600b8009000a02cc42d8027025a48645284027846e03e40118034802f002409b82e900120674002823701f2008c0e1826110ea22f4059842b2432303442d87d1286a0fe401b80171b8a260a00bc00505aa097c0138016806f05ec012823b19ce19bc2114017846e012c0c14009806e005c04e8883000a02cc1e481b72432065431d808d057e02e41ff804304f248640ca863b004a002434c921723e624dc8b68b3e8087116c01280ad00121a6439a8bd918522c1460f8187008502e60ca823701b203f201bc09d046e00dc13b40b7816e0bfc1868d82816f123c024409d813a02ac00280b3032a486434240a7a47a0ed4a22409d802e14dc00b80050166476c90c876f0a11020e0658f732209005e002823701f2008c01a8017038600de6e285dc806b00ac01b8007033e0c2c01a90d4802f0b4c002823701f2008c05994db073650d439380ad0352159c5f34005800a0c7c080801706c602fc11b8275013a220c22694170c32178c0418437039e21ac19a871507720a9c018409d802e0e841cf8361000a0c7c21b808314a2166420b81350185020e0928016807f21dc46a886f22ee108c79784470139005e01f826b002e001404180a701b21132053d1b323b6319a041c005007e02dc04180050e22073c18f84170b320632041c371007f08dc13b8017000a00fc44182590a62029c21e91db0105029e002803f046e09dc0888882807f001418f802d805611141838e20802f0014080831f002e008c514802d1286200c21f85aa805b09ac02e832f1b9a29e200bc005046e09dc3b7888322e60442002c005005a10dc19087b7002e1bb401f8de90772321c4eb409d88463cbc9c78638807f00b421b800506421edc00b91570395005e016800504ea1bb419083a10ec62d445408c95002e1e042ee402d800a0c84011803f005a10fc21e823700960014011817b06421bb476081c3055a18c48b9836506ce07940ff809d0216020a04ec2c1018e0302041c0a718cd00b611b8005064204fc01181c300961edc29585dd0872381c0168339013900fe3db8083007e074420a4083846e070c3db8321082e043c08880b88023480c003816b1d2d00166ad8005002209d40cb842300eb19d47974011800a09d400283150056051c11b8039002209a4041831100ea41ea041c315005609a40a380111f5a08dc01c8075809e10bc148812480233a5c1888f04800b08dc00281d9017e067c008831103920312002c0bf0009014e73e8f0304fa3b0a002c005091e08dc01c817f048221dc46a8c570cb607348cb8447090239fa002c17b057e0014029920300ad014e11b803902fe090443b885102f6001c73e8e9703ae05ac076826c800b0afc25b81d702f6480c1368237007205fc120886f22f6076c31d83e3098a01d400284531e563fc40298fea80eb439c7ad90e521be014e118848912c6) (ReplayFast.packedGroup 6 0x7c3b7800f268a000411b8277002e001412b892d00ca017c32494af16120a742758086801f003c25b8017004a19bc04d802c801f00dc00b803d007218ec1358023002200041b5800f055a106c148800505d2315c012802f000a0ba4a218875115e21bc43d85fd044e00fc0b68027007641ec3aa86dd071e1eac1c687ff0f260d2c0e6809f20ea112c7bc402782da00940008011046e05241f1802f000a0ba42fe807320d21d5402791b1071e18843708026807f00bc00282e9288621bc43d85fd0022000484d8d8320da013c12991b106a6172c31082a10f91003e0008011046e0524002808d016604ac6f3843f07f6003c28e83cc807300f401b802f000a0ba4a21886f22ee005c0088001046e09dc01c8e07053a00fc19b820d091e124c892908f0cfe42da01fc03d046e004413b803700720a44156829d04b6381c017800505d2510c4379177002e1dbc01a8de71e5e021c13e81a7022a422201ec037005e0014174944310de21ec00880010bba00f4148826b091e122401f403d811a00dc2ee801700220014000823704d6008c05981491bce10f421f83fb0086003e0008011046e05241f1803d091e003a021c51d0512028c014806e807f41cc86e90b10077013c1a48252801f00bc00282e9288621d44578011046e09dc01d863b001d00ee000909120c6420401d9084801f00bc00282e9288621dc41e800f084221cc497886f10f645dc2fe938f272a46ec07a83c10ef2061434c916d0fe2035449b809f23e622c4199935301f6188c990403d805e0014174944310ea22bc43b88d50bfa00448de80011efe3d3c7ad8f5500771d540b6894880730044000823704ee19242ee40378a6a005a01ac06500ed00c6321808c804f073c05640218046108a00bc001046e004407981c304d600440bd81bd000208dc07981c3002e056400285dd029a017c31b8e0708fa19248d68026802f00440de817b046e000407981c3000a18ec00b85dd0c6e381c32481150c860082013c643055a127c010c6e70275005e11b8011000214cc0794011802200840cb8275084500460138275002200840cb8017096e07c200bc825000a005c1948011009200841988f0500023b4436e879704ea0e147804011802e004401a8031096e251c13a849101c100d613a8011004200c425f8f2e80632094008c275002100b603d85990035004600880279bce005a008c197004200440008145000a005c1948331092605d43d391308023001400883ab15fa0eb4032856b03e5004625b800505d200bca218873125e21d449a801706620ca42fe8021032e13142229435002246e490685cd0c9e0b4438340178042005c13a8027000a0ba40d7803c804f0014174827f002f008400b800505d2009c74b80011da217f40938d58802f123c13a8017000a0ba401085fd000205a424983c3216d005e0108237000a09d47f782e90072510c437887b074a09a400b8fac804f00141748237004200e4a21887711aa17f40cb803104ea009c024802d062619d42468058805b17f40008e971da2156c73e4027891e00c413a8237004200e4016800505d2510c43b885100023cb42498175004e42da016c005006209d41748237004200e4a21886f22f621ec134800102ca3efc7958fef19d600b42458fb3052204747f489311fd613ac2654031800a0cac010827500ea001417482370072510c43a8935000200c47808e97020e3b42018c0010062124c11e90b68063124c7f7402d98fe12447d6402782d2044a010c535000a008400081fa80430b2c0cb801f000a0cac04a832904d20ba4000823722aa08fc4378875126a0084018802d102a009c75e8f1f01fe1b740f7866d0499009e0008815003e00c401384bd006a3c5408684871e1900d69bd8155021a121c74c403180023c8478e8ea126f63b6a016c021000a0cac174801f032e0ca411b9155047e00b474f8f1f098e12ca016c021000a0cac174801f032e0ca411b9155047e21d449a886f10f60f8c13483a506ea0004013802d00e63afc30f84d117de00c42e686e30a824a4a018c00505d2297c0978f1504a20434786402d800a0ca419582e9003e065c11b9155047e21d449a8021000a0ba400084650a52141a013c0011d1239cc9bd8e768043001419582e9003e065c194823722aa08fc43b88510002009c010800506560ba400f8197065208dc8aa823f012a09a4000849301ae03fc028846107ae21dc428886f005a45c47d7402d8dba038443d825103de0a44328866d05160b1c7dc4021800a0cac174801f032e0ca411b9155047e21dc42880010042009e24990cf22e24012010c493000a0cac174801f032e0ca411b9155047e21dc428809507560e941ba8027004245c4439892f10de45ec00f84d117de2bf4105802d1ffa17542a28930805b007c08682e2804f007c0008fc709a205a457e4021847a3cca00bc12f18fd00160158005002e00b40138020805b000411b81930046050200bc005004e00ac00b80218a6e000411b8020802f00140158493002e000400383051d21009e0158001003e001401381410a72000413d8cc4804f00140158001046e124c0038e0d05da0c1429c8e90802f0bb417c819e800b005c00282750a6e00b40158031091a009a018c001070d00b60158001091e124c7ae4027800245f200bc533000b09d40158017000a)) (q (ReplayFast.packedGroup 6 0x10fc21b807f00ce054421e818f0ede1db4323873902f607ac066809a8017000421b843f001e062a002c0010322000400292191ab6033c0e081c507c604640148599015a002c1578bed01620614588808f181613442628009009e015c00c400b8002070400280cf002a000401286992432071405683e3023206240069411127e24dc49c885f1162252c02d824700162be2006c001004a00a412b8beb002611fc2c48052801702c44254009800200940148599055e30c40578b0a800b0014004800b007a09b2005c28f02be15a400782568013000411d800504e2008c13580090382009434c863b0e6a0004138801f18560034582821d001647b49c38038801b000401287f103821a6401182710c7608ec0af800f18523a3405586b90e1e2f6449d8011001a1e4c08f400f8002008c6464009800205dc40480a707fe0162002c00103aa009c10e81aa8003001400080bf000e0052000c23b000e0014000813d0046006c01f801f020a372402340018476001c002817b000201143bd801b29d6099460e91b31c823882000c23b000e00140bd812f003609dc018811102060004720800f00f6028c15e84b7094a1394807800880030184000401b807a001600b802104e2007c002801b0092018a00dc02104e2007c03180050372006a010c005004253ac01580491c4100ae002802129d609943b78d0f008a3884822877d0ede04bc00d832f11360cb402f813f03a600aca1a402180420014024804280430084017802d0e6e1234019402d817e01fc822876f025e028c03d8277006200b40b040218ede001400d81110385006e0cc803b038d00160028017832e001e13a8002800b0014020801704e2008400d849f000e16641df8035029a463487a804b0049006e0028064802f01042cc8005004a00dc00b801b008601bc9d48011009719bc2cb806c8087005c0178035806a045201bc005025e069c24f8277003e01bc01c804b06d61a94026803724fd01065288005800a09c40ea4005825e0144052804100ba00c4026800480830144052880d025e06fc00f802304d6191c08b807f065e0e0401c80430ca6022c026805509f203240208ec680a301440df805d803e018a028c12f037e01441738e8f063a2f7c03d856715f64adc142405184d6017444d803700a2028a032c12f0096319a023c1b300c500ae0238567005500ce019801f193e0012031c007091e00ca015cb3707e60fc45784027804e00aa00ec2910039017e33d808c80b704cc015405982ba00aa02bc12900550156054808c80a70a4408d40519b2e0232027c29100f90136155808c80972c9c04640018002107a024c2e91519011e17486f2808727b40464041800237c201fc2e9296900f69fb802a80770ba48ef4039800239b201bc2d3005500ce0009028805f0004817402d84ba0232010c2430055005e0008eaa80230004818400f80024042006c00120650026000902c800b0004003902f091640aa001c0bb04de000c0008533083d000e0018005076210dc1378011001d001605d826f00020014004800305d200340da40098012053c0008003000a09bc17481310369004600081b505d2107c29c804705ee124c0a5400f800206d406f8493035900261378001000a01a420f4005800209bc20f800302420ba4a1b400380560e9401583ab075a000c194826f000a009c2cc813706e5001600081b480070004002802b00220eac1d6826f010a0094013859909263adc26c8002800b00ac00283ab05250016008859b07560eb42cc83730012165c000826f010a0c54195800503ba003c7a84011875603941d5801100ae005c0ab85a314e1005e1f1826d15f6340c582401180ae166453884f90375001600080051ce9003e000808502d207d2002c0011e463d2c79c93c31e8d000600b82370022003c002800100e2354200bc4d9001f005c08b82370022000400b802301e60524135801f001e001c002802106d600b403d80890b32025c275865b15fa3b1415684050052036a016c597096e008400b801f034200141748237004605fc1208873125e21bc8bd800f039a20940268f028043005c00f823700460004008814901e6003c016807b0b32025c02b80210cb6073c01782ad00520244046402f811201ec0198142804308dc00b8023003e09ac0d0800505d20082016c00505d212dc00b801f04d6068411b8023004305fc120886f10f6315c008800f000e000475d8ed105863bf200bc01701d2135c00bc017002200bc04d817a802f00b411b801104ee001417484b7001e008407b886f22ee00043248c57002d00be0168237002209dc0078007000a00043248439055a069c0528026805b1774010c535002208dc0078007000a0ba40008227013205ec8aa823910de21dc8bb84d1004a015c010807913ce07e4905806b271e0a440598407080a02b40c481850082280c0cd805b00a9009e1ce8a508043004411b8277000a190c068401785220a74029400f817e00dc00b800f0041005e2478011046e00dc0078017005e0014174817f048221d4457800104d600e200bc011001e00dc11b80010292009c25b8017268a1dbc696815b039e0e4a013c0271bce005a013c027005a09ac011800f000200141748011005e08dc0bf824110ea22bc62b8039a1ca42e483c913306920a52016c00f0845009e00b85390022) (q (ReplayFast.packedGroup 2 0xa412b86ff004a3ec42ba87770cde077c2c4819a800f000c00a800301c600040128003038200243f880b1019e048c16e40038002000c005823b0382001c00e8a5080070004005823b032a000c6a4880f0315002e000800b086e10f4531400b800210fc21b800b02a210f40c78061001a008c2ee400d8002) (ReplayFast.packedGroup 1 0xb8001000600a4012800524320f8c00382570012259449d948d038100260008599055e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32903 : (runProg 6 (evenMask 217) (s32903,get4 s32903 0) p32903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h68 h84 h86 h88 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32903 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3274 63),Z7151,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4278 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1532,(R (R Z5384 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2550 49),Z6462,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,Z7413,(R u65 Z237 65)⟩,⟨Z1049,Z4700,Z1049,Z1049⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5599,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2793,(R Z6723 u68 68),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z440 65),Z3726,Z7694,(R u65 Z440 65)⟩,⟨Z1300,(R (R Z4946 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u104 Z2065 104),(R Z5964 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2980,(R Z6845 u68 68),Z2980,Z2980⟩⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,⟨Z1404,Z5111,Z1404,Z1404⟩,⟨(R u110 Z2331 110),Z6159,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3152 127),Z7001,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7221,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4356,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5409 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2607 49),Z6534,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z295,Z3561,Z7575,Z295⟩,⟨(R u88 Z1159 88),Z4756,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1897,Z5719,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z6746 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z488,Z3765,Z7740,Z488⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨(R u106 Z2110 106),(R Z6007 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3006,(R Z6883 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,⟨(R u84 Z1429 84),Z5191,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 Z2390 110),Z6202,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3203 u46 46),Z7043,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7251,(R u65 Z67 65)⟩,⟨(R Z889 u22 22),Z4468,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u88 Z1650 88),Z5479,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2669 u20 20),Z6592,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3614,Z7602,(R u79 Z331 79)⟩,⟨Z1236,(R (R Z4798 u22 22) u86 86),Z1236,Z1236⟩,⟨(R (R Z1946 u40 40) u46 46),Z5803,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u104 Z2891 104),(R Z6781 u68 68),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3832,Z7796,(R u15 Z517 15)⟩,⟨Z1338,Z5031,Z1338,Z1338⟩,⟨(R u44 Z2192 44),Z6050,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3056 127),Z6908,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,⟨Z1465,(R (R Z5331 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6255,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3235 63),Z7098,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3458,Z7292,(R Z139 u68 68)⟩,⟨(R u84 Z952 84),Z4612,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6671,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3668,Z7646,(R u104 Z383 104)⟩,⟨Z1283,Z4894,Z1283,Z1283⟩,⟨Z1969,Z5859,Z1969,Z1969⟩,⟨(R u49 Z2929 49),(R Z6819 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z567,Z3875,Z567,Z567⟩,⟨Z1370,(R (R Z5075 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6099,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3108,Z6979,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z737 15),Z4180,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1499,(R (R Z5352 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6410,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),Z7122,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3294 127),Z7172,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z4292 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1542,(R (R Z5388 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z6484,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z247,Z3522,Z7431,Z247⟩,⟨(R Z1071 u86 86),Z4716,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5607,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2802 u86 86),(R Z6730 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3733,Z7702,(R u65 Z450 65)⟩,⟨Z1304,(R (R Z4950 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5982 u68 68),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R Z2988 u42 42),(R Z6853 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z4018,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨(R u110 Z2376 110),Z6166,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3164 127),Z7008,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z7228,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4400,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5413 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6539,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3575,Z7580,(R Z299 u86 86)⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨Z1912,Z5723,Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6751 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z496,Z3774,Z7756,Z496⟩,⟨Z1326,Z4988,Z1326,Z1326⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6022 u68 68),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3013,Z6890,Z3013,Z3013⟩⟩,⟨⟨Z692,Z4078,Z692,Z692⟩,⟨Z1433,(R (R Z5315 u22 22) u86 86),Z1433,Z1433⟩,⟨(R u110 Z2398 110),Z6222,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u110 Z3213 110),Z7052,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z7257,(R u65 Z71 65)⟩,⟨Z917,Z4498,Z917,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2691 84),Z6607,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3618,Z7611,(R u79 Z343 79)⟩,⟨Z1248,Z4817,Z1248,Z1248⟩,⟨(R u104 Z1954 104),Z5807,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2897 104),(R Z6791 u68 68),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3845,Z7815,(R u15 Z531 15)⟩,⟨Z1343,Z5043,Z1343,Z1343⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6915,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4126 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1479,(R (R Z5336 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2512 49),Z6284,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3242 63),Z7106,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z194,Z3464,Z7322,Z194⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4619,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u36 Z1773 36),Z5541,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2753,Z6706,Z2753,Z2753⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3682,Z7652,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1288,Z4910,Z1288,Z1288⟩,⟨(R Z2002 u40 40),Z5891,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6826 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u44 Z580 44),Z3879,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1387,(R (R Z5080 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u44 Z2261 44),Z6110,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3118 u108 108),Z6983,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4254 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1504,(R (R Z5360 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z7128,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3298 127),Z7190,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z4302 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1549,(R (R Z5393 u22 22) u86 86),Z1549,Z1549⟩,⟨(R u113 Z2574 113),Z6495,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z269,Z3538,Z7452,Z269⟩,⟨Z1129,Z4733,Z1129,Z1129⟩,⟨(R u36 Z1834 36),Z5650,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,(R Z6735 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z471,Z3741,Z7709,Z471⟩,⟨Z1308,Z4966,Z1308,Z1308⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5991 u68 68),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z2992,(R Z6860 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z647 79),Z4032,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1421,Z5145,Z1421,Z1421⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6186,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3177,Z7024,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7236,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4426,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1629,(R (R Z5417 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6559,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3589,Z7588,(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4787 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1920,Z5748,Z1920,Z1920⟩,⟨Z2859,(R Z6755 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),Z3816,Z7767,(R u106 Z500 106)⟩,⟨Z1330,Z5008,Z1330,Z1330⟩,⟨(R u106 Z2172 106),(R Z6027 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),Z6895,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4092,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u84 Z1437 84),(R (R Z5321 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6227,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3219 110),Z7070,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,Z7269,(R u1 Z92 1)⟩,⟨Z937,Z4548,Z937,Z937⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5519,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6623,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3635,Z7631,Z353⟩,⟨Z1260,Z4850,Z1260,Z1260⟩,⟨(R u110 (R u104 Z1961 104) 110),Z5812,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u88 Z2903 88),(R Z6808 u68 68),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z545 79),Z3854,Z7852,(R u79 Z545 79)⟩,⟨Z1355,Z5049,Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z6078,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),Z6959,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u110 Z717 110),Z4136,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1483,(R (R Z5340 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7110,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3489,Z7351,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4644,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨Z2774,Z6711,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z3697,Z7665,(R u1 Z411 1)⟩,⟨Z1292,Z4920,Z1292,Z1292⟩,⟨(R u104 Z2009 104),(R Z5954 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),(R Z6830 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z594,Z3883,Z594,Z594⟩,⟨Z1392,(R (R Z5085 u22 22) u86 86),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z6130,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3122 u108 108),Z6990,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4260 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1512,(R (R Z5365 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6442,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7135,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7216,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R Z4310 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1553,(R (R Z5404 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2593,Z6524,Z2593,Z2593⟩⟩,⟨⟨Z282,Z3553,Z7567,Z282⟩,⟨(R Z1153 u24 24),Z4740,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1892,Z5697,Z1892,Z1892⟩,⟨(R u63 Z2815 63),(R Z6739 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3761,Z7731,(R Z483 u42 42)⟩,⟨Z1317,Z4974,Z1317,Z1317⟩,⟨(R Z2104 u42 42),(R Z5996 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3002,(R Z6872 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z660 79),Z4052,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u84 Z1425 84),Z5179,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6195,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R Z3198 u46 46),Z7036,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z7245,(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4452,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1644,Z5426,Z1644,Z1644⟩,⟨Z2645,Z6566,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z317 15),Z3595,Z7595,(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4794 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1930,Z5752,Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6763 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z505 106),Z3827,Z7775,(R u106 Z505 106)⟩,⟨Z1334,Z5024,Z1334,Z1334⟩,⟨(R u106 Z2182 106),Z6034,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3045 127),Z6904,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z705,Z4108,Z705,Z705⟩,⟨Z1443,(R (R Z5326 u22 22) u86 86),Z1443,Z1443⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3223 110),Z7079,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z7281,(R u65 Z127 65)⟩,⟨(R u84 Z948 84),Z4602,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1737 u42 42),Z5528,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2732 113),Z6664,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3644,Z7640,(R (R Z377 u24 24) u40 40)⟩,⟨Z1268,Z4872,Z1268,Z1268⟩,⟨(R u110 (R u104 Z1965 104) 110),Z5823,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u49 Z2917 49),(R Z6815 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3866,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1364,Z5053,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6092,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3093,Z6970,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z730 15),Z4160,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1494,(R (R Z5348 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6346,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7117,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3496,Z7360,(R u65 Z226 65)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨(R Z1813 u100 100),Z5581,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2778 u22 22),(R Z6719 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3704,Z7687,(R u1 Z424 1)⟩,⟨Z1296,(R (R Z4940 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u104 Z2058 104),(R Z5959 u68 68),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2965,(R Z6837 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3911 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1397,Z5098,Z1397,Z1397⟩,⟨(R u110 Z2326 110),Z6139,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3128 63),Z6995,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4267 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1526 u22 22),(R (R Z5370 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),Z6450,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),Z7160,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z4279 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1533,(R (R Z5385 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2551 49),Z6463,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3506,Z7422,(R u65 Z238 65)⟩,⟨Z1064,Z4704,Z1064,Z1064⟩,⟨(R u36 Z1821 36),Z5604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2796,(R Z6725 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z3729,Z7695,(R u65 Z446 65)⟩,⟨Z1301,(R (R Z4947 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u104 Z2070 104),(R Z5966 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2983,(R Z6846 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z620 15),Z4000,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1406,Z5112,Z1406,Z1406⟩,⟨Z2339,Z6160,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7003,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7224,(R u65 Z31 65)⟩,⟨(R u79 Z794 79),Z4364,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5410 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z6535,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3566,Z7576,(R Z296 u86 86)⟩,⟨(R u88 Z1161 88),Z4757,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1900,Z5720,Z1900,Z1900⟩,⟨(R u127 Z2840 127),(R Z6747 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3769,Z7742,(R u106 Z489 106)⟩,⟨Z1322,Z4982,Z1322,Z1322⟩,⟨(R u106 Z2112 106),(R Z6018 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3007 106),Z6884,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,⟨Z1430,Z5192,Z1430,Z1430⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6203,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u110 Z3209 110),Z7044,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,Z7254,(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z4480,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,Z5504,Z1655,Z1655⟩,⟨Z2678,Z6595,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z335 79),Z3615,Z7604,(R u79 Z335 79)⟩,⟨Z1238,Z4799,Z1238,Z1238⟩,⟨(R u104 Z1951 104),Z5804,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u88 Z2892 88),(R Z6783 u68 68),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3837,Z7805,(R u15 Z518 15)⟩,⟨Z1339,Z5032,Z1339,Z1339⟩,⟨(R u44 Z2193 44),Z6054,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3057 127),Z6909,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4118,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1470,(R (R Z5332 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6262,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u63 Z3237 63),Z7099,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z146,Z3460,Z7297,Z146⟩,⟨Z969,Z4616,Z969,Z969⟩,⟨(R u36 Z1770 36),Z5538,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6702,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3670,Z7649,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1285,Z4895,Z1285,Z1285⟩,⟨(R u110 Z1970 110),Z5863,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u49 Z2930 49),(R Z6820 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u44 Z569 44),Z3876,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1371,(R (R Z5076 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u44 Z2252 44),Z6102,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3110,Z6980,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z739 15),Z4182,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1500,(R (R Z5354 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6411,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7125,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3295 127),Z7176,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R (R Z4294 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1545,(R (R Z5389 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2571 113),Z6486,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z249,Z3524,Z7433,Z249⟩,⟨(R Z1072 u86 86),Z4720,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1828 36),Z5619,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2803 u86 86),(R Z6731 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3735,Z7703,(R u65 Z452 65)⟩,⟨Z1305,(R (R Z4951 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5983 u68 68),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R Z2989 u42 42),(R Z6854 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z4020,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1415 u20 20),Z5136,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u110 Z2377 110),Z6170,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3165 127),Z7010,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3342,Z7229,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4408,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1606,(R (R Z5414 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3578,Z7585,Z300⟩,⟨Z1181,(R (R Z4784 u22 22) u86 86),Z1181,Z1181⟩,⟨Z1913,Z5724,Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R Z6752 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z497,Z3794,Z7757,Z497⟩,⟨Z1327,Z4989,Z1327,Z1327⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6023 u68 68),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨(R Z693 u46 46),Z4080,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u84 Z1434 84),(R (R Z5316 u22 22) u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z6223,Z2401,Z2401⟩,⟨(R u110 Z3215 110),Z7057,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3399,Z7262,(R Z87 u68 68)⟩,⟨Z934,Z4500,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),Z6618,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3619,Z7620,(R u79 Z344 79)⟩,⟨Z1256,Z4823,Z1256,Z1256⟩,⟨(R u110 Z1955 110),Z5808,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u88 Z2898 88),(R Z6792 u68 68),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3847,Z7816,(R u79 Z539 79)⟩,⟨Z1345,Z5045,Z1345,Z1345⟩,⟨Z2231,Z6063,Z2231,Z2231⟩,⟨Z3068,Z6916,Z3068,Z3068⟩⟩,⟨⟨Z714,(R (R Z4127 u22 22) u86 86),Z714,Z714⟩,⟨Z1480,(R (R Z5337 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6286,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z7107,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3465,Z7331,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4620,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1784,Z5553,Z1784,Z1784⟩,⟨Z2756,Z6707,Z2756,Z2756⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3684,Z7657,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1289,Z4915,Z1289,Z1289⟩,⟨(R u104 Z2004 104),Z5915,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2943 113),(R Z6827 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u44 Z581 44),Z3880,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1388,(R (R Z5082 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6118,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3119,Z6984,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4255 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,(R (R Z5361 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6426,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),Z7129,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3300 127),Z7193,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R (R Z4306 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1550 u86 86),(R (R Z5395 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2575 113),Z6503,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3539,Z7458,(R Z270 u22 22)⟩,⟨Z1141,(R (R Z4735 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5652,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u63 Z2808 63),(R Z6736 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z480,Z3756,Z7710,Z480⟩,⟨Z1311,Z4968,Z1311,Z1311⟩,⟨Z2083,(R Z5992 u68 68),Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R Z6861 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4036,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u84 Z1422 84),Z5146,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6187,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3182,Z7026,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7237,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4428,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1630 u24 24),Z5419,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6560,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3591,Z7589,(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),(R (R Z4788 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1922,Z5749,Z1922,Z1922⟩,⟨(R Z2880 u40 40),(R Z6756 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u106 Z501 106),Z3817,Z7768,(R u106 Z501 106)⟩,⟨Z1331,Z5009,Z1331,Z1331⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6028 u68 68),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3025 63),Z6898,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4098,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u84 Z1438 84),(R (R Z5323 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6230,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3220 110),Z7072,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,Z7270,(R u1 Z104 1)⟩,⟨(R Z938 u20 20),Z4592,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6627,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z354,Z3637,Z7632,Z354⟩,⟨Z1262,Z4855,Z1262,Z1262⟩,⟨(R u104 Z1962 104),Z5813,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6809 u68 68),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3860,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1356,Z5050,Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z6079,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z6960,Z3086,Z3086⟩⟩,⟨⟨Z718,Z4140,Z718,Z718⟩,⟨Z1490,(R (R Z5341 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6311,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7112,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3491,Z7353,(R u1 Z213 1)⟩,⟨(R u84 Z1011 84),Z4676,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1809,Z5573,Z1809,Z1809⟩,⟨(R Z2775 u22 22),(R Z6713 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3699,Z7677,(R u1 Z414 1)⟩,⟨Z1293,(R (R Z4937 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u104 Z2010 104),(R Z5955 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),(R Z6831 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z603,Z3884,Z603,Z603⟩,⟨Z1393,(R (R Z5086 u22 22) u86 86),Z1393,Z1393⟩,⟨(R Z2317 u46 46),Z6131,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3123 u108 108),Z6991,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4262 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1513,(R (R Z5367 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6445,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7136,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7217,(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4336,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5405 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6526,Z2594,Z2594⟩⟩,⟨⟨Z288,Z3557,Z7568,Z288⟩,⟨(R Z1154 u24 24),Z4746,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1893,Z5700,Z1893,Z1893⟩,⟨(R u63 Z2824 63),(R Z6740 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3762,Z7733,(R Z484 u42 42)⟩,⟨Z1318,Z4975,Z1318,Z1318⟩,⟨(R Z2105 u42 42),(R Z5998 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6873 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z669,(R (R Z4058 u22 22) u86 86),Z669,Z669⟩,⟨Z1426,Z5184,Z1426,Z1426⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6198,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3200 u46 46),Z7040,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7247,(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4456,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1645,Z5427,Z1645,Z1645⟩,⟨Z2647,Z6567,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z318 15),Z3596,Z7596,(R u15 Z318 15)⟩,⟨(R u88 Z1228 88),(R (R Z4795 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1931,Z5790,Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6769 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z506,Z3829,Z7784,Z506⟩,⟨Z1335,Z5025,Z1335,Z1335⟩,⟨(R (R u106 Z2186 106) u108 108),Z6035,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3049 127),Z6905,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u110 Z706 110),Z4112,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1447,(R (R Z5327 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z7095,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z7282,(R u65 Z128 65)⟩,⟨(R u84 Z949 84),Z4604,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u106 Z1756 106),Z5531,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2733 113),Z6666,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3661,Z7642,(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,Z4874,Z1273,Z1273⟩,⟨(R u104 Z1966 104),Z5829,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u49 Z2920 49),(R Z6816 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3868,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨(R u44 Z2248 44),Z6094,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3099,Z6972,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z731 15),Z4168,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1495,(R (R Z5349 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6347,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7118,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3498,Z7361,(R u65 Z227 65)⟩,⟨Z1038,Z4690,Z1038,Z1038⟩,⟨(R Z1814 u100 100),Z5583,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2779 u22 22),(R Z6720 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3706,Z7688,(R u1 Z426 1)⟩,⟨Z1297,(R (R Z4941 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u104 Z2059 104),(R Z5960 u68 68),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2969,(R Z6838 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3976,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1398,Z5102,Z1398,Z1398⟩,⟨(R u110 Z2327 110),Z6146,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3137 63),Z6998,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4270 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1527,(R (R Z5371 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u49 Z2547 49),Z6454,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7146,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),Z7170,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R Z4282 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1538,(R (R Z5386 u22 22) u86 86),Z1538,Z1538⟩,⟨(R u113 Z2568 113),Z6470,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,Z7424,(R u65 Z239 65)⟩,⟨Z1069,Z4708,Z1069,Z1069⟩,⟨(R u36 Z1822 36),Z5605,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2800,(R Z6728 u68 68),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),Z3730,Z7696,(R u65 Z447 65)⟩,⟨Z1302,(R (R Z4948 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u104 Z2071 104),(R Z5970 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2986 u42 42),(R Z6847 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z4014,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1407,Z5116,Z1407,Z1407⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z7006,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7226,(R u65 Z32 65)⟩,⟨Z811,Z4376,Z811,Z811⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5411 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3572,Z7577,(R Z297 u86 86)⟩,⟨(R u88 Z1162 88),Z4764,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1901,Z5721,Z1901,Z1901⟩,⟨(R u127 Z2841 127),(R Z6748 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3771,Z7745,(R u106 Z492 106)⟩,⟨Z1323,Z4983,Z1323,Z1323⟩,⟨(R u106 Z2113 106),(R Z6019 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3008 106),Z6888,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z683,Z4072,Z683,Z683⟩,⟨(R u84 Z1431 84),(R (R Z5313 u22 22) u86 86),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6210,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u110 Z3211 110),Z7050,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,Z7255,(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z4492,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨(R u84 Z2682 84),Z6598,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3616,Z7606,(R u79 Z340 79)⟩,⟨Z1241,Z4813,Z1241,Z1241⟩,⟨(R u110 (R u104 Z1952 104) 110),Z5805,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6784 u68 68),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3842,Z7806,(R u15 Z519 15)⟩,⟨Z1340,Z5034,Z1340,Z1340⟩,⟨Z2215,Z6055,Z2215,Z2215⟩,⟨(R u127 Z3061 127),Z6911,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z711,Z4119,Z711,Z711⟩,⟨Z1471,(R (R Z5334 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6270,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z7101,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3462,Z7320,(R u36 Z159 36)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4617,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u36 Z1771 36),Z5539,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2745 113),Z6703,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3675,Z7650,(R u88 Z393 88)⟩,⟨Z1286,Z4900,Z1286,Z1286⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6821 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z577,Z3877,Z577,Z577⟩,⟨Z1381,(R (R Z5077 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6103,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3112,Z6981,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z741 15),Z4184,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1501,(R (R Z5355 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2535 113),Z6412,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z7126,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3296 127),Z7177,(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4298 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1547 u86 86),(R (R Z5391 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2572 113),Z6490,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z256,Z3525,Z7444,Z256⟩,⟨(R Z1074 u86 86),Z4724,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5623,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2804 u86 86),(R Z6732 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z455,Z3738,Z7704,Z455⟩,⟨Z1306,Z4953,Z1306,Z1306⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5986 u68 68),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R Z2990 u42 42),(R Z6855 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),Z4028,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1418 u20 20),Z5139,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 Z2378 110),Z6174,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3166 127),Z7013,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3343,Z7230,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4420,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1627 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),Z6547,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3582,Z7586,(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4785 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1918,Z5741,Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z6753 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3810,Z7758,(R u106 Z498 106)⟩,⟨Z1328,Z4990,Z1328,Z1328⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6025 u68 68),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u63 Z3019 63),Z6892,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4086,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u84 Z1435 84),(R (R Z5318 u22 22) u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6224,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3217 110),Z7058,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7263,Z88⟩,⟨Z935,Z4508,Z935,Z935⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5517,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6619,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),Z3620,Z7622,(R u79 Z346 79)⟩,⟨Z1257,Z4825,Z1257,Z1257⟩,⟨(R u110 Z1959 110),Z5809,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u104 Z2899 104),(R Z6806 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3848,Z7817,(R u79 Z543 79)⟩,⟨Z1349,Z5046,Z1349,Z1349⟩,⟨Z2235,Z6066,Z2235,Z2235⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4128 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1481,(R (R Z5338 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3467,Z7333,(R u1 Z201 1)⟩,⟨(R u84 Z1005 84),Z4628,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1785,Z5555,Z1785,Z1785⟩,⟨Z2761,Z6708,Z2761,Z2761⟩⟩,⟨⟨Z406,Z3686,Z7658,Z406⟩,⟨Z1290,Z4916,Z1290,Z1290⟩,⟨(R u104 Z2006 104),Z5942,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R Z6828 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u44 Z585 44),Z3881,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1389,(R (R Z5083 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6122,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R Z3120 u108 108),Z6986,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4258 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,(R (R Z5362 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6438,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z7131,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3316,Z7196,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R Z4307 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1551 u86 86),(R (R Z5396 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2576 113),Z6510,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3540,Z7460,(R Z272 u22 22)⟩,⟨Z1142,Z4737,Z1142,Z1142⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6737 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3758,Z7711,(R Z481 u42 42)⟩,⟨Z1315,Z4970,Z1315,Z1315⟩,⟨Z2095,(R Z5994 u68 68),Z2095,Z2095⟩,⟨Z2995,(R Z6862 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z657 79),Z4044,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1423,Z5164,Z1423,Z1423⟩,⟨(R u110 Z2384 110),Z6190,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3188,Z7034,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7238,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4436,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u24 24),Z5420,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3593,Z7591,(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4790 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1923,Z5750,Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6761 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z503 106),Z3823,Z7773,(R u106 Z503 106)⟩,⟨Z1332,Z5010,Z1332,Z1332⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6030,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3035 63),Z6899,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z702,Z4100,Z702,Z702⟩,⟨Z1439,(R (R Z5324 u22 22) u86 86),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6231,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z7073,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z113,Z3434,Z7271,Z113⟩,⟨(R Z940 u20 20),Z4597,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6662,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z364,Z3639,Z7633,Z364⟩,⟨Z1264,Z4870,Z1264,Z1264⟩,⟨(R u104 Z1963 104),Z5814,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6810 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3861,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1357,Z5051,Z1357,Z1357⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),Z6961,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z726 15),Z4154,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1491,(R (R Z5343 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6338,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7115,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3493,Z7354,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4680,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1811,Z5575,Z1811,Z1811⟩,⟨(R Z2776 u22 22),(R Z6714 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3701,Z7685,(R u1 Z415 1)⟩,⟨Z1294,(R (R Z4938 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2019,(R Z5957 u68 68),Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z6833 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z612 u68 68),Z3885,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1394,(R (R Z5087 u22 22) u86 86),Z1394,Z1394⟩,⟨(R Z2318 u46 46),Z6134,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,Z6992,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4263 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1516,(R (R Z5368 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7137,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7218,(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z4348,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6530,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z291,Z3559,Z7569,Z291⟩,⟨(R u88 Z1156 88),(R (R Z4752 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1894,Z5704,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6742 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3763,Z7738,(R Z485 u42 42)⟩,⟨Z1319,Z4976,Z1319,Z1319⟩,⟨(R Z2107 u42 42),(R Z5999 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3004,(R Z6881 u68 68),Z3004,Z3004⟩⟩,⟨⟨Z671,(R (R Z4059 u22 22) u86 86),Z671,Z671⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨(R u110 Z2388 110),Z6199,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R Z3201 u46 46),Z7041,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,Z7248,(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4462,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u88 Z1646 88),Z5442,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u36 Z2655 36),Z6578,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3602,Z7597,(R u15 Z320 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1934,Z5791,Z1934,Z1934⟩,⟨Z2886,(R Z6776 u68 68),Z2886,Z2886⟩⟩,⟨⟨Z512,Z3830,Z7794,Z512⟩,⟨Z1336,Z5027,Z1336,Z1336⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6906,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u110 Z707 110),Z4114,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1452,(R (R Z5328 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2454,Z6250,Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z7096,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,Z7290,(R u65 Z129 65)⟩,⟨(R u84 Z950 84),Z4608,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1758 106),Z5533,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2738 113),Z6667,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3665,Z7643,(R (R Z379 u24 24) u40 40)⟩,⟨Z1274,Z4875,Z1274,Z1274⟩,⟨(R u110 Z1967 110),Z5856,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u49 Z2921 49),(R Z6817 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z562,Z3873,Z562,Z562⟩,⟨Z1367,(R (R Z5073 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u44 Z2249 44),Z6095,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3101,Z6973,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),Z4172,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1496,(R (R Z5350 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6402,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),Z7119,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3500,Z7411,(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),Z4692,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1815 u100 100),Z5587,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,(R Z6721 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7689,(R u65 Z434 65)⟩,⟨Z1298,(R (R Z4943 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u104 Z2060 104),(R Z5962 u68 68),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2972,(R Z6839 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3978,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨(R u110 Z2329 110),Z6147,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3140 63),Z6999,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4271 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1529,(R (R Z5372 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2548 49),Z6455,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z7149,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3293 127),Z7171,(R u1 Z15 1)⟩,⟨(R u15 Z762 15),(R (R Z4290 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1539,(R (R Z5387 u22 22) u86 86),Z1539,Z1539⟩,⟨(R u113 Z2569 113),Z6482,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z244,Z3521,Z7425,Z244⟩,⟨(R Z1070 u86 86),Z4712,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5606,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2801 u86 86),(R Z6729 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3732,Z7697,(R u65 Z449 65)⟩,⟨Z1303,(R (R Z4949 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u104 Z2076 104),(R Z5978 u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2987,(R Z6848 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z622 15),Z4016,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1410,Z5126,Z1410,Z1410⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6163,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3163 127),Z7007,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z7227,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4388,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5412 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6538,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3574,Z7578,(R Z298 u86 86)⟩,⟨(R u88 Z1165 88),Z4766,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1911,Z5722,Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6749 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3773,Z7747,(R u106 Z495 106)⟩,⟨Z1324,Z4987,Z1324,Z1324⟩,⟨Z2135,(R Z6020 u68 68),Z2135,Z2135⟩,⟨(R u106 Z3010 106),Z6889,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z688,Z4076,Z688,Z688⟩,⟨Z1432,(R (R Z5314 u22 22) u86 86),Z1432,Z1432⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6211,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3212,Z7051,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7256,(R u65 Z70 65)⟩,⟨(R Z915 u86 86),Z4496,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5510,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2688 84),Z6599,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3617,Z7609,(R u79 Z341 79)⟩,⟨Z1247,Z4815,Z1247,Z1247⟩,⟨(R u104 Z1953 104),Z5806,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2896,(R Z6790 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z530 15),Z3843,Z7807,(R u15 Z530 15)⟩,⟨Z1341,Z5035,Z1341,Z1341⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6914,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4120,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1478,(R (R Z5335 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6282,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z7104,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3463,Z7321,(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z4618,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1772 36),Z5540,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2750,Z6704,Z2750,Z2750⟩⟩,⟨⟨(R u104 Z394 104),Z3680,Z7651,(R u104 Z394 104)⟩,⟨Z1287,(R (R Z4905 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2001 u40 40),Z5869,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,(R Z6823 u68 68),Z2935,Z2935⟩⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,⟨Z1382,(R (R Z5079 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6106,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3115,Z6982,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z742 79),Z4188,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1503,(R (R Z5359 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),Z7127,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3297 127),Z7189,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z4300 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1548 u86 86),(R (R Z5392 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2573 113),Z6494,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z262,Z3536,Z7450,Z262⟩,⟨Z1075,Z4732,Z1075,Z1075⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5648,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2805 u86 86),(R Z6733 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z459,Z3739,Z7706,Z459⟩,⟨Z1307,Z4962,Z1307,Z1307⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5990 u68 68),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2991 u42 42),(R Z6857 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z646 79),Z4030,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1420 u20 20),Z5144,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6182,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3175,Z7015,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3345,Z7235,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4424,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1628 u24 24),(R (R Z5416 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z6558,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3585,Z7587,(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4786 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1919,Z5742,Z1919,Z1919⟩,⟨Z2855,(R Z6754 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z499,Z3813,Z7766,Z499⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨(R u106 Z2170 106),(R Z6026 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3023 63),Z6893,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4088,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1436,(R (R Z5319 u22 22) u86 86),Z1436,Z1436⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6226,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,Z7065,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z7264,(R u1 Z91 1)⟩,⟨Z936,Z4546,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5518,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6620,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3632,Z7630,Z349⟩,⟨Z1259,Z4829,Z1259,Z1259⟩,⟨Z1960,Z5810,Z1960,Z1960⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6807 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3849,Z7841,(R u79 Z544 79)⟩,⟨Z1350,Z5047,Z1350,Z1350⟩,⟨(R Z2236 u108 108),Z6071,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3084,Z6922,Z3084,Z3084⟩⟩,⟨⟨(R u110 Z716 110),Z4132,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1482,(R (R Z5339 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6302,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7109,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3488,Z7342,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4636,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1791,Z5556,Z1791,Z1791⟩,⟨Z2767,Z6710,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z408 1),Z3688,Z7664,(R u1 Z408 1)⟩,⟨Z1291,Z4917,Z1291,Z1291⟩,⟨(R u104 Z2007 104),Z5951,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),(R Z6829 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z586,Z3882,Z586,Z586⟩,⟨Z1390,(R (R Z5084 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R Z3121 u108 108),Z6989,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4259 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1510,(R (R Z5364 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2541,Z6440,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7134,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7215,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z4308 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1552 u86 86),(R (R Z5403 u22 22) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2577 113),Z6522,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3542,Z7478,(R Z273 u22 22)⟩,⟨(R Z1150 u24 24),Z4738,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1873,Z5696,Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z6738 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3759,Z7720,(R Z482 u42 42)⟩,⟨Z1316,Z4973,Z1316,Z1316⟩,⟨Z2096,(R Z5995 u68 68),Z2096,Z2096⟩,⟨(R u106 Z2997 106),(R Z6871 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z658 79),Z4046,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1424,Z5178,Z1424,Z1424⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6194,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3195,Z7035,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7240,(R u1 Z42 1)⟩,⟨Z864,Z4448,Z864,Z864⟩,⟨(R u88 Z1643 88),Z5422,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2636 113),Z6563,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3594,Z7594,(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4791 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1924,Z5751,Z1924,Z1924⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6762 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z504 106),Z3826,Z7774,(R u106 Z504 106)⟩,⟨Z1333,Z5011,Z1333,Z1333⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6031,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3037 63),Z6900,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z703,Z4104,Z703,Z703⟩,⟨(R u84 Z1440 84),(R (R Z5325 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6234,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3222 110),Z7076,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z7280,(R u65 Z126 65)⟩,⟨(R Z941 u20 20),Z4600,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6663,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3641,Z7635,(R (R Z376 u24 24) u40 40)⟩,⟨Z1265,Z4871,Z1265,Z1265⟩,⟨(R u110 (R u104 Z1964 104) 110),Z5815,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2912,(R Z6812 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3864,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1361,Z5052,Z1361,Z1361⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z6962,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4156,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1492,(R (R Z5344 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6339,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z7116,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3495,Z7359,(R u65 Z225 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4684,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1812 u100 100),Z5578,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2777 u22 22),(R Z6718 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z420 1),Z3703,Z7686,(R u1 Z420 1)⟩,⟨Z1295,(R (R Z4939 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2029,(R Z5958 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6836 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3886,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1395,Z5088,Z1395,Z1395⟩,⟨(R Z2319 u46 46),Z6138,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),Z6993,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4266 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1519,(R (R Z5369 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6447,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7142,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3323,Z7219,(R u65 Z29 65)⟩,⟨(R u79 Z791 79),Z4352,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5408 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6531,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3560,Z7572,(R Z294 u86 86)⟩,⟨(R u88 Z1158 88),Z4754,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1896,Z5707,Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R Z6745 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3764,Z7739,Z486⟩,⟨Z1320,Z4977,Z1320,Z1320⟩,⟨(R Z2108 u42 42),(R Z6006 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R Z6882 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z676,(R (R Z4060 u22 22) u86 86),Z676,Z676⟩,⟨(R u84 Z1428 84),Z5189,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 Z2389 110),Z6200,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R Z3202 u46 46),Z7042,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,Z7249,(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4464,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u88 Z1647 88),Z5463,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u36 Z2664 36),Z6590,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3613,Z7599,(R u79 Z328 79)⟩,⟨Z1235,(R (R Z4797 u22 22) u86 86),Z1235,Z1235⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u104 Z2888 104),(R Z6778 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3831,Z7795,(R u15 Z513 15)⟩,⟨Z1337,Z5028,Z1337,Z1337⟩,⟨(R u44 Z2191 44),Z6043,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3051 127),Z6907,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z708,Z4116,Z708,Z708⟩,⟨Z1464,(R (R Z5329 u22 22) u86 86),Z1464,Z1464⟩,⟨(R (R Z2478 u40 40) u46 46),Z6254,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3234 63),Z7097,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7291,(R u65 Z130 65)⟩,⟨(R u84 Z951 84),Z4610,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1761 u100 100),Z5536,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3666,Z7644,(R u88 Z382 88)⟩,⟨Z1282,Z4890,Z1282,Z1282⟩,⟨(R u110 Z1968 110),Z5857,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u49 Z2927 49),(R Z6818 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨Z1369,(R (R Z5074 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6098,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3106,Z6974,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z734 15),Z4176,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1497,(R (R Z5351 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6406,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),Z7120,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3503,Z7412,(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),Z4696,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1817,Z5596,Z1817,Z1817⟩,⟨Z2790,(R Z6722 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3724,Z7691,(R u65 Z437 65)⟩,⟨Z1299,(R (R Z4944 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u104 Z2064 104),(R Z5963 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2978,(R Z6840 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z3986 u22 22) u86 86),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1401,Z5106,Z1401,Z1401⟩,⟨(R u110 Z2330 110),Z6158,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3151 127),Z7000,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4272 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1530,(R (R Z5382 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2549 49),Z6458,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7150,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32903 ok32903)
