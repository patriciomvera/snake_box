import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s26660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 105558217064488) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 1359910) (lf 62127843434513) (lf 62127843434513)) (lf 16443662549)) (node (node (lf 15944059559941) (lf 1116999922186387510) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416606357) (lf 9150449851752004452406) (lf 12416606357) (lf 12416606357)) (node (lf 118211594469526) (lf 1704016) (lf 118211594469526) (lf 118211594469526)) (lf 68727329366077)) (node (node (lf 10182981044251920580612) (lf 8855391997673941401616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1135043453861691468) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 129755526299716) (lf 7852564549) (lf 7852564549)) (lf 3457291)) (node (node (lf 14698111115) (lf 9298275989428408090648) (lf 14698111115) (lf 14698111115)) (node (lf 15637995657) (lf 111060070252556) (lf 15637995657) (lf 15637995657)) (lf 7584210991) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 981897974504865832) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 108863060230186) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130743)) (node (node (lf 9731956871) (lf 963883583041880142) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675520901268) (lf 954865381221695546) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1126020317460381850) (lf 134156257230956) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9445872513900345131228)) (node (node (lf 5838675991) (lf 819738698689347608) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 5460866824533992112136) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 8707809069770579001418) (lf 1908841) (lf 1908841)) (lf 3293461)) (node (node (lf 85837127663780156267462668) (lf 9297942725255005323292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129207314800843) (lf 8117414146134136815628) (lf 129207314800843) (lf 129207314800843)) (lf 62129722695761) (lf 3293515))) (node (node (node (lf 1122313) (lf 107212584583192) (lf 1122313) (lf 1122313)) (node (lf 1941675) (lf 1135039055815114792) (lf 1941675) (lf 1941675)) (node (lf 51132995624981) (lf 108863999754296) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554793)) (node (node (lf 10035389073414974177288) (lf 9150287701274697891856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 1116998268757835840) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 8707773031077955321912) (lf 121510733455517) (lf 121510733455517)) (lf 2056439)) (node (node (lf 84626873552489231146975240) (lf 7822239225953552613400) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1597507) (lf 7231889363602151653384) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 127558113624156) (lf 7315742763) (lf 7315742763)) (lf 3490079)) (node (node (lf 270359) (lf 954848888547278876) (lf 270359) (lf 270359)) (node (lf 51132727140421) (lf 8707854071681992327180) (lf 51132727140421) (lf 51132727140421)) (lf 1153054011731804368) (lf 3424599))) (node (node (node (lf 5033271307) (lf 116561319460904) (lf 5033271307) (lf 5033271307)) (node (lf 130853629116558) (lf 1116988373153185838) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330671253) (lf 127555966140476) (lf 121510330671253) (lf 121510330671253)) (lf 8255332443)) (node (node (lf 5570207763) (lf 837748700628860944) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 9298140903429819285568) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 8707773033276978577468) (lf 876647) (lf 876647)) (lf 2105593)) (node (node (lf 828746454143238280) (lf 927825091357147160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14228693186) (lf 8707745983091911983112) (lf 14228693186) (lf 14228693186)) (lf 68727060930661) (lf 3326259)) (node (node (lf 2214797329) (lf 1116988373152940072) (lf 2214797329) (lf 2214797329)) (node (lf 12322920481182758551566) (lf 103364025614356) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007157) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 981890277923356712) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 103365233573926) (lf 16174948559) (lf 16174948559)) (lf 16980549845)) (node (node (lf 9731940491) (lf 105558217089088) (lf 9731940491) (lf 9731940491)) (node (lf 1466517) (lf 1135007169977614390) (lf 1466517) (lf 1466517)) (node (lf 1794139) (lf 134154378182736) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 10268876947) (lf 9150666003643397701648) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 9298113889528636407886) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927751) (lf 9003056050843736145988) (lf 7449927751) (lf 7449927751)) (lf 3260685)) (node (node (lf 15944730714125) (lf 85767007567900) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077577) (lf 120955675049996) (lf 15638077577) (lf 15638077577)) (lf 16175194343) (lf 3227973))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 101167015591986) (lf 120410819158163) (lf 120410819158163)) (lf 16577781943)) (node (node (lf 13892706443) (lf 5756068777307456864272) (lf 13892706443) (lf 13892706443)) (node (lf 11437512781245968695318) (lf 1135009369000869946) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398294557) (lf 134152364916786) (lf 51133398294557) (lf 51133398294557)) (lf 9335178535360133824700)) (node (node (lf 12282175639) (lf 927825091356852248) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 7231754255613330292744) (lf 16980091037) (lf 16980091037)) (node (lf 66527500738601) (lf 134153975529546) (lf 66527500738601) (lf 66527500738601)) (lf 3473689)) (node (node (lf 121506572230797) (lf 837755297698627612) (lf 121506572230797) (lf 121506572230797)) (node (lf 981897982089117834) (lf 107761535320076) (lf 981897982089117834) (lf 981897982089117834)) (lf 13577380161132323242064) (lf 3490125))) (node (node (node (lf 22541129293829) (lf 107212584878104) (lf 22541129293829) (lf 22541129293829)) (node (lf 1941645) (lf 837765193303277614) (lf 1941645) (lf 1941645)) (node (lf 64327672045637) (lf 1507384) (lf 64327672045637) (lf 64327672045637)) (lf 141303956185273)) (node (node (lf 79724190736521) (lf 927820693310341136) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772715033) (lf 8043708263219759530048) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053717661) (lf 129754720993336) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 10330428900450345598984) (lf 837753098675372056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 101164197019656) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 134155988795496) (lf 16040960235) (lf 16040960235)) (lf 3424553)) (node (node (lf 188431) (lf 1116978477548535836) (lf 188431) (lf 188431)) (node (lf 59928820162573) (lf 93468420816916) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219) (lf 3440987))) (node (node (node (lf 9597722763) (lf 136347495235619) (lf 9597722763) (lf 9597722763)) (node (lf 63225878437907) (lf 9298086850338686091310) (lf 63225878437907) (lf 63225878437907)) (node (lf 1098999269653364884) (lf 114362363281476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599019)) (node (node (lf 12013707411) (lf 7822284257551779889168) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 954876376337989708) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 127555966140476) (lf 1925351) (lf 1925351)) (lf 2105537)) (node (node (lf 1946378259) (lf 1080947480969445400) (lf 1946378259) (lf 1946378259)) (node (lf 12027736546106338197510) (lf 120955406614536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13429734148749317144652) (lf 3359035)) (node (node (lf 10805813393) (lf 927841584031383592) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 111060607123476) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867109) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 113254932774952) (lf 100067236438150) (lf 100067236438150)) (node (lf 1712273) (lf 111062083518506) (lf 1712273) (lf 1712273)) (lf 8121147495)) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 12685090965) (lf 9298276005921082507318) (lf 12685090965) (lf 12685090965)) (node (lf 121510733439179) (lf 1802332) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 14295408787) (lf 6862891440528599253016) (lf 14295408787) (lf 14295408787)) (node (lf 1548475) (lf 8855401042256591503444) (lf 1548475) (lf 1548475)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863)) (lf 3408145)) (node (node (lf 33537050976269) (lf 981870486713860124) (lf 33537050976269) (lf 33537050976269)) (node (lf 127557309087880) (lf 7231952416195958210572) (lf 127557309087880) (lf 127557309087880)) (lf 16040943791) (lf 3162439))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 981902372551442472) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 114361155321906) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528440393833)) (node (node (lf 7600842263877932630150) (lf 7600743184681767469072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 9150566947541339553850) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 9002857885863061717048) (lf 68725718556749) (lf 68725718556749)) (lf 1056879)) (node (node (lf 12282159239) (lf 1116976278524985368) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664571351072) (lf 76974940848136) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 136905372803303) (lf 129756331606096) (lf 136905372803303) (lf 136905372803303)) (lf 3391773)) (node (node (lf 121506572181645) (lf 864776895462899740) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928820162635) (lf 7674755338759085572108) (lf 59928820162635) (lf 59928820162635)) (lf 132507192107217) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 85767007789084) (lf 84122371432583) (lf 84122371432583)) (node (lf 1360147563759878158) (lf 7822284274044454305838) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12544308438262509879316) (lf 134152767569976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1121531563521933496)) (node (node (lf 720655664502898824) (lf 1116971880478474256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 8043735284817523802176) (lf 66524816023593) (lf 66524816023593)) (node (lf 17181671632) (lf 9003074058645175894072) (lf 17181671632) (lf 17181671632)) (lf 8658034801)) (node (node (lf 101715094462601) (lf 9297996766251510611992) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 127552476479496) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3260715)) (node (node (lf 1319055) (lf 9298113862040845713436) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 114359142055956) (lf 59929625468941) (lf 59929625468941)) (lf 16443662547) (lf 3318163))) (node (node (node (lf 11476787339) (lf 878301994572759086) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 9150539919346505515054) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 129755526299716) (lf 65426780905495) (lf 65426780905495)) (lf 16846315707)) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 981901273039798348) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925315) (lf 7674755369545411149892) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 6107389979) (lf 9150512885654113337368) (lf 6107389979) (lf 6107389979)) (node (lf 15503909063) (lf 7231790286609372577804) (lf 15503909063) (lf 15503909063)) (lf 16175177963) (lf 3277117)) (node (node (lf 12953329817) (lf 1135007169977434152) (lf 12953329817) (lf 12953329817)) (node (lf 1071971074416656582) (lf 129752305074196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13724936103172250681444) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 131948912148520) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033618231379) (lf 129753781469226) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575)) (node (node (lf 5301723147) (lf 1135014321366990912) (lf 5301723147) (lf 5301723147)) (node (lf 16443187349) (lf 8855301948771138011194) (lf 16443187349) (lf 16443187349)) (node (lf 1126020867820241098) (lf 129757136912476) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 141304224719069)) (node (node (lf 954848893111279762) (lf 8855139800492854706200) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16980091067) (lf 9298276022413756923988) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 114362765934666) (lf 16577781959) (lf 16577781959)) (lf 3522833)) (node (node (lf 85835946946058649289785356) (lf 783712102170083356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 8707691942095406694412) (lf 58829979639883) (lf 58829979639883)) (lf 8855513644349823500462) (lf 3293511))) (node (node (node (lf 11208417415) (lf 116561319460899) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 1080983764853276712) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 129754318340146) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070710259515448)) (node (node (lf 44531361898505) (lf 702640709391581200) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685277862) (lf 954868679756578880) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853205) (lf 8707746009480191049784) (lf 14832853205) (lf 14832853205)) (lf 1720445434587955310)) (node (node (lf 1253401) (lf 8855220865286147522584) (lf 1253401) (lf 1253401)) (node (lf 140750441906360) (lf 81372987424776) (lf 140750441906360) (lf 140750441906360)) (node (lf 136355549880550) (lf 127557442535506) (lf 136355549880550) (lf 136355549880550)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 8855301932278463594524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336231399437) (lf 114358605185036) (lf 42336231399437) (lf 42336231399437)) (lf 9445818464107210014928) (lf 3277139))) (node (node (node (lf 83572548509830) (lf 5100601379) (lf 83572548509830) (lf 83572548509830)) (node (lf 131403384938639) (lf 927837185985052718) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 114361826410556) (lf 134704470319301) (lf 134704470319301)) (lf 8389615731)) (node (node (lf 936836693155217544) (lf 8855220860888101011472) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416639129) (lf 8855401031261475225664) (lf 12416639129) (lf 12416639129)) (node (lf 17181573280) (lf 8707746011679214305340) (lf 17181573280) (lf 17181573280)) (lf 17249050865)) (node (node (lf 101715631349897) (lf 8043645190834743672856) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953868503918561476612) (lf 103363220307976) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772246187) (lf 3440943)) (node (node (lf 87971266216078) (lf 864786790262095912) (lf 87971266216078) (lf 87971266216078)) (node (lf 100344827939109294114897932) (lf 129752305074196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846315731) (lf 3228003))) (node (node (node (lf 13624500363) (lf 1135014320159031342) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 837769591349788726) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1654858) (lf 135804116164807) (lf 135804116164807)) (lf 2072701)) (node (node (lf 1220629) (lf 1116971880478769168) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450858) (lf 1135024762163740748) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7852597349) (lf 8707800059272789360708) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 14698127515) (lf 9298113859841822457880) (lf 14698127515) (lf 14698127515)) (node (lf 15637995717) (lf 91268860657676) (lf 15637995717) (lf 15637995717)) (lf 1957999) (lf 3408193)) (node (node (lf 1581217) (lf 981886979388424232) (lf 1581217) (lf 1581217)) (node (lf 1071970524325265550) (lf 103365233573926) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104933028083) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 927847081589604392) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843418129) (lf 127554489745446) (lf 62127843418129) (lf 62127843418129)) (lf 139104933028053)) (node (node (lf 42333143965709) (lf 878307492936286266) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187379) (lf 9298023804341949300790) (lf 16443187379) (lf 16443187379)) (node (lf 135254360342678) (lf 120960238452816) (lf 135254360342678) (lf 135254360342678)) (lf 68727329235005)) (node (node (lf 10182981046450943836164) (lf 9150539902853831098384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 8043735292514105196622) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 134153572876356) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 14698373275) (lf 819740897712603164) (lf 14698373275) (lf 14698373275)) (node (lf 15638077637) (lf 114358605185036) (lf 15638077637) (lf 15638077637)) (lf 7449960527) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064743462) (lf 1080977167783411752) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120410953392339) (lf 127554758180906) (lf 120410953392339) (lf 120410953392339)) (lf 16577880279)) (node (node (lf 11745239183) (lf 1080980466318344227) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 963872580610654266) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 103366038880306) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 5838921751) (lf 837753097467265048) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 6272523563778688778248) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642343) (lf 120959835799626) (lf 66528037642343) (lf 66528037642343)) (lf 3326229)) (node (node (lf 85837127663781805736230924) (lf 7084369465202851627036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129206509461643) (lf 8707709956493916209164) (lf 129206509461643) (lf 129206509461643)) (lf 111225898279995991999184976) (lf 3342667))) (node (node (node (lf 13745036271623) (lf 878307490654584856) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906201741) (lf 1135043453861691432) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158341) (lf 111063023042616) (lf 64327135158341) (lf 64327135158341)) (lf 136905775456441)) (node (node (lf 10035389081661512728588) (lf 9297861653864642740240) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 1135012667535753280) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 114361557975096) (lf 16980353237) (lf 16980353237)) (lf 2056431)) (node (node (lf 10330320810210796666888) (lf 9150404799263056248856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 93467615510536) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 129757136912476) (lf 7449960523) (lf 7449960523)) (lf 3522847)) (node (node (lf 270351) (lf 963856087936237596) (lf 270351) (lf 270351)) (node (lf 59928820162629) (lf 8707908114877520871436) (lf 59928820162629) (lf 59928820162629)) (lf 1153054011597586640) (lf 3490135))) (node (node (node (lf 2885902347) (lf 117660831105064) (lf 2885902347) (lf 2885902347)) (node (lf 1071952929991475342) (lf 1135002771931103278) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206549) (lf 129754989428796) (lf 134705007206549) (lf 134705007206549)) (lf 8255332411)) (node (node (lf 5570453523) (lf 9297996761853464100880) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 9150666030031676768320) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 114361826410556) (lf 942187) (lf 942187)) (lf 17249018049)) (node (node (lf 828750302635278472) (lf 954846689524023320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630279) (lf 111059801817096) (lf 1630279) (lf 1630279)) (lf 62129722662989) (lf 3359031)) (node (node (lf 4362346521) (lf 1135002771930857512) (lf 4362346521) (lf 4362346521)) (node (lf 12322920481182758518798) (lf 7453367392674450538516) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 68727597867123) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1080969471201902632) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948559) (lf 129753513033766) (lf 16174948559) (lf 16174948559)) (lf 1135043461982863572)) (node (node (lf 10537246859) (lf 107215269232704) (lf 10537246859) (lf 10537246859)) (node (lf 2007219) (lf 9150512902146787754038) (lf 2007219) (lf 2007219)) (node (lf 51133398278219) (lf 1720402) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 117108257235091) (lf 9298275985030361579536) (lf 117108257235091) (lf 117108257235091)) (node (lf 1423205656064114716) (lf 9150666037728258162766) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6912794663) (lf 9003074065242245660740) (lf 6912794663) (lf 6912794663)) (lf 3293453)) (node (node (lf 33537051025429) (lf 927827290380107804) (lf 33537051025429) (lf 33537051025429)) (node (lf 127557309087940) (lf 127552744914956) (lf 127557309087940) (lf 127557309087940)) (lf 16175194319) (lf 3260741))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 1080980466318344232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 103366038880306) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871)) (node (node (lf 11745222791) (lf 684626310882066448) (lf 11745222791) (lf 11745222791)) (node (lf 11437512781245968597014) (lf 8855392020763685584954) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605901) (lf 103366441533496) (lf 68725718605901) (lf 68725718605901)) (lf 9445872510601273245884)) (node (node (lf 14429659287) (lf 954846689523728408) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 7305541231908302716936) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 8707854105766852788298) (lf 66528037642281) (lf 66528037642281)) (lf 3490073)) (node (node (lf 88521223348365) (lf 7822257242551085383708) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053955576127045770) (lf 8117450174931155845132) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13577380161132323209296) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 107212853018652) (lf 22541666230281) (lf 22541666230281)) (node (lf 129754989936780) (lf 7822257252446690033710) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995510293) (lf 120958627840056) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284712)) (node (node (lf 88520417976457) (lf 954842291477217296) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 8855365002464456196160) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135028616763703452) (lf 134152767569976) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067577)) (node (node (lf 10330428900450345582600) (lf 7822257240352062128152) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1614019) (lf 103363220307976) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 134156257230956) (lf 16846266603) (lf 16846266603)) (lf 3457321)) (node (node (lf 1288047087359016974) (lf 1134992876326453276) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59929625468997) (lf 101165002326036) (lf 59929625468997) (lf 59929625468997)) (lf 7718199347) (lf 3473755))) (node (node (node (lf 10403029131) (lf 136347495456808) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 7896161322331974303790) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098995421161226388) (lf 1605700) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980599003)) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1080977167783411788) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 129754989428796) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 3959660571) (lf 1116976278525280280) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 129751499767816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429788193594314408012) (lf 3391803)) (node (node (lf 12953329821) (lf 954863182198259752) (lf 12953329821) (lf 12953329821)) (node (lf 114912858300559) (lf 8707773011286746021908) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867093) (lf 3260781)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 126456052433063) (lf 116553870311464) (lf 126456052433063) (lf 126456052433063)) (node (lf 16174948497) (lf 1392682) (lf 16174948497) (lf 16174948497)) (lf 8121147479)) (node (node (lf 1140973575) (lf 981891934036115520) (lf 1140973575) (lf 1140973575)) (node (lf 16443220153) (lf 864793388137316410) (lf 16443220153) (lf 16443220153)) (node (lf 138003542139091) (lf 1900648) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245789)) (node (node (lf 10537345173) (lf 7084252369413516525592) (lf 10537345173) (lf 10537345173)) (node (lf 12685107357) (lf 8855419056655101018196) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 3440913)) (node (node (lf 51129237020685) (lf 1080949679992406044) (lf 51129237020685) (lf 51129237020685)) (node (lf 127557309071496) (lf 7453313345080875483148) (lf 127557309071496) (lf 127557309071496)) (lf 16040911055) (lf 3211591))) (node (node (node (lf 13355786375) (lf 107215269134371) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 1080981565829988392) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 1458226) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528306077753)) (node (node (lf 1187857) (lf 8855121781696298680336) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9298239979323086733370) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995575837) (lf 7453367412465659838520) (lf 51132995575837) (lf 51132995575837)) (lf 1007735)) (node (node (lf 14429642887) (lf 1134990677302902808) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865304096) (lf 8117197971152999383048) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 16175145191) (lf 134154378182736) (lf 16175145191) (lf 16175145191)) (lf 3440925)) (node (node (lf 6936696433977169445004) (lf 7600923335263932383260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535388921869) (lf 111060070252556) (lf 44535388921869) (lf 44535388921869)) (lf 141303419347177) (lf 3539279))) (node (node (node (lf 9731907719) (lf 107214597963816) (lf 9731907719) (lf 9731907719)) (node (lf 1360147563759845390) (lf 8855301942174068244526) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 121510330785989) (lf 107764756545596) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315186360)) (node (node (lf 936828446616682632) (lf 1134986279256391696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023577) (lf 8855392024062220468288) (lf 66524816023577) (lf 66524816023577)) (node (lf 14765654176) (lf 7453367414664683094076) (lf 14765654176) (lf 14765654176)) (lf 8658034753)) (node (node (lf 88520954912905) (lf 864774696439644184) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 129751499767816) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3309867)) (node (node (lf 1269911) (lf 9150666010240467468316) (lf 1269911) (lf 1269911)) (node (lf 100344827939109294114947140) (lf 1212436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515) (lf 3514795))) (node (node (node (lf 13624270987) (lf 878304193596047406) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 9298113871936450363438) (lf 16308953267) (lf 16308953267)) (node (lf 1540295949585891398) (lf 134153572876356) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 16846250203)) (node (node (lf 14161240211) (lf 9298023783451228373008) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1080980466318344268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 111063828348996) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 10537361555) (lf 9298086838244058185752) (lf 10537361555) (lf 10537361555)) (node (lf 14430036103) (lf 7453151215494289850380) (lf 14430036103) (lf 14430036103)) (lf 16980484331) (lf 3326269)) (node (node (lf 1319065) (lf 864793387331960872) (lf 1319065) (lf 1319065)) (node (lf 936862535504150670) (lf 134150351650836) (lf 936862535504150670) (lf 936862535504150670)) (lf 13724918087124272316500) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 136347495530536) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 134151828045866) (lf 63228026216531) (lf 63228026216531)) (lf 16712130803)) (node (node (lf 5301723143) (lf 113262784528460) (lf 5301723143) (lf 5301723143)) (node (lf 1548437) (lf 9150449853951027707962) (lf 1548437) (lf 1548437)) (node (lf 990912328639266970) (lf 134155183489116) (lf 990912328639266970) (lf 990912328639266970)) (lf 141304224653533)) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 9298239994716249522262) (lf 1581245) (lf 1581245)) (node (lf 16577781927) (lf 8707800062571324244042) (lf 16577781927) (lf 16577781927)) (lf 3178773)) (node (node (lf 85837127537679366701088780) (lf 7600842270470639566876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081278475) (lf 7231970430594467725324) (lf 50033081278475) (lf 50033081278475)) (lf 1974385) (lf 3162443))) (node (node (node (lf 13355901063) (lf 107212047712272) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 1117012562409111592) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 134152364916786) (lf 1744981) (lf 1744981)) (lf 13872496543863466164280)) (node (node (lf 44531361882121) (lf 6862891436130552741904) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685277846) (lf 963875879145537600) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353243) (lf 108863999754296) (lf 16980353243) (lf 16980353243)) (lf 2105595)) (node (node (lf 13745439023113) (lf 9297942723055982067736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901280) (lf 6936642379230459625480) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1925227) (lf 129756465823826) (lf 1925227) (lf 1925227)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 9150449837458353291292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59929625469003) (lf 8707800028486463782924) (lf 59929625469003) (lf 59929625469003)) (lf 1153054011731837160) (lf 3539285))) (node (node (node (lf 1006739467) (lf 5100822568) (lf 1006739467) (lf 1006739467)) (node (lf 96218677297294) (lf 954858784151928878) (lf 96218677297294) (lf 96218677297294)) (node (lf 117112149942421) (lf 115461338054716) (lf 117112149942421) (lf 117112149942421)) (lf 8389615723)) (node (node (lf 1204243) (lf 9150368766067990708240) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 9298122889031309770816) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 108864268189756) (lf 876645) (lf 876645)) (lf 2105597)) (node (node (lf 6789122479188201341064) (lf 8855301930079440338968) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11953940561512599404548) (lf 8117414143935113560072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9224444023324234301610) (lf 3162419)) (node (node (lf 2214830105) (lf 95662612267048) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 134150351650836) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 3260771))) (node (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 9150422830154240180278) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 120959835799626) (lf 118211661586583) (lf 118211661586583)) (lf 68727732084845)) (node (node (lf 46731190542357) (lf 1134986279256686608) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 1117012562409111628) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047258181) (lf 115461874925636) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 12550627475) (lf 9150548914451132366872) (lf 12550627475) (lf 12550627475)) (node (lf 13356277897) (lf 101164465455116) (lf 13356277897) (lf 13356277897)) (lf 7584211051) (lf 3440961)) (node (node (lf 319523) (lf 1080966172666970152) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 107763280150566) (lf 1712209) (lf 1712209)) (lf 136905641320661) (lf 3506545))))) (node (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 954868679756480552) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271052884082704) (lf 134151559610406) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 16980582645)) (node (node (lf 9887797105876965343236) (lf 102259682205754) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1548467) (lf 954863182198439990) (lf 1548467) (lf 1548467)) (node (lf 135254360244374) (lf 127557308317776) (lf 135254360244374) (lf 135254360244374)) (lf 68726792364093)) (node (node (lf 10182981046451145187332) (lf 9298113855443775946768) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 8855392031758801862734) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 8707854102468317904964) (lf 7047274567) (lf 7047274567)) (lf 3195149)) (node (node (lf 8043618171440365453450) (lf 837755296490520604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14027366537) (lf 115458116829196) (lf 14027366537) (lf 14027366537)) (lf 7449731119) (lf 3178821))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1117005965339246632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605092925651) (lf 129753781469226) (lf 133605092925651) (lf 133605092925651)) (lf 16577880247)) (node (node (lf 13892722831) (lf 1080980466318344259) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1080966172667117626) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 107764085456946) (lf 51133398294605) (lf 51133398294605)) (lf 9445872513900345000124)) (node (node (lf 10268893331) (lf 864774695634141208) (lf 10268893331) (lf 10268893331)) (node (lf 1548445) (lf 76974940848136) (lf 1548445) (lf 1548445)) (node (lf 66527500754985) (lf 127556905664586) (lf 66527500754985) (lf 66527500754985)) (lf 3375385)) (node (node (lf 86322065875085) (lf 819740899189112860) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768011) (lf 7453367388276404027404) (lf 129207314768011) (lf 129207314768011)) (lf 13577380161132323242088) (lf 3375437))) (node (node (node (lf 22541129293831) (lf 83567984271384) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548429) (lf 819750794793762862) (lf 1548429) (lf 1548429)) (node (lf 46734814781461) (lf 114361557975096) (lf 46734814781461) (lf 46734814781461)) (lf 141303956283625)) (node (node (lf 10035389081661512728584) (lf 864770297587630096) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558553) (lf 7822347334334842257472) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 115461069619256) (lf 14832803997) (lf 14832803997)) (lf 2023663)) (node (node (lf 10330428900450345598996) (lf 9297978751853001097240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 8117333079141820743688) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 134155183489116) (lf 7449960491) (lf 7449960491)) (lf 3162407)) (node (node (lf 221207) (lf 981870486714155036) (lf 221207) (lf 221207)) (node (lf 44535388872717) (lf 91269397528596) (lf 44535388872717) (lf 44535388872717)) (lf 1990771) (lf 3359067))) (node (node (node (lf 5033517067) (lf 119859854393384) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 7822347324439237607470) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 134153036005436) (lf 134704470204565) (lf 134704470204565)) (lf 8255135803)) (node (node (lf 10134659219) (lf 864770298393133072) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 9298239982621621616704) (lf 16711622809) (lf 16711622809)) (node (lf 876611) (lf 115461338054716) (lf 876611) (lf 876611)) (lf 2105585)) (node (node (lf 828750302635262088) (lf 963853888912982040) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 56630687948871) (lf 8707773004689676255240) (lf 56630687948871) (lf 56630687948871)) (lf 68727060930637) (lf 3424567)) (node (node (lf 4362346513) (lf 864791188308672552) (lf 4362346513) (lf 4362346513)) (node (lf 12322920480632667160590) (lf 107762072190996) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 66528306159701) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 1116998268757737512) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027448465) (lf 101166478721066) (lf 14027448465) (lf 14027448465)) (lf 2023543)) (node (node (lf 10537279629) (lf 927848738507571264) (lf 10537279629) (lf 10537279629)) (node (lf 16443138197) (lf 8855392018564662329398) (lf 16443138197) (lf 16443138197)) (node (lf 12765696388745191374874) (lf 127557442535506) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 114852565098911132447113276)) (node (node (lf 10537312403) (lf 702645107438092312) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656265465884) (lf 9298239990318203011150) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040927463) (lf 114362497499206) (lf 16040927463) (lf 16040927463)) (lf 3326221)) (node (node (lf 51131384569883) (lf 954848888546983964) (lf 51131384569883) (lf 51131384569883)) (node (lf 114362498449544) (lf 129751768203276) (lf 114362498449544) (lf 114362498449544)) (lf 16175194287) (lf 3293509))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 1117009263874179112) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 107764085456946) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934)) (node (node (lf 13892706439) (lf 7084234350616960499728) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 9150539925943575281722) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 8117414170323392626744) (lf 51133398229021) (lf 51133398229021)) (lf 1056891)) (node (node (lf 12282159251) (lf 981868287690604568) (lf 12282159251) (lf 12282159251)) (node (lf 1441187618913452064) (lf 7453115184498247565320) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 13282196226605860044900) (lf 115462680232016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522841)) (node (node (lf 121506840682645) (lf 8855274910680699322396) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173196812426) (lf 8707745985290935238668) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13577380161132188991568) (lf 3408207))) (node (node (node (lf 9739988966106397196292) (lf 878307490923020316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9150422825756193669166) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 127555697705016) (lf 64327672045589) (lf 64327672045589)) (lf 9445854497302812360888)) (node (node (lf 114908697043081) (lf 981863889644093456) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 9150512907644345892928) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248788689) (lf 8707854095871248138296) (lf 17248788689) (lf 17248788689)) (lf 8658067569)) (node (node (lf 84122774184073) (lf 8855274908481676066840) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 9003074085033454960744) (lf 15906726091) (lf 15906726091)) (lf 3162411)) (node (node (lf 1319067) (lf 9150512887853136592924) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 103364025614356) (lf 51132458639373) (lf 51132458639373)) (lf 16577896691) (lf 3490139))) (node (node (node (lf 11476770955) (lf 136352529055784) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 8043735274921919152174) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653250196) (lf 120959433146436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980598971)) (node (node (lf 12013723795) (lf 8043645186436697161744) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1135020364117164108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 134153036005436) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 6107144219) (lf 1134990677303197720) (lf 6107144219) (lf 6107144219)) (node (lf 14430101703) (lf 134149546344456) (lf 14430101703) (lf 14430101703)) (lf 13429788191944845590604) (lf 3506491)) (node (node (lf 1319069) (lf 1080963973643681832) (lf 1319069) (lf 1319069)) (node (lf 131405666967751) (lf 115458653700116) (lf 131405666967751) (lf 131405666967751)) (lf 66528306045013) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 126455515504774) (lf 117653516156968) (lf 126455515504774) (lf 126455515504774)) (node (lf 16174948497) (lf 120957688315946) (lf 16174948497) (lf 16174948497)) (lf 8121147447)) (node (node (lf 3154255887) (lf 1080971125838446656) (lf 3154255887) (lf 3154255887)) (node (lf 1515669) (lf 7600923351756606799930) (lf 1515669) (lf 1515669)) (node (lf 138003542139083) (lf 1933420) (lf 138003542139083) (lf 138003542139083)) (lf 139105067180253)) (node (node (lf 14295441557) (lf 702645109854011416) (lf 14295441557) (lf 14295441557)) (node (lf 16980091067) (lf 9150666041026793046100) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 8707854103567829532742) (lf 16040911047) (lf 16040911047)) (lf 3457297)) (node (node (lf 51131384569877) (lf 1116978477548240924) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 7674674273965792755724) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 3227975))) (node (node (node (lf 11208351879) (lf 13086851107) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 1117010363385823272) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 120958225186866) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872528070710259515496)) (node (node (lf 9346855575561) (lf 9150269686876188377104) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9298276008120105762874) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 7674728341350577111096) (lf 68725718556701) (lf 68725718556701)) (lf 1007727)) (node (node (lf 14429905047) (lf 783709903146827800) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865271328) (lf 8559919828922833928200) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16712016103) (lf 8707854109065387671632) (lf 16712016103) (lf 16712016103)) (lf 3473693)) (node (node (lf 8117288054694580748428) (lf 7822284264148849655836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688581) (lf 8117477196528920117260) (lf 51132458688581) (lf 51132458688581)) (lf 132507057856721) (lf 3244369))) (node (node (node (lf 10268778631) (lf 107214866432040) (lf 10268778631) (lf 10268778631)) (node (lf 96218744414351) (lf 9150449847353957941294) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 108864268189756) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410180968632)) (node (node (lf 936836693155233932) (lf 783705505100316688) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279021593) (lf 9150539929242110165056) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671584) (lf 107764756545596) (lf 17181671584) (lf 17181671584)) (lf 8657969217)) (node (node (lf 101715631349909) (lf 7600923333064909127704) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042086981) (lf 134149546344456) (lf 55531042086981) (lf 55531042086981)) (lf 16846250187) (lf 3326251)) (node (node (lf 1269903) (lf 9298239962830412316700) (lf 1269903) (lf 1269903)) (node (lf 100344237589254090412032012) (lf 120956211920916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275) (lf 3162467))) (node (node (node (lf 11476885643) (lf 878307492130979886) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 9298239972726016966702) (lf 12550824083) (lf 12550824083)) (node (lf 1540295949585891350) (lf 1622086) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16846250171)) (node (node (lf 14161436819) (lf 927820693310636048) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 1117009263874179148) (lf 138001260044443) (lf 138001260044443)) (node (lf 133056612319426) (lf 8707773037675025088580) (lf 133056612319426) (lf 133056612319426)) (lf 3293443)) (node (node (lf 10537361547) (lf 8855392002071987912728) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 81373255860236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980517101) (lf 3350935)) (node (node (lf 12953329809) (lf 102259682132008) (lf 12953329809) (lf 12953329809)) (node (lf 1071971074416656526) (lf 97867675353126) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13724936101522781798484) (lf 3441009)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 138546787221544) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 103365502009386) (lf 50033618214931) (lf 50033618214931)) (lf 16712130791)) (node (node (lf 5301985295) (lf 117660831105100) (lf 5301985295) (lf 5301985295)) (node (lf 2007229) (lf 9298023806540972556346) (lf 2007229) (lf 2007229)) (node (lf 1126020867820241050) (lf 129757942218856) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 139104664527069)) (node (node (lf 1677910035) (lf 9297861658262689251352) (lf 1677910035) (lf 1677910035)) (node (lf 12953559197) (lf 9298276025712291807322) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 8117513259410799607882) (lf 15503777959) (lf 15503777959)) (lf 3195157)) (node (node (lf 85837127663781805736280084) (lf 7822203199355556839452) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291179273090748661770) (lf 7453331359479384997900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856946281) (lf 3195211))) (node (node (node (lf 13356032135) (lf 878307490117713936) (lf 13356032135) (lf 13356032135)) (node (lf 1548459) (lf 1135026961187029032) (lf 1548459) (lf 1548459)) (node (lf 51132995625029) (lf 103366441533496) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710259417144)) (node (node (lf 10035172900632860393480) (lf 7084252365015470014480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685179542) (lf 981890277923455040) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 7674755362948341383224) (lf 14832853149) (lf 14832853149)) (lf 2105591)) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441906336) (lf 8117233999950018412552) (lf 140750441906336) (lf 140750441906336)) (node (lf 7449976939) (lf 134154512400466) (lf 7449976939) (lf 7449976939)) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 9298023790048298139676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688525) (lf 120955675049996) (lf 51132458688525) (lf 51132458688525)) (lf 1085498367919587536) (lf 3359063))) (node (node (node (lf 1812045835) (lf 13086851112) (lf 1812045835) (lf 1812045835)) (node (lf 130853629149350) (lf 963865983540887598) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470319253) (lf 1540156) (lf 134704470319253) (lf 134704470319253)) (lf 8389615707)) (node (node (lf 1812111379) (lf 9297942718657935556624) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719513) (lf 8855419045659984740416) (lf 106115288719513) (lf 106115288719513)) (node (lf 942181) (lf 111063291478076) (lf 942181) (lf 942181)) (lf 17249050817)) (node (node (lf 720660063086346376) (lf 9150449835259330035736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940565910645915652) (lf 7453367386077380771848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1941613) (lf 3227955)) (node (node (lf 2214830097) (lf 954858784151683112) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 101165002326036) (lf 44535523139655) (lf 44535523139655)) (lf 16309182643) (lf 3309923))) (node (node (node (lf 1155085) (lf 107214598144054) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322962) (lf 864791189114060854) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116066455) (lf 129755928952906) (lf 135804116066455) (lf 135804116066455)) (lf 70926889558077)) (node (node (lf 83418980732527781374738436) (lf 9150512881256066826256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486385306) (lf 1117024657037197388) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852630117) (lf 120959433146436) (lf 7852630117) (lf 7852630117)) (lf 3227913)) (node (node (lf 14698111123) (lf 9150666008041444212760) (lf 14698111123) (lf 14698111123)) (node (lf 15638077639) (lf 103363488743436) (lf 15638077639) (lf 15638077639)) (lf 7584211047) (lf 3473729)) (node (node (lf 352291) (lf 1116994970222805032) (lf 352291) (lf 352291)) (node (lf 62127843434573) (lf 114360350015526) (lf 62127843434573) (lf 62127843434573)) (lf 16712114419) (lf 3539313))))) (node (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 963875879145439272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712335) (lf 101166210285606) (lf 1712335) (lf 1712335)) (lf 16712114389)) (node (node (lf 9887797112474035109892) (lf 105558217064483) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443220147) (lf 1116992771199696950) (lf 16443220147) (lf 16443220147)) (node (lf 1108003719927611542) (lf 129756331606096) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672658419804)) (node (node (lf 86321931657363) (lf 9298122862643030704144) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570860061) (lf 9150539936938691559502) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 8707908145663846449220) (lf 7047274535) (lf 7047274535)) (lf 3244301)) (node (node (lf 1286173) (lf 864776894657396764) (lf 1286173) (lf 1286173)) (node (lf 15637979273) (lf 1146892) (lf 15637979273) (lf 15637979273)) (lf 16175194347) (lf 3195205))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064743432) (lf 1135020364117164072) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 118211795902611) (lf 134151828045866) (lf 118211795902611) (lf 118211795902611)) (lf 16577781975)) (node (node (lf 11745222795) (lf 1117009268907638868) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 1116994970222952506) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605909) (lf 127555295051826) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513899808129212)) (node (node (lf 10268893319) (lf 83567984312344) (lf 10268893319) (lf 10268893319)) (node (lf 2072765) (lf 6936606350433440595976) (lf 2072765) (lf 2072765)) (node (lf 66528037642341) (lf 129755928952906) (lf 66528037642341) (lf 66528037642341)) (lf 3424537)) (node (node (lf 121506572230805) (lf 9150404801462079504412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212802) (lf 7674728317161321299980) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577312605488510992464) (lf 3457357))) (node (node (node (lf 13745036271621) (lf 83567984533528) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941693) (lf 7822239238048180518958) (lf 1941693) (lf 1941693)) (node (lf 64327135158293) (lf 115461069619256) (lf 64327135158293) (lf 64327135158293)) (lf 136905641238713)) (node (node (lf 10035389081661512712200) (lf 79169937801232) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023607) (lf 7896134310629814681664) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 127555697705016) (lf 16980353181) (lf 16980353181)) (lf 140754267586798)) (node (node (lf 10330428896601853558792) (lf 7084387477402337886232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 97865662087176) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 129757942218856) (lf 7181262891) (lf 7181262891)) (lf 3375401)) (node (node (lf 221199) (lf 1080949679992700956) (lf 221199) (lf 221199)) (node (lf 59929625501773) (lf 91269397528596) (lf 59929625501773) (lf 59929625501773)) (lf 7852679251) (lf 3391835))) (node (node (node (lf 80396297311661228071944203) (lf 131954482479144) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 63225878470707) (lf 9150512897748741242926) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098999269653364932) (lf 111063828348996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599027)) (node (node (lf 10403094675) (lf 7600923328666862616592) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 9298276011418640646208) (lf 136902151184537) (lf 136902151184537)) (node (lf 106994141370981130044981282) (lf 120958896275516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248952513)) (node (node (lf 1269787) (lf 981868287690899480) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 115457848393736) (lf 47834057990151) (lf 47834057990151)) (lf 13429788193594314408036) (lf 3506487)) (node (node (lf 10805813401) (lf 100060658843688) (lf 10805813401) (lf 10805813401)) (node (lf 114912858300615) (lf 8707745989688981749780) (lf 114912858300615) (lf 114912858300615)) (lf 68727329415253) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 1135012667535654952) (lf 127005875298439) (lf 127005875298439)) (node (lf 1974481) (lf 103365502009386) (lf 1974481) (lf 1974481)) (lf 8121147507)) (node (node (lf 85771571798154) (lf 954870336271843392) (lf 85771571798154) (lf 85771571798154)) (node (lf 1548473) (lf 9150539923744552026166) (lf 1548473) (lf 1548473)) (node (lf 12765696388745191309338) (lf 134154512400466) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 114852675792886373586534460)) (node (node (lf 117108525670547) (lf 6420169582758764707864) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559227) (lf 9298276019115222040654) (lf 12953559227) (lf 12953559227)) (node (lf 16577798375) (lf 115462009143366) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 33537319477269) (lf 963856087935942684) (lf 33537319477269) (lf 33537319477269)) (node (lf 127556637982856) (lf 134149814779916) (lf 127556637982856) (lf 127556637982856)) (lf 16040943823) (lf 3342661))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 12550791339) (lf 1135023662652096552) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 111062620389426) (lf 133605092909203) (lf 133605092909203)) (lf 2039929)) (node (node (lf 13892968591) (lf 684626313297985552) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 9298113878533520130106) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 8707709980683172020280) (lf 68725718605853) (lf 68725718605853)) (lf 1056887)) (node (node (lf 14429642899) (lf 1080947480969150488) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865304120) (lf 7674476113383164837896) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 13282196222757368004648) (lf 127557308317776) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375389)) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535388921925) (lf 108861046964236) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107241) (lf 3457359))) (node (node (node (lf 9740061028098481635332) (lf 85767007526940) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1360112928808026126) (lf 864786791067549742) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135043605) (lf 129754720993336) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284664)) (node (node (lf 114909770817677) (lf 1080943082922639376) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953443865) (lf 9298086860234290741312) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832771233) (lf 9003002001051137835064) (lf 14832771233) (lf 14832771233)) (lf 8658067521)) (node (node (lf 101715094462613) (lf 9150422813661565763608) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 1114120) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3244331)) (node (node (lf 1319063) (lf 8855392004271011168284) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 107762072190996) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147) (lf 3539291))) (node (node (node (lf 13624254603) (lf 138551552344104) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 8855392014166615818286) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 16846315739)) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 963886874261880908) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990891) (lf 8707854098070271393852) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 3959644179) (lf 8855364980474223640600) (lf 3959644179) (lf 3959644179)) (node (lf 13893165191) (lf 81373255860236) (lf 13893165191) (lf 13893165191)) (lf 13429788193594314358860) (lf 3178813)) (node (node (lf 10805780625) (lf 1116992771199516712) (lf 10805780625) (lf 10805780625)) (node (lf 113813078204559) (lf 127553281785876) (lf 113813078204559) (lf 113813078204559)) (lf 112434676557187077582389332) (lf 3285391)))) (node (node (node (node (lf 106662426919046) (lf 3219847) (lf 106662426919046) (lf 106662426919046)) (node (lf 126456052375686) (lf 119852807847976) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728595) (lf 127554758180906) (lf 1728595) (lf 1728595)) (lf 7986896983)) (node (node (lf 5301739535) (lf 1116999922857476160) (lf 5301739535) (lf 5301739535)) (node (lf 2007225) (lf 7822284280641524072506) (lf 2007225) (lf 2007225)) (node (lf 121510733373595) (lf 1998964) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719085)) (node (node (lf 14295474325) (lf 7822122132363240767512) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 9298239993616737894484) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 7748569370736682729546) (lf 16040911015) (lf 16040911015)) (lf 3490065)) (node (node (lf 51131384569869) (lf 1134992876326158364) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081294923) (lf 101164465455116) (lf 50033081294923) (lf 50033081294923)) (lf 16040714415) (lf 3260743))) (node (node (node (lf 13355835527) (lf 113262784528419) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 1135024762163740712) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 127555295051826) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 113643749955258445950943288)) (node (node (lf 44531361898509) (lf 9297843639466133225488) (lf 44531361898509) (lf 44531361898509)) (node (lf 828762948696850582) (lf 927847081589702720) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718491165) (lf 107764488110136) (lf 68725718491165) (lf 68725718491165)) (lf 974959)) (node (node (lf 7896026202252887867526) (lf 7822203197156533583896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115490054304) (lf 8707493781512778776584) (lf 106115490054304) (lf 106115490054304)) (node (lf 16712081641) (lf 120960372670546) (lf 16712081641) (lf 16712081641)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 8043645193033766928412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59928551710789) (lf 8707773006888699510796) (lf 59928551710789) (lf 59928551710789)) (lf 141303419347153) (lf 3162451))) (node (node (node (lf 10268844169) (lf 107215269134376) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971431) (lf 9298023799943902789678) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785941) (lf 111063291478076) (lf 121510330785941) (lf 121510330785941)) (lf 2056315)) (node (node (lf 936836693155233928) (lf 7822203192758487072784) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526455) (lf 9298113881832055013440) (lf 12953526455) (lf 12953526455)) (node (lf 140752254009504) (lf 8117450201319434911804) (lf 140752254009504) (lf 140752254009504)) (lf 17249050873)) (node (node (lf 101715094446217) (lf 7822284261949826400280) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565911115702338) (lf 101164197019656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16846250155) (lf 3359023)) (node (node (lf 1237135) (lf 9298275991627431346204) (lf 1237135) (lf 1237135)) (node (lf 100344827939109294114947084) (lf 127553281785876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243) (lf 3195235))) (node (node (node (lf 13624369291) (lf 927848737299611694) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 9298276001523035996206) (lf 16308986035) (lf 16308986035)) (node (lf 1540295949585793046) (lf 114362765934666) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 954842291477512208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846779546229620890) (lf 1135023662652096588) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 12550643867) (lf 9150539907251877609496) (lf 12550643867) (lf 12550643867)) (node (lf 14027382981) (lf 8707529812508821061644) (lf 14027382981) (lf 14027382981)) (lf 138554573168874) (lf 3375425)) (node (node (lf 1319057) (lf 927843783054671912) (lf 1319057) (lf 1319057)) (node (lf 1071971074416623758) (lf 101166210285606) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13724936103172250566740) (lf 3457393)))) (node (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 954876376337989672) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 107763548586026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130775)) (node (node (lf 9731956875) (lf 131954482479180) (lf 9731956875) (lf 9731956875)) (node (lf 2007189) (lf 927843783054819386) (lf 2007189) (lf 2007189)) (node (lf 1126020867820175514) (lf 134155988795496) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 139104664395965)) (node (node (lf 3691192343) (lf 783709901133512728) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 9298276037806919712880) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 8560235117180634153034) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 8855220867485170778140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233316286277107722) (lf 103363488743436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 62129856946257) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 107212048007184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400973) (lf 1117024657037197352) (lf 1400973) (lf 1400973)) (node (lf 64327672045651) (lf 107764488110136) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710125199416)) (node (node (lf 82209907356971112272592904) (lf 702640711807500304) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107986125593821334) (lf 1080969471202000960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 111063023042616) (lf 139103053766869) (lf 139103053766869)) (lf 2105583)) (node (node (lf 31337759285257) (lf 819738700165857304) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441873568) (lf 93467615510536) (lf 140750441873568) (lf 140750441873568)) (node (lf 7315742795) (lf 8707854110164899299410) (lf 7315742795) (lf 7315742795)) (lf 3473695)) (node (node (lf 270363) (lf 927827290380402716) (lf 270363) (lf 270363)) (node (lf 59928551710733) (lf 129751768203276) (lf 59928551710733) (lf 59928551710733)) (lf 1153054011731837136) (lf 3408215))) (node (node (node (lf 2885787659) (lf 113262784528424) (lf 2885787659) (lf 2885787659)) (node (lf 130853629149326) (lf 1080959575597350958) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206597) (lf 120958896275516) (lf 134705007206597) (lf 134705007206597)) (lf 8389615675)) (node (node (lf 3422724115) (lf 7084387473004291375120) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 9150566950839874437184) (lf 136901614297241) (lf 136901614297241)) (node (lf 827427) (lf 8117477222917199183932) (lf 827427) (lf 827427)) (lf 17249018097)) (node (node (lf 828750302635278484) (lf 9298023787849274884120) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681115943859833552900) (lf 8117450172732132589576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930667) (lf 3309875)) (node (node (lf 4362346525) (lf 1080959575597105192) (lf 4362346525) (lf 4362346525)) (node (lf 12322785372643846045710) (lf 8560117993903508357140) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 9224480056519836713138) (lf 3342691))) (node (node (node (lf 15944059559947) (lf 927848737836482614) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515699) (lf 7822284278442500816950) (lf 1515699) (lf 1515699)) (node (lf 135254360342726) (lf 134153975529546) (lf 135254360342726) (lf 135254360342726)) (lf 68727329366109)) (node (node (lf 10182981046451145187346) (lf 8043735258429244735504) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1126002723126591642) (lf 1135039055815114828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 127556503011396) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 12550627467) (lf 9298239960631389061144) (lf 12550627467) (lf 12550627467)) (node (lf 14027382921) (lf 107761535320076) (lf 14027382921) (lf 14027382921)) (lf 7584211023) (lf 3506497)) (node (node (lf 417827) (lf 1135009369000722472) (lf 417827) (lf 417827)) (node (lf 44535523155985) (lf 115459861659686) (lf 44535523155985) (lf 44535523155985)) (lf 16980549875) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p26660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb221bc351086d39c61a68e709cd70b7c7354e978b1a170274ac03504291c9e40787269d27084410b851704bd3a466b382170a260e3a747c25b0156028c02c4e8d80460d72745c1031c060d723a4c80f0e911f0e3e987c28ecb203c3b24e89806a0762743cc4f0d023142742c58d0b753a0e11782f69d03012c5a44e7f8be60d7473ec78d100939ee06f8e408e8f376c3a34e798e42201273bc0351cde085273ac1f302c539ce018803d071d0966363825903b139c601e851d06e939be05580a7002d0d761a1835c9cdb13b400782149cd71884734c1290575399e26184d49ccb2f5462f81911711355e0bf8d5697db2fb4223844317c92fb65f6844f19f510d61a884349cc704ac72b4e6183be0c0c72fc16b03391efe0b58bc708321f143e38827103a1cbc3df819d038211d239cc7830e712f1e0b8866516f310642464b5b8cda0be259ecbc718122c9e0c88b7893cb16242c384f4927b04a415b480d901e2032490c93d13ca2494163892093cb0b4c16689e4927b0b5416582d112792c865938b3d032a065c5904b3d967a06445994b3b8a2614e2593cb3b164e064c5ad4e418686008c0808e0306b910d62ee8434928739044a14e5d86a20d2c2354e5b82ea022c0d94e598db215d43514e578c4e0dc42424e559ace38dc729c627090939466398bdb088a323a727c1f302bd10d607a843487cf0e3c1c983e706e939364b580831169392e1a7855909e93926276800f042d391e0f986db09a9391601880589c8707cc26a47558eea1d52720ce41059e0b144f74e41941a0b245404943928624c4161895c9c7f03ac21b4e3d801e016271dc1191c73003402c4e378062085a71ac51b0a2e1b1a719c22f05f109ae0ff826a82b7079c0ad4e3186a203ac21a4e2f8cda0bea553cac113920c0c5534dc18db23702716c351086938ae2b984f49c53144c1094e2783e235ee18f833a8eaf35ec3ab4e25812a094a711c66d05f938860bb81b89c3f07a404680d49c3b07ac19b4e1b84ba16462ca859109e90d661a183589c2f07f402f822c9783103c37284d8976b1ba419f4bab976a385c5d583b71781385e5da8e17076a2eb270cc4fb06b9385e1dd8bb5976e2ed41e58ba49c2b1d343814e13969202ec5bd4e118d821aec3294e0f8256120a682c3bd07723412706c1cd03a60572705c1fd00ca08b2704c4ff06bd1e363e8878c9c0f07340e981628e431f443904e0585aa17ca701c78f0e471dd43914d678a3a359a700c6e903f20cea6ffc6e91bfb07e419e4dfb8b0202541284df98d9a19742b284ab0d1616a46fbc81b103a1fca6fac6dd067937ce36783308d57023404586ab006a005a6f8c343078613fc1ad4db189fa36c26f7c0d90e3533c60fb8cf082cb1ba40b24ded8c8619243634deb80ca08aa3adc23104660eb206cc8150eb5034e06c81d101a505960fc84d882c305840e781649bd303d421c4de7803a0d6a6f2c34d006e02bc1ba42ad855a359a6f1c0171ada09ec15d4de180de0ea26efc17902ea0ea26eec7771bb7209c3ab4731903a1cc26ecc12b02c5375e2d58d1b9af61eaa67cc6690cce13d2678c0a301ad31de03783aa9777321c1db8c76974f2eec67c8ba719e12eee68d83b9076e2eea68dcd1b079e2ec26eac555074e19bc27a4dd38c8e14e26e8c1c70185373e0b6848e974f0efc1db8ba69b9b16042d54dcb8b02080c1294d7f815e35fa6e4c06f0759371e19486a89b8b080c2c0825303920aaa6e1c66502e20bba6e0c5870d8d36fe26284d4837b14d432541bb837607340de4dad89ce36b42b64dbd889e037c0814dbb859e0b2453e481783de058a37dc8170df536e62c685be9b6f07dc374865588221362328c6550d7a19426dac7bd104e1c926d9c6ed0f0936c6340856c9b5f139c6d6c7e7102a1f522b4c53f0ad136ae5cb83b9197d36a62a085688e3f079c0af46f38f161bcc38f81029b4f0d6c2b68da58f121fa640387e89b471a042fa4da18de6200c2fa4d9f8c5604d415d479b8f3620543c24d9d82a605340ec4d9b8a02008c227835e9b3316cc2d786c69b2f111c07081029b2b18ac09a84829b271fbc38f4d918c8219143634d8f8242184c0a4863d1b1b1cac3e988109b17162c2df4d898b1a09826c3c66b093936161a78d848b870abc2b7c039042d15ae2b784db0ad516f62de86bf0b8536162ac80790755360e33a82f881cb039c07281d89b031d6c40a87fe9aff165c1fa4d518b2e0fe2355c1a50356022c0ec80e51aa11aa635486bb0d5535460478017034a06ac6a847998fa21e626bec6b90b5620946bdc8270fe11e4640a879a8ddb1bb43c847a78ff21e9a232c34b08c91d3640a874c8f3b1e4c3ce4d79877631b23dcc6f30f711f8e28283688de31bc43f147938de21e4a6bbc6f70ea535d63cd88150fcd35ce36685aa8f432df41238b8c88cb11941b046f78dee1e823a2c8150e8935c63ae874f900e1d3a38ac7f90e2935be0978133002d35b6098812d002d35ae0938125002d35a604a80c49acf00f410b4d6583d60cf26b1c23104bd35860e781d30371357e0f3812902c532e665c8cc1079e32ca65cc3bf077232e26aec3cf19a5356e0d381ad03b135666ac8ba3079a33ba6acc3cf07962e826abc6bb046a0bf26aac17705f5354e63185a118c1354601c81d89a9f353c5df83cd1a85353e1e783cb1779) (q (ReplayFast.packedGroup 6 0x2bc1fb4f9f82463e7a178c2f10ed71dac3bc4f899f120d6a77cc6651df13efe0f28dfb0daa376c3bb83349f7b077436680831e8137460ee87170e6e37427ddc7a70f951d9e091861903961d9c1544fb981560824130410b8216005a7b2cf6501853ede21184829f6b1c0439381409f67101c6434fa38b2e3e8a7d8c1d7057d3ebe37484d49f5b1ba46df4fab8cba1a2a3b6c76d03393ea636086250c5638c424e4e21862e3882087c173021e06d27d3c13509093e96737826089370d441a7849a9f4702bc1304fa182ee06da7cfc61905513e760be81d89f3701040624f999d5e03127cbc0c51d46067277ecefd033d1db639b876c9dff05ac32f8eff033d3e5609589209f2705b42464f918de21f5237bc3e307c2141437b839e8e0b1e4c3824f8f82de0bba755c0af1d553e360428f8b8e1a1e3a3a9c22d004e002600487529f1314bc37887868487090c6dc4f3583da3cd27c3c675046e0bf27c2ce0900b119560fb86db0ca93e0e393877b06693e060fb8bc09eff05e425e81b897772eec6344f7d86de0fda7bdc0fb03353de616e8e009eef012c0624f758666067c7b9c7370efd3dc604b80c29e8315947a04ee98db63ba27b7c1d109b13db636c85751b713dae3618f069d8f1b6c7634f3782d63cda7b4c17302ea005a7b3c12b09093cde1838f369beb07d46fa4f658e2a1cf23d6c7c70f593d8e0b9810f036d3d861b183e29ebf1af436086a69ebb1c343f64f5b8db619b43534f5997122dfc1da8b809eaf0ee463846238c461b1a7aac3970b0a0f827a9c67105f6175e2eb86c69ea31b9c19e4f4f8d7e098279cc1771e713d361ce86f78dee1cfa7a5c021010d3d267a483cd077a319a7a4cc6d077231ea7a3c67505f93d1636084829e8719ac25d86a69e8302542c08dbc9e7f0c2436783329e7b02540614f3b845237ea79cc22f1e0e1b0c17e4f378cbe0bc279ac6e509ad3cce3678f3186663cbe3458f2d90061de2795c107002d3ca604881c70b593c1636a8f049e4f071c7874f2589761352791c665072e123a790c3311e3f1cac0a44f1d9ada0af278dc67709413c6607d81449e2f022400b4f15824611da789c1ef01a13b062bf8ec09e230254787c3331d96030a786c0a101ad3c2e2c08f049e13028c783c22f04bd3c167688f038ffa16a2780c5650d9a12dc0b6865d072e1a2c76d848e9dff1a2c77ec73910453bee0b8866505e13be60b8848e9def028c70f4ef583a2075c0ae4ef382520af2778c031042937466e8819e9ddf144c10a4eed9d960cca775c12102913ba60f684c709ad3b9e0f684d89dcb0fec0b24ee382f2127a770c57f07c13b7e0b684af1dbb19742474edb8eea208276cc1830cee127a76bc0fb03393b5636284849da7050c39687ce8b5b0bc4114825e8b4f16b435885a69da3077c767c6d506653b3634586b50b513b2e38b877e9d93028c12f4ec7898e3ad2762c0a31d593b0e094815e9d83025c1f04ebf8fee16aa75ec3c316fd1ff63c087fc9d7707dc26a4eb988223ade0fb84d88e571cac3bf4eb583da1352759c16d0cba2de2758c57f0b553abe3d5870e9d5b163412f4eab8b2e097a754c58504a53a9e2898e369ca32fb47284ea5818a369c2d54ea38e2a1cd2750c65d09193a7e0eb81628eab1d543a04e7f8242051270cc1eb067d3826016802f03b137ae004873e9bcf144429c4dd583e20cfa6e0c1cb0fb936f606185a91b4f1c643fe4d6980160162682c5011cfd250e2c585b892430db424248318cba373a417c097018920b62c6825c90571a2427e868a8f7f12a43df43e7869e0f9a414c3431b4d209e1df8d04903b007470c481b8cd2370240ac9211285203e1a18e08900f0d0c6f347f98a8e37aa3f1c6e70b7d1d6e1a7875a8fa70d143f147d1869e37523e6c0231b7906f630e81bc845b07f4116422b83fa08aa3c1c1e51ad10dae1a2836a840f07ec103439d868e0e72136c1ff04d90d6e1a1835a86af0d0c1ab435f86860d7a20fc349083d0da61a283688e771e0c39d47818f061e02396c7830e591c663c1871883971f4c0e547378fa61cda3d4c7d30f511ec63e987b08eeb1f4c3e647178fa61c5a395c7d30e551dce3ba87728e1b1dd438646ff8eea1bfa3b0c7750ec100263e880088e171f4438540678ff2019a3fbc7f90fed1ebe3fc87ae8e971fe43a547c1901e1f02401c81d10351f1e40e87c68ed720743b547d9904e1f6237ac8270de91f1641387c48f7b209c3de47ab904e1eaa3b4c8270ed11d8e41387628fdf1fbc40147718fde1dc23dac8070f691e7e403879e8e0f201c3834743902a1d0a375c8150dd51ede40a87b68d7320b435c482590621ae23efc8290d711f7641786b88fb720ac35c47d9904a1ae2273c7db09cd1f5e3ec84e68fab1f5c27347438faa139a3a0c7df09cd1cfe3ee84e683971d040e5473d8e7e072a39dc74303951c0639e81ca8deb1cec0e540678e02019a004c6f500111bbe37780088dd71bac0044e9d88c23a621cfc347073d10861a484209d3707e45da4e3f86a238fa713c2e11c4d0ab628e82ac9c17151c7054ddf869e377a6f0c34f1bc137a62ee8de89b930d3c6e44d9b8686366a6dfc1ed1b7d31de1a78c7686c30d3c1b04e9986960d821d4c34f07510e9e1a783a688630d44218443986a210e2219c35108650dd61a6837487570d3c1d543ad869e) (ReplayFast.packedGroup 6 0x1854166863ca21b03c40ec4d8d9b1a052265cccb917322e441db8b92999f1a143408cce96c719ec3ec4b3796c62d941dc8b3696c70edc5b1510b876e203a884c40702c9441e09a82bca20b077c1848df2837f1f1c3bc41a382da3bf47d541a1834206fc0d1414b89463eba0a3c14b0382051a881c1c5033937967388de504b5440650582c713d93c863698f20a1ff0b544ad50fd925e282c16289eca1f7060c17f50f9807a0852846c331211a1dea87bc6bf0d8a194a87ac031005e0afa879ce73042d43c61db8806a1df0efc1f050ed8eca3f7a875c1f309b133c62088cf09e43078c79050e9880e1362330c661073d439e0eb80d0a1cb03cc21c50e38d7e1b1432550e18c2a18f23fac80d0fe9437e12b8598973b2e741db8b9a97470ee45d150dd87d231da86dc023089e172468250d98b92037c13650d78206001404350af81be42ba86ac17301ed429e1a490a6a12b111c84a50d38aa20eb26f1c4f31bc520a627f8828a08f13e482345ef89fa17ba855c0232155368e27e8da29f7b100c7de4f0b8daa3c2a788c1e51e21423e010908ea1170084845505d89fe41727aac09d1ea93ce618b8f389e4705c47914f3d83ca3cf2759c4a91d6541f62c5907c9c470c1c7114f3f83be3cfa7bfc1ed1efd400e0f98dd8903b1b6c7334343868620723fcc1fd0ff1371616586151b89117622e90029efb10247be4e278dba389a868c05f0a8208aa867c49107593e9e3158fa68643143428786c683d707ac19050cd845e41fa865c4bd1e69033e00880cf035e023a864c1ed09a500de01b81d8a18f2d3c05d8b86a18b078c0a250c3869a147467c48a983be07940f188a899a7334c1e583b719bd334e66b83bb19a543062c784f4a17f025c200857f07c53ebe0fc8faea17b01dc24b83aca1771b5c325433f8dc60cfa85cc1f7082a035285bc6070ca116b60b381d50b5942d6172815ea1670ec41ee8aeaa163114c74c50af8b9209aa856c2dd02bd41163de880889c7122c2719044a157111484750a98df61c72578c43d076a2bc2853c0e30b961d0239cc739104917be33f85eea14b0f7484b435f86be3e2e7c580869f2f07747cb50a39f160d6a850c7250291427e20e83670dd542761768e0a8de71bcc1ac509b901a1f6a84cc71b0205425e015850b06d142562e38e791b2d424e3e08700a1230b546c74da19b421e2a847c3b906bd41a62778438813741a43c740998132026c375508d901a18f2845c3cd06bd42260808e799cf217d2843c0e10b8e37aa842c6d50afe07942009083866a3afe75f877ca1033cb434447e58fde1f926f4c3511bd13dd62a683a69e4f12dc201808303ba1b341848f271ee941fe33b818305f93d661848307128d3cc6367865d1e613d267a48f58867f07c4173833ea0fb10241fb4e2f862a38ba83dc6df0ca537be06f85c9020237bc136504580c20ef482244e389c61082384cd930e1141e636285b895e3122c57850778a9a0eaa83ac4e9042941ce2ac83aca0e301841df8084a0d7018429f906aa0df141401483689b47368c0c888050e42365a836c5050a5d41ae1df839ca0d31c8c0804fd18c563f42833c37500660e4a832c23502fe0bda831c6d30662415c31c50619e7e1bd43bb505f83be3dd282ec3b70a7e15b282dc00504d941663698639066a415e3c08812a0ab1fbc3f5474184da1d843a0476f81b21dba829c6d3066929e64d28a7d060629e2828c0df004604046f7826a80cf019c39e504f8dd61c6a826c011011d412e2a0856d060e382a6d1c4470b8e368a824c47706c60fda6dec5651b79411e31985f2a08b122c1cf504380ca151c1ee839c8f3b1e741ce47998ba238b239fc7990e7d1e5e6d08796a08313a42bb503f8c1640f62778576a07704847e790399b1a051281bc2c3151d40d634e860aa06712442184e7b889e39ea818c029009d40be1ed87d2a05b156403c823a9f233e44297502b92d6409e8138a86a0531f0c23b5027858a0b3456050258a6e192a811c3a7075213a40058218a04310ec74c501f8016023a80ecf730339406e2488dc8a03301942a3839ea02f1744305501588be3a62809c0f50bba09f2808c54d0aed403e6b8826c9c0b172406f900f04d61d7c06c87210ffe3814080500f85920b2c806c1011cf217ca805c05f010d40261768e178a82385a803c50500520daa20fc5cb01c6107a802c5c90be5400e2e88e3ea00300c41084fff8b0216a27fec65f0fb13fee36a8f0f83ca3c3a7fcc781104934761a8888b111a2244449888f08320e5c2528d1c8baf176c2eb4ff78cbe1a2a6b1c0171cde358a7fac1f302563fce26a86bd09093fc626c81d107e93e6e2908f9b071d3fbe095815c9fdb1af436285ba9fd7184c09084769fd307c419b4fe7830619dc24e4fe58dc2193a050c09f0142005a7f1c4c51fc31b8475a4ecb9d960cd2711c16b0cbe0bba19ec3191c450c86190833c9fbf186409182aa9fbb048430984749fb712dc77f4fd98aca249a7ebc1f517693bfe1838efe9fab35b400b827105753f4e6b784849757115425048279756209c6a78cf29d6314ac7584fd1826a121a7e7c6130c7103ce07980ef03b13d5e6938f57177d3f3608b81b29beb0c7c6fa4fcb82ee0c4c0d94fc983da13142694fc78d9e19742558f309efb02b42c58f7c9f8b05dc17e4fc38ce219d427a4fc18b2e))) (q (q (ReplayFast.packedGroup 6 0xc9c35452398d861aec2df52378a6233e2781c1f3020b1b8426c40ff8daa3c0c1974003820a000c07f4ded89d2152c6f685388b470e5c2bf86cd0aca12ac32e85a30ff61dd43d8848f246b071c1f05233860a2612918c193032e2f32917c31b1bfd2a564d98a95060e2b3a916c987141e0c1c4f95229860a27526d1c01f1b45487e11a921ea1bf154c86f51f3836247ca699c1e11a6544563359114a27b189489e4e6783e6399a903c6e11d711abe31286ae9aab19c46aa51078c56441a87cc51d21f143762a890dc9f3716847cd509f868a427a3a0c1ff0e8134761a78d1c9e83100c7a04bb7a40e48a45db8ac0a4530b0c1688a86976f0b2c53e4977859e0b444bb4ba787920ec45c94ba5974e2edc1e183c907622e928ffd1ff245a48a4560522d85a20b544a9522b83ee135a914c2cf12d5489e9138988954b2afc5528303138d489e4fa8303140133d62a883a6976f2edc1d983c519e92ede5d683af176d48960a881d8a447074c24e522194962944181899ca43f05fc8da521da43a2f6c2248bcea43b11342258c729a0b1724682521b864e396290cc2c713d5485e0ef91dea42b09fc15f5213853e0582908c5170425483e11791b48ffb1ff48f147558a8e1d543fc520d8aa6092a8efd1df23c5482e1378b5aa203440450550df8a2e437a904c92714020b144f3510381f6440a903ca1b14020b1c4f3520587920ec45d943ed8a2a0fb42cc5203a1ce05723fec7fd23b5480676791df8ffa477a682c4491a0942562808191212947fe4938a1b05a628028fec8151891390607084451c8147ee35f8eb890db21b442982c710ad47e628b8214a3ef171c68251f598d6325c2278bd2a3e7115c8d047ef8fde47c62e385f4a3df0a640ae51ed8a56470a8f5cb4f1926087c600510193f60c0c4c94cc78d861afc35185ff13c933061818cc0980f440451f458f8b1e37248cd4b57980e331c10f8b56a3d31afc3629158a35f17748d750b3992a31d46498c8118f216848594c6787620f0c6334ebf8daa3afc7684cc182d6417a5cccb990766330281cc2cd2071479e0f182d323c5470e36991c3066947960798432a3c71b5419a51e1858e0b4c49f51df8daa16a2578cc9118d631e45788c8aa3bb31246498633192d3dee0ed8f7aa3b71b542d251d999da18cc67444738c2611ca8ebc34d06960e328eac0f508d5474e117817723a30c5c17e4edb89563b6a8e7c65d02da12bc2464ab58bfe16424ebc9d7060a0c244d749d793ae0c0c55a50e983e643a265ec3b91979473646f88f2a39712ec1f451c9897a390a8e3c1d303ae01ec6b543e98aa20fa41d344bf897e1a828e2c4bd1d693b6e36783051e463b6c7fb51c3a0ae18ea8e0c397176136360908d8d1f9d46e608b81ba9daf12d476b48dfa37222f418388dea37f15947fb51bd89861a92771c4bd1dc546ee20784d0a30b461456151b9860a0c2445d4d3383c6076c45e4d2f998634bc69951b78a9215da8dac31105f946ce8c9808ea28b1b0c35f8249048a1a8a751c6c3228a279205fcea3017d46c61b68fa6a35f03d421b51ad89761a828c6c26f231a0bea8d5c1cd09ad295e527856514ad36b629f8daca353150441451a7864a04340d9510d862209bc83240ed81da44328d2c6d30661468e18289a8a34303ac08c519f8d861afc25f86090d4946765cf8cdd077233525f3c3b917cd466e05283f2a11b1b4c8464b758032006c5ba51998aca2b02068c1e9011a0342873c1cf21cd465e57289b9060e2a628a2c3270bfe39627e9d1451fa5457e0e7915e8477092c17d823a956305b40b58ab0a32b15441d5519380d601a40ec51919c6a08626e1c2651b85463e1378e2f231b074c15d518b802204628c0c2cd230145760e7915ca2c70b4c8b1516da2da1c928c4c16d0395461e3e1877ea30b12bc55e5183863e37fa8c0c6cb03b603ec8bfc5eb207145f62618faea2f70b5c74d4d55862609dc6aa517986a21642833d067071545de1718e9aa2eb3d548b9c7b10efd45c618187bea2df0b8474d46af85b21aba215c42b0bbd45360ef83091be6415c8a6516d82da1bd28b5c40f0b7945a627584ef0b31459e18e8dfea2cb073c5e0510383b6440c198516381f6078c18484b51be6440e3bd877f0e4e1cdc8815039823e185481c476f8ede0c2a8b0c2bb057204c410a515f83ae035a8aec1d701a9456e0898160a2b3181432750a783fe429a8abc4b909a945560bb831322a709bc17d5103a20605128a8c8190d111f7e3e387dea183143429c476d896a388c183816b0ed9164e2c990c0a29f09dc17d514d8d9617ac31c4ba399c22e8c66c514b872e349a8a4c11502c1451e13982b8a28b0d441a6847ea28704d415f8d9522830d442ee84f49dab073c76a513f85b239a289ec273057544ee172864e8d5f09cc734463f8cca05c4246463b8c7e1abc31d51398c2618f289bc4f5084a365289ac1f3178144ce182865f226317ac344512f9e461eb47aa4d2f8c6634ba896c0fb0341445e88b8638a07340e431c40b180220034058512b83f22f02894c26f1b3d449e09a82be9bab0b846ea5125824611d2891c0fb0bd640ea890c1cd0939447e20c84749b6b36d40a4511d898611b2870c2c721c1446e1b18fa6a23309bc71781d3057d1bbe37d86eea22f200c40551158976127a889c39719b944463b282aaa21f) (ReplayFast.packedGroup 6 0x9fc893536588060ff4464514386e218ac8a15363941a27f41828a42a6c3164427a854f04bd4d7619281baa453090476451978a92153c7644ab3a32e48a44d68309156548a618192289e2b3e8c8ca935c9b6b18640908db51e294d7e0e886bf04bd4d766c2825ca6b71fa42b553598dc23b9a9abc5d1086d4d5603880730ab54d4e084815ea6a307dc06a534f83a2057a9a6cfa31b091d6e3ad8d7e814f029c9a5c07703b14d26147824aa68f146430f8374a68b0f14010835aa6870a7432853418dbe4af299fc49108d539ee2808e7aa62f13bc98b5137869a0dc489b533d86363fa270ec2711b3d0c7618e8e1ca677330c1e18cc8a673029404f83aaa66f0d341b8812f090610bc27a532d875e0edc6984bb997724cb299ac08b23154cce18d92f4a6634cc45f9829b19d94cc614f829d17c14cbe12690f897730ebc1dc8bb8a65b34641e28bb2a657352414e8ce892af48bc4ab53298d7a1b142e0505b85da416c1165327a1f2359c7558d9f1ce14c960908db51fd54c8e6a393219a921a0467451a98d0246a298fc61f0ca54c7636b86a30d8242ea130c0a304c1168e1fe85a29fff100c7ff531b825215ba893c62b224d4c6624891aea62f08cc70d52e3a5c639c298ac29b049541d61d6931120e94c4e2aa849507594c468398eab07514c3e03983eb07514c3624a9242a313085c714803504bd35d635782d91cd6182c150407f812e077c8f190850efe462403f40bd831202f203fc77d0fee1dfc3d887170daa079493a857f012e13dc1f080c30a7e01fc2b68d7525194c2e16291dea61305ac183819e834712bc0d1508b8892422a983c6cd1b794c162009200a60711b4867846aa01b171c070900c88fb11f41ba5301981a30a41768c3c83870c4486640c78a7e0ec42b640c18182070c06352658da21dec3be880d0fee499431e45e98bd2158434352ff83a60bea97ec6cf02da12bc82f5247812e491a97dc1e51f33025c7cc90bea5f3189413982be9af30edc6bc42f186063b440b582f0a5ef0c6c19c52f58dce0ce28a7c671229d0c8e19186dca37f1b348df52f38c0a1942933c6210ca53e0e2498430997b222c00b48499092005a65ac52b044932ce0f18f8284d7038c1354b958a9a0eb25c9c1e324cd2e466598b91172a0ebc5c94cb3997a32d41d98cb2997b0f1465e4d4d89fe13ec2808d4ca5e34ba42bb52ef89f614046a44cc5996e33142228bdca1ff0b4487f52ed92fa0b3c57152eba0e6092a902d2eb240a34641df8bb8a5d734c45df83b31a4d4ba6274853899c7336c67183dd19b94b9e276853889e313c42bb52e5864a092a971cd951acd4b867d390f9220d4b7e372858d0d8d4b7631082baa5b709c415b52d99ed206ca96bc9e50b754b561018a7ca5a7007c0c88086a5a30c1c54952cf97e234042228d3aa59b0b6477952cb9c561a8a0c0c60503014b2616192c784062fda918c5410ad93e369188b6f032a2df2384c7090201201e7c68806a58b110c8478e7d23e14b0e2e38420a5831b9c2dd52bf82f207b425e81b69f2712a47c9516d8c3e11fa6bdc2e31af505168b681448bf717ec27a45958b2a1b1a95ec9e50b81387e9228e1e850f0a1c6cf52bb8ba2116430552b98db612ec2684d878976361a95bc61f0dc6194a95ac07307554ace0f3815ca5630a2c17d4efd9dfa1a220fac1f5066d4abe0fb84d29e5b1a2479691a4a55b3cb419952ab8106417a954c2d71c014a960c18f1b086a4a92953c183254b19dc17d52a39d320e2a94cc34f2531248635f86bd124144ee172816083031b5c89d417d830205f400b4f2f9e5e0cc2936cf73066146ae36d926c9e37060c78d46738db612ec8d591148cdf19bc33984f4a54302941fb529f8d022bb294ec06f011d4a6e37084d0a533153427a52978db6134294ac00d02314a4e22b8e3ea52301bc00b528f80d201bc1fa48178dca13420b7c61f1c1d018e3a68063045a05bc375426b8b9609aa36ec6dd067101460288816a51b14fc1cf528b8dc2390a944c68109fa159a3aac1fd0ea94a1e31086c6a50b15c427a509183c2012c848507380f241ca941c1f309a517562ec85d50d8d4a06053825ea4ff144c10b47b583b607744574405880a1ed43c450b98b9e17343634ec58cba129c3434ea9821a39ba20ac09d1d51090e76286e5082a090c85c45858b0a080c712527d83e61b6c6cf8d9509aa12ec8d7527b8aea16f293cc61d0c3613d293bc6e305c6386293ac57f080216a2765c1e51d9549ce6628ccb088632da938c12903e6188473582df02be0a347f2526f83ca025c36a857f08023a92936c4c309a124861b6892103ae0fda935c53720f53b2e76580c4a4d3102c2c586e50b81499e09086130da60cd43bd87270f8220348628fdd088e18e2395c72b23c5373629a8cf89b971b5c35047578a561b4404a8dcd0eae372a932c6b70b5517e62fc90baa4c7187c24252618a021f342e48e78a173028c85c525f8dc2497620384d0a4b7146436352599896313c33f8c50a4af1b8426a5255802e39bc0188260a4a70794900525183ca0cca927cecb018549360f291c29ddb079477680bca4971744218521da43a31b464d844f17a949262959084a48f10047fd4c8d991a31bc2228bd6a48b07440ea808d234e0282921c555074d490636186bb0b7548fe2998cf8a47b1aec360864aa477)) (q (ReplayFast.packedGroup 6 0x44c08a829b0c32212c43085ad0f5b1b0435d864e8b5b0d3c1a884a105f621948b888548ac71b5c8ac42df869a0d2c1c782df25cd14f6160933310d907ae37181eb0822212c42e80131076023c284c083170d135e42e856510dd0aa636a834103ca42148f1889b106e228443f877b0efa048c30c87c10eca1fdc23b847505560aa42d585a7212e08142e5853d0ac61cfa16fc12905be39d224cc34b06a239421aac6c10d4502761aa809d0caa22621aac09d11320d540098ec7011d0d5641e809d11320d5424c84c70a1112661a5834f09ad0d5604e88990932224c1a7835106aa2e042458b8489af3d2444543559712027444c84991126090c26b889510ea20f404a84a3098e130c445884d111e100c0ee816d01863d94387871106aa376c3e28731112237ec0cf8bc7024608a41808883241621ea284c88b0106213226bc09d11321eb4284888c8937182435443d3869a0d3c9c3409d813a21340f68bc1013a21341e984c5111619e444a84f10aca223c04e884d06960d3c1a892cf03623d5a1e9c88b013a213433c83d326e622542788565013a213424d889309560d3c6958397080e22321e9c09d109a126c449888b095607b433c834d069e135c79a86bf112a13c41f885651a2a223469a83dd1a550d5608d85ac813b19e41aa84f1013a3e0441e409d86a20d3c33c835509e21eb444688191e36220c1218875013a222c25b81dd01060ffc29687350e2a030a1aac88b048621d41a6834f06a20d5418388831e36206444687ad112a3ef41e9883c9033224c44584b7048621d41cb88310f961ebc7aa83ff07fa20f47c0889486ab222c0c3801306960d3c1aa8895081e2e947c0808e8f5b0d341a7858b08160fc21aac24310ea0d341a78fbd107a0d5444683d3881a466a1aac24310ea3ef441e85810d9a12dc1a783511e02224c78d83d31105090e1fc83550f5a20cc6db888d109a226412188950afe1b345b288571106222c25b83d3a37e20647fe83d3240e225a42bcb6510660d543d68db71132090c44a83f9111a213400a800f00260d3c1a88f1b10ae224a5b2c3550f5a20cc6db8899109a028c180830711063c24117825b0d860be41378e4890af3c0465e4843a3f648a2419c65506a91eb61aa84111ded090e12183548f4f07847bb47198da2025c200857f0a563a921aad22f06a919ce362825c8b5b0d341a884808b53073419d44f389e645dc30545a38da214ac848435586aa16342d14583845e092a1efcee10f5a373a1aac3f9111a20f41a7835111160d544418f1b11260e5c1ef8583010621340f6831702ee08bc7e5828905ed0f7e1fc888d0b460d5444183df11160d441a78f1b11260e5c41e83ff00260d340478f07098a474c0eb888f0d82121c4488419081e345a2c1c34f17650f7e4458351069e3c6c4498397107a0ffc1ef8583081e2ec22c1c01326e6023a1efc07d010621340f68e2086ab168c8dd883d07f2223444585a30a1222641aa81e107bd142641e888b07fe103c2d4435589460fe44468097069a0d3c1a8865f06aa21340b583070a5a1cbc3b487c50dea3c8c08d88930b5a12843608487112204841efd13510850d5632f84a30dca0fe444683ff012e20cc24d84c51126223c1cb8f230f961f143d387af10320f7c1f086b10a12160c1aa855d0bcf103c6dc452d81064c221e9c34d06a21854309887b1fa222421aac59b06820d3c1a883d30d0e0d5422185eb0bce1d0c6908d170fc216d42968d1e8b47168c42b45a9911620f4009834f1dd219cc426808f1126020c8e0449b897a126a2d1c3f9111a20f42d487190b46225444c86cd08020d2c1a784f1111615945b08b6524ea0ee43fd8eaf8e2e03022d1c8950e32226436685a9107a0fe4446857f08020d2c1a6834f06a24e341c7888b0a424b9c2b285a30b561b8494588930fe647242518f1b100621344418d1d860e3fda38cc7190932224a38cc83d07f2223438c938d107a004c1a78e47098e222c047884d072e020c5d94719891222541fc888d0802025c1a686db1d5e3b843d98719018a07740f0884d1086131c6df8ff51a393abe00a800f00260e5c65e45a9912a20f41fc888d0802025c0208e3d0b52226424c88931d8e213444581dd072e03147578ee089330d3c1a8866b097612622d4c89507f222342bf8401069a0d3c1a886cd2722224c78d88830cbe16a49c786b9112e18343098f67112116a636685a8a72322541fc888d0d9a15fc200865d27224e3c2d4c7f7111615942d45391912a00540078013112e14ac2d18cbca71f1b341fc888d0afe0d44370816f271e224416f887b0c321ae21fcc59707f14e3e3668351069e15fc78183891116194c2b2860d24ea1fc43fb8ffd0d72220c32e8f1b11250fe61a6834f015e0fe29c6c83d1086012c42b4d379a6e33f42218d44a7170d341a89389825612029c3c58b07e14e160e684d4a3771b948dd449b82f2126a6a8c0af1aa14e0e0f38113036d4e0613792dca6ff13ac29892d6a2a3197475986cb0bd61f148a8537d82e604340db50cb8bb210c2822c40f219518e630982d31fba411431c537b9ace3e8a9bcc2d505a2257a894c2db225142d609590b48d371a6c34a86c6a6ef1b9c6ea53758baa10da9b9c6e51d694dc613782bea6df0c147fb536d8dc2194a9b5c1f702094da62a4854b0d8d4d9e25184d2a24f) (ReplayFast.packedGroup 6 0x3312347c6d31d951a360f684c5036916a634786ad0d190bee36086bd061e16a417d483d801e387a41dc597232920e601185011c0920d600786030d82373485d48338afe1faa2dbc1b1253916c62d885b7217120c630e851e865f1b3c840832e90530074414482d9f1a39923f7c13f169d1fae36a90828fbf100c1fe88b08e57078c39590c48fa714041ae479b8dbe40923cbc6e325ed1e3e36186a48f070fec3c1476b82da41823aac6210579051607d81448e1b196c32c87d48ddf106423a81c51d4117ce33683191cb1172e64c8d7918f516b616891ec8a7b0b0474d44f399a6338466c83b519dd13b6377804e89bf184c3ef8bc689bb078c8f144db8da60b4c881436586ca10746f544998db6399a20fc4f90f2e1f4a1fcc6e71c310ee63d8877507fa0e5c91a8edc873f0c4c7d0439d860e397a1acc57f26090d4661f8c43076e313a071c5cb01c50d3e0f381b3069b074c0af434b8a5635f21a0c2e11c010b7e80e925083d70e5c418419d83be05b40ce40c78cba1b3c344409d8c423f92042c76b1c4500ae31082b8801f107c007834f18f1003e00780c7077200841ad809d010a0904015800f018e01841dc802106a21e143c7874d0e1a322c64b8c131c16021c18392c4813b021412082470056003c0638341069a0d446768ce519b630742e3844303fa151c84787850e9a1d0c3fc850b049a39b4604402b853a178400780c700c2008403e8341069a0d44145829f013a4cc46728cdb1946038422290ab03fe1e143c780d90dd61c8c135802b02060a8c7248b3c813b0a7c00780c700c20ee404e870d0f1e20cc847409d83d6031a007c50109ba02141a88241048e027469e8c2719da038c65482890932003a071c0e304db0bb41368d711c15027614f8833001f031c01083b900c20274042824709b6003c1a6834f06b21e143c787910e1a0e741c48ce303d74b4c5e9409d89f6137c26d8341069a0d449778d391a220a7c1458bef194e111416f4085810a13fc64a408583d632541fd853f018e01841dc8021001e01041ad88290f0a1e3c3c8870d073a021404380b31c7a077404b80c50e2a1df479f916f013907ae06383b9069a0d2c0f58d131a620f749a2889b0f0a0fe437690971cda302a0f5c0c7077200840f5906b0f221e141ad41eb869a07ac686853f018e003c1dc883500c200841ad87850f1e1e44386839f010a427c059889d271638f20f5c0c700c20ee401081eb268a1e3c3c4870d0fd20214200856887a70f740f5c1eb26890d2e010834d06a2343c69d8d2d07ba37c40f5c79b20d5031e1a88c8b001e2e1c1e9838903d60914124834b069e031c6798cdd1a4e34a468c84ff08861a042e383c31b420d5a063c1eb192e003c5c383d307120914124834b09da16b429e880510021e343f480c7265a0d5a063c4ed1a0233dc27980c68b5b0d2c2218c6a8a7b0d2c5c3824909da171c00783d30712091411f834d23e217cc31792e70b3613cc99683570f0a1e243c887e90ad2344c6989043184913ce680868119a913b628084fd1a010f4e0f58b87048a09242d6834b069e0d4467f8d251a72351c99192ef1a92417422187ef0fd507ae5c3823f0b5a0d3c1a885e1053e0a2c0f58d251a724cac6118bef194e03841768e0b0b96403a0f5c28b052e0a7c122823f0492003c1a584ed06a20e240f592e725ea02741e98f6d0db2182473685bf0eaa1b1466291610a7a13cc161887087a70a5c0f592e725ea02741e9828b069a0d3c416886f10be338c182830910aa212c41bc17705ed20b614b81eb25ce4bd404e83d3051613b441c86bd0d760be44168e6d22c213cc41b482d905a3ab472481d7057520de1a6834f106d20e697a809d07a60d341a78db90b7e39b436286c305720be4279883790ee21e4439830519c513ce96484f311011d56453886109e71d5462441eb85160a5c14f86050c0e13cc04e81eb10670d445e9841f1033111464541eb86960d444308c6b1892322c5e98c3305860b3c0f5475585820b44999809c8b5b2e1c20f8341069a0d3c1a88249047e1d542d68297052a09fc24c8e5d107231d46458c79192a304c5e98c330a7e0edc032802305bd16b66248c01192a08742d6885c8eab08fc27d8341069a0d3c1a88e6d049a31d46458c79182614143aa85c70b96325c37fc28b186502fe0d081dd017d107e1a58c6a88274cec65b42439eae090c67983bf17510b7e07183590f0a1e443db86eb073a0d9c20f4243876e090a154d1fb1d91090e1e78bb283d7172c828404d8dc60ce200ac26f05720adc36092fe80270ee45c3400f86960d341a791d7071e07ac0078b4f18d631d463c8029003a004c973862f002a312410d8c011cda093412182cf009a1be437f874d0f1e1fe46098241192a13fc878401586a2322c1a58c6b052e0a5464b8bed23ed004e20985b5107e16b464a400fa3ae103c0078819002a07ac5a7804b002621249c5834d06960e3c29091d707f64b9c44f82df067e21f404e82c3080e0aa240cc34b069e31ac63c85ad077232541248b868b5b0d2c1a784f198d60edc63c44d79b660d720f5d1d7081e0d341a5838f23ae4b9c43381eb103216b4310856309e2135c64a45ad869a0d2c1c78819013a4b9c42985ad189120661a584ed06a2374c14a846b093221822d6c2c1058a21049c581611c0e218c07c829f0512)))) (q (q (q (ReplayFast.packedGroup 6 0x247209bc61f026d410e7f6907a97732ee463547a397a6324c6008c970f4630ca815c6d919ed409e27d84f718e12dde8158b7723c2254a5bbcb77204d40de7ab82baa04b3d5c7344fb183ae4d3a6c4cfb11b11026e227809aa03b11e4363500f8ab613d27ffc6750ce235c2786c0531e193fde368863c876b0ed46934ff18d8a1afc3274fd58d823f527f3ccbd0c953f562ad8f569fa319dc87d4fc38db216ea10cc61d04313eae65e879a806f00dc1ba45c18d76170205dc0bb04213e9620892ae9f433d5c363425584de09527c6d0e31f07097412f803517d53c5e0058f169eef042c0ae4f699516438a7b3cd67071d319e16289f097d738d410b43d5895a0f52311c6230c4e13d25f3c3710a3d10ae337842a96ef319c7b34b7397ce2faa5b8cb7116ee0edc5b94f67859a29f27acc44f089a33f27abc6290c4a13d27aac5550d8d3d3e2a784f49cf32e0478e41039cf2040a7a1c337067207447a74f41a3b232aa79acd8504853cae36c8ca30d4532a60ea81d1195206ca792c6d9184e16ea790d0b71d313c7e738838e9e3b181478dc6d70d453c5e0068cee9e130754783c1d1036d3c0636086bb0c993bf60d781a903b13ba60ac815123252fbe5f782fc9daf32f483d4ec384ea005a754c67f0d0a3192350cb810d411c7e59e871e8faf05f424e47218d7a1b142df470b803e1c8438590d68f733f9c81645fb916212022b4c5fb1c41142e03b80731b39001663a8c010a160012273c66f093d138e29f834709fa171c6d7856883f703840c9801f09c64262002cc95191631e46008c91192e07ec27e853f068e122c2e387d709ce1e7c3dc80048e13007c384907082ff05fc0bdc17b002d3a360a6815323263a3404781a51c11319e16282d3150d2eee5dd8c6718fa0ebc6384ea582520762751d07f235d3a8608488809d2b012c0f082cf1e3e223217dc26f061e0bea746d1931812023a744c6db1e4939de8f781629cbb12d472e4e6f83e639b6095815e86830c3c1a040bb80723a2200ec01d078a02ea733c029044204fc00d804e9ccb24f488384349c07140474647cd889e1f3470187d280eb01d40ec463b8a560b5431d448586fe121272ec6cb226139260b5865f1df938f607d90389c57077c181926d1cc1388e2ea90e49c4332f4327418981ba06240814de78b4236a24bcc0311ddd252e4ab8979060a252a6c0cde707191e8e2e482a5215e360482346f381be1bca3c8c5df1ae11c8e39187a289c71e443db84e2900f13a477840fda15203f2379c0230de502ee05d8806800b4a3400292c28137366c011809a8f4b0b4481b434b8c261b441a543d582da0e5c1ea87a50f561f141f086b5091d387e25d922a903f2a2c32742939eb224441828912850f0a4c14346ef90421dd440f87c10ddd0cee30c912485f70b5c17d918d05761aec19d4e1b801601d402c8e0b82b24892702c29d256137c608a913a951717f427a4a6794ce2b3451292c9151537ae2e484fd0d0215042fa87ff0e9a036482d4de5815202b40854de387a231c26eec6cd0aca3ffa381c7032015374e32e84af065d37362b291de9a5b12bc6964db38dc23fc2296c1dd096e14b26bdcb3d02b900de01d80369ae314d427a4d6f810637426b6c1830cee0c448a94d6b8c42158a6b1c0ad002d05260e481489a770b6476142ff846e13d212ac2ff03b2095474a4d39811622c2696c16d1d4206fc882473f8e7e0da2210c0e1084134ae2898511007e005a1dcc4ab0afe0ee2692c6cd0aca3eaa690c4571c61347e25c84d5039e3eda194c3290375145628a925a8c73106431c400f801e4d0268cc00f26c1345e007937e9a2b003c7d24ab5801e2ad2689c00f262d17ee00785fa9a23003c9484d0f801e4b2a337c00f0cdd343600792d682fb003c0be4cf9801e4b6267bc00f257933be007925499c3003c7b44cdb801e4912669c00f1b99331e0079236997b003c93c4ca9801e3aa2653c00f1e39328e007923e98f7003c9424c27801e331a612c00f238d308e0078ea28b27003c2c94c1d801e358a050c00f0141302e0078fd49813003c795410b801e042a2c8c00f0b212fbe0078fc297db003c78b4bb1801e39da4f2c00f13c92e260078e1a970b003c71546ab801e1aaa5c0c00f19f12d960078d6c967b003c6b548b1801e35ba00bc00f002d13d600784f4914f12ac2bf85650d9a19741dc88210d0d22866c2931119ea4a02424c6df1091227e06f85c90e81170636185c0913b1b347a0489b83ca0cd241fc309107d07ae25581ea91331b3c9b743d389fe0f4a44bc40125f5225618492fc897f19ac25f4893893249f2448c2db270111f628c847c8bb317647c1488f8a02422a028c12700a11b8e3718d7a911b07948f1488b825a4b6a2fcc61b0bf1220e18a920a9103003c737458f8b1e4a8243fc1db1dad21f6367913290f70b4c79048798c4a378a43bc173234d21d636990e090e73aac6f24871814a0fd2437c6db1e85094e6ee825290db1df419a48678dca43aa238c6e51b7d0f963d58ffd0dea11c41f2433b839e0cea432c52b0b55218e095926290c3025c765485f83c60b3c3f5485d85a214ac3f5485789522f1a1acc1e506b12156201930690a70e5c1ef41478096051a426c7310ef20cb2425c4a326e5212629b8942908319ac352483f895e031a0a0c1e100960502356c43b1d32) (ReplayFast.packedGroup 6 0x30727b4c9c70a5627225fbcaf5142614ac57943af988a30fc5fb8c41181a0ebc621409f9d724d4435e809f1815028e018900101463a4a7a8c20b09e93af67ab8ca68a0f2d9415b40d58f3608ec06a82e90a72144c2a4850f071248ac8ae909681ab0ba411d850703ee3af41c280531d724d4435e86db014615dc40380d49d7b141c17481f700a63ae420886bd26a2028c75e4507852e0a3c91585730a0d3af61c590f901a935de5808ac1061227224d7caa50a562a9a442c46d08d612e421c47f98a5626ba3a0caa7154a14ac91345078476324c64b8c5d09f20904722829504fe304c600857717a630cc17685070a76360c06f85c9110a1d021a3d0f90a3a21ca11dc00f08120d1c6c283850ff20e248cd824304764ccc3cd823b9f02003c1c487f924820d1c6b4827f1aee1b9c960831b1d0a154c7a881cd047535de7c0800f07121fe47f68f7c8ff309041a346f383221bca1a3c00f07120d1c36f8f69068e1b7c00783890ae2456476b45478ff235dc80c43479f02003c1c48d6924aa0d1c75e824b06363e0400783891ad2151c8fe4ebd8a8e091c8984547994e18943148c7b1fd90d1e7c09255001e10241c283891ad20a5c75e8dab04960a5413f907718f230046358c131926325c5e98c3318ba0d1c2a392ef0a0e48da75ecf8100b200bc007838924c23fb475e52619f0215c416b922aa4b747d4919401398f2004c63552559f0239126d5c31b05d132de6d58cb6a48b09bc17c51c7839e06ca71ec1db1c7918e636986388ddf129c377476b83be1daa8a8c6cb22a1450e0f191428f9b008c3e64189803e0622692c4ab1a4920e62278838a2ff113c93046718ce2471a760c54d2671387e36d8e1e88fb1004760403b807611f216fc1dd05bd05160ed814480ff100403f5151859a45fa806c4472019450e2c0930a80c707f40314eb18da23ac26f6c4a922a11f8e8a18fa68bd31b442f445498a9237b23cdd1ff189116ce0d785b2801f1f8c124800e8b6706a47c2400f8fc615c42d98537001e32f42fe879aa47f293c96a8a00a46f0bb444f406598ea304c6408c7900ca30022d9c7e31f0215c42d9816524570ba47ab8f7c87672e1c64083b318f148565608ac30bd62ae27bec2e91ad2391484590968b673e046b485b3070e016401893332652329c88291fc9987485466145b3a6663e0488287e30ae235a41208e4500b23a3c7be803307560e2c5c885b30b5e14cc5d3881497232e446208c4518862fdc0328c0ca2830b5447850f59b3e082c8a047e3a26a1f8a750c1e71cb61c7a6b2c08b002d1f8e2de8ea10a6e1c8491c8f8100b2002c915827f051e43d417486e71aca1f8c7a88587039a023c11d4be599fa340c2268be4a46b335460f8d031a0237ac652523398ba48b664a8c33192e37ac609522b9f0216f43908059005e3a844bc8537057a48ac1229130a45716f475089791f0201640178721057a14dc915824b063647f2915c23d22634bd48fe4ea18e4248e496f47a58f4a29fc1658ad49c3701c470d4dbb9d423ec2436c74b10d9174e2e99130928336ec4a0505d85b64b72641c3cb190541565b282ba8acf41542b34ebda0ba092a1e2c3c5171a3af45c143c5878a31a41e78c86878b0f241e28c70a4530b4c4c35225874e0ea4274921980160852495ca2d140a0b4c495497185a20b3c4b8521598860ecc5bd52119eae425a796c6cb1e5934862508d2109cd482e6488b87077a31e2901ca2d243228128e0c3271e3939e61228e78972f36ec8e043d3996e32ec5cb8cc919860f4c65f49eb93d624aa4a0c953058624fa40fc2cf05862502298c5310b6615c465e881e8c9b1b7c32651f78ae23b5a4d1c9bb0596268a8f8c2311d2547be1188d5ca3db475c65551e197f2087463051d9988a30fc1e28b7aa3af47648eb50d7a1ae257a633cc67126547669168309060627fa8ebc9972466261a8e4c27505ed471e13b82f89e5f1b3c79748b19162120a8e0c29312d9403e4f2900e950329541018a80931f263c1848a36a34f022414a8d7aa26707bc899519b8dbe3da28b8ccdb01a13da67b485baa2b332f414b864aa2a7218c095838102c5188e31186c69a2f1b7c68b46a78db21a9a899c295240544c62e880f6a24f163490850bb997a42ea892ccbd1fce1a44363407780ee0ea206ad15d01aa0afc04f8271002d441629b932924d5440e0ef8334a1f70d8c7f550f18d861a9a78cc1db1e31439608480169ed3161c2c48f6898ab045474c47618ec21fb25cfce35042511066078c5318b22fe462a83af18ad07ee5f08ce719ca2e7c66e844103f543860e9807b16c903c65b2801703b203c415f50d7941e0b2454149eb940a0b144f550ab84061052854c26f227d42965218933141e28bc51b8b9385a62e4a5f3d0b90c15189e3138be690f7048443d509f932a260c1638986a13300ec0958374a0f31af483c5097a42a0af2847c4e906e910169a283c50809422e5b28b3d05d1420e4948a2505a6280a83dc2c120f63bcc8ff508189d6182a83dc05710291e7616a82cf13750ebe1d780658a8e01941ee879d2149357659e801701ca057a5d3c4f51eae175c8b04b99974e2e625cecd5d173941c63158135224e0af26aec3bf1ab90bd609a862b03b20bd4363506193e2283c1638a42a0bb0a1414782baa0a304d43159370a08f0a2c8ee491d8526)) (q (ReplayFast.packedGroup 6 0x30c61248024805f009402c8b19005d2fee1648a908c4f189c5c0402f805e009402c8c31063a407a017c02f004a016458cd01f034a06ac7c2402f986247f4618802500b200c40178e391ad201f415b82bd220e1af436086c51e2e0924142823f05163fb48fa91dd0d463f545fd8af512062b545388b151632079444e4c31804a0a3c14b824904fe2f8e11f925a979b2f346298c650f9a30aa5b9c6e124cd2dc65b88b73077e0f3c5f14c058aa20e9a5ffcc6b17a6112c6484bfb88d611b4981849120d12fd62a883ac96ff353c5bf8de318d92fae1148fbe87434c0c23584ef074210e25edc4bd1fc12f665748bd18daa21825cbcff12181110608281cf08812e3699f846c971745a485c45518aa23d5213dc27b057d2dbe898802300422dba5c1c5a1192927a65088a190802231a2cac1e91f9509662ca85c304b127469438bea87670ecc03245918bf216444e840e981d24752019c35b21f1009601983850049027e64a8c79077e2e1a012c025013e08ee6408c9507922e1a04fc03306f60e1c0128385254627a4029823b216e3f5c9a8809f1d822054661423b80660e144f4936b00660e144f4823b004a45745c58b831bea15cc90882e8971708ec01989e9070a0dec1c392a3171646ac2bb49e980660dec1c38025070a01640168d69048e08ec95189e917052e2e27491971de12e0e80883b293d327a48cf8b95076527a61fb90770765275626291b890731ad47994831832245fa402d3690aed00ce0198bff1d3500ce4028033082200cc1bf838917fe009472288390ca243dc41885fd2532004a41cce451ad22ffc41c854d1d7a47f241cc013004900ce5ff802504762ee48ec901100662ee42a6933926a100ce2a68d691c8a016483b8ebd006600b41fb91e91029206616782c31289201637980248f0f18143aac6d71c411d1678a856a8e174dec7e046ff899637a423546f398d62e1c1e78c948de320146378c9f17ae20e461b43d398ce435a1adc2331ea10c363108c0a840f27d4500830514390096012830d070e3c8438586f281ab035449790191415035687f92ec804b0f4c1c483d306fe1d5418680d519262e1c63a8c6b204e0084282835b0f0a1e1c3a286f11fae324c6248e4500b23004012821d0a5e081c8ee82a50dfd201610e8bf517f62f1441c8c048fdb0a2c82a475587a610441e9837f07120c3471c8e4500b200bc37990b70ca217f493187551c5a0a7c624881f18d620645e943d387a61afc18692f707a61fb4286830d01aa08ec8608ff1053a483454547ed87a60c3487b879a87a70f4c385c30d1d350f4e1e9936b0de70c343cd43d3861a08ec02083d3189201647228033005e00b41c5875507ee14844a088c721fa280493789e88bef3f046c243d3a3fe35a418680d504760164019802d07160f4c1fb92e907550c3606a828f052a0a5c13f830d0c5e1c2c1c391f518ba1bcc3f684fd0d022f6c40285f68fdb2e346388bd9172e30e2385c0d5052a1c2c186862f04fe0a3c8108b8a8e170c3431780d504fe0a5c14782950fda2e2c1c2870b247a470411d8d3d18ba324c5c38c9717a616840c8868113a91c2e62c8b83190a2f446448c3103221c2a69ec62f0fda061c6498b871866325c5e9870b89ee1c2a3f6cb8d18c62f640c88d3c8e171c2c3f64d3d993a2e346508bd918721c2c27c87ec97170a5c8fa90bb17161bcc8138d3c8fdb201480247739d4e359c1c5456ba0e64a9c816430d851e03545ff8387070a09fc14b8295224a0cac62e8b87192a324c6408c9717a6168434081910ad60c343b987eca24b0a5c1c2838705d20a8c64a8c5d192632046198c9717a61684857868126b61d725ffc28f04fe0a5c14a8bfe9a7b2f6c40285f7200a1a0461c4bdb8f1a0d5c5bf8bcf03221c2a379cb8f17b630ec3798c7297ff31745c38c6b1866325c5e98b9783221f325c8c4eb0a7129fe21e8d3c93d324a44f482c5140527ae49183051265207e4f5881f14fe0b244ab479793b6280450c89272286279a222ccc5088a08746464445978a2fec2228bfe88831d54171c9412411035606a82e30f2e1104356c37b070e0e1485b92a28883035490382e301aa157411d8e39088218142fe86070dc22e5c5c88389080e43dc708931f0aee4a1c716854f048e0a7c1458d830d5a25044638a111402287450c89f5060a0d62356d3010d5a2a825c8c6e1071619045c84b978dc200cc1c0837f21ee194c9a390111b652e469b48d7088830b8c06a86510f5a0e241c085351fe21b847f284d926b24a1c30d8cbd039a3a9c5c2854d0a9e46d45c8824708822e5c8eb50db992e31ac2248c9085c7035490382e2a177314c6328bcd21b630aa747c57313a31b5c89245df81ea404c11a801685c70a5c2ef838906fe0e1471c80d505c60b6c11d8e4500b20a541208e8f005e47d493189d109de17e42bb49d187f61574442919a8bbf35a406a82db047627441c085351d4e190c3238649048e016413f82411d1e00b485d857319a62e1435285df219e0fcc2cc85d4a17740f42a48d7093a303544e886050ae642ea4e8c23b208248aa4d5c9ab13a20c144da522b8482035416d8e3704760164019901100c9466e52d8af315722a148a18962971731845c58bd7032231bc61b8c9f0f9a2f5a8acc59307ed44c65bf801f179d035691780d4a0330b4c51f4f7d9f72) (ReplayFast.packedGroup 6 0x726b1cf510d8d1e3e0548d6288cf1afc3c7411189861b6c40e911d08ce46f476181cf022219ac3338e5708713d4e612815c970b073c97c45999c6a2e121f5d0bd07d503fe2c080fe8a2b1a5434d85150b313d4671a85989b0336041c94f2fa526124c80e8cfe952f2b445288a97225e2b1278bc1e523bd3c5683f80ca9de3410480884a09daf0c141974ec992ba2604184891a9c9b393448d4321864214e2761cb810d49352693284dc803b017c00e4b0995ae2c5c5848359120935062008ace8c4f1b0c3134d3785f20bdc35d938499ff17547184ceda30e3faa66accd5096a12cc50e4cd5932e12c44c4443f887e34da53fcced19aa069c53f4ced99ce069c6a04a7f9a92112467f443f94fe112421f4a7f94fe340a550caf715720c145504cd599da112466a4ec18d7a394a75bc52b0b4d3a8e04180c09d3f15fc42a4e8b85ca003a2a4c5490aed394e36086c50c4538e67e08d6704c5354616c800e99f7098c6b38d50887f10fc67d4e239d46404a6f1c2d11235364613790a90d820be26a7c675248925c64b88acd05aa353a250c66f094134ae4d1909e8f4b1e9490149a7930e020c46249a393460b4416189a6928710244a14c2d9ea60bfc616409b81be026a613c6d9184e16fa202d135080900fe59e803e99133d5c779415ba0ca0bdc0ea8d2a80eb2cf40ad407180e201d2616cf53185910162028de30ae23b5c207840518921b9474d932919ee451c40a45db91523cca298c6cb224510166f18531080a378c74d85af0dca14cc2ed8814880b378c2da8e23191214cc2d786e50b3631ec85c8c3f188a31445bd85010809319e6c88c6699a336141254ccfa3ee378a1f5c3eb03b1107e2e3841e95132b0c54482c512d933366678cd10d0633326c4cc6518c619fc62f45db8ae231ec5d38f571f42176c6c44e238492378a3a2c0790e8935660d8808e99b3075c87045d78bae42e41504cd79f8a41fc9214b9b9ab22e6c66c83d119ad384e40486349beb487c76182f885fb487c17c827505fa005c0e981d5007d378e6f1916a8937130c24d4de78116329a4f5c9eb1249378e29b86e51d362f0420791351892073c2df8815227a27924bbc9c115720c0c550492b925625dc4ab82d515a936ae2ea84309b23364416791409b2322b416888b49a9f25c44aa4ce58b1a3df25f7cced19aa110c6724237846e46d240cc819011d275e188914f05fe2fba48ec10d0d5513c62788c94903301bc11c855a884b1804212846a8ecf02543b34293852624744af830312a100be4eb802e87a7435c40c83d29a7b25a4682c8af08022582442c46b110a02c47114cc5a1320e3a545c12b1f4e394c10b45538aa62a2a661c1d11d3d3006624821b969e086c60047ef98921fbc5e940ad87ee02b47774c899c26311201dc2b900760ada131c597015e098a633c8ab11a20b4c4624c2d9e8e13d25dac51323112e0e5dc82e296333d5c15c4aaf98e62f3c6f78c2c93574584714499b804234122abcd710aa7154c2ab8d908c8f3c7436085628b6743e41c6458f8096078438c44818d6a3cba209cd951ace11fc240851b0add04ce970821121f2084c0998e5287e3164c1f841a7a3ae2acc0d3852b005d0eae7ff82f8805f00bc54d830715cd0b5e886817b05ed0abe302923d238106b65548ac30606272a065c0cb13562b5c1838a96834f475c559852b13ad032e4d5830906062aba064c8e508022ada051c1ad034e3e12032c17d00ed014e2c0857f133500be4eb89ba805b1a5c3488fa0804b074c8e3400f804a00bc1c0858f005a014c06583870712003c29a86450c8e1904545830d049215447538064801f0094064802f0b1e0e240078381070e4ba45c885391676456428783ab0492091411f8297177607d483d83ae805b009402c8031005a00bc06583810c82191429a838707122a2c9b4855100cb2eec11f8064805b00bc0128389001e01640168381172245642c792e900620e1c124823f0756028a065c025055e032c02c84130356407a157c0250b1e0abc20980e505ae2c6400b4413804a00bc1c483870492091411f84128b1f02246b4441398d62f4c64b841318ba304c64a802323510b5e0298bec855f07540648f8481472eec032402f8146481c01740a3804a35a4047802f0b663f82017c02518ce032c0518bb5004a319c06580c9005e014c1578dab17da03b462e8e99052e092411f843b24590abe16b80a281e332045c18c9281470094633805301e2028c8fe888b17d9028e078802518ce0abc11f80a2855f009463380cb0192014c5f680ed01123e04017838506f621e45b290551f3a18a483a858f1de2346485940f1804a319c06480cb00a600bc1c282af01120ba407886bd1d6d0abe012802f06f6319c1c2805301920ba406582af03b205f48c9858f20ea3e0412490b298cf009402c901f005e0e1401285b3219103363628fd4805f0334012802f0192032c02980e517d930c60118e8a819b00bc0668fd7052e00940178053019a0c6c06580c917da03cc076824918cd104e64a8c6b07863202066c025005e03240658053019a30c45f680f3191220545e58c4d187e3114662802309f60d743c48249047e1fa462784131bce3032644cbed0112302c44586c50c523bc411f8ec8986300bc01280c90196014c174828f17da03cc1388c31052e319e11f8e512465))) (q (q (ReplayFast.packedGroup 6 0xada12ec457056102fe088903d208207cc05f8e0102ca3ebc7bc802d052a0e147f7862d055902fe13d8111017e09241209011118102fe0889041207a4bc413d80bf04ba015435d86bd03e61574746811502123a6400b8d57086a05f46ce80731762127c96684cd23ba2ee4017842e886b38fc26584d3087e101c0658f4111fe2c245838af515aa3b6c556425d84ba452474c425d83e60e4c203825c817f43ac1fd8e43094643a413d811125e207cc820855d049209042bb91b72022230c460825d01f204540848289008201542658c1d1b06005c0be8ef1042a01ec73291dd012200bc4e68695017e10be5db8c3c84bb33140b141118db637f42b986db04f6044472390e921d612ec1d388c304ba092412088c1184a0a2473a8b5b071230f465b91dd154d097636d827b0222391c25d857321d20e9c87588c3049209044608289204a004c5db411184f615cc36d843504ba46ac8de84c30222101c335866d07060e9c1248c3d18862dec6258c4d077a1d0212ec4350ae609ec36d824904823a6412e8289231604648d08b5b01ce49cc6c38b95187a32dc4bb425d8cf20a844028e5311b6388c3ef841308fe13d429c842f06da09748b448dba5c241c487a8d94886b15cc13d86db102a10d440e91ab237a130c08881cf0cd6274c81b8de9051211a221ac573102a3d5c21a82892316415221ace991256205421a8e5125c243d483848c3870a3a740b048c1984a393a21ac2a11d3210d4728892a900b0a8421a8c3d18a22dec5e58c3f16de425462347df86e211fa3c8d1cd11be238c18188c28d2b230448488db1e1623c2324c64908060ffc586464995fe100457640c981922afa233c4671a79190e8c289b086530ca468c89bc8a9f1f7c682417582ea01ea1d9c4071b6509ee1d98549064e09ec1d985490c92153c29a8ec28a9f09ec1d98643005a15cc34a827f21621e421d9c24704f6438c747802d05b6085c2bb854f20220a542ae824905b60b9413f880507664a6a402c3fb07664d74416920b10090ece8588872842f15dc820903d042e344a13dc27b005a253448c838506f63a64124824109320eca4d7c8f908022bf2214c01101ee10a41d6491984f60a540168e990482092424c90111231253661d827b052a0b64120894d1c6e056440e9040929b3bd4749812702b92466612815c85af19c416b820f09e909ee016827b25e20e0c47ed1ab1d310ece80883b28bb7176c20183ff1615176e48483fd11f9119e56887df129a246425b895b0cbe176a13dc247005a0ba413d85770a9e404461d82951a9e092413f89d508ce114c4394467905a26ba194c4ad096e2b8213dcc3b23560a5461d82e904f600b42b98f57064e092412083291106119c26186db080e20b46b1866b248626be9058c9318ba26bc4c4427b864e090413d820b1701119e1bb8b810986119c28f4d19895626da5c0c6db170246f20aec1f302b9323e0f98fee93a70ddc7d349cd918226ec4e98359139931be6f283f498773a6401640e39876323c60d80e318fd21ce6098c5d18f230cc0718c8a805b21cc0168e8b001e0e249788bcd8db643aa5e2d16f001d02fe04180be90e700b4745887295e31e3c1fb487390e600b414b82490482091c2bb8295001e152c8b7827f0272056402a8df519f22bc40d38c5c910b11b420384cd099e12e44424479846211e2593d18b234222c2578cc6f17ae327c73d8c36822318240884a7f80ae003a439c327049200b400781571f7d20c636d8eba900b26944d88915138e450c4cc47e3963e1004587462788aa405a12ec25d08f221cc3629336805b189c2a4802c807f00fc00b462784fe0a5c1248295064e3f522c8d34d205914563c0888c805b48bc01644799102096a217c6270c4510ae34e8e4687db265404188d0868f07cc7bb402d849200b4120829503e60e4c7a9840720223a247ba42b18baa3cba10bc217006a3462016c247052e0924016841101a500b6158802d207a090414a827f0aee40448db8d83068e40140c381ed1efe21dc5e684371ca2004c550434788d611b41c783930972133c20384cd055a11e4442428185024a9a158c02d0562344c2bb42b1856243e41c742b1852e00b41208249052a09fc1a382e90562082416b846d26ba29fc58143478dc20b6c91e8f8c856300b417482b107260ab6266880484b33b5426c4185a09a0462016c327071e0e4c2b9818504b20fb41568605005a0ba2156c38f072615cc12c83ed0db6101c0888fe705d21f8c7ab8fa10a2a19ac865924315e109661c785730b220ba43f18241068d06161c984070db60e3c76385730cf243e47a882ad25c63c7c593851d21861664719847922f210bc2158467099e09640c2806b231620c221ecc8b087a31aa593c38f07261b6c78f90c30c451a5e6ad92948d23022c59345998d221a5c2ff8598964f079c6048d7a89932c9c5e24347868e2e242758872865313241945005a3ea2c0e0658c5c8ce707540e881b284f719cc13d4ad192e622dc4af835912fd23fe58188ff15a20d645894fff9102097a789c0a11e253f5633c883084f72e2412d81d704f622027dfc679052e09fc418cc5d17a630cc5c38c97106231aa54ad07f20ca0eb23fac7f51fed014e2bf8581152a014c1848a689e3f101c78f4f55842238a47394f519ace44dc738415b85ee074c0ad401d8a02) (ReplayFast.packedGroup 6 0x1a1e64c8681193519c66488b8707a23252326c6bf0d861a8a313c12526a5015e265928280a3015c02845d78cda07be36d86a282c70a7c65e8fe480a3175c02881ef02c604945f68f128baf07bc02b91a700ae44ca1d9cb37076517366228c85043a2ff201ec03d002d121e760848688c7118c5a945c19a9a170468484fd1a0d170627b84f91a1515c66c185708adb13f42b68da51b350ed61e583b4892f125c03b45b38016423a2d8cb9d174514062808da08b5f033489f4599927a201c81b43bd87a20ef469345718ce213d22a5d23d093d15262ce8b6288cf231c467856511a5115e62f8c9b193230d46f58c14884b25e42d943c1878231c21f7c7930e3900ce89a8032874321dc8eb4033852a00cc5c6828f048e003c212838d25d62e34235846d00de3784047836d07de0e840d780f2884b10246c28de1269100ce22b85330a6e091c007840f24720e34019823f201e1c8414a922f0dca0ba46c5842488c72cfc5a58b551bd62d1a019c00f071a0a3c1258721245e1b946c5803288af091c8b5423997e20edc5f4403385d20a54212803309ea425c11c908a884b13bc2128f5106ea04c484b442b89823782213cf3504950ece5b08b5d077e2ca21b7c011084e22c217ec00d06dd091e1238012856322a448942ad81062ef20fdc1d72279007602a8d7a8027004c0fd842b003907ee009801d053e1a74124882d0aea0a5c36e81bb001e09042b986050b320a2c58c8b5b056220545ab93011309065e0e6815e81c7032c0d38c8c802707ec00e8e99053e07ec0cb801d207e45dc81e90411e9e46dc071828b0492193481e90411e9e404446090111892004c17141fb83f6007407181970482092414f828b0c0e40441568459202221ca156cd811182003a0fdc3fb05fa37fc00e8601032e41047a785772022038c145829f0492360c0dd88c1055a003c22c81bb03f61fbc14942fd803a180430383fb08c6131442082ad9bfe0074300819720823d3c30392f10aee4044071855d051609246c188c1001e0e3c9938d13055a20545ab879684f71b2c3434197803a09ec0718e99032d083e1078c0a84f7007413d845f237509ee071801d032f065c10bd135001d065e202819718f617342e785b11b320e4a0cbc5330a3a0e3a0aac6cb1b19038e14b801c817f189c07b401d803a038c2ba80be81c70554007913501c505ee17b906502f505560aa80e3178207440e7840f0dca3b9c40b91351bfe15c400e82411d5a085c29985af18f6175c5d38e9d032d085e67b85c10ce244f45cf881516ae47b20aac0e30ae237fc00e913505d23d5c5e081d1039e103c40b8241212e09fc75690f907220e3483e8d991d32114c9868872829f05540a781132365065e5da82e90809041608386aa81c7007405f404d819630f2016c0e318c9007610b8755003a15cc36b86950ad100763d08535042e157481e8577236e40447a7802d009a09ec7f18fe525363c0c08283b30c42003c0e68f470492007474e87ef08cd00760078b83003901362a4804c805b1e842bb854b0a6a40f47a79011236e085c2ae83fb07060e241be802d009a3f8c7f286e10c3e18847c18885176a0924144811505fa1e5c4398457032e3d244a04797a3ae46743cb47a18d2a194210bc2170eab15c47d54217842e1a568bb827a842f085c2b98754842f085c34a82491d3219443d0800f07123c0a3d0d13b037647d43f7882d122d1a5610b804d0c5e15743288ff10a6a090412482890756193474c90db032e207c34a80cb0f42314c6328c5f133630aa326c62122c24a0482a4217842e15c429b8cbd0c99085e026855d207a41047f286e10ca23fc431090110766085c7a7888f11763c0c773800f09961fbc83f84678526119c62c48bb8aba0fec1c1838923ea058440f919b049232da447c6e11fca3fc430f8cff207a41047a79011051221ca43bc29300961e422b4ccbd0ca614d42b4469583ce358434a805502c5210622f90348ce719cc0ba4805960e240c2008b148fbf361466b430d85b60c322cac6db237908de33a823686cb02342ca434986920d9239fc66f1a410d161a2873e8eb7478461e469b8af615f43a143f187e20fcc13c878e86df0dbc57843cd86724d7c19b414785aa051a0cbcc3d16f6312c0cb83cc8457017c8058e1504551a5667081b8803b30fc5bd8c0d1692314400e8c448c5b336415d42638eb6098a01bce0d071e3fbc01b44c78db612ec42040bf817e48bc13d40bf817e131c0f3915b022601541248cf8898f0924700862d102a02fc0c38f7f13aa090474c869505121a6c26383cc8d3740f48088e3f10e51a560f6887705423f2c9ae827d098e40f2316c2491c0202fc0f689d510ee090474c862d05121a542b984c71ac240da34ac1872082404466c82b71762356c1e68f4923fd18b60f689d51efe38041508e5b1f964d748d78b95098e39444958cb7154230f2275c4eb0c4a458223fcfb904121b14653443580aa33e2217c055002d0f366258c0d16f6314461f888f00be0f340108f8a85632d6c29c8b3b2182143c15c869b102a312c61e8b7b26022d240cb89851176012c48841118f4a312205fcdff02224bc4217827b017e0a84124800f086a09bc15891dd0fde39345be4435a5e209ec40a91dd187a1fbc764442f82224bc413d8241051215dc6c18c5d0563477401742ad99b2)) (q (ReplayFast.packedGroup 6 0x514130cb530caa06b20a2c145154a016c16d8aa7244e23942d1858f157646c455b405b96fa0abc55382a902e22d4c0d6805b0bc218244bb8e3d04c229e21a5c4a906950aa636886d3028a2a92130c2af027247fc913817116a606b4304897701f62a9c2f081db04c20c0c36985ad20762a9455186d9184618ac6cf8135220e1b1c40d82710cd6430c9ab848684c30abc09c91ff02e22d4c0d6860912ee03ec2f08aa703b6051455287410da240ec55d8d9f220e0a3459d8bde80b70abc553817103b604e45a981ad06020d542098f81154a1b4491391ff0e82016c13082a9220e0af44458abb0262363c5f6804121cd0aa615784131f020c045a981ad0c9a1d0409c91ff154a489c02d8261154e1b442ae82a9149e04cc2c08abb0c26426c89c42a985523ee41ad426184c205c202dc2af154e1b440b881db14f2016c490877b101a443a2aec30116a606b432b81ee882705c4209826186060982209c2af244e0c045a981ad0c9a2a9c0a288e5154a168c02d8abb1b3e441c13886db098e126c9ba841284c30abc553855d0bca17b4470830116a606b479585210c9a2a4c16986d302e2076c913857b12421dec13087490402088a2f6c30116a606b47958aa50bda489a2f2c2af154e1794470922715260b4c369817103b62d4c0d6804b066a1dfc38b85ed154a1b64742927b0f0629222f6c5a30b1e2a8c12c8a9e8bcb0abc5538a9305a63e043a08c4c8af70abc3a09227154a2a9c54982d30da605c40ed8a49066a1dec3bb8765101a376c6e2913914f24b84551455d855e2a9c54982d302e2076c5a981ad0aba15d4552857b149216043a087fc8af7210c12342af96a606b415784df8ae61e1a157cb53035a0c043234171855e22fc0b89207139105c615788bf16a606b40fb8171103a25da0b8c2af117e014448a89b11f022a945c989c302e215fc247c259137d05c64d48b53035a123c25d89c50cca05c42618976891f0abc45f8b53106206b20b8c4a3135205c415788bf00a224544d882d30c5e078c7c08aa50daa213c4288b53244e1d0449085ad0ffa1dfc3bb84fd0bca1dd43ec848f0c2236b21a5c66509bd0abe4d88729154a17b4553857b055e0fec0f2834b122a0b4c3a087ea869726c43948aa50bda2a9c2bd8b53035a0c043e4886f138a26a433287db14f20abc1fd82d91126270c1a592268fb71b5416386151ff222323e4c9b10e522a942f68aa70af60abc1fd81e50aba477c3a5c2d1244d17b6059824701660abc3a58b53035a0c042f686468e972d4c0d686050602091c98e472996a606b439487dd13911ca65a981ad0aea0c047928b53035a26c40f283010a421ca472c85e1244e0b448e1472996a6328c0d642af96a606b418082af0aea309a157d22713622d4c0d682af05820b441618b5a855f26c455286d516a606b4180888d0ef620341578aa70e8242144df82592272270a157c0b3048e2c2415745ed93621484160840f154a421420389be8af718bc35b86d50b36489c3a082d10c7a415c446414582722de455389b116a606b47c088e5028a25dc07d840f24f6148491391ff0096051c394874b044d05165a981ad0aea0c0424d405b94f2047c5bc8aa70c2a04e45bb89b11526221c4448b53035a0c043688b7d10de2af424d89771c7a17b42f28f19028a1c9c254866502d61ccc3e487db1ef63be42bf857b0afa016c7a64b7d848e014400783010492004c0694b7996a606b45b1c605060221069038841048e0aba5b0c6052639210690382471081274e09081db0952274c07d8ed28fbb1b5c30285751846486c66385ba8c7f2adc04b8aa50afe2d4c0d6866b157a1b0c35d86570d821b444d881dd152605ac18086a90eaa128c4bb863f0c2a184c53c8abb244e04d47d38d95090a163c12e815d12a518fe6e087dd02361dd431f8bc7082e120c55d4b5b939235ac53c4b5396a6468c4d84b5386124b424e8ce1121ee274259bcf81048d21e62278e0286b708c443c835a961b12448394771a706003a3a8cee91ad11c1e02f874f0e0e1fa470b8087060e48c2185d00905da1d443b8830a9617379c6b082bc804b34e40124107820e43521aac6bd06a90c8634c86930c0a0c82584ccd31e39205e36986368f6f372412540138822004a34dc061102d1086070801b0a0a1bb43db869b0e8641bc210839901320f82568c43b1c5a10fa47fc4cf08d9096612c88fe955b163c56440339f0200ca550c40b1b15275665e936c93a705b45bc4137a50e04da4e6c5651929266e1cb870f0f5611f24a6c2ab04023e8a4a0c39708f9040e2e480df0205248616783349233078c30982d320b1245e0258911801e2d3a484c6cd0aca49d247fc40706da24847b783f691c715fc1fe8dcc91bf0b4c6a448db8c26197420c8fdd0f821f6a460d1df0efe1c5c3d890ef018522ee8ba889a84b3101c1b686bf04b1223e028800f01a52216028800f01ad21066698f1a845b150411648178042428c7a54085810a3cfa25fc609097d1a2e367868a900f1afc87846438db2308c2dd42918972108c68f84d50d824482077ce2d1c6203bc0af428185220a02194c3290c851f1e0ee808303351e863e387f28f2f1e5c60c8c7d213a30e23cbc3b718fe30bc6f58c108eab130c35447218a7e15b238ec42d099510360fb80a5081a035a36ec3bb19e51a563418ea91941) (ReplayFast.packedGroup 6 0x5f614a8bd2807b156474c828f04fe0a5403c8d8520e615ac3a2826b0b2e0bf47e0817d007a170c214463f8e9a03642e4905a8c233784037808f014a07dc442456789fa159c2fa43438bea39f41a142c9a2221d62112c2c904060892301c6d110c917b6193824a8bcb037c2e4908884db037c2e4826c8ab704ac8c9855a8b7f0c446fa45bb849239e22dbc1e31241115e36d845686cf1b94550412588122122083c125020d0d261b383488ab70144047451d9b062a52283c1830cee46d2279c6031b9513ae25c925688af19ac8d642198dc2194c5b9821888872cdc2df443783e6455a1f0c6cb0c2a1ae219cc09702da0e5c3e3872f0f561f141f086b51b9d0ae60ed81dd03be22b20c4c05b18b9037606e904f03110a8e15186d50d9e2bfa151cabf0d9a2b0a135cfa30a3a3f020b1ce1121ee156a079c43b1ca2033e80d849109de4c3c21b80cf01e5056e7e48e98806b407c01a80391df9046673882b8820b362434a868681cf04c415b400d820a091411f8295051200340c2815b02c6039c0078c3d169209ac1d04105848a08fc14a8289001a06140ad816301ce003c14f810504920ce408c826b0526475c43b82cf168e2cfc1768a9c84d70914124829f02c60a54144800d02b648ec1aa90550986462a08cc18502b60a8c6158c6318ca172427e81190876110c2fa923b0ffe47cc06c826b18b50466007807d266a046494a888b061a2cec2dd444398ca318c27e8c2b0b92303c21d85f50ffe200406c87e904d648c462d91f308b613ca19cc245047e0a54144800d030a056c0b180e7053e092433c83390c4241548c5843b18ba003c27543398cf2091411f8295051200340c2815b02c6039c007810505ae0ce48eb81a710ee2d4219cc105052a0a2400682d7048a08fc0b180e7001e0a7c124807d0b750b5e59d92e916310a969148994830b360c16b801482b7022c48e850681cf0a9419b84e9039e40da006c2451bfe0032016c02d126627c41668a42805b00b45fd8980805b0b541658944801b0ce4144829502c60a7c082823f04920914006923b1d3a16dc8f9802d02b6039c61e415b84920a7c122823f020a058c14a828906720034323881481cf30346278c29187e311c2218dea801b003c00683d3187a2d246288c0d189e30a46f5843b0232039c8e483a0801b003c03e818502f615c417c800d02b63c0440a8e870b7506160c285b723e621ca0c2c4570876061222bc00f08c6115c75483a118c513ce007808f253a462c279843b09d7475c43b846286730a2414a8163053e08fc1248245036220dc08b8dc71d320ce4275881f05c612c43438c5e86730f4c6278c3f2602312c1e58aa8854b0ce41e682890d7a45820b1c295051204141528113022a058c5c885391cc638c4047823f048a01bc4394163820a0a94089823f053e09245cb87ad253a156c0b142a5853e194415245bb969630f46308c65044218cc51f8a0d11a2354c36a8f11248e27847558a24828b05ec0558144854b3a3411f8245053e31548ee8e0705ee330c7f48113071e4c9c49e825b054a2d3c2dd8a0d15022d5c1108c028b7716ec98083031a5516ee52689fd259229ea152c75b185630f45fc82a513dd041614a82890b7609242f28fed1cd2490411f8e8d18aa10140828e8d203e330c75686e5232117962dd823f022604242f2851317623ab480f8eee8bcb16ec08a82951d323a3420245bb8b760a540078117123a3a6420245bb801e0a5411f8249011e407c03485bb080a3a748dd45bb9d5a3bbc8fc857b8dca16ea275cccd196232b433f8cae84d3198c1348f8e86bf025c1fd8eca804300841af44df8dca3a5a0b9c1e7036e06ec706806b02e610ba0afc1e702be2cf41928e5a890f15046d78da88827104c16782d51535104e4a782d1128d0d2e25891be84e709cc27541ad872e11f40b8cd1b1d6105167b58e3280b705c402d814506062de44a98aa700a20d2c16082d9244e29e430a81ad156e137c552874101921fd475841ad890e102c0b8814506062d4c0d6805b12a62de4553834b244e0b6453c8aa50af6293c2098301080e35fc71c886f20e515ee02888e50eae15761fd8bcc869705c40a2830300b6254c5a981ad055e05c40a2830316f2137c02d895300a22a9c180841316a606b41a588e50db607bc31f90ea890f05c40a2830300b6254c5a98bcd03590d2e0b881450606016c4a99135090e2d4c0d6860912ee104c0b8814506062de4553805b12a60c0455286d10db6224c4378abb157a0d2c2bf90e9156d121e5a981ad0db605c40a2830300b6254c26f848707f643aa26fc171028a0c0c02d913512a5121e0b8814506062de45538a790c2a2d4c0d6841300b6254c1808aa50e821b4443790e9157a2adc332857f1af9104e0b881450606016c4a98051048d051602d8b53035a0c044a48145154e104c17286468827016c4a48b53035a051455382e509bd0aa61238646828b104c31781450e820aa2209c145154a016c4a4805111c22d4c0d68401153e0abe36d90e885532a4c3a58a9300b6252402888e1028a2a94932888c828b016c89a894880b72d4c0d6805b027205145b182e884c318144204145a44e016c16d8aa70552051415782610ef50abe0b881db12410986913805b05b62a9c0a2817106062d4c0d683010e4e098412388e10936051c07d8976828b))))) (q (q (q (ReplayFast.packedGroup 6 0x44c750409ba3d600043ad80530ca2477404d4107849640b412140af80a2079c057409b801e015402881f3080e026c057cea1001a053460480710495026e0f98fe900a2016c01784270d520d543aa81ef001a156c77980af0205014e0ca800123d6003c0288041053e0a748b7875b020e026c0cb83fb1d422acc3c88247080e014c02d842700fa08fc94e80c10e2e1fec301802f02c627520cbc75b23d6003c02885cd1d42038e55987910806016a04dd1eb001e026c1bf8bcc813747ac00780510002065414f916f051624f407186090c0a091c083829d0eb6010472781f31cde2f347638e470db621bc8748b3d01de0fec0cb805b094601b42228a970f4a026c62693010851065e8f5800f127a31244d184c9043a324a083c10723d6038c00786c10d761b0c33a84f50a3e0dfc8754107a3d6003c145829d20ca2cf414f8001032e3812071d1eb001e0004145829d0eb645bc14f81950b9e17442fe86010bfe041c071914f02ff01540bf40e3801e45bc1a780e2820f003c11f82f901c6079c72d8107085d065610b91ea832347ac00781390de2314461f8bcb1cf630a20c7c001054102b62c58fc10159062e0288f8103130b5c40a417d895e19740b681df0efe1de439b8775100606740cf8edd091a1a2c070870882b30c642eb415195722b5c2b28ad2828b2414480856511ed040e3d28a2d151e4b1c53840f3895a214a06fc22f0289036e65990c481b30ae469982b0813313ec7c440678d261a6471a403d8a2626aa010c6d52205001e319822120d9000e3c783f280030a3c0ac80f30b92000c0be8681000209b401e400182fa056400180f3004200042cd800700ce05f40ac82eb01e500f60be8159000603cc01080010b3600f4003c68109fa1724176854121b218fc3ae87ff0e9e17c4116862f000e14e4281889e800303cc00181590002150431f838a800305f40ac80f300061a042e4800104da0362033c23f182500060be8159000203cc27e80030d0200842e4801b01be07fc74c83790876062408185e50bea159c0c7818b02761ffc27084e50a7e019c5d7823f1841019e376802906d21bac04c806681b305f40ac80f3000600f614b8295183e08fc27e803d1751033e7c08051125d00860c8817d000203cc0ac85c90006036c340826d0036065406c827f052e0a5467e830b0042061c11f8151183d0086728823f019e0082185cdeb047e307a0cac68109fa11340ca810281b7036c0c8ce9908760a5c06c823f0006112413f922c81b703cc0ac817d01b6064486c875f0f1a21e20c8c15901e61724001817d04da0c1c3e640db8892340206cc44901b605f40ac8001000603cc1af82970b82340406c819101be113c61840d98b92006c06f8bc3175a113c1a18c3106ba09b40c787850cfa3bfc06c40db88920a5c1af85c102b203cc2e4800302fa0a54340803d04da2ea201ec6810322062418580db22fe00f47288cf3161a307a06dc3bf01b50e2e3f3928886bf05f40ac80f3051e0bae27e8e990876000c3408189170d0a3e2248c94835345ac46740f3852e325a067c0f30715000e1478c5c800311240018b6b00060a3c5ac8159000611240be828f052e0a540d482eb0b9213f4340826d019e0004594819103120c2c2268b4116be2c341d980db16b9000634084fd0b923a64858843b0d522c840dd8deb0bea062408189cb0ffe2c8c5998001078e0eec3768b2f165a0e0c1bb8d85166a40bc59540cf82fa0bac0ac85c90d0209b40d4800306be061c0ca823f019e3a64858843b1bd62d12067c0cf16bd09b6011844f0a01033e11f8b411bd609b421d8b5d019e0e2e248861086bf0bac3408159000605f43e6835f047e2d040a8c2ed02a10d7e0018449051e09fc14b8e99047e10ec23142eb80060a5c5b641a982b2000c0be829716da2d9c2238da31bd62cc411f8b428313007c0c8810282b309fc61941518ede436206cc0d921b1036e29f80611b623d7496940af88761764728409b8136240c58a880517a22c1a04dc6d301361dec3a482270a4214ac1c5890106be2c1204dc1df20a500f65f28f5908963512001c28f052a026c001800f02b210d2001c003070a112404d828f049600f4007805502a22f1453f827f052e0a549028e1b002e02bc0ea80f721621aa44168105139502be705817f0311026e0018a7f051e09fc14a800f02a2056402a91b31cb605cc00b90b1020d000e224817d051e09fc14b82950006026c0578a7f253a003c06d81a902e5036e53f929d001e47d40f38e8b0ee2036c0838e091a21036e53f929d030e01bc867849109de3784175800f00aa00cc00b92e901b648d42e08c3085d7096481940af8006026c224934881370a3c13f800f20e6361403c856b02a2056441d80af1f3a33ba010cca51a0633cc1368c1e8007003c0ac8151027229fc224817d051e09fc14b829523ea0084121823f246a008c8d9818700061c6c6c9874d0f161e5c631910b18ad008614b829523ea003c0ac8139178a11240be828f04fe170c04d802105d610d402d402196de2abc32b8b8f18fe32840c8806109fe008232bcdef187230bc340872081373194615809b18a5170e224828f04fe0a5c14a8be280b329fc02c45598dca110a280c5010fa511261248247111e0a3c009434389f21a0c2248342885326143fc89ac84d709241c2888f048d) (q (ReplayFast.packedGroup 6 0x38d410a44298bfe164a1e0c429190e0f0464c4429885231a41e38c6c88530f0c641423984722f3a1dacf450fad0c2e18585ca8573187c7e9429185221af435d82b8836b12f40bc81ed03690cb698684cd0d8d028e0518e3a86170ed436e8d00828703ec0a142c985923892157c2c123fe0b8c310926a851f0144007917082af1b0c86e8ee2815f0c94057401d80160072093c88d22e642fa057c127051e0154028824702ae02ba147c0011d4106060f2924e824f044c95981271c1a079c19286910365049609584851bb100de874837d06fe00da022c125008a24dc0c08a51059e27720c0c53d024b0494528828f03f206043718a728303049452881811dca0c2c46b809703f2011449b8bc114b629bc366856524ea1fec38b87a713b90606532812522122942092c28f0616235c022893703c20604196877910061dfc09284290946497c8dd8a65055e29ba214c429133a0c2c46b8d6f14b510a614786e103da3b1c8e28bc114e6296c5368d2514dd0496147830b11ae296c20183ff14de299412381248767446c85f4181830229bc1d983fb080e0abc53243b38616091c147832b07661b84180935909b226740e68309229e3e1c5398d7116c10abe18582af11ad0606195828f076606045398309133a109e0f68bc0830318142f94045851e0b944ee828f067e2944022865118920b0c523828b1cd5011618588d7051e0cfc52881e5226a109c1fd824714de14841c4837d0706060484287eb1692313c6208c3f0afa0114024836909fe135a0c0c28f0586291c3108e6b1abe42a40c08265133a292c0428a72884f3c0c14743f3973e014a1bdce99071d0a3e147837b225629421bdc37b051e29c418588d703ca1b4c89a893713ba0cd4025877b0e4e109c7758a6b04b20fcc53244278616235c0f28a710da60dec19a877b0e4e0a3c89a893713ba012c0a48eca87e70ffc52d437b85820a3c538837b126e0b4c9998a5086f729c41f9837b14a10fce9bb828e855f0a8452d42958582456a147c2af126e0a5418588d707e629440f28a6f1d8e29cc52d8565084e299404b857f11c60d6442a82c1060201f41474427852a3b1c5398a6f14b6159418588d70806091c7d942af94e229bc1f98a5105a610d429589dc852b267421382af085229cc53783f314a20c2c46b888d0efe091c5388a5b08060a5415083b314ca056412c85e1123229aa14ac30b11ae29bc20187b107e6294453882951ade2994256825914da29ac22b85e1123110d653783f314a20c2c46b888d0ef6203453886d1210a44e4532825914d50abe5378427133a29c449b89dd0a560abc2148a72855f0c2c46b8a6f07e6294484282af14c910a61f98a5114de0c2c46b8f2714b5109e1f98a5106f629c2211c3270d5e0bfc6c843f394de45bc49b830b11ae29c48848a650b1e27721d9ca51149648841828ec714e50e2e205858b0ab10dee16889dc869f1484029430b869e3e04185837b00a224dc1678a6f09ba1dec40686d5240e29c4295913910ea29ac523800125c10dee18589dc86df005c21687d686bf1b347ed435d8622160a1a7cdb7061629421a1cd5105d10c2e53f8cf085df05ac17742f997e618cc5eb42f3943e28ac502924711950bb645f89bf0802271a175ca7f1c890ae67db842324450ac65898b1715a622544e742a782261c7a14ac57f07fa494c14a9246854307942bf80971182223214ac3bf08f90a3e089834e834f3ef479389d8831747fc9668bb6830b0a4c62e40d7a40e0234044823f049209140008fd700a220540c281a7051e062c02880011fae205453f80d68317014440a8b6514fe41540c582b706aa4c9c80a838e830b08fc122800104de06120d3c051102a29fc0d380d784e202840fb841101ad069e0288f8101aa062c14a82a10b42069c2088c58854330dc6308c1705da104c8eb429598c6069c64e428f84920914000923b1ebe1fb2107c51b041d09fe4a9804b140109de3a8808e84db0c144a4426b85a6469210ec1dd03be254c02888e483ff17fc27a41ef83da131472d8f63002d067e0088478832f077c32f876d096a38ac73082a70e71065600081f483230dbc38e848281371b9421b4053800247ac00781f300a601546dd91ef04b5014e8f5800f0002014c04d831103e6189c1c290eb1aae10ba081c1151c9d026e0008103053a477400081910b9a026c8f5800f00a6040c142893d053a19445e2837b00a207cc87586270d7e2bc42ed89af14cd06468f5838500a5026e8f5805301360642081c09b23d6014c0818191870a16f2081c05323d60e14000875b23d6014c5e2800f0b9a3a640288bcd1f92038a04dc05304d647aa029c09b0536000404d8053050a064204dc053032a00048f5800f00a21d6c04d85cd032e00340c881031fd2014432891dd1d42176c5e68d768207003c02a824900a200347f4865123ba3a848fa819f002e03a44458102833f4a3c0379145177635da0cbc001013647ac007875b00a6065c7f4865123ba2f340b1802e832f00048f5800f00a619448ee8197033e06420cbc00f1fd20a248fa826f020611ac0288055048e177c125409b813647ac00781970512067e832805521c9065e029800123ba194404d91eb001e3fa40c891f504de09d413b810308d6065c17985df03e638220cbd07f1cde10e204dd1eb001e0144123809a82c7) (ReplayFast.packedGroup 6 0xe0c192929d209a000a155c27307060de4006818f07e20d847e4929c84f302fc624427387060de4950850d1f0214e435f86c50002193a12ec0711ffd090613c818e844b1b9459b85e6842b24cc7ec892e842716143a38224841f1bd485042038406389435b82aa825b14dc68b8e850426014a08ccd9f06ea146408c40bf858200d46678b3704ba0b0405f800f080a00d47f682bd03a6073c1928de71f9a3a6205fcb37006a16f409680bf25ca43742bd40bf825a4b9401a9241025a0b0412e80bf04e6022c107900e825b0b0401a825d017e09cc12086e51a1902fe160825d1d8e0c94104858d06b63394670825f025a043413880bf1e0d00d676382c1001e0afc20282dd06fa097419280350b1a08246728ce106b604b413880bf1e12097a01acf81057e0b041be83f9048e0c9412e800f080a144c10a827305ce092c01a91ff081e0f02173c00f058210142898f81048e392c11f8243055d0b869bc893305a6283a16ec2e105820fe400782bf080a097408b892b0a2604345d88ce505ba09cc31582b51ab60a7c56842e1801e0b0415f84050a261b7c70c8117021a2ec41708213224e49fc2b78bb5103e1a5c2a9823309ea175421f42e1801e0b0415f84050c420b760868ce5051200f215fc4711d310976160831d1029088e090911e82831a4c34c86c6815b103c37280ad1dce021a056c6e5081e3e041238db9126a0974372840f1f02091c6dc8935115e0794317832b23fe414c3bb8ddb0ef620343a486d3015a0b744a4816b030e0cac02d85211f0222bc0f2862f23fe414c3bb87690ef61d2449380950dea046c1118203127e050430686b3057e099417741419f0222bc0f290530ef62034369862f06560502056c935040243e4056841512c10b76290862f23fe249c16e893f0406088a16ec62f22ca4dc4306814084bb3e0445781e50c5e0cac8ff90530eee376c4938247081e1b942dc9079128615e44b08e250b0a080449f9165212d07c625c91ba828314848ff863c817b012c0ed877b0efe1c9c38b81cb017a05020b7c7c121f5021e0b781f103f23e0445f825d122a078404389c31312012c77587270ef6414c89589b084bb44d40fcc16f0c5e26247b489c703e2021c4e186131fee204c3c081f913620b7445f85a304b90b764e381f102de021c4e186130c5e26247b48ff710261e040fc8db7136107e60f8888d09ba07e445f41f182de0b740f8842084bb45bc48a41f1891e05ba043c25d010e245409581f105c239d2043c25d2256271c04388bf05ce05ba12ec2ed04ba003a176c087136205bc12e891505a61b4c23788a9066a1dec3a4898905da148411342ed810e0bb45e081cf2376103c1c9824720f242c4241446f810e097448a88bf00962622176c9b1010e0974454816f0da6245416983350efa1fdc3bf87b1117e09644df809708de213c42889c705da11e42bf92751dc2421485f81810a7e148c2938363200e01847d387950f2626943cf87d50cc21f6a043c051122a3e044e3816f0c5e3ae432a86e91396021c4d841f980a224520b7c9c9099226245e081f9136214dc207816f122a3e0445f81e1059e135c4df84df133213844e586cf066a1ddc6ed8585134a0b6c5b944e18a6e17e481544df881e14dc26f44d78a6e49a2264c9c902de24544e3922f13621b540f18989059e16dc3bd8727240e22fc025847904b23bac4e14479917e271c36a89bf05da21820b7c16f084345bc4d8416f82de135c4df416fa26a05bc4e189c70daa014445f81e513123c0c1fd857f24e2269416191e30fd621843bd821f21d9021e0f189c905a6478c3bd880d010e27042f5863b1311021e0f189c905a6478c3bf87b10ef61f0439386cd0cf2213c428843b09921484293808713863bac48c81211fd63f7402085e301b60d8c1c8801b1b2e0fec210871a810f078c8f1877f0f621c5c2cd846f04b226fc23c88bf05da42fc04b847d018621840308047200e1c14043447994fe3ae40fb841108f113260f182d323c61df43fb877b101a1b3433c9139138609644df857f210a35cc45f83fb14fe3ae40fb8479a55e3c34069915f0d7a0dfe0c88bec85cf0b9c4c485a313850b9e37489891d7244ac12c88bf138e163c4df42dd922a0b544c4425d936209744e4913502dd097612e89b083e34ddc0f889c900aa014409584c91caa2a2c23c82dd23620dfc1c08d9f05da0a3469741f183e20b9c8a992b6899326240b2838900a5097689a825d091f0b444c4425d84ba400c0208051117e1324247425d84b2014445f89c7058222343be87f7137e0bb4758898882df014445f89c70c3e218c1b181f31e0605bc1fd899909ae160404a89bf04ba0f8a0b7c86306c6187c02888bf138e07cc781816f137e42fc12ec1250f660b0428a416fa5161b840f9816f10c6165c12e90b489af1b8487444c983ca025c2648861105e1a3c358870f13921eac7b0886289930f6c059913505d91216041809703010d360e6834c82c70c940b1447983e204a485644639d26014a226d0dd0899113e0f2906286fb000459b8537208504ce000840906ee0dfc2028e7106fa01a40368ead02650df67c0808f08120ddc1bf840506fa39cc7388d651c3a359a226c6c70cde2fd21eac09707a902fe05f818e889719746e042b385661b1a224c1f31d49111659b8c27071210e61c18404886b))) (q (q (ReplayFast.packedGroup 6 0x25a4188907f219a03f20fcd177020348bc080417d9b0a4a92080c1f5010e056c080896d12d617ac25a895306120cbc359914c820325ac0fa808702b625b44b1834902ca254c79f877b0efe1f043ba817d03f2258412c89650202134426986bb0d7e07340e883f507ee0e541b18edf12ce127420b8472820307d40438963069205940be81f912c209644b288af02b625b44a98f3f0efe1dd439b8309043a128c25c896705ce22540b68edd1e62067420e808120d61c8c080417d83ea021c0ad896d12c605944a983091e7e02cc957817d0972259a0fcc3db043a254c0ad896d015a25a44228847115e09cc0fc434983ea021c0ad896d015a25a4422884707f6104420388af0f6a25842bf809703f2254c7d784a30972259c32e816d07be0e6c1cc89270e323ac402487fb0fe61fdc3ba87b110060f8424683e30bd224fc1b18fa712ca09b620d834883f3025c2bf86cd1e7e2184842921710ba06043bf87770a4e148c2af80810f620f8c81886f90df61d0c386860f0fb107d60568969124e459c4a981f512c63f247f18411080e25ac8ff88af249225820fac1f903ea135c136916712a602b44b48459240e4d6445783fb1e2d116626b826d22ce254c49380ad12d225ac29584590ff9135e0fc916712a6249c056896902b625b436686b70afe16044b08935080e09647e0935912ca0d8c4b591ff0b5a3f3c0e09029102109b60fc916712a602b44b481f509ba135c2bf85810b3a258449a84071dee4d6413644dd83f202b44b481f522ce254c1fd85a126b220f4136c96b249a22ba0fad16712a6056c4b682c1051e47fc17181f5115e1b8419285fd16e63f848e28d710aae128c4b38d4f04da0f7226bc0ad12d210ec8b38953124e0a3c45781e5111a21743f5877f12d61c5c3d89359080e258404b83e306c63a647cd445983ca0a3c45741f9a2ce254c056896902b625b436685e10bd625ac370920726b222bc1fd840703ca25842bf81f5111a1fac8ef8777032714840c9854883eb0b0421541bb82ee09bc74141938c1a192a0adc15b0bc202b44b48927020a25ac8c189531d8e021c10e85ac82b7022491d84a3064e460c08291ff015a25a44a986d51d8e115c0ac808712ce252402d80211c561ddc07c87691b86063a082c001064e022432340fd845237ec49a40ada25602b4044916a815b14dc0568952800f03f46408383000d03f61fd848f02ca219c3cd40e19d32001c07e8bcd250602bc0438e9b01c23204247846108be12e472791dd15f6046c47c8ac116021dac05b889481fb003c04480070b7a123c74c815b01fa47744b591ab0fde2c04230829b020903f6232901501f9056e0038e9901c2123c00687ef12d647740b2815b23560a744a9808712da0c2462e40e1800e03848ee9015255d03860038a7f01a60144044848f12d61fbc2328e9d03ea1372003c38506ee135c74c843b000e119480a845901c103f614e81ba81c31fbc6248c8b1922324c5a78bd316ea31d45c380e11cce064c07e4007870a123c8ee800702c207e2003d1dd070a3a6421d83770112116c2308c49191632446498b4f192e325463a84f7000e171c3f285ee89af123c04484d708ca3a748ee800d03ea014426ed1ff2476496458041f5801a0a6c0fa44d7870a123c0b087ef12d6477480a8faf091e05843cd448f891e13261c18f20891f4a6c78181651d32117c2158c48890713a42a884a083f31fbc4b541bb905a06ec0fc435f8aca0d7a21ec43d192111e60008c4888df07940f0895a86eb0dd42024435989e2d2461f8c430a7e20a2215d1ff013a0b8a105c4e904162c62210ce9304b5105629984f487f31e3c00b934b07e9042e17e8059021631ba04cc50501310fc62c685890b1648648ca43dd83ca031a1e3cd671efa43e21e0c5630dae181419386c10a1e343a1d3c3a70b660ea202bc0af00ad031e36792ad018d0ec636591170d11054e08a8058829b4a0c0074071801e01540a9814d00e24392066c0cd0c590e46450902280cf019c840410b8a16042a1adc5a71b4e3a8a104c20906b509060ea88810ba60902099c133071d0dd61128eee865b101c19641b39bbe07b495f8de103650bbe62b8c53076e318a03bc7d100ee0ea467a935503b10bb64a9896d1ba6259a173c95312da34b44b342dd903a073c72b860909861b6c04486a0852312e414842bf8da61b3c58f42bd886a014a155c73b0f9d022612382ab1f0229fc75c8655082207dc35e86bf07220e4c95790110aee21c42748a7f01a63c340448375216222c2155c2ab166e1b8436d92f085573ae4123413d823e036a001c0010006038e06b8c4880070e1c0018e99022a00040b0400380063a62056c0ad12d5000e122800306f20e0c15582bd02ca46ac7e48247253a023c036806b05ba038c00082e681c70e0c7e4808f00d601b494e91ab048e09cc0b2838706f20bb40718b59057e338c09e8a1101922bac74a88f485db453c7a3910d1ae22052173ccab197632fc66583b107ba4a7a16ecceb01c6453c7a3910d1ae20ba440a8cc8857f0afc67542bd848a0af462e42bf87620f1c66e82bf19cd0af615e8c96857f10ac94e42bd8a662cdc0018c95057a14ec29f8c7718f10af63408b370b3610ec1c185670b8a13d44f280012472312405f881885570e0c64042739a7a153c4b783ff1165000e155827306f2) (ReplayFast.packedGroup 6 0x29405781b51442101c0b741b5822e070207fc0af115624b410a89eb124624bc0f281b5066a197c201807d0eee477c07f8ffb0ed215e4794891e83973f8c08b80a50396070450441db9096026a0e5c0af05a624b40e0c325257d066608a809b11a602bc7f180a51f5a283c170819908e229020ccc2a105e2289a0c6d0b7014905fe1508a26822b0a3c04dc4a31f4a06340bf84a3022a265c255809b132104560c6817f096e12b408a8a3c831b05fc66a898d096e28ba08ac17f094606344cb809b9f5e22e44c3809b121a045494d8199058a0d9c4c14199917207c44c982a10331045645c80a5022a07c44c9411585a6159420182a1131602247d9409b930e079494581f301364a0c4c981151a7634ac4718199880e262a0c6d22f02fe12dc46980830946283c0c6928b03e6026c94181151a76290483082a1080e289a0c6ca0f11a6077424483ed19aa128c499818d038206640b589ff06223b6483f8d6d039636120e0c933141e234c04b8a27039607041b380a48383024c04b82d304d6184c43d877b0efe113c84680b90f82070420f8fea83970f4c92f8338833304840ee81cb0dea1c043bf872f0f8209ac0cc80a501f2181c1b3846913e2105c19d418d83ba0c048eb818d219a4a9c6b689e304ca27c41e9876682ff0c0c36d84ad0966128c72382f3125a28a40ed817f22fa0b748d58eb91472282451883fb080e23340908a210106025c923818d1ec90bce17984111c3d0bce36d8faf09a246ec044840710de0c0425f88cb01060bca181c303131a12944c8840b0c0a1032205c6db09460294723890d1d763ebc26891bb0815103619384c686070c0c0528499121a1b6c0bf917d23563ae4205c4071326261c45c898b07ef0b4c1504303906a0c0a1fac29114290fb651e8291146d0f7e7038cc3089106fe79f81bf1dbd05be4968a091442479c12c83f70ef605bc51843db9c4a1d4c12843678c42181c16d8fe483cf044c0f38e6c83831f0c38b8475039207040614359857e06021a4c81506730ba462443339f02033c505899322c62902197c7b920e505ce19281728607130c04484f283770c440dd40df81be42a217fc0011e410a861fe82a084ef29fc13b42e787fe0b9a15fc6d5057d08760ed821c84d7078c13542ed8daa16da06ec1fd090d017602e80dc826f04dc36342e7895a0ce2104c00104110aa619382a8856704a42cc414f80a2053a131c26f056d07e635d844283eb3f046b38262818322ac041890c814b48bc50d82ed0566234450681f501820294057893103c628fc521856503f20d641738a25145a0bc62038fc885db07d406082b311a2283405280af1262078c51f8a430aca07e436a93631902101c51288e324ea20543fd8d6d077228ea159c1f501820a3c05240c18caa3b1c4ca8a0d05da0c0c4fe866d06021b6c0fc81f5147e23441f6824710de056451d80c10e5e1cd439887ab0e2a1de44a08f3d111a28944f0840721d210a41318e3305662052060cec7132a0bb41808a0d048e21bc51d816d093628b418189fd1eb6128c1f688d10cda1b6c0fc81f5147e1f1c7bd80f9126243a4060899b14490bb65068ec7132a077c0fc81f5147e1b54199877f0caa23441f68d6f248e12cc5128a2d080e46aa060cf3d018227840208e0d241d0b9e2b284b104eb20e490041f9943607d451f840307fa23445128a7f081907d60fa8427132907d60fa8a43143612dc7c0818707da283418486cf11a2494444a877f14761cdc0f89135145a44b449841f5943628347c088d103ea09d451291bb0946130c25d8a2d14760ce407d81f884eb3e0446881f5030e0fb4372840b1eda278479e87110e62134425184c3097628b451d816d1ef607e689a893083eb15d47c088d107fe0d9c512417f881e46aa0add18f0203220c314862505fd03f6616817f1c0d037e31484228157037c79c82750156359465440a5947e290c50689950612077c0528a1b096e159407e40a5941a02944688f27143502961fd81f726ce283450d81f71e7e1df43fb877910061dec3e0830903be21ac43485651a4a46fc1fe8f330b5228ec4fe8a250d661ad432d86590306096405291db03b228d427c811b08ee14147c840fd90723c12056cf3f06123dcc43f408181020b0474d815b12da07d404389531e7e1de440187771bb60c240fc88af0202020416080ad12d21b3421585e107ba1a244b3865f01f907e604082c11fae481c0fc410185ce481c08088ae85cf128c7d781f9a3fe0202080c15b12da07d404384a3096a258c7d789531e7e1dfc3d884af12ce020416080ad12d21b8492f92570ad225840e684e908fa0e54273408183ea021c0ad896d020218bc90388af03f20b9c4b384af01010b9e08082f112c6181c0ad896d03ea021c0fc89531e7e1dfc3d89207115e02b44b484b924ae497c0e68961210a11f429083950a9502060ad896d12a63cfc3bc88030efe1cdc18480ad12d21b344b382e705da197444a819d1056020480642f182b625b40fa808703f2254c79f877f0e6e0c2425a82f112ce0b9c176844703390bc60ad896d03ea021c25a81f912a63cfc3bb8ddb0efe1cdc08092070f6a22bc178930901fb03f44a442f182b625b40fa808703f2254c79f87771bb6040490388af011202b44b4807d01fa252432f82f104524d2462441938bc21b340c940fd815a)) (q (ReplayFast.packedGroup 6 0x46ca010c2ed00420204057808681bf07cc6ae40d182ca03440c582b323fd03460b28f030881033e007805503e6033c00b80010c4d033e1c4800f21d61afc35e86c91e0607cc05781650702028453f8387008214840088af1019e0f14640818b010e27a40648227043a21b2067c011001e144c4bc931b04b9028653f8246807307540e88fb11f09005607f80df01a224bc0678a2b02b2264c01c801513da028405285eb0c2a05fc1668a39073e19741d840a181a224bc00a89ed023e00e40ac899301fe49dc50590fd01be034449780a1119e07846f9877b0e4e431407c9359080e4afc50c8a230366444c51c409d81160c3200ac03901fe037c05088cf01a24aa450586cf002a27ec32f839f013a0b0406a86211fca178434488230f02494204ec0df0cbe03fc9548a0b0d9e028446780d1125e07840678a2b1be61de4401868910fa178405282db0139005607f92a9141600e40ac899301be028446780d1125e07840678a2b1ada28e425380c7002a17ac61e82db014900e60ac899301fe037c068892f019e28ac05088cf032a282c367830513f608dc0dd8d6d04de277c51c8837012a08a400a889b0ef61ddc3e08ddb04a2093c35b8201044641445194015a2aa1b0413781bb0582035400a82bb007200f410c423781be0654505830513f605644c98a1901fe095405286e126b2022411b8407238a1a0451187df229628e211bc0df032a282c18289fb02b2264c50c80ff04aa029437080d121fa05dc11b8d550d9e028446793591ae20fec20389d5238a288c3ef8a3911760e5c69489df05063a0a12ac0d103d318bc1a4419582b2459c4c9417f81be028446780d1125e07840678a2b22a203e495f415981be034449780cf145605641848307141627ec17d89ed230245dc0524159a45e03fc068892f019e28ac07d8be101be282c0ac89fb015a05b451c8d6d050243f461e415981be034449780cf1456282c8b180a50d9e061c8c59295096a03ec715830d21f903fe06f80d1125e033c515831b064a0c44505899307da27ea06fca41064e290406f80a10552290406f86051d8e264c0678a2b098e28e425482c101fe19b40448f1c81ff48bc50580d1125e033c5158a411d8e264c07d80a1119e07844fd9101109a398206fd22f01a2037c1748a41125e033c5158a0b1d8e264c05286db01f62e4c5198bd31b2a022414c80eb10de19349ba40df81a248bc06a8c4881a30344057899281a3037c4fd80d1146606540528613019e28ac0c3922f220205641608c07025203fc51c87bf01f2393a07fc1e9032a48bc0528a0b0da6061c06f910113f6028446781dd019e28ac0bf8a41096a03fc72441e9832a02940678a2b0bd629040bf8195014a033c515922f02b2301c0c380df220207cc4fd80d11466184c51c87bf01f234ea0acc195014a48bc50586d3030e037c88089fb01a228cc30980cf1456028446781dd066245343bf8a410eea05fc42b8a3881bf037c52080d1146606540528613019e28ac0f9922f1416453418482c1180e37b409490a904c628e4360851b0306095206fce27141603445198195014a184c05088cf03ba037c60390590bc2091c0ac4195832a0b0478183fb245e1b8405088cf21d2288c04b81e9055229020f4c0a1119e28640418a0b0d9e0c24787419585ca3122087c61f1e060b9409240ff81062862068c1f30142233c50c8083030e156c5c340cf873e02844678a19021e03447d78a0b019e264c7638fe31b7e3f2452080d5057e1aec1fd840701fe288c24483971176277c8e988a113f60c141928cde819f0344050810f119e24bc0f08a190876033c04191ab05e60b741fd8407147228cc511816d0242025c7b240d1898a130c068410f815e1264068c993019f48bc0688a39097229040678a1901420ab446740d18142233c5058a41061205b41ac40cfa45e282c184824518bd02860508a0b063602840ca8a0a81433e94050899305ea28ac06781e3098612e450c8a4114720c240df8895077e3f1a050c2f514560c4c0f4808d021e014400780a101a10c4e17a84c514550bd619c89ed240e02941998ec7148217ac0fb80cf065627ec8aa831302ee09bc35d86c30cee0bdc51c86391466336c17a432ba40e02941998ec7148217ac0678051065603540f1865f060a0e7c7964339a40e02941998ec7148217ac06786d300a20cac06a81e30c2a40e483180f9060a0d944fd4333819e481c05286d300a20cac06a8993066603ec36d8a19013638ac4fd91fb0cda1b1c080833887db05ac056439f813628621afc1e319da414a1acca0b14321b3c04d92aa8607284c1688af485671af4875428f8d861aec5f3426b9d4e27420edc2b32001072e0b5865f1b81070674c84248333197c76b417f83e63a220b7c4b71add052e3048594822b0774041835e8137026c763809b094604540b781990296070425888d303da02bc8228a4124ae283c05290a505c209640bf41c18296066404d816f015e04542518a0511963f84495904514560a8450f8407219106660b78199145e129451e4199896212ac514416f89463ebc0b74173822e05ca0b7c1990956045404d84a303b603fc0da8a0881ff045c07f81c1147103fe08b80ff0382233207fc5651fc6029436581cb022e07b41cf80ff08060a840b7809103aa0d6403e868c82df078c8ef85791fc6) (ReplayFast.packedGroup 6 0x30662491f50f4501461c28050807b2cec060803c849f405400142358516000a0ddc24f046a06ec34f8001044a09544bc844484ab08d40dd8001202a3b1c0bf424f846a02241228f2a848f0d4421a42378112490415e42358112190a0ddc089064e201c7e18089064e06ea0dbc32503da05e425e8227036e045c7d44227864a06e40db937d0d562c2a10fc2cf1d01024604881c92091086625a912c8367101c0d942138112092a067c0cf0f3a0a9205dc0830175083e32f8e5c83f31b0c0fc414d85ca05343568160829b05341c38df11d31081665c8c51188630fc6278b7b09fa1a6a101c7ef010107de04080fb010d07568cc8ae6805700ac16b4137a61a125c1d483e9261e07640058011026d054e2b28274829b1194328400980be002486840bb87fe3dc2028c00f070e00040a68e990176014402a81530072037474980df8252393a06ec65101b902ee007807100aa00047d8834d047a058c7f48c5d070e2f3472780df03e604a41188235017607520a6c14d1d31075602991d6829b117c0a641d197c22dc402d40dd80a6477405240d78142058201ac3890002484c01a80d7053a022412585fd0aad035e01a8383000231240e881d516760a7420492f504963cd4157403581ae0004624803501ba2cec0e840dd81ae000462483830c8a190429a8e190112022c226828b20aa13c417140d780020e2406e853518922d3c11f829d01ae16ec14591770ae20e8462e40dd800231240e883830712000459d80d701b907562da8b3a83a300040e88e9b069107461c483830002101414582d6838317dc19741bb99461a9a0d0c81720ae414a0c5c57f0315066604b81958afe375c770418b8da216aa075cad1087e03ac90e417f9f02037680f83748183188471440b383e6156a049c0b30182243449683d51251021618c8f5a808b02140ca8b110246075458a8015059607dc58b80930382273c5698f3f0ef61d940c589010eee376c10180451fbe08147cf877910061da43bf873703a20c2436588a502fe070c555865f0a5a3cdc44c8267105603720bfc015010a075458a82cb032a2c440fb8b17012607044e78ad31e7e1dec3b28fdf040a1dfc3ba818b03a20c2448081dd11462c4c1588edf239e05fc063808309c5024e04281951622048c0ea8b15002a0b2c30a81f7162e1b2c0c589010382273c0ee88a322de25d40258db52122024c77585050a522aac392830f0ec61ef43e28f9f08ea099485392a70cb62c4c3ec85431dbd06560cc897503aa2c540fb8b170d9607044e7818b120207cc8b78ad303a20c2479f877f0e6e065482f81a1038e03e477680411fdd066600a81bb245e2b4a042c015151a02144ba81bb22f62b4a049c16b05aa012c36581dd0c2604847759091264a363410787250a4a14a42f18093012e1da47fe83450a8a3cda042d16f151a075458a81f7162e1b2c0e089cf15a607440428cc1056235b4555408583ee2c5c0e881c1139e2b4c184801503aa2c541688a8d05b21b2c0c5890103ba020c0428aab062230f2042cf3f0ef2200c3bb87690efe1cdc184865f010a066479b839d1a3a20ac85787611b5107460e081d1139d07de0ea81f71c4e2b4c58a855d002a0b4436981c1139e062c48086db21d200842428b0483ef00544ba81bb15a60c7c00a81bb1bfe2b4a0eac6e1031624040e089cf03ba07549458f0321d2128c1fd8b050042025c04180c30e221c54398877d03ee023458b41f7831624040e089cf03ba4c2479f8aab06822b4a0eac01512ea06ec8bb8ad283a312dc01041c1838202bc4ba41c1a2ce2b4c0dd8014831711e4160818b1fae2b4a0c5c051031506ee1678478832b020c010418b92ea0b3c00a417f837e473c2458f30817302e4155412d880220ba010ca13004205fc096833f1572014447b8f0324e20fec54282c3031504b60bf80211426003c04086e122ee02249038ab911ee0b3c5a4818b07f64d6404382db150a04b408f8af305da100405e8ae9012a1c2c022418b9902103c2038bd915e505fe0108a1302fe0204025920711ed05fe0108a1300a20cfc47b8ab903ca1b8489a90e91e0649c45798ae907f62a142bf82c323c61fac3bd821f069e1d946b38fdf10c62bba046c05105ca0aa2010c021011a103c640408d80420fec07f8021011a0fec7c088f702fe2ba489a8a130102012c221858d008a161c290841504262a1426c81c1170905fe1c5802182fe0fec04690eb17ee0234509922f15ea020416a8af30da22ae4010877b101a44e4577818b04b22ba20c5c58f1d7223da0bfcbf715e62bd40bf8081245e237c55c417f811a05fc6ea8ab882ff014447b8c8115e62fdc1819085080e2ba2046c08d0dca2fdc5798a130dd22ae40bf808110be15fc0998ae8811b1b945fb8af30d7a1b2457a8a1307f61ba436d8ab902fe24ac010800f01021dec406913915de2bcc509825915d2163c47b92af111e07dc8af8f0d011a0dfa0bfc17f0db62bda0bfcaf315720c0c02888f717ee421457486bd15ea1b4c0f283350efa1fdc3bd880d0f0202bc043830902660fec94184a31f2a2bbc309863702b212042d241598b3e19ec4124133880e320207fc0890b7903460998392819f244c6f1890c8143003c06780ff07120e04050838714fe02bc13b808f253a01b41d78bbb01a103fe53f85130062016405781f32636)))) (q (q (q (ReplayFast.packedGroup 6 0x340228021028a100c64081b309e101ce1248073017d034678a82ee817f3a64058c331012713c401040739d3200348fa406b8142001e000840f1d36085c035800702d2042c1c9406b87163204039806b01122e648829135068a0ffc13140738716024a032c05500ca382c0588073085d024e0008217081e03fc04986e519ea228422192250871024e0498217080a0fc4372840f0885024e0f88e9880db039c02c406b842e00041be8139229201ac0368c49017e05fa036c0d100d709e409c81bb0656023c03680691d5a051c0358237001a09143738d570fde0a4c071406b8272051c07f83fb0322023c0358331000e0d4c044859b014a06a48ee825508ca1fbc1c58092828f023c0368331070614cc0fc83070c02000a09cce99081e101407f810b844a1092072c089029e090c0728bbf17660eec74e8bbc81cb090c1de80e51d3a350a072c3bf1d3a348a064c1f30d7615548758e43015342f41f592b503b1015e36a82de809310fc5bf8020806704d40408147158200cc55d80490042280489a8abf0a5604e402b8ac3015e021c3099215054618d44058803041e2a4c33b88091bb6062a024ca01026a020489a8abf028e2b0429580331576184c09c82a315860a6402484b925060fec2038ab7012e15fc0ca8eb1072a1fc476c8ffd152501260198abb028e2b043098135010244d455f82990092101c0548a7d176e07d40918a4f247e160416440a9826a020402490e90d7e101c0f981290152042c69d40a9880e43a435f82fd03e60d1c0ae80a901c9012609c8ac3157a197409a8081015e0ca45009135157e051c560852b0546021c10e80331576221c14c8ab70192025c38c857f032a180c024839907361fec3f987750f62200c8e783e30bd209b20a3c135010244d409c82a315862afc0578087043a00cc55d82990dc249c48748a7d156e048c30c80970afe051c21b8abd02da112a0a3c139158604d4040927114fa0a6437090e9156e025c0198abb024602bc043821d226a2afc2bf86190546072c549928b0996141c188817c827304d404080331576126416c8020826b0a64500804b02722442089c36703e9043e36586130446044c3778ec50f7a16747094033821e0a6412c8fa7156e0d8c1328ac10066020489a8abf019228040b890be806700cc0108265158208b4043829901f604d43998727028d04d61438269045a021c019802101f609945608259156e043c7d381350c560a6413f93710cda280487c858f25be2afa143c269006600840878089045a021c2548abd08ae0a1c437427f810e0874549805b1cbd09a61328ac100660084116808701f6043c6ca841705322b0c90a84b508a21eec3968147828e2802019c10f1b2a105c7d3836304b22adc116808705320a4416e8abd1586473c3e587af217e2afc8dd822508aa114c01992e084cb043c1328367004109960879271010208b4043821d026a18ac07d912920ba0b6c54982650ac61db4561422d821e0a6405781ed010207841168fa726b20d8c1fd827f23622f0455b8f99157d08b60578a0101022b040f6822d17822afa116c2990b1e096455b410f821e0b8c23c4169800e1012087ca7d03e605a40878ac082d32804165847882770b9485b406380c61c0c04a8168803f03ec09d801f0de905a60b5816907b5013e2a0805f0032013c27686f90dfa1d343a1870704d208b2039c0731c150b6614c86db21d22adc04b80af010e07cc7448abd02da2f341fd9135157e087419d82e505b22b045008a7d1d62048c3fb873c86771b6c8748ab7179a44d455f80af010e087414c833b00820e249798a010e322b0219dc1f31d122af420c82990db643a455b8097015e021c0b6821d07be39d453e811b21260cea0c5c18305320c4486691b51e76293a02bcac3226a2afc05780870876132c02b8abd1c860fec203865d0d7a2adc2bf818b0fe61fdc40183e1041e29f48548a9281e7025c07943a1812e3a7a06bc00101ad0dfe1bf8266873f1f8c15840e381c630f2183c089201d02ee0ee80ba841f0c1c107435f85a60d7a1cbc001099102ce05780b2832f002c23f41918112490201bc03709b101de2a68076825f1b3c0cb405d825e064200fc01f00b901fe150807e870b0f04979427f84fe0a62079c3fd01e506b620081ac82271b2c46d4075822601d21c0c56512b50dfe20c82a885ab0b54624425b87fa0bca120c233197905360a6838e83af096c5c481d704810dd604d8a0081cb03941fc40d38aca34946fb8eb68073034c01c40b181a602c2051c0d3014509ce0698272828b034c0a240d981a603620d4c0d303510036069800c86cb034c23340c981a603221acc0d323650d460698d58869f034c4d3434581a6319a1a0c0d313d10cfe06987908673034c70d433381a64d92198c0d325390cbe06987b48657034c80f408f81a6023a18fc0d311650c4e06988c6861f034c45c430d81a62312181c0d311b90bee06988d485eb034c46442f381a6239a174c0d3116d0b3606988e88587034c47742bd81a623e215dc0d311690ace06988d28563034c48542af81a622f2155c0d311b10aa606988ea854b034c478429981a62392141c0d3120d0a0606988f284ef034c47d426791da034e00080d281c733a41108b5881a729fc20880e301a5098e4b8908283ef07dc010425d94ae294a12acbab093d) (ReplayFast.packedGroup 6 0x4bc13b8023006a1bca097cec7003608540f182d3066a1dec39381bb02921a3a068c2d3024224647ee90870e5502660738d41050101e603c847922ce02bc76382e080f3006c0578ec70562260402580a48037459c05781ed1d8e18bc7f186e101124d6426a91c5080e04dc097801b01a201e404c40d1806a026604082770096287200dc3fb1d32006c2788033010209dc0688aed03c631ac09f804b024e0264419412f8dc24714057935903da1354203813707f602248b38ec7025e059e01a84f0825f00cc13b81f901a22bb493788610a420b045b98a8880f3090c0d88238807f086c1608161053e03740448125004604248a48cc322de02340c48511007e01e41608089011a2edc74c8242824b008c98a40efa3e2067a046c12f01de058c7819271024a101c04682b3146e289c4f88a1d012e048c4cb8015141e1b5415981df01063c3c7b2830123ae059c7c3914f01f904be1fd8f0281f302244e640ef82c60054781840701de28444c582f51e4e280a077c6e101de13bc2fe8e2081df049433c8f032516058c05084cb0dc207cc07780fd01f2194c7f284830712074c73b40fd9ae2275207cc61d0d8a07cc31381631e060fec09d80150afe19e494580a10996128c93886e101fa04bc07c913b069a10bc1d284a0827700542bf86cd061a261c019809703ba020c6de40fd860203f48eb412f802a1b3433c813b0aca0764010808713ce0b7c097816713ae27d209dc01524a63c14187412583e63c0c30f812481af00543668df90626021c928925307ba3afc0c98776814337c4035813a80df035c25d90731d8e1a7c34e806f0141035e25d869f0d3a4baa003c00701ad00f6003803c843b001c12e402b800e00aa022c007008900560038014842f001c2374215800e0afa107c007042907fe003827282a3001c0a841f9800e0a8a0f8c00705ad0766003836483af001c6c041cb800e0e7a0ddc0070c9106be00383408353001c5c84195800e4ba20c8c00721bd06360038ab28317001c59d4189800e14e20c2c007063d05fe003893882fb001c565417b800e0b0a0b9c007137105c60038ae282d3001c54c414f800e2b720a3c00705550516003899e8283001c4ad4139800e2b62085c00714bd03fe0038afc81db001c4bf40e7800e2b9206ac007163503460038afe817f001c53a40b1800e2c7a03bcec70d3e1a741988cd11d8e0cc434f869d016213a485e824b00ee1a4c702859081633b1c34c91cb21721a7c34e84f51c9602c203bc699239642e40a086930d3e1a7471a81ff1c963b1c25d84cf00ee02c61d180a080ef0e4415a80768143023c1254093840600d601a80758112325201ac03500ea40540394075806a0e0c64083c9049e2e1a01ac023006a2e1a039c00100d301440398c811926022464a85a10ca2477403a80691d3101d600381610fde25f2039ce99011232548ee8023170e038401a800701c219440118089192a014423088c30fde25f415d856501263b1c284891a80d3003423080890ce20004070403587a23242011c249048a00d424d8022809b001c1c0895e8047001c03a8249192a01a401a800d009a008c0288001046a01cc0508b5518a2327c09f822102c20852050c68101271fbc0b091dd0ca22602039cb3917ba2f5c17c82210319008e0348075009a092464a8035087608fc122800d00462fcc5e7868100e608e41e583c301622f52011c06900ea01341248c95006a08fc1228093014231cc011843b017e203c3c487e90f0a1d3427f8c1b01a231fc82584c5010d03462628330817f0edc1e18c7f016302c464040a198d601a401a80930972091411f803500ea0924034804d0126325434080a10ada0f0c64080b1076e003405f808b1bfe23fc23586ff06b2156c23d8fa707a6000462140bf898a023a058c06f26260cc47e284c1035e4c3c6e480ed1dfa13bc5b2827c814314ec2a0853f182201bc25c83ac81270034236407580d20914006818e80d301d401a828b052e08fc1228249001a023c195833100d241946ff80070c0e024c2d791490142317423191d68127325400787ef052602040658c3c80eb00d4303828b052e08fc1228249001a022c18e8837192a024c05880bf00ea1fbc04080cb187a312c980868512a1032e00380d50aca0b844c040bf82e6003a058cefd054e2d941a44093898a3c22039cbcf179213fc1ab8da5246101361228c5c806b01cc1248245006a0134370800d1d323b9c0d9809280e701cc122804d04c20a2c01a8dff047e09240588d3701963a64010833105dd02c60398245009a098401a8dff049208fc80a80d0809b00d41228dff00e608fc124800d017e02bc0f9801d01620a2c6ba828f000216fc3d2804c816302bc7239015016102fe01a82451bfe01cc11f8249001a039c76380be81cf0a2c84080010ae2003c49587ef129630f201ac00d006a3a645ff403b800e035201ac07301ce003c01d8007001a000462482451bfe08fc1458189000e0c843f78dff0dc20eac01a8ee7030900ee003800d048a01cc80a80e7001e37fc1248c95047e0dec1c984cd080e0a2c0008c490fde4c9c0eb805300762e2c10a83851029039e0399015048a37fc124823f015e039c02a828b066205ec62e84f100b5039e006829702c10346198802101a2132a039ce99001a47d400380731d323b1c1248c95048a)) (q (ReplayFast.packedGroup 6 0x1e844844039814a00e4507831504c100e601c80a517b6261c00a830d010a069c0194085838600e650480a5061a00540068a0f0072261c9ac8a01080e280c036c06d121100e6504800d141e197400a808d140a0c34042892503c205b401c84011406096450381211d6602e44e9403994120214492808d140a03ec0c3800d141e129c18680151402132c17385650072280a046c0a5061a00540468a03001a3f8c50789870cba03cc019408d861a00545008403013602940068fe3141e261c1a78565034e08bc1b38cfb072a0f5c7dd8ede810b0294057800d1e06283c1fd84070276280a03fc015066606ba03dc1e1074101de0b787fb10423b32038d27500db0ee43fd4067801a2602031c063001a0ba2031c081011227340c24025804a07b426281ef06e63fca02fc3170155016e05d8da71d61014631887d8809f3c9c040403183ca0cd43bd880d0f821c9c0908eeb227224641af8fdd0e5600a4023852306d20fbc6cb4019812e15fc36a81e50efe1ddc3be87170f621fdc09683e324ea010c28285610abe3e4429786590fc21f64376861706d50026446877f0f6211f429f8019210a049c282802909ee025c3bb8769001208ac2a3804f023a1dac03f40279c4a009c02f801900c5004e2bf8a10801b00041938031053e02242eb80710062004c0338e010db612ec03680511d8e003402d407180a23a6202dc0b10486016a036d29308ba199c3514031800201bc01880510026133c191806d1d3212ec03880771ca20c9c130892b189101de8d78d9f23ca07ec218407180a2004c0368e99097601c472891af064e063a038c05106460c9c130811080db014474c806d00df001c0b0406d80a200c40098ec700da07dc03b869d09e101b600990150c0a2f74009869f17c201b401880770d3a08e2036c3230062004c2678ec700b601b469d8bb680db056c5bb4067802600c403791cb06aa0cb2009c001064e004c354829f0db6390c1938e0100263d6c43780511d8e008c2f690731d32209c0fb81d0802700c4193801280af008c12540518c120224261923a806302245e6929700ae1a4c261803100423b1c0438105064e128c95c86db01020cbc0b2805100ce01b40808001231901b601980ff0daa008404080fb16ee04f45434067806603ec2ff85e105a6414c36990590efe1ddc71e80db0c1a1adc39b8ddb03920714363819b0b262ad403e85ed0452064412891191489014604380fb00a1015e94b84c3006200847638087020a0c9c25192b90bae2f3404080fb1bfe0146019805b09b603fc15e8ab100ad00c694b84c30062014474c8bba80a30c9c36d86a30cd24ae483987b680634a5c03788fd177500be1528171005e2a6c560803113760454573866b00a20c9c0a54051805e2a6c0b882a5158200c44dd811515ce0144180808910dd014601889bb15822b540178a9b02e20a9408a8ae70976014403380fb1c8e2572033c32717c101464dd8ac115aa12cc57382a50106391c8c5808f064e2e82018c1b5054a02bc4ae81e102e23b1c5738ac1005e2a6c56a803114aa12f40f684d302f212f40f6832503724df495f891d02ae345201cc089080e34d2018cddd113a1fcc03e88031efe0c041a5402f82e200bc5738ac1030619dc15281c314aa160404a8fbd1bba26ec3f88ddb04a208a48e8402f830619dc6c386db097644540428e2f067a0c642b985dd01ea361435285930c4618243cc400780620a5c6248031052e00bc14f8039000e01441a6844880a30bac036400780620a5c14f8039053a00bc003862f00460144044800f178a01547278b3d01de41940838bb6805f0a2c018400780620a2c5e28031053e0a5c00780df00620a7c14b800f069a0a740b180390046014404480071d4e43cc7aa87730a36145c74180711a56019c3d28609005e040c59e8bb7046201ec1968b9a80cf10ec033882c80e300c414f8297001e0d3414e80511eaa3a0c3b9805502c6181c082826b160601442668bfe800f00c40078297053a008c04480070bfa023402985570495001e018800f053e02940038052806301c402891f500a2008c01880710002003c02a8039018232041c480dd1c9e2cf409480ef1ea9030604483fb04760082058cbef0b620082038c07101c100c60188071006208f40c7800f00a203a4235803100aa10bc2ef83390252040a018c0b1050a0224092800101820bac01880ed1f620352060c05100d60302076c1db05d50386044812481ab097c21086c51cd102c60118212813b05f41ff817a80e700d40704003800601ca04cc035061501e60cb809d25ca08cc11882091d79006e03c801b1d8e03b404c821503c6035415880b11602100c6408407161e20bc430870f05820b143d58a91128206dc58e409981da3b1c0448c9500f2459c0738281026a04cc04c40d581da04fc7638079003608540f182d3066a1dec3938eeb0506035457c812f0267100c09940ed9d8e01e400d9167015e03b44af82e91302020420181e51902101c4b98719126504fe03c801b22ce02bc7638259027e03b44af82e9130225cc0ff86d5112e21841b182c71f4e251209fc2591d8e022464a80790036026410a813f056202c40e58b0f112e21841b182c51f4e2a4204cd1671d8e039c1408135159e02640f08035105e1c3c3d5894108fa2b8425e8d78827f0964763808900f2) (ReplayFast.packedGroup 6 0x14d40448005004600e414f802b22b6381c8a48105024a00dc30d861f1c62392c39f84cb009100de01b8039804605841018089000a1bca015c02301120a2414f9177024a0a6c015803d048200da015c00b000a1d14015809f05c630f41028309048d00de14f8fe4804b0fec122823a800b00041c38035000a05841014005853600140008024800b0004044837907060e1c02b818b1d324524049843b01120a7c230845b038200d400240339e7e1dfc3ba8737061212d432e80c7033a111c7c94025806a123a008c2d11969000e16080250066004440a892b006e00e40d2808b06a224740d5822716ca0adc312828d000603aa01cc03700220c94019892b102a009416080391ac244f4718843d05120a7c0f88068807300dc00888150066009416080a300720a7c14481f100d20e3c87c80dc807304344408d5b02622d9411881750512082c0c4836107cd00de00882c101123b1c0078c950fde032c8ff40338582045c0af8117064a47fc0448fc9098a06cc04c40258582079c0198325004900ce16088151b3e09c488383251b2a3e9c97083731aca0a24104935d002e4c64339402f83b2325200ec6cd0806159425b80768023001c14a400b8066003401c80890016004401780af003a096420382f1006e01140478ae6808b15946988403054a099c03182a9059a17ac087403782f6039c0b88217008a17ac06a401d805e02bc008801d007611e200ec02f015e0044005800d0072013401b801d12bd00de006800b0022013401b80390aca3adc3fd805905e60ee41334059801a002c008804d005e02bc01c8059155a256202cc037001a002c008804d0072159475b87f310061b44295802f015e06b432e84ab01a6255413d8301212217ac5638ac5004b045c012404d95ce075456f82a5159a1b34038402f8022002c00680390652013402c802f00ba2b9c56f82a5010a2b3202ec0370a56037c2b28eb70ff61fcc39b87170eea1ea4401805d0106016c0ee835b01860f64564804b038e19748e787c70bd2390202ec2f303d6099a02cc17b02e6039c0be814f03d61f2c38a80ba809b02242038023047500460118035002100de076809c802302240088407047500be1578173137a26cc03689b680230224005802f00221b8401b8607037a01345d29067074e01ac1c6404d899e1b84044809f014204da01bc0890ce10046006800b009a00bc370808909964a2c92f929b006e01640088397087d00462198e991b560044869882680b3132c19485e124960164156817b05020dfc2b28d3e80b305cc4de89b3114e26da01bc2cd136a020c01b404d81121b8400580af03da4d647f08407026e059a01bc045059a2b5c562807b12ad00be30f800b0dc20964602808902cd007607382810b1e2b3a005c00b00ea096400e804d005e07a401b8371000206248238118809b0074005805900ea0a4405880890c3e2c9c000804c806f007400580590162036403a829104b200340448fa7006e462c0f4802f0dc2498c08d81cf009a135426c82c107f601748b684a3011200e42498c9502a2487c032856502f605cc0be8169031a012c07d809702d63e5a032c281137a2b3c54e804b01f6025c0b58fb480bb0074060404d801a32543f7804c806f005c21685fa8017007403a800b06e60ae47d38348803b01d40f9801d000e376200ec075016602c404480b9003a00dc24892831fea0ddc5bf4037825607cc9c48e0f06e61af487283b521d60e94054401d8256032473181f3052209640068c8f003a0194053801706de10b402e8e9927121af401b40b980ea04ac00380e480eb003404480db00ea27341404075817203840178f0307f61b84874927101b602c4006803900ea15944de8adb159e2a0c0ee8083012e02ec0918f650e1e05ac6ed8a9d2156070c10e40e582ba039473a40e181d2036c058800d0112038420380ef08063202077c0390a5618bc14082cd0aca17ac6a38d4b0352182a070c0e101db100c12d40e181c227344de40e981b602e40f980b1001a12e472184eb25061b240178407007214ac1fd808901d20fec04480e081d30abc4d98199192a00d46bc40e18072273406fc28100b62b3a06dc0b102e605ec0418023170d02e601c80b902f6245c0a040b9817202c406c800d0072030407c8281137a2b6c025840302423a8c389870f0e2a1c9c3d5807501b6054425c80df24be2b3a06fc281012e11f41ca8ed9153a05ac39e40db8242050a060c00d0112013464a40b98162003404480b90972030206ac03902f600ec0a080e70272012c0aa40c1805e022401c80c102f600ec0a0817301ce012c25b8c4906862da2060c0c1007102e60178039017203064e6808e81730364022803b028205cc0738531027102c60f684bd24ae00bc0da84bd015e0034044803900020b544ab895f009a12c46a1408f92be0a042d18ada807300540068a0f06ea023c01c8a091402159425e80891a8500e60198015001a283c2b2808f06ea022401c8a05098a350a01cc08f015e24940068a0f007200542f5810f114e281c12c8a02811f0034507801500721b44186898703ba28041a78565022a069c4f9822f0386282432e81a301e60c0450184071afe07d4137851c811b101c0fa40858cba03ca01cc015001a283c186803913e6280408a8987013602943709359238a101c5048a031e46))) (q (q (ReplayFast.packedGroup 6 0x42dc0448c95189200b4340932104422d52001c00d004a001c00d800501c6000c0048023011239cc1c78e91265e0044005400d8046000c0068e8b05b63d9c0294025800600049a1402385fe000a005c00b000a008c0038089020a00dc01380248037000c014801b053e1942014c06f00370b94001c4790036003c0048201000a002c00180cf00760d1416782d100ce160404a82531e7d006e23c800f001202241608023102a00ec010802525ca015c00d80050016033c1a280d906020c9c14282cf05a225c420986d51da205ac6cf80cd130215fc04b877712f60e541f2400f88f20b040038161053e0224092810900d203741c7932f001e0f1a013c24d0089004603c8010804b0d7400840218412004200fc3cd002100767a1801080373aac0084019841a004200ac2330021004e1188010801f095c008400d85ca0012004c053000b00146ff831b000b003400a800b03c60014004800f002600640148ecf0efa1fdc317801526b2216442d83fb080e009450840198026003c00480050dc2002c01a8015060a4d648e284070032081c4fc806d13ed0066002800f0112002c1808009002a05dc0558d551f0e004407e805705822faa009c01b001f0024006800b03c600d400a80271d9e1dfc0078997003a2872007c015001600340f18005004e3b3c3bd8727001e00243708029010e004c1fd807f1afe3f042cb839506da4a6c0df8a15142e12e424a81f7250e0b8c73f4013801600340f18009004e00a4043885b10b20054767877f0e6e1ddc00780131ba2006402180b5003e06741ce8a17038627d200cc00b001a078c002800900520054767877f0e2e031409681c7142202b492f8407004212e40894013801600340f180050012009c01480870dc218bc251929b03c600a442c8015080e004c00c4029802a026c2018152804f003c0048005001a002c0f18035002a0c048eb822f0082009c18480871306100c2b282c5023e477c8f188e30d6e1dec4c587651299009e1808005006a475c007822f0082070c004800b002a28741e982a1011a289a007c009000a005400586d5006a004404a800f23ae009c4cb8a1d0106100c0c08f3d07a61c3c6ed803c804f002c00a830901f2021a007c0090022003400581e3006a0054767877f0efa1fdc00780151bba00744cb400f806a28740078086803b005404d84031add003e00280890022002400a800b001a078c76787771bb637ec0fe800f0b021b84317801d004e006425184b9142e225406b807d218d006600a801d10b6078c76784d124ba0fec00c8a10804f0054004801d10b60044005800d03c63b3c3bb8ddb1bf632542a081fd04521dfc39b800f0b0200840fb84b5015a00cc10c839d142e009c4fa8b3905123f42002c005001300d4044802e800b003400580a5002a479c3bf87770e2e376c01480090062001403f4009805200e4262804b001a029401a824d000a01fc02f800880730054006800b014a00a48f387771bb61dfc38b80351d6a432435d83fb080e00c412691d3001228741fb8a268013002c00a91e70efa1fdc3bc88030efe1ec438b877705a6078c004809b07ee159444c89f680131da400a800b0daa216c42c8a11040e27d404b857f08fa04b401c9275248e3ff4030853f0a4e00243078efb0ded00c6044800b002237ec79e822900fa4b92014c00d006a002c0528031002a479c3bf87170ef61f0416986d50052287404d840307ee020c6b78a271e7a060412c84070022263c2cb8613012100a6006803500160294018801523ce1df43fb877f0f621c5c3bd87c103c61b54793830922c6216c42c8021000a01fc508857f08fa42fc096803924ea491c02480610a7e141401480470a4e285c06883f4800b022420380048063005416981e30daa021c4cb809b08060fdc2b2898b04ea0964018898e80970294006800b002a479c3bf87b1006a429412c83490766289a024c77910061ddc32e8051107d00f6188803d008309bc44881d305ed00f6114822f1bf6004201ad183064e002c0068261014a0b4c23c400d811200341078c94800b0054078800500d6075a00cc0191d7d009600c8038802348bc01a8025001a002c01e805914c6021c79f877b0e920124020800f00d601540298201042200449388a608093002c006805914c600d40438f3f0efa1fdc3bf87b10f02022464a80250daa01340f2803d0096013c02d8a59080e09646408f0314ba168453082d10c26012202dc4011d6242fc01c8a6106c614840a64059801a022464a8035004a0134005803d0806159464089a1080e29a402d82a114ee0b04022404f9276013c487404b801a022464a8035004a002c02681e5007a0bb4025877f0e2e04b402c84030aca3a8c4d04059807a0134025800b059e0034531808714b20c24203825916b2320452e824502422c9405b80bc806b0094005804d03ca00f4057801b011232542b28081059e0bb4025877b0efe1c9c38b812d14b209647758a5c804b0034005804d03ca00f408580bf011200d43678c95004a02bc007817f059e012c19a8b4d0efe0f0c1e78eae804b32540858035028a3cfc1848083096e1dfc6e883c3004a314a026c14705f6022464a8565001a0c0a024c15903410116370802b16e638441f9403d801a278c00a80f913b500e62bf8d72805701ac01540378526475c10f833e8057) (ReplayFast.packedGroup 2 0x32004c00700060c6c8b780090112015c005800d9ce60e3c748932f0041002e74c80070006000499e800900164cbc039838e8017000485b800306360c8c00e801f066e004c00a81cd039e001c0108d6700160a2c30084f50032005c07b92bb071d002e000800700060c6c8b7800501c6007400f80210646)) (q (ReplayFast.packedGroup 1 0xc000802b03163002003c001000600ac0c58195191200fc6244003800e002414f800f000a014c0008003265e01a41c740038006000418d801f00d2) (ReplayFast.packedGroup 0 0xc0358007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26660 : (runProg 6 (evenMask 217) (s26660,get4 s26660 0) p26660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h82 h86 h88 h90 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5259 u84 84) u102 102),Z917,Z917⟩,⟨Z2040,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2040,Z2040⟩,(R u90 Z3001 90)⟩,⟨⟨Z258,Z4464,Z258,Z258⟩,⟨(R u90 Z1317 90),Z5606,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3195⟩,⟨⟨(R Z483 u26 26),Z4886,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z5816 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2549 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3366⟩,⟨⟨(R u79 Z659 79),Z5056,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1854 100),(R (R Z6951 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u63 Z2815 63),Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5287 u84 84),Z990,Z990⟩,⟨Z2108,(R (R Z7456 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z331 79),Z4628,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1337 90),(R Z5673 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2347 u111 111),(R (R Z7566 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3224⟩,⟨⟨(R u15 Z519 15),(R Z4924 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1540 86),Z6713,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2647,Z7806,Z2647,Z2647⟩,Z3418⟩,⟨⟨Z696,Z5101,Z696,Z696⟩,⟨Z1911,Z6988,Z1911,Z1911⟩,Z2871,Z3668⟩⟩,⟨⟨⟨Z141,(R Z4056 u84 84),Z141,Z141⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5311 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2143,(R (R Z7503 u24 24) u88 88),Z2143,Z2143⟩,Z3099⟩,⟨⟨(R Z376 u24 24),Z4766,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1394,(R Z5723 u102 102),Z1394,Z1394⟩,⟨Z2381,Z7665,Z2381,Z2381⟩,(R u127 Z3253 127)⟩,⟨⟨Z586,Z4984,Z586,Z586⟩,⟨Z1659,Z6783,Z1659,Z1659⟩,⟨(R u49 Z2707 49),(R (R Z7843 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3465⟩,⟨⟨(R u15 Z727 15),(R Z5158 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1935,Z7032,Z1935,Z1935⟩,(R Z2910 u88 88),Z3719⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4228 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5479 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2180,(R (R Z7519 u24 24) u88 88),Z2180,Z2180⟩,(R u63 Z3136 63)⟩,⟨⟨(R u1 Z415 1),(R Z4840 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1432 90),Z5746,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2514 49),Z7710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R Z615 u108 108),(R Z5021 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z6846,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,Z2764,Z3561⟩,⟨⟨(R u15 Z763 15),(R Z5220 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u47 47),(R (R Z7123 u44 44) u108 108),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2965,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5263 u84 84),Z960,Z960⟩,⟨(R u100 Z2062 100),(R (R Z7348 u44 44) u108 108),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u86 Z276 86),(R Z4519 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5624 u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2295,(R (R Z7551 u24 24) u88 88),Z2295,Z2295⟩,Z3200⟩,⟨⟨(R u90 Z488 90),Z4901,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1516,Z5822,Z1516,Z1516⟩,⟨(R u49 Z2606 49),Z7767,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3376⟩,⟨⟨Z676,(R (R Z5064 u84 84) u102 102),Z676,Z676⟩,⟨(R u100 Z1863 100),(R (R Z6955 u24 24) u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u127 Z2837 127),Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5293 u84 84),Z1023,Z1023⟩,⟨Z2116,(R (R Z7489 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z341 79),Z4733,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u31 31),(R Z5679 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2355,(R (R Z7626 u44 44) u108 108),Z2355,Z2355⟩,Z3228⟩,⟨⟨(R u79 Z544 79),(R Z4929 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1546 86),Z6721,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2662,(R (R Z7811 u44 44) u108 108),Z2662,Z2662⟩,Z3436⟩,⟨⟨Z706,(R Z5129 u102 102),Z706,Z706⟩,⟨(R Z1919 u102 102),(R (R Z6996 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2883 u24 24),Z3677⟩⟩,⟨⟨⟨Z153,(R Z4088 u102 102),Z153,Z153⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5445 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2153,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2153,Z2153⟩,Z3115⟩,⟨⟨Z380,(R Z4776 u84 84),Z380,Z380⟩,⟨Z1402,Z5727,Z1402,Z1402⟩,⟨Z2393,(R (R Z7680 u44 44) u108 108),Z2393,Z2393⟩,Z3264⟩,⟨⟨(R Z590 u44 44),(R Z4993 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z7847 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3510⟩,⟨⟨(R u15 Z735 15),(R Z5163 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1940,(R (R Z7068 u24 24) u88 88),Z1940,Z1940⟩,(R u49 Z2921 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4245 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5487,Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R (R Z7524 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z440 65),Z4852,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1445 u84 84),(R Z5789 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2530 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u15 Z619 15),(R Z5026 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1788 u36 36),(R (R Z6874 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2776 u22 22),Z3589⟩,⟨⟨(R u79 Z786 79),(R Z5239 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,(R (R Z7147 u44 44) u108 108),Z2006,Z2006⟩,Z2976,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5277 u84 84) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z7403 u24 24) u88 88),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,(R u63 Z3023 63)⟩,⟨⟨Z300,Z4532,Z300,Z300⟩,⟨(R u90 Z1326 90),Z5652,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2326,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2326,Z2326⟩,Z3208⟩,⟨⟨(R u90 Z495 90),Z4909,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5840,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2623 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3393⟩,⟨⟨Z688,(R Z5068 u84 84),Z688,Z688⟩,⟨(R (R u100 Z1869 100) u108 108),Z6972,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u127 Z2847 127),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R Z5298 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,(R (R Z7494 u24 24) u88 88),Z2130,Z2130⟩,Z3073⟩,⟨⟨Z349,Z4743,Z349,Z349⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨Z2365,Z7642,Z2365,Z2365⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z555 79),(R Z4935 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1629 u31 31),(R (R Z6726 u44 44) u108 108),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨Z2678,(R (R Z7825 u44 44) u108 108),Z2678,Z2678⟩,Z3452⟩,⟨⟨Z715,(R Z5139 u102 102),Z715,Z715⟩,⟨Z1927,Z7009,Z1927,Z1927⟩,Z2888,Z3686⟩⟩,⟨⟨⟨Z172,(R Z4155 u102 102),Z172,Z172⟩,⟨(R (R Z1153 u24 24) u31 31),Z5457,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2159 u44 44),(R (R Z7511 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z400 u88 88),(R Z4782 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1412,Z5733,Z1412,Z1412⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z7687,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,(R u63 Z3269 63)⟩,⟨⟨Z599,Z5001,Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6803 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3522⟩,⟨⟨(R u79 Z744 79),Z5177,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,(R (R Z7088 u24 24) u88 88),Z1944,Z1944⟩,(R u113 Z2946 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4320,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),Z5492,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2209,(R (R Z7529 u24 24) u88 88),Z2209,Z2209⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1471 u31 31),(R Z5797 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2535 113),Z7741,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3320⟩,⟨⟨(R u15 Z634 15),Z5034,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1799 100),Z6891,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u86 Z2783 86),Z3602⟩,⟨⟨(R u79 Z790 79),(R Z5246 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2024 u111 111),(R (R Z7165 u44 44) u108 108),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z2987 u26 26),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R (R Z5282 u84 84) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2084,(R (R Z7409 u24 24) u88 88),Z2084,Z2084⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z315 15),Z4552,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1330 90),Z5660,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2342 u111 111),(R (R Z7562 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3215⟩,⟨⟨(R Z507 u66 66),Z4918,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u86 Z1535 86),Z5852,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3399⟩,⟨⟨Z692,(R Z5093 u102 102),Z692,Z692⟩,⟨Z1885,Z6980,Z1885,Z1885⟩,Z2855,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1059 86),(R Z5304 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R (R Z7499 u24 24) u88 88),Z2135,Z2135⟩,(R Z3094 u44 44)⟩,⟨⟨Z360,(R Z4751 u84 84),Z360,Z360⟩,⟨(R Z1389 u95 95),(R Z5718 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u112 Z2375 112),Z7650,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z565,Z4963,Z565,Z565⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z6734 u24 24) u88 88),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7834 u44 44) u108 108),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3458⟩,⟨⟨Z721,Z5145,Z721,Z721⟩,⟨Z1931,(R (R Z7017 u44 44) u108 108),Z1931,Z1931⟩,Z2906,Z3703⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4217 u84 84) u102 102),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1174,(R Z5473 u102 102),Z1174,Z1174⟩,⟨Z2170,(R (R Z7515 u24 24) u88 88),Z2170,Z2170⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z405 u88 88),Z4810,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1423 90),Z5740,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z7695,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z608,Z5007,Z608,Z608⟩,⟨(R Z1734 u36 36),(R (R Z6834 u44 44) u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2745 113),Z3539⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5211 u84 84),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1950,(R (R Z7093 u24 24) u88 88),Z1950,Z1950⟩,(R u113 Z2955 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4368,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1271 90),(R Z5589 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2229,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2229,Z2229⟩,Z3177⟩,⟨⟨Z459,(R Z4874 u102 102),Z459,Z459⟩,⟨(R Z1495 u95 95),(R Z5806 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2543 49),Z7752,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3351⟩,⟨⟨(R u79 Z648 79),Z5041,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1847 100),(R (R Z6927 u44 44) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2806,Z3615⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5253 u84 84),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2029 u111 111),(R (R Z7309 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2992,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5260 u84 84),Z922,Z922⟩,⟨Z2046,(R (R Z7317 u24 24) u88 88),Z2046,Z2046⟩,Z3003⟩,⟨⟨Z262,Z4472,Z262,Z262⟩,⟨(R u90 Z1318 90),Z5607,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7548 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3196⟩,⟨⟨(R Z484 u26 26),Z4887,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,Z5818,Z1503,Z1503⟩,⟨Z2594,(R (R Z7762 u44 44) u108 108),Z2594,Z2594⟩,Z3372⟩,⟨⟨(R u79 Z660 79),(R Z5060 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1856 100),(R (R Z6952 u24 24) u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u63 Z2820 63),Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5289 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2110,(R (R Z7480 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z334 79),Z4661,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R Z5674 u102 102),Z1341,Z1341⟩,⟨Z2348,(R (R Z7583 u44 44) u108 108),Z2348,Z2348⟩,Z3225⟩,⟨⟨(R u15 Z531 15),(R Z4925 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1541 86),Z6716,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2652,(R (R Z7808 u44 44) u108 108),Z2652,Z2652⟩,Z3420⟩,⟨⟨Z697,Z5116,Z697,Z697⟩,⟨Z1913,Z6990,Z1913,Z1913⟩,Z2880,Z3670⟩⟩,⟨⟨⟨Z146,Z4080,Z146,Z146⟩,⟨(R u86 Z1112 86),(R Z5312 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2144,(R (R Z7504 u24 24) u88 88),Z2144,Z2144⟩,Z3106⟩,⟨⟨(R Z377 u24 24),Z4767,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,(R Z5724 u102 102),Z1399,Z1399⟩,⟨(R u112 Z2386 112),(R (R Z7668 u44 44) u108 108),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z587 u44 44),Z4989,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6788 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z7844 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3467⟩,⟨⟨(R u15 Z728 15),(R Z5159 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1936,Z7034,Z1936,Z1936⟩,(R Z2911 u88 88),Z3722⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4232 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1181 u95 95),(R Z5480 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2181,(R (R Z7520 u24 24) u88 88),Z2181,Z2181⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z426 1),Z4848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1433 90),Z5750,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2518 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z616 u108 108),(R Z5022 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1765,(R (R Z6858 u44 44) u108 108),Z1765,Z1765⟩,Z2765,Z3572⟩,⟨⟨(R u15 Z764 15),(R Z5221 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u47 47),Z7129,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2966,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5265 u84 84),Z961,Z961⟩,⟨(R u112 Z2064 112),(R (R Z7390 u44 44) u108 108),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3012 u114 114)⟩,⟨⟨(R u86 Z281 86),(R Z4520 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5630,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2300,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2300,Z2300⟩,Z3201⟩,⟨⟨Z489,Z4903,Z489,Z489⟩,⟨(R (R Z1525 u22 22) u26 26),Z5835,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z7768,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3378⟩,⟨⟨Z677,(R Z5065 u84 84),Z677,Z677⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z6956 u24 24) u88 88),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u127 Z2840 127),Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z5295 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,(R (R Z7490 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z343 79),(R Z4734 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u31 31),Z5690,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2356,(R (R Z7638 u44 44) u108 108),Z2356,Z2356⟩,Z3229⟩,⟨⟨(R u79 Z545 79),(R Z4930 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,Z6722,Z1606,Z1606⟩,⟨Z2665,Z7813,Z2665,Z2665⟩,Z3437⟩,⟨⟨Z708,Z5131,Z708,Z708⟩,⟨(R Z1920 u102 102),Z6997,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2884 u24 24),Z3680⟩⟩,⟨⟨⟨Z158,(R Z4124 u84 84),Z158,Z158⟩,⟨(R (R u86 Z1126 86) u88 88),Z5447,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2154,(R (R Z7508 u24 24) u88 88),Z2154,Z2154⟩,(R Z3118 u108 108)⟩,⟨⟨Z390,(R Z4777 u84 84),Z390,Z390⟩,⟨Z1403,Z5729,Z1403,Z1403⟩,⟨(R Z2399 u102 102),(R (R Z7681 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z591 u44 44),Z4995,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6795 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7848 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3512⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5164 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1941,(R (R Z7083 u24 24) u88 88),Z1941,Z1941⟩,(R u49 Z2932 49),Z3738⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4247 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),Z5488,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R Z5793 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R Z5027 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R (R Z6876 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2777 u22 22),Z3591⟩,⟨⟨(R u79 Z787 79),(R Z5240 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2007,Z7150,Z2007,Z2007⟩,Z2977,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5278 u84 84) u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u100 Z2075 100),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z305 15),Z4536,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1327 90),(R Z5654 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2327,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2327,Z2327⟩,Z3209⟩,⟨⟨(R u90 Z497 90),Z4910,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1532 90),Z5844,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2624 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3394⟩,⟨⟨Z689,(R Z5070 u84 84),Z689,Z689⟩,⟨(R (R u100 Z1870 100) u108 108),Z6974,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u127 Z2849 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z5300 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2131,Z2131⟩,Z3086⟩,⟨⟨Z353,Z4748,Z353,Z353⟩,⟨Z1382,Z5706,Z1382,Z1382⟩,⟨Z2366,Z7644,Z2366,Z2366⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R Z4936 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u31 31),Z6727,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u100 Z2679 100),(R (R Z7826 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3454⟩,⟨⟨Z718,Z5140,Z718,Z718⟩,⟨Z1928,(R (R Z7011 u44 44) u108 108),Z1928,Z1928⟩,Z2896,Z3688⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4204 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5461,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2167,(R (R Z7512 u24 24) u88 88),Z2167,Z2167⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z402 u88 88),(R Z4783 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1413,Z5735,Z1413,Z1413⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z7689,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,(R u63 Z3271 63)⟩,⟨⟨Z602,(R Z5003 u102 102),Z602,Z602⟩,⟨Z1712,(R (R Z6804 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2739 113),Z3524⟩,⟨⟨(R u79 Z747 79),Z5190,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1945,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z1945,Z1945⟩,(R u113 Z2947 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4324,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),Z5493,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z7530 u24 24) u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z450 65),Z4858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z5799 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3324⟩,⟨⟨(R u79 Z645 79),Z5035,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1800 100),Z6893,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u86 Z2788 86),Z3604⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5247 u84 84),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z2025 u111 111),(R (R Z7166 u44 44) u108 108),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2989 u26 26),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R Z5283 u84 84) u102 102),Z978,Z978⟩,⟨Z2095,(R (R Z7410 u24 24) u88 88),Z2095,Z2095⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z318 15),(R Z4592 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5661,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2343 u111 111),(R (R Z7563 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3217⟩,⟨⟨Z512,Z4919,Z512,Z512⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5861,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2635 113),Z7801,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3412⟩,⟨⟨Z693,Z5094,Z693,Z693⟩,⟨Z1886,Z6982,Z1886,Z1886⟩,Z2859,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3984 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z5305 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,(R (R Z7500 u24 24) u88 88),Z2136,Z2136⟩,(R Z3095 u44 44)⟩,⟨⟨Z366,Z4756,Z366,Z366⟩,⟨(R Z1390 u95 95),(R Z5719 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u112 Z2377 112),(R (R Z7655 u44 44) u108 108),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3248 127)⟩,⟨⟨Z567,Z4965,Z567,Z567⟩,⟨(R Z1655 u95 95),Z6737,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2700,(R (R Z7835 u44 44) u108 108),Z2700,Z2700⟩,Z3460⟩,⟨⟨Z722,Z5146,Z722,Z722⟩,⟨Z1932,Z7020,Z1932,Z1932⟩,(R Z2907 u88 88),Z3715⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4219 u84 84) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5474 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2171,(R (R Z7516 u24 24) u88 88),Z2171,Z2171⟩,(R u63 Z3126 63)⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨(R u90 Z1424 90),Z5742,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2510 49),(R (R Z7700 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z612,Z5009,Z612,Z612⟩,⟨(R Z1735 u36 36),Z6835,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2750,Z3553⟩,⟨⟨(R u15 Z759 15),(R (R Z5213 u84 84) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R Z7094 u24 24) u88 88),Z1977,Z1977⟩,(R u113 Z2956 113),Z3771⟩⟩,⟨⟨⟨Z244,Z4428,Z244,Z244⟩,⟨Z1277,Z5596,Z1277,Z1277⟩,⟨Z2230,(R (R Z7542 u24 24) u88 88),Z2230,Z2230⟩,Z3182⟩,⟨⟨Z472,(R Z4875 u102 102),Z472,Z472⟩,⟨(R Z1496 u95 95),(R Z5809 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩,⟨⟨(R u79 Z656 79),Z5045,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1848 100),(R (R Z6947 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z2808 63),Z3616⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2030,(R (R Z7310 u24 24) u88 88),Z2030,Z2030⟩,Z2994,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5261 u84 84),Z926,Z926⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z7319 u24 24) u88 88),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u90 Z3004 90)⟩,⟨⟨(R Z270 u22 22),(R Z4479 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5618 u102 102),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7549 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3197⟩,⟨⟨(R Z485 u26 26),Z4888,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1504,Z5820,Z1504,Z1504⟩,⟨(R u49 Z2597 49),Z7764,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3373⟩,⟨⟨Z669,(R Z5061 u84 84),Z669,Z669⟩,⟨(R u100 Z1857 100),(R (R Z6953 u24 24) u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u63 Z2826 63),Z3632⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R Z995 u24 24),(R Z5290 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2112,(R (R Z7481 u44 44) u108 108),Z2112,Z2112⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z335 79),Z4663,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5677 u102 102),Z1343,Z1343⟩,⟨Z2353,(R (R Z7592 u44 44) u108 108),Z2353,Z2353⟩,Z3226⟩,⟨⟨(R u79 Z539 79),(R Z4926 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z6717 u24 24) u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2656,(R (R Z7809 u44 44) u108 108),Z2656,Z2656⟩,Z3432⟩,⟨⟨Z702,(R Z5118 u102 102),Z702,Z702⟩,⟨Z1917,Z6993,Z1917,Z1917⟩,(R Z2881 u24 24),Z3671⟩⟩,⟨⟨⟨Z147,(R Z4085 u102 102),Z147,Z147⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5434 u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2145,(R (R Z7505 u24 24) u88 88),Z2145,Z2145⟩,Z3108⟩,⟨⟨(R Z378 u24 24),(R Z4773 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1400,Z5725,Z1400,Z1400⟩,⟨(R u112 Z2387 112),(R (R Z7673 u44 44) u108 108),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z588 u44 44),Z4990,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6789,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),(R (R Z7845 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3498⟩,⟨⟨(R u15 Z731 15),(R Z5160 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1937,(R (R Z7054 u24 24) u88 88),Z1937,Z1937⟩,Z2912,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4236 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨Z2182,(R (R Z7521 u24 24) u88 88),Z2182,Z2182⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z434 65),(R Z4850 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1436 90),Z5751,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2519 49),(R (R Z7718 u44 44) u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R Z617 u108 108),(R Z5023 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1782,Z6861,Z1782,Z1782⟩,Z2767,Z3575⟩,⟨⟨(R u15 Z766 15),(R Z5236 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2003 u47 47),(R (R Z7132 u44 44) u108 108),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2968,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R Z5266 u84 84),Z962,Z962⟩,⟨(R u112 Z2065 112),(R (R Z7399 u24 24) u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3018⟩,⟨⟨(R u86 Z287 86),Z4524,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1324 90),Z5635,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2318 u47 47),(R (R Z7554 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3202⟩,⟨⟨(R u90 Z491 90),(R Z4904 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5836,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3380⟩,⟨⟨Z681,(R Z5066 u84 84),Z681,Z681⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z6957 u24 24) u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u127 Z2841 127),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z5296 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,(R (R Z7491 u24 24) u88 88),Z2122,Z2122⟩,Z3068⟩,⟨⟨(R u79 Z344 79),Z4740,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨Z2357,Z7639,Z2357,Z2357⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z550 79),(R Z4932 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z6723,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R Z2668 u36 36),(R (R Z7818 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3439⟩,⟨⟨Z710,Z5135,Z710,Z710⟩,⟨(R Z1922 u102 102),Z6999,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2885 u24 24),Z3682⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4148,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,Z5452,Z1129,Z1129⟩,⟨Z2155,(R (R Z7509 u24 24) u88 88),Z2155,Z2155⟩,Z3119⟩,⟨⟨Z392,(R Z4779 u84 84),Z392,Z392⟩,⟨Z1404,Z5730,Z1404,Z1404⟩,⟨(R u112 Z2494 112),Z7683,(R u112 Z2494 112),(R u112 Z2494 112)⟩,(R u63 Z3266 63)⟩,⟨⟨Z593,Z4999,Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6796 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z7852,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3517⟩,⟨⟨(R u79 Z742 79),Z5170,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,(R (R Z7084 u24 24) u88 88),Z1942,Z1942⟩,(R u113 Z2940 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4248 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),Z5489,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2188 u108 108),(R (R Z7527 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z5795 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R Z5028 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1796 100),(R (R Z6877 u44 44) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2778 u22 22),Z3595⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5244 u84 84),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2009,(R (R Z7158 u44 44) u108 108),Z2009,Z2009⟩,Z2979,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5279 u84 84) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u112 Z2076 112),(R (R Z7407 u24 24) u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z308 15),Z4544,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5655,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2329,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2329,Z2329⟩,Z3211⟩,⟨⟨(R u90 Z501 90),(R Z4912 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1533 90),Z5850,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2632 113),Z7792,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3395⟩,⟨⟨Z690,(R Z5071 u84 84),Z690,Z690⟩,⟨Z1871,Z6975,Z1871,Z1871⟩,(R u127 Z2850 127),Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3938 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z5301 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,(R (R Z7497 u24 24) u88 88),Z2133,Z2133⟩,(R Z3092 u44 44)⟩,⟨⟨Z354,Z4749,Z354,Z354⟩,⟨Z1387,Z5707,Z1387,Z1387⟩,⟨Z2367,Z7645,Z2367,Z2367⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),(R Z4957 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1631 u24 24) u31 31),Z6728,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u100 Z2681 100),Z7828,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3455⟩,⟨⟨Z719,Z5141,Z719,Z719⟩,⟨Z1929,Z7012,Z1929,Z1929⟩,Z2897,Z3691⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4208 u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,Z5462,Z1167,Z1167⟩,⟨Z2168,(R (R Z7513 u24 24) u88 88),Z2168,Z2168⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z403 u88 88),(R Z4804 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1414,Z5736,Z1414,Z1414⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z7692 u44 44) u108 108),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R u63 Z3273 63)⟩,⟨⟨Z603,Z5004,Z603,Z603⟩,⟨Z1729,(R (R Z6805 u24 24) u88 88),Z1729,Z1729⟩,(R u113 Z2743 113),Z3525⟩,⟨⟨(R u79 Z748 79),Z5191,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1946,(R (R Z7091 u24 24) u88 88),Z1946,Z1946⟩,(R u113 Z2952 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4328,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),Z5507,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z452 65),(R Z4868 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5800 u102 102),Z1493,Z1493⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7746,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3325⟩,⟨⟨(R u79 Z646 79),Z5039,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,(R (R Z6896 u44 44) u108 108),Z1817,Z1817⟩,(R u86 Z2794 86),Z3613⟩,⟨⟨(R u79 Z792 79),(R (R Z5249 u84 84) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2027 u111 111),(R (R Z7307 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z2990 u26 26),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5284 u84 84) u102 102),Z979,Z979⟩,⟨Z2096,(R (R Z7439 u44 44) u108 108),Z2096,Z2096⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z320 15),(R Z4600 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5662,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2344 u111 111),(R (R Z7564 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3220⟩,⟨⟨(R u15 Z513 15),Z4920,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1538 90),Z5868,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),Z7804,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3413⟩,⟨⟨Z694,Z5095,Z694,Z694⟩,⟨Z1894,Z6984,Z1894,Z1894⟩,Z2860,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5306 u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2141,(R (R Z7501 u24 24) u88 88),Z2141,Z2141⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z374 u24 24),Z4757,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1392 u95 95),(R Z5720 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u112 Z2378 112),Z7660,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3249 127)⟩,⟨⟨Z573,Z4980,Z573,Z573⟩,⟨(R (R Z1656 u88 88) u95 95),Z6744,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2701 49),(R (R Z7836 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3463⟩,⟨⟨Z723,Z5147,Z723,Z723⟩,⟨Z1933,(R (R Z7027 u44 44) u108 108),Z1933,Z1933⟩,(R Z2908 u88 88),Z3716⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4220 u84 84) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5475 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2172,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2172,Z2172⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z411 1),Z4812,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1426,Z5744,Z1426,Z1426⟩,⟨(R u49 Z2511 49),(R (R Z7707 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z613 u108 108),Z5010,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1736 u36 36),Z6840,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2753,Z3557⟩,⟨⟨(R u15 Z760 15),(R Z5215 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R (R Z7113 u44 44) u108 108),Z1978,Z1978⟩,(R u113 Z2958 113),Z3773⟩⟩,⟨⟨⟨Z247,(R Z4436 u102 102),Z247,Z247⟩,⟨(R Z1287 u81 81),(R Z5599 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2235,(R (R Z7544 u24 24) u88 88),Z2235,Z2235⟩,Z3190⟩,⟨⟨Z481,Z4881,Z481,Z481⟩,⟨(R Z1497 u95 95),(R Z5814 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2546 49),(R (R Z7759 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3353⟩,⟨⟨(R u79 Z657 79),Z5054,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1850 100),(R (R Z6948 u24 24) u88 88),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u63 Z2811 63),Z3617⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2033,(R (R Z7313 u24 24) u88 88),Z2033,Z2033⟩,(R u90 Z2995 90),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R Z5262 u84 84),Z941,Z941⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R Z7338 u44 44) u108 108),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,(R u90 Z3007 90)⟩,⟨⟨(R Z272 u22 22),(R Z4517 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1321 90),(R Z5623 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2241 u111 111),(R (R Z7550 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3198⟩,⟨⟨Z486,Z4893,Z486,Z486⟩,⟨Z1510,Z5821,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z7766,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3375⟩,⟨⟨Z671,(R Z5062 u84 84),Z671,Z671⟩,⟨(R u100 Z1860 100),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u127 Z2834 127),Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5291 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2113,(R (R Z7482 u44 44) u108 108),Z2113,Z2113⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z340 79),Z4668,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,(R Z5678 u102 102),Z1345,Z1345⟩,⟨Z2354,(R (R Z7624 u44 44) u108 108),Z2354,Z2354⟩,Z3227⟩,⟨⟨(R u79 Z543 79),(R (R Z4928 u84 84) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6720,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2658,(R (R Z7810 u44 44) u108 108),Z2658,Z2658⟩,Z3434⟩,⟨⟨Z704,Z5125,Z704,Z704⟩,⟨(R Z1918 u102 102),Z6994,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2882 u24 24),Z3675⟩⟩,⟨⟨⟨Z152,(R Z4087 u102 102),Z152,Z152⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5436,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2146,(R (R Z7506 u24 24) u88 88),Z2146,Z2146⟩,Z3112⟩,⟨⟨(R Z379 u24 24),(R (R Z4775 u84 84) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1401,Z5726,Z1401,Z1401⟩,⟨(R u112 Z2390 112),(R (R Z7679 u44 44) u108 108),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z589 u44 44),Z4991,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6793 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7846 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3508⟩,⟨⟨(R u15 Z732 15),(R Z5162 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1938,(R (R Z7063 u44 44) u108 108),Z1938,Z1938⟩,(R u49 Z2920 49),Z3735⟩⟩,⟨⟨⟨Z218,(R Z4244 u84 84),Z218,Z218⟩,⟨Z1248,Z5486,Z1248,Z1248⟩,⟨(R Z2183 u108 108),(R (R Z7523 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z437 65),Z4851,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1439,Z5752,Z1439,Z1439⟩,⟨(R u49 Z2524 49),(R (R Z7723 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z618,(R Z5024 u102 102),Z618,Z618⟩,⟨Z1783,(R (R Z6869 u44 44) u108 108),Z1783,Z1783⟩,(R Z2775 u22 22),Z3578⟩,⟨⟨(R u79 Z785 79),(R (R Z5238 u84 84) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2004,Z7135,Z2004,Z2004⟩,Z2971,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,(R Z5267 u84 84),Z963,Z963⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z7400 u24 24) u88 88),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,(R u63 Z3019 63)⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4528,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5636,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z2319 u47 47),(R (R Z7556 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3203⟩,⟨⟨Z492,Z4906,Z492,Z492⟩,⟨(R u90 Z1527 90),Z5837,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2622 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6958 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u127 Z2846 127),Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R Z5297 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,(R (R Z7493 u24 24) u88 88),Z2125,Z2125⟩,Z3071⟩,⟨⟨(R u79 Z346 79),(R Z4742 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5692,Z1375,Z1375⟩,⟨Z2358,Z7641,Z2358,Z2358⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z551 79),(R Z4934 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1628 u24 24) u31 31),Z6724,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R Z2671 u36 36),(R (R Z7824 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3451⟩,⟨⟨Z712,Z5136,Z712,Z712⟩,⟨Z1925,(R (R Z7004 u44 44) u108 108),Z1925,Z1925⟩,Z2886,Z3684⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4153 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5455 u102 102),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2156,(R (R Z7510 u24 24) u88 88),Z2156,Z2156⟩,(R Z3120 u108 108)⟩,⟨⟨Z394,(R Z4781 u84 84),Z394,Z394⟩,⟨Z1411,Z5731,Z1411,Z1411⟩,⟨(R u112 Z2495 112),Z7684,(R u112 Z2495 112),(R u112 Z2495 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z594,Z5000,Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3521⟩,⟨⟨(R u79 Z743 79),Z5175,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,(R (R Z7085 u24 24) u88 88),Z1943,Z1943⟩,(R u113 Z2943 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4252 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),Z5491,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,(R (R Z7528 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),Z4856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u31 31),(R Z5796 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2534 113),Z7728,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3319⟩,⟨⟨(R u15 Z630 15),Z5033,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1798 100),(R (R Z6887 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R Z2779 u22 22),Z3598⟩,⟨⟨(R u79 Z789 79),(R Z5245 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2016,(R (R Z7164 u44 44) u108 108),Z2016,Z2016⟩,Z2986,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3868,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5280 u84 84) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2083,(R (R Z7408 u24 24) u88 88),Z2083,Z2083⟩,(R u63 Z3030 63)⟩,⟨⟨(R u15 Z309 15),Z4548,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5656,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2330,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z2330,Z2330⟩,Z3214⟩,⟨⟨(R u90 Z504 90),Z4914,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1534 86),Z5851,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2633 113),Z7797,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3397⟩,⟨⟨Z691,(R Z5072 u84 84),Z691,Z691⟩,⟨Z1873,(R (R Z6977 u44 44) u108 108),Z1873,Z1873⟩,(R u127 Z2852 127),Z3647⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z5302 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,(R (R Z7498 u24 24) u88 88),Z2134,Z2134⟩,Z3093⟩,⟨⟨Z357,Z4750,Z357,Z357⟩,⟨(R Z1388 u95 95),(R Z5717 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2368,(R (R Z7647 u44 44) u108 108),Z2368,Z2368⟩,(R u63 Z3241 63)⟩,⟨⟨Z562,Z4959,Z562,Z562⟩,⟨(R (R Z1653 u88 88) u95 95),Z6729,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u100 Z2690 100),(R (R Z7833 u44 44) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3456⟩,⟨⟨Z720,Z5143,Z720,Z720⟩,⟨Z1930,Z7014,Z1930,Z1930⟩,Z2899,Z3697⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4212 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1168,Z5463,Z1168,Z1168⟩,⟨Z2169,(R (R Z7514 u24 24) u88 88),Z2169,Z2169⟩,Z3124⟩,⟨⟨(R Z404 u88 88),Z4806,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1421 90),Z5737,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7693,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,(R u127 Z3291 127)⟩,⟨⟨Z605,Z5005,Z605,Z605⟩,⟨(R Z1733 u36 36),(R (R Z6824 u44 44) u108 108),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2744 113),Z3536⟩,⟨⟨(R u79 Z751 79),Z5192,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1948,(R (R Z7092 u24 24) u88 88),Z1948,Z1948⟩,(R u113 Z2953 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4340,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),Z5508,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7539 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3166 127)⟩,⟨⟨Z455,(R Z4869 u102 102),Z455,Z455⟩,⟨(R Z1494 u95 95),(R Z5801 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3326⟩,⟨⟨(R u79 Z647 79),Z5040,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1845 100),Z6899,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2800 u102 102) u114 114),Z3614⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5250 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2028 u111 111),(R (R Z7308 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2991 u26 26),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5285 u84 84),Z980,Z980⟩,⟨Z2107,(R (R Z7448 u44 44) u108 108),Z2107,Z2107⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z328 79),(R Z4612 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5672 u102 102),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2345 u111 111),(R (R Z7565 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3222⟩,⟨⟨(R u15 Z518 15),(R Z4922 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),Z5872,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,Z7805,Z2645,Z2645⟩,Z3417⟩,⟨⟨Z695,Z5099,Z695,Z695⟩,⟨Z1896,(R (R Z6987 u44 44) u108 108),Z1896,Z1896⟩,Z2862,Z3665⟩⟩,⟨⟨⟨Z139,(R Z4016 u102 102),Z139,Z139⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5310 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2142,(R (R Z7502 u24 24) u88 88),Z2142,Z2142⟩,(R Z3097 u44 44)⟩,⟨⟨Z375,(R Z4759 u102 102),Z375,Z375⟩,⟨(R Z1393 u95 95),(R Z5722 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,(R (R Z7662 u44 44) u108 108),Z2380,Z2380⟩,(R u127 Z3250 127)⟩,⟨⟨Z579,(R Z4982 u102 102),Z579,Z579⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z6779 u24 24) u88 88),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u49 Z2706 49),Z7838,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3464⟩,⟨⟨(R u15 Z726 15),(R Z5157 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1934,(R (R Z7029 u44 44) u108 108),Z1934,Z1934⟩,(R Z2909 u88 88),Z3718⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4224 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5478 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2179,(R (R Z7518 u24 24) u88 88),Z2179,Z2179⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z414 1),Z4838,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z5745,Z1430,Z1430⟩,⟨(R u49 Z2513 49),Z7708,(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z614 u108 108),Z5011,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1737,Z6844,Z1737,Z1737⟩,Z2755,Z3560⟩,⟨⟨(R u15 Z761 15),(R Z5219 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1999 u47 47),Z7115,(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z2961,Z3774⟩⟩,⟨⟨⟨Z249,Z4440,Z249,Z249⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5601,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7545 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3194⟩,⟨⟨(R Z482 u26 26),Z4884,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1499 u95 95),(R Z5815 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7760 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),Z5055,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1851 100),(R (R Z6949 u24 24) u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u63 Z2814 63),Z3618⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2034,(R (R Z7314 u24 24) u88 88),Z2034,Z2034⟩,(R u90 Z2998 90),Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26660 ok26660)
