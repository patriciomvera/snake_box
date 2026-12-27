import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023647) (lf 1099008066416705644) (lf 90117)) (node (lf 1826971) (lf 1335348) (lf 8117477209723059650596) (lf 1826971)) (node (lf 1581121) (lf 113260972589096) (lf 1581121) (lf 1581121)) (node (lf 139103322218709) (lf 1062926485121916940) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 92918464454791) (lf 3309861) (lf 7748434226463977652232) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 1098989367538040880) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 117661569302606) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676933) (lf 936853736860024868) (lf 15906676933) (lf 15906676933))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 6936804511016068513804) (lf 82209907429036952849072140)) (node (lf 92487031319405306755432466) (lf 136349106503696) (lf 9002920942854914785348) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 1008908577555447866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248919761) (lf 114362027737136) (lf 17248919761) (lf 17248919761))) (node (node (lf 1677893641) (lf 89619861766160) (lf 7453331363877431509012) (lf 1677893641)) (node (lf 66524816023593) (lf 105558217064472) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510272597) (lf 105012487651336) (lf 6510272597) (lf 6510272597)) (node (lf 16712130745) (lf 891820491177246788) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1204363) (lf 2105593) (lf 6789068426640514777096) (lf 1204363)) (node (lf 6509830161) (lf 14631329882) (lf 6936777503711955402790) (lf 6509830161)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035))) (node (node (lf 11476770955) (lf 3309873) (lf 7305793433487435923464) (lf 11476770955)) (node (lf 12416524455) (lf 963883583041880142) (lf 9002857882564526833714) (lf 12416524455)) (node (lf 59928551710733) (lf 138553498501216) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040039) (lf 860285396503117862) (lf 2040039) (lf 2040039))) (node (node (lf 3422724115) (lf 3342685) (lf 8707745985290935238668) (lf 3422724115)) (node (lf 64324987412501) (lf 9150512881256066826256) (lf 9003074078436385194076) (lf 64324987412501)) (node (lf 1744981) (lf 1135020364117164108) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1004410480989077554) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944730714125) (lf 10939170840) (lf 9002920916466635718676) (lf 15944730714125)) (node (lf 32439015923739) (lf 1008922871206674456) (lf 32439015923739) (lf 32439015923739)) (node (lf 991329) (lf 909801897895477256) (lf 991329) (lf 991329)) (node (lf 16846250203) (lf 1062972120760156228) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 7453223270889304653832) (lf 4630814725)) (node (lf 1466531) (lf 107214597963828) (lf 828760191729549360) (lf 1466531)) (node (lf 1630279) (lf 622644) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 936853735786283028) (lf 876647) (lf 876647))) (node (node (lf 702640716170477700) (lf 3350935) (lf 6051198665889813790732) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 1008926169741606947) (lf 9002947954557074407474) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 864793387331960884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819))) (node (node (lf 29138736029715) (lf 3260781) (lf 6936714443421567451156) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 11274616856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 8043735292514105196622) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 860290895269298232) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 136350381572120) (lf 7748398213060121411620) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 136349911810076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 860277698176778252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 1099000917913403462) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 79187223900077411688054791) (lf 3375389) (lf 9002776794681489833992) (lf 79187223900077411688054791)) (node (lf 56628540203047) (lf 1135007172595253302) (lf 1062952873400696880) (lf 56628540203047)) (node (lf 581701) (lf 116560715481146) (lf 581701) (lf 581701)) (node (lf 1990851) (lf 765702102982148132) (lf 1990851) (lf 1990851))) (node (node (lf 11745239183) (lf 3342663) (lf 9002749775282748817420) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1116971880478343184) (lf 8707809059874974351416) (lf 1071961176664260750)) (node (lf 5436465229) (lf 123151745384500) (lf 5436465229) (lf 5436465229)) (node (lf 7449927727) (lf 1062954526829281322) (lf 7449927727) (lf 7449927727))) (node (node (lf 116558702747780) (lf 3391869) (lf 909808493555744788) (lf 116558702747780)) (node (lf 35737953558581) (lf 16643981336) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 9298167937122211463254) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1099000916973879352) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615890572) (lf 981891931620196380) (lf 7748434241857140441124) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 8043708243428550230044) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057749) (lf 882782499154460684) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 1062963868517261392) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155659) (lf 1827007) (lf 6567671468958578475016) (lf 155659)) (node (lf 1564815) (lf 12483584058) (lf 8707809048879858073636) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 136350717116456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520916) (lf 1099000914021089292) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 756683911430455428) (lf 3375401) (lf 7231952413996934955016) (lf 756683911430455428)) (node (lf 22542605918217) (lf 116559171977292) (lf 1098992666072973360) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 138552290541646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15369543845) (lf 945846088077295652) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3277145) (lf 7674674273965792755724) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 7822284257551779889168) (lf 9002956971651933814852) (lf 1089971177395601554)) (node (lf 102158438020456222074355730) (lf 963875879145537600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 120959097602096) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946378251) (lf 954870333050617872) (lf 9002857866071852417044) (lf 1946378251)) (node (lf 106115288719529) (lf 116553870311448) (lf 106115288719529) (lf 106115288719529)) (node (lf 794711) (lf 1004400582565707784) (lf 794711) (lf 794711)) (node (lf 17249018041) (lf 909834883244310596) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597587) (lf 2105537) (lf 7453151213295266594824) (lf 1597587)) (node (lf 15100813469) (lf 16644595832) (lf 6936804525309719674918) (lf 15100813469)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 6510321745) (lf 828743701672427540) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476885643) (lf 3227955) (lf 9002893888271801679880) (lf 11476885643)) (node (lf 12416524425) (lf 1135020368882270286) (lf 7748515314347014651954) (lf 12416524425)) (node (lf 59929625501773) (lf 864786790262145070) (lf 59929625501773) (lf 59929625501773)) (node (lf 1876137) (lf 882810541465698342) (lf 1876137) (lf 1876137))) (node (node (lf 10134659219) (lf 3473761) (lf 7674755338759085572108) (lf 10134659219)) (node (lf 31339638464533) (lf 8265096187314162008080) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933397) (lf 1117009263874179148) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 909832140035276850) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537050976269) (lf 107214866432024) (lf 8707854076080038838292) (lf 33537050976269)) (node (lf 103916399648939) (lf 1008926169741606936) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449786155032) (lf 945830694914506760) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2072701) (lf 909835982755938374) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 9002749773083725561864) (lf 13221568645)) (node (lf 10773348927599102173218) (lf 113260637044788) (lf 990889780730806320) (lf 10773348927599102173218)) (node (lf 6912925767) (lf 14630469684) (lf 6912925767) (lf 6912925767)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581))) (node (node (lf 85771370446980) (lf 3506497) (lf 6936642381429482881036) (lf 85771370446980)) (node (lf 26941189349391) (lf 1135026965952036954) (lf 7453331383668640809016) (lf 26941189349391)) (node (lf 131405666967751) (lf 1008908577555300404) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1004403883382341674) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 9002749779680795328532) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 963862685005709336) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 8265105228598277226574) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1004410481391730744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914654638221) (lf 10940022812) (lf 882795691481890852) (lf 103914654638221)) (node (lf 35738222026781) (lf 837755296490618908) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956382669815962) (lf 747674510333100044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 990902981514461258) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 882780298319101960) (lf 13355786375)) (node (lf 88859811120685952419553314) (lf 105564055633984) (lf 936856480001851440) (lf 88859811120685952419553314)) (node (lf 663621) (lf 116561118134336) (lf 663621) (lf 663621)) (node (lf 1876069) (lf 1004400584444756004) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3260747) (lf 765688905688498188) (lf 11745222791)) (node (lf 26941189333009) (lf 8264898028930557345808) (lf 7748515319844572790844) (lf 26941189333009)) (node (lf 5436465169) (lf 1135023662652096564) (lf 5436465169) (lf 5436465169)) (node (lf 1958095) (lf 122607492284464) (lf 1958095) (lf 1958095))) (node (node (lf 3691192343) (lf 3359103) (lf 6789203541226405904404) (lf 3691192343)) (node (lf 35737953558569) (lf 102258474123288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653250196) (lf 107764958093380) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 891816086688284732) (lf 16712130743) (lf 16712130743))) (node (node (lf 778267) (lf 1134996726765027356) (lf 8117396144929766834212) (lf 778267)) (node (lf 1135012671898730652) (lf 8265096193911231774748) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51132995575837) (lf 909832137485139980) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 990907373118521426) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 7674476113383164837896) (lf 1138821)) (node (lf 2214830105) (lf 1335372) (lf 6936741474914936373286) (lf 2214830105)) (node (lf 141300197728441) (lf 819747494782468136) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135028616763703452) (lf 860278798225293332) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1138699) (lf 3309867) (lf 7748461248061741924360) (lf 1138699)) (node (lf 31339370061861) (lf 119857706909772) (lf 1099008059235991600) (lf 31339370061861)) (node (lf 51132727140427) (lf 136353669906516) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023655) (lf 1004423674189283364) (lf 2023655) (lf 2023655))) (node (node (lf 114909770817673) (lf 3440987) (lf 7305757406889440149516) (lf 114909770817673)) (node (lf 31339638579237) (lf 927820693310636048) (lf 9002920943954426413126) (lf 31339638579237)) (node (lf 133605361361107) (lf 8043708263219759530048) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 134153237332016) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361555) (lf 1008913528579162128) (lf 8117450179329202356244) (lf 10537361555)) (node (lf 105565532897448) (lf 136347495530520) (lf 105565532897448) (lf 105565532897448)) (node (lf 712729) (lf 860290892048072712) (lf 712729) (lf 712729)) (node (lf 8389615675) (lf 945863686705791044) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 1008911880453062800) (lf 927848737299611694) (lf 6936777505910978658346) (lf 1008911880453062800)) (node (lf 5704884293) (lf 116559910174766) (lf 5704884293) (lf 5704884293)) (node (lf 1153045214564942032) (lf 882810540257738772) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3359031) (lf 9002902895471056437256) (lf 42333143932939)) (node (lf 10994736881380318601250) (lf 1008922877850550356) (lf 8117459203021131530290) (lf 10994736881380318601250)) (node (lf 51132458639373) (lf 837769590141796404) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 945860936248999974) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3162467) (lf 8117504218126684389388) (lf 12013723795)) (node (lf 64325524299813) (lf 9150548910053085855760) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158341) (lf 1117010363385823308) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 945860937054306354) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 113260637044760) (lf 6789149506826970382372) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 10469408796) (lf 138001394393259) (lf 138001394393259)) (node (lf 104575551798932480008470554) (lf 1062924286098661384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 945864779774967878) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 7231871349203642138632) (lf 11074183301)) (node (lf 125355601207458) (lf 138549404860468) (lf 891813885987192880) (lf 125355601207458)) (node (lf 127008023109831) (lf 102266795671606) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131))) (node (node (lf 5301739535) (lf 3227973) (lf 738667307924226060) (lf 5301739535)) (node (lf 61026049810471) (lf 1135043458626453624) (lf 7453367412465659838520) (lf 61026049810471)) (node (lf 131405532717199) (lf 963875879145439284) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639370194860933196) (lf 891806191083634730) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 83418980840616371656237060) (lf 3342709) (lf 9002758786880050085908) (lf 83418980840616371656237060)) (node (lf 135801968418967) (lf 12482723864) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 9298276019115222040654) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 936849883938816056) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506572181645) (lf 878301993364799516) (lf 1062939679261065252) (lf 121506572181645)) (node (lf 68723570860061) (lf 7084387479601361141788) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 1004400582834143244) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 1062960569982378058) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 945830694041813000) (lf 13355901063)) (node (lf 127005338443943) (lf 954870336271843392) (lf 936857579513495600) (lf 127005338443943)) (node (lf 1663051) (lf 138551351017536) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 1004406082002976804) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 3359055) (lf 891789696731316236) (lf 1187857)) (node (lf 1369121227842846736) (lf 102264245534736) (lf 7453376426261984362564) (lf 1369121227842846736)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 103360468844592) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 3473791) (lf 7674647256766074994708) (lf 14429642899)) (node (lf 66524279136281) (lf 117653515960344) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 666607515869544456) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 936852082962071612) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319067) (lf 783718705078321192) (lf 7305793448880598712356) (lf 1319067)) (node (lf 532543) (lf 9150593952646429409308) (lf 532543) (lf 532543)) (node (lf 105180088500219139439820828) (lf 936825694683004940) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105583) (lf 1062970471157170268) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 17249050873) (lf 6124985639985762959368) (lf 1138823)) (node (lf 2214797329) (lf 14228414548) (lf 882796790993518630) (lf 2214797329)) (node (lf 1153027620231151776) (lf 7896161319033439420456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778331) (lf 765693306889125908) (lf 778331) (lf 778331))) (node (node (lf 2885902347) (lf 3178801) (lf 7231970428395444469768) (lf 2885902347)) (node (lf 10920724719606218145800) (lf 136352529055820) (lf 7748461271151486107698) (lf 10920724719606218145800)) (node (lf 59928551710789) (lf 138552827412566) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1098968476817285156) (lf 16040911015) (lf 16040911015))) (node (node (lf 936836693155233932) (lf 3178845) (lf 7305793435686459179020) (lf 936836693155233932)) (node (lf 33538661834773) (lf 7822347307946563190800) (lf 8707854105766852788298) (lf 33538661834773)) (node (lf 8043744303020015894674) (lf 963883575726948428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698111123) (lf 92369915805720) (lf 9002902902068126203924) (lf 14698111123)) (node (lf 1116998273120780456) (lf 1117005965339246616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510256153) (lf 1004410478170505224) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 6789140484234552836104) (lf 2483134469)) (node (lf 417827) (lf 1008913530592428078) (lf 7453331375972059414570) (lf 417827)) (node (lf 116561454579844) (lf 138550143057966) (lf 116561454579844) (lf 116561454579844)) (node (lf 1153045214564843680) (lf 891794096455729172) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9887797112474035109892) (lf 3211577) (lf 9002947931467330224136) (lf 9887797112474035109892)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 8117477217419641045042) (lf 129205167055019)) (node (lf 1695823) (lf 981884780365135924) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1004423674323501094) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 3309923) (lf 9003001976861882023948) (lf 14161436819)) (node (lf 1499191) (lf 9150593946049359642640) (lf 1499191) (lf 1499191)) (node (lf 7852499029) (lf 1135026961187029068) (lf 7852499029) (lf 7852499029)) (node (lf 112434676543674628493180980) (lf 1004423675128807474) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86322065875085) (lf 117660831105048) (lf 8117315080136474017828) (lf 86322065875085)) (node (lf 138001260044443) (lf 116558702215196) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 1099000913752653832) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 1062958376529264710) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3293461) (lf 765686706665242632) (lf 1105927)) (node (lf 30239724216359) (lf 954870335600754742) (lf 882808885621522480) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 123157516910646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892515) (lf 1099000914557960212) (lf 1892515) (lf 1892515))) (node (node (lf 5301723143) (lf 3162439) (lf 7305649320498383061004) (lf 5301723143)) (node (lf 131403384971407) (lf 864770297587499024) (lf 9002893914660080746552) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 113254932774964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484331) (lf 945849386612178986) (lf 16980484331) (lf 16980484331))) (node (node (lf 954848892909928580) (lf 3539321) (lf 801722100888240148) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 14227767320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 1062954527768805432) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117288054694580748428) (lf 927831143905607708) (lf 7231925407792333471780) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 1008892084881031196) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605901) (lf 860290892316508172) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 1099000918181838922) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1677860873) (lf 3178789) (lf 6789203534629336137736) (lf 1677860873)) (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 1098987168514752560) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 15033172044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 891802892548751396) (lf 2007269) (lf 2007269))) (node (node (lf 26940249612301) (lf 3539279) (lf 1062926485121531916) (lf 26940249612301)) (node (lf 32439284441139) (lf 116557896908816) (lf 7674755369545411149892) (lf 32439284441139)) (node (lf 14027448465) (lf 8265105215404137693238) (lf 14027448465) (lf 14027448465)) (node (lf 16040960209) (lf 122608700391472) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870385950048390) (lf 756694357259911184) (lf 8707691946493453205524) (lf 963870385950048390)) (node (lf 31339638497305) (lf 138546787024920) (lf 31339638497305) (lf 31339638497305)) (node (lf 999917328870719638) (lf 860277697908342792) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 990895278490615868) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826977) (lf 963877533915988008) (lf 8707745998485074772004) (lf 1826977)) (node (lf 1581247) (lf 100066832859176) (lf 1581247) (lf 1581247)) (node (lf 123709890977949) (lf 990896930777956364) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 1098999263142862940) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 5460866824533992112136) (lf 155653)) (node (lf 1237135) (lf 1597492) (lf 8707773020082839044132) (lf 1237135)) (node (lf 35738222010417) (lf 116559507521576) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709890928797) (lf 1062972117002059788) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 92918464454789) (lf 3326245) (lf 8117369107938839773192) (lf 92918464454789)) (node (lf 1384489) (lf 1135014321366990912) (lf 945870276460675120) (lf 1384489)) (node (lf 129206509461643) (lf 119860592590926) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676901) (lf 936838888822538276) (lf 15906676901) (lf 15906676901))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 7231952416195958210572) (lf 82209907429036952849072136)) (node (lf 133603213631667) (lf 138548129792016) (lf 8117504248913009967172) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 8265105217603160948794) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105553) (lf 114355585286192) (lf 2105553) (lf 2105553))) (node (node (lf 3825410069) (lf 878301992559493136) (lf 7674692292762348781588) (lf 3825410069)) (node (lf 66524816023577) (lf 963875879145439256) (lf 66524816023577) (lf 66524816023577)) (node (lf 712789) (lf 74773166424072) (lf 712789) (lf 712789)) (node (lf 17249018101) (lf 891820484734795844) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1335435) (lf 17249018081) (lf 6936642379230459625480) (lf 1335435)) (node (lf 6510092321) (lf 15033720928) (lf 7231925408891845099558) (lf 6510092321)) (node (lf 614467) (lf 9150593959243499175976) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 801722103908155412) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3326257) (lf 7453367386077380771848) (lf 13624254603)) (node (lf 11342766217) (lf 1008919577168183374) (lf 7305793456577180106802) (lf 11342766217)) (node (lf 51132727140421) (lf 138555109113976) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892521) (lf 860288695038050342) (lf 1892521) (lf 1892521))) (node (node (lf 5570207763) (lf 3318163) (lf 9002893890470824935436) (lf 5570207763)) (node (lf 33538930286629) (lf 9298086833846011674640) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820755) (lf 963886874261880908) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 891817741525762098) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 13086654488) (lf 9002947938064399990804) (lf 33537051025429)) (node (lf 67623924949035) (lf 1117009263874179096) (lf 67623924949035) (lf 67623924949035)) (node (lf 794649) (lf 936823495659749384) (lf 794649) (lf 794649)) (node (lf 16846250171) (lf 1098986074036666436) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 7674584199774221926408) (lf 9463472261)) (node (lf 1351717) (lf 107215269134388) (lf 846774590507466800) (lf 1351717)) (node (lf 5839118407) (lf 13825065012) (lf 5839118407) (lf 5839118407)) (node (lf 942183) (lf 936830092729516052) (lf 942183) (lf 942183))) (node (node (lf 702640716170477700) (lf 3375425) (lf 666609713886167052) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 1008926174237950042) (lf 9002956961756329164850) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 102259682132020) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 105014769352746) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 3309933) (lf 7231862348601457147924) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 92362466721816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 8265096221399022469198) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 1004406083345154104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719730843) (lf 136352529055768) (lf 801730896981262372) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 138548935098396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 738667311078342668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 936859779543466058) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 801715503818473480) (lf 9597689991)) (node (lf 56628003266567) (lf 864793393975787578) (lf 1098981670956531760) (lf 56628003266567)) (node (lf 4765294601) (lf 123157785346106) (lf 4765294601) (lf 4765294601)) (node (lf 1990819) (lf 105014366699556) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 3162443) (lf 747674507178983436) (lf 13892722831)) (node (lf 1071961176664227982) (lf 85771570872336) (lf 8707854095871248138296) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 1008919572671742004) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 1098983323848310826) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 3416479) (lf 936830091722620948) (lf 1237015)) (node (lf 31339772813353) (lf 16912449560) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364884) (lf 9150593986731289870426) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 882810542942093372) (lf 16712130803) (lf 16712130803))) (node (node (lf 270363) (lf 1008895937198424092) (lf 9002812838871671652388) (lf 270363)) (node (lf 105565801365660) (lf 8265069172313467502620) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725987057741) (lf 1004410478438940684) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 1098992671106433104) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 286739) (lf 9445859000902036996286) (lf 6789032397843495747592) (lf 286739)) (node (lf 1826959) (lf 13087752250) (lf 9002956954059747770404) (lf 1826959)) (node (lf 96718788228421268288176160) (lf 138549740404776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1008927827197329564) (lf 860277698713649172) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 92368171745412) (lf 3162411) (lf 7305739390291907379208) (lf 92368171745412)) (node (lf 31339370061863) (lf 116561319460940) (lf 1098993765584617520) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 117661971955796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892455) (lf 1004418176631062564) (lf 1892455) (lf 1892455))) (node (node (lf 88520417976457) (lf 3293529) (lf 8117396131735627300876) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 7896071233846752313360) (lf 8707854102468317904964) (lf 1089973376418857106)) (node (lf 120410953392339) (lf 981890277923455040) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 120952655151152) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959660571) (lf 963877532305375248) (lf 7305793440084505690132) (lf 3959660571)) (node (lf 136902151184567) (lf 117653516156952) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967255) (lf 860288693024784392) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 1004413780731969604) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 7674512142180183867400) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 16912769148) (lf 7453331373773036159014) (lf 12953329809)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 1004403881905946644) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624369291) (lf 3309875) (lf 7453376393276635529224) (lf 13624369291)) (node (lf 828755251310133384) (lf 963886881576763476) (lf 8117450195821876772914) (lf 828755251310133384)) (node (lf 51132727140365) (lf 954858784151732270) (lf 51132727140365) (lf 51132727140365)) (node (lf 16711983273) (lf 882796792805621798) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403094675) (lf 3490145) (lf 8117477196528920117260) (lf 10403094675)) (node (lf 64325255864357) (lf 9298113855443775946768) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995625029) (lf 1135023662652096588) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306044981) (lf 936853737799548978) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 51129237020685) (lf 107215269134360) (lf 9003001981259928535060) (lf 51129237020685)) (node (lf 103916399648923) (lf 1117015860944044056) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 990866691188293640) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 1004413780866187334) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 747672308155727880) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 116561319460916) (lf 1098976173398310960) (lf 10773348921001831055364)) (node (lf 56630151012359) (lf 15033172020) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925349) (lf 1004418175557320724) (lf 1925349) (lf 1925349))) (node (node (lf 85771571798148) (lf 3522881) (lf 7305577262904345001996) (lf 85771571798148)) (node (lf 26941189316623) (lf 1117015863829921888) (lf 8117414170323392626744) (lf 26941189316623)) (node (lf 114912858267791) (lf 1135009369000722484) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 860290894329774122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237074) (lf 3178869) (lf 747678905225494548) (lf 83418980840616371656237074)) (node (lf 101717107859607) (lf 11677319192) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 8265123242996786741326) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 891813887665029176) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506840682637) (lf 13087506460) (lf 891802890870849572) (lf 121506840682637)) (node (lf 68723839311931) (lf 864776894657495068) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 860280996711710732) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 990902975072010314) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 891787497708060680) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 107215269232704) (lf 990899676335603760) (lf 88859811084653856798556166)) (node (lf 5436383241) (lf 117660629778496) (lf 5436383241) (lf 5436383241)) (node (lf 7852630117) (lf 860288694903832612) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892706439) (lf 3293515) (lf 828739301008605196) (lf 13892706439)) (node (lf 35737416622097) (lf 95667175669776) (lf 7453376421863937851452) (lf 35737416622097)) (node (lf 53331750412305) (lf 1008923970718318644) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958063) (lf 105015708942384) (lf 1958063) (lf 1958063))) (node (node (lf 5838675991) (lf 3383707) (lf 7231925398996240449556) (lf 5838675991)) (node (lf 35737953558553) (lf 105557411659800) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 129755190755423) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1004411581171810364) (lf 16577880279) (lf 16577880279))) (node (node (lf 188431) (lf 1135014318951071772) (lf 8707691955289546227748) (lf 188431)) (node (lf 138551150198940) (lf 8265105201110486532124) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718556701) (lf 909804096918732812) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 1004423677276291154) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204357) (lf 8658034785) (lf 8707493781512778776584) (lf 1204357)) (node (lf 2214830097) (lf 1597516) (lf 801731996492890150) (lf 2214830097)) (node (lf 869299194305118368) (lf 864783491727261736) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232471708) (lf 747678908379611156) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 2885787659) (lf 3326251) (lf 8117396129536604045320) (lf 2885787659)) (node (lf 26940786647049) (lf 119859854393420) (lf 6936804531906789441586) (lf 26940786647049)) (node (lf 59928820162635) (lf 138552693194836) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892551) (lf 1062954526426628132) (lf 1892551) (lf 1892551))) (node (node (lf 720655664502898824) (lf 3473755) (lf 7453331359479384997900) (lf 720655664502898824)) (node (lf 31339638579221) (lf 954842291477512208) (lf 9003074066341757288518) (lf 31339638579221)) (node (lf 133605361377491) (lf 9150512907644345892928) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 134148203995184) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361547) (lf 1116982327450206224) (lf 8707745989688981749780) (lf 10537361547)) (node (lf 1116998273120780456) (lf 138546787221528) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120885273) (lf 1004406080123928584) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 945863680263340100) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 6272631650169745866760) (lf 2483101701)) (node (lf 303139) (lf 963877534318641198) (lf 7231925411090868355114) (lf 303139)) (node (lf 97926681115943859833552900) (lf 119858445107246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 882786897200971796) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42333143965709) (lf 3408183) (lf 8707773004689676255240) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 1117009268907638868) (lf 9002902918560800620594) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 864791188308672564) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 945847187588923430) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3195235) (lf 8707800028486463782924) (lf 14161207443)) (node (lf 64325524299797) (lf 8265123208911926280208) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 1135024762163740748) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1004418177570586674) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663781805736280076) (lf 113262784528408) (lf 6936723459416915230756) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 105563585773596) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 1098953083654234120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 1004418178912763974) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 7674593206973476683784) (lf 13221666949)) (node (lf 1026913085091496068) (lf 138551552344116) (lf 936849882931986480) (lf 1026913085091496068)) (node (lf 118211393151111) (lf 105565330604086) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 1062954525352886292) (lf 1925351) (lf 1925351))) (node (node (lf 3154239499) (lf 3260741) (lf 6567779557548658819084) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 9663873040) (lf 7748515317645549535288) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1008911876090232884) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441399517260) (lf 1004411579963850794) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 117108525670547) (lf 3252619) (lf 6936741465019331723284) (lf 117108525670547)) (node (lf 135801968320663) (lf 12885426200) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 8043744303011894837332) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 945860937456959544) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719730837) (lf 864780749122306076) (lf 1098968476816900132) (lf 121508719730837)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555816989) (lf 860288693293219852) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 1062972121162809418) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 990866690986606600) (lf 13356032135)) (node (lf 100617059360903) (lf 963875884313002048) (lf 945864778902454320) (lf 100617059360903)) (node (lf 50033081294923) (lf 13825065036) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852564517) (lf 882810541331480612) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 3408207) (lf 909804095509233676) (lf 26939175854093)) (node (lf 1369129474381430800) (lf 105562780467216) (lf 7674737355146901635140) (lf 1369129474381430800)) (node (lf 6510223377) (lf 9298023804341949300790) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 122608163455024) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 3506559) (lf 7748434233061047418900) (lf 12282159239)) (node (lf 35737953542185) (lf 119852807651352) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 860268901815189512) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 945860937725395004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319063) (lf 92369915904040) (lf 7453367401470543560740) (lf 1319063)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 105181121531399715726983196) (lf 1004417075508805644) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105567) (lf 1062970465587028060) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 2105597) (lf 6272559592575707807752) (lf 1204359)) (node (lf 4362346521) (lf 14362632278) (lf 936839987327270950) (lf 4362346521)) (node (lf 1153027620231119008) (lf 8265096200508301541416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 105013292957716) (lf 778327) (lf 778327))) (node (node (lf 5033517067) (lf 3211569) (lf 7305757404690416893960) (lf 5033517067)) (node (lf 92919941079177) (lf 138549404860492) (lf 8707691962986127622194) (lf 92919941079177)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 1099000915631702052) (lf 16577781959) (lf 16577781959))) (node (node (lf 936836693155233928) (lf 3244381) (lf 7453367388276404027404) (lf 936836693155233928)) (node (lf 64325524299827) (lf 7896134284241535614992) (lf 9003074068540780544074) (lf 64325524299827)) (node (lf 8929188018558074372242) (lf 981897974504865868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1004406082942500914) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698373275) (lf 1335320) (lf 7748542319452104507412) (lf 14698373275)) (node (lf 136352328261800) (lf 1135020364117164056) (lf 136352328261800) (lf 136352328261800)) (node (lf 991317) (lf 891817738707189768) (lf 991317) (lf 991317)) (node (lf 16980598971) (lf 1004423676336767044) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 6936714436824497684488) (lf 4630618117)) (node (lf 1351843) (lf 1116999921649516590) (lf 9002857878166480322602) (lf 1351843)) (node (lf 125357547602052) (lf 12214255668) (lf 125357547602052) (lf 125357547602052)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877))) (node (node (lf 9887797112474236461060) (lf 3359035) (lf 9002956938666584981512) (lf 9887797112474236461060)) (node (lf 837765199679471754) (lf 1008923977362178134) (lf 9002920932959310135346) (lf 837765199679471754)) (node (lf 44535523139655) (lf 1008906378532012084) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 1062954526560845862) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 9003074034455920082956) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9298167898639304491024) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820693) (lf 1117015860944044108) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187076642734132) (lf 1062954527366152242) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 103914386186389) (lf 119859854393368) (lf 6567806592340562624548) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 117658213859356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 860268902083624972) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 1062958370959122502) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3326229) (lf 6789167505832317108232) (lf 2617319431)) (node (lf 56628540153895) (lf 963877534855512118) (lf 909830483788398640) (lf 56628540153895)) (node (lf 1035945575395639430) (lf 136351656640566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 860278799299035172) (lf 1990891) (lf 1990891))) (node (node (lf 5301985295) (lf 3211591) (lf 7453223273088327909388) (lf 5301985295)) (node (lf 131403384938639) (lf 963849490866044944) (lf 7453376419664914595896) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 116553870311476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 990896932791222314) (lf 16980484325) (lf 16980484325))) (node (node (lf 116558702747794) (lf 3187075) (lf 828743699055116308) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 14362001432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 9150593983432754987092) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 1062950674377728056) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939732) (lf 927848736091652124) (lf 7305712384087305895972) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 1134992876326453276) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398229021) (lf 846753702135431180) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513899808129212) (lf 945870277333106768) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2751602697) (lf 3195173) (lf 6936777487219280986120) (lf 2751602697)) (node (lf 8486322024707362447522) (lf 1008913531800387648) (lf 936859778536783920) (lf 8486322024707362447522)) (node (lf 99740291233316286277107722) (lf 16643981388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1876165) (lf 1004411579561197604) (lf 1876165) (lf 1876165))) (node (node (lf 44533509398541) (lf 3162451) (lf 6789203536828359393292) (lf 44533509398541)) (node (lf 32439284424723) (lf 117657408552976) (lf 7748542345840383574084) (lf 32439284424723)) (node (lf 15101206673) (lf 8265123229802647207990) (lf 15101206673) (lf 15101206673)) (node (lf 1958097) (lf 108858027065392) (lf 1958097) (lf 1958097))) (node (node (lf 13745439023113) (lf 10939924496) (lf 9002839851673342902292) (lf 13745439023113)) (node (lf 66524279119913) (lf 864791188308672536) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553951382) (lf 738665112055087112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 1062954528037240892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269911) (lf 1116999921246863400) (lf 9002893903664964468772) (lf 1269911)) (node (lf 1564859) (lf 102265856147496) (lf 1564859) (lf 1564859)) (node (lf 139103053766869) (lf 990868890211549196) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 1099000919389798492) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 90119) (lf 1958111) (lf 6051162634893771505672) (lf 90119)) (node (lf 1564823) (lf 12215148598) (lf 9002920925262728740900) (lf 1564823)) (node (lf 96716463925156082222497824) (lf 119858042454056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139103322218653) (lf 1098983321835044876) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 756683911430455428) (lf 3162407) (lf 8707664918298619166728) (lf 756683911430455428)) (node (lf 26940786663461) (lf 113260637044812) (lf 990906273405468720) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 123159127523406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443547845) (lf 1004417077119418404) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3342675) (lf 7305739392490930634764) (lf 79724190736521)) (node (lf 837769598262853778) (lf 7084369458605781860368) (lf 8707800059272789360708) (lf 837769598262853778)) (node (lf 102158438002440724053245970) (lf 9298167921729048674362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753462198480) (lf 115461539381296) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3825410057) (lf 927831143100301328) (lf 7748479269057321205780) (lf 3825410057)) (node (lf 66524279021593) (lf 1008911876090232856) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120885333) (lf 122604673695752) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283577) (lf 1004411581708681284) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597579) (lf 17249018049) (lf 7231790284410349322248) (lf 1597579)) (node (lf 10805813393) (lf 15033983072) (lf 7453286337776762372134) (lf 10805813393)) (node (lf 680003) (lf 11677368366) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3162419) (lf 7674728314962298044424) (lf 11476787339)) (node (lf 12416524453) (lf 1008919579315667022) (lf 7453367409167124955186) (lf 12416524453)) (node (lf 59928820162629) (lf 819750793317351470) (lf 59928820162629) (lf 59928820162629)) (node (lf 16711999657) (lf 1004403883113906214) (lf 16711999657) (lf 16711999657))) (node (node (lf 5570256915) (lf 3375457) (lf 7453376395475658784780) (lf 5570256915)) (node (lf 33538930286613) (lf 7896161305839299887120) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933445) (lf 981901273039798348) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415221) (lf 891810589130145842) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143888187405) (lf 100066497314840) (lf 8117513229723985657876) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 1008923970718318616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967193) (lf 1004417075240370184) (lf 8120967193) (lf 8120967193)) (node (lf 16846119099) (lf 1098986069003329604) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 8117306057544056471560) (lf 10000343173)) (node (lf 55528894308389) (lf 10939367476) (lf 882803388063301680) (lf 55528894308389)) (node (lf 6912860231) (lf 14227767348) (lf 6912860231) (lf 6912860231)) (node (lf 942187) (lf 1004417076045676564) (lf 942187) (lf 942187))) (node (node (lf 79174300680324) (lf 3408193) (lf 6567707499954620760076) (lf 79174300680324)) (node (lf 1433647) (lf 1008926176385433690) (lf 9003001997752602951730) (lf 1433647)) (node (lf 131405666967755) (lf 954865381221548084) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 860285396771553322) (lf 16846250187) (lf 16846250187))) (node (node (lf 46731190542357) (lf 3342701) (lf 7305649324896429572116) (lf 46731190542357)) (node (lf 101717107957927) (lf 819747494782369816) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 9298113889528636407886) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028053) (lf 882810542673657912) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88521223348365) (lf 138551552344088) (lf 828752495148138532) (lf 88521223348365)) (node (lf 1548349) (lf 783712100559470620) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1004392886252634124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 1004417079669555274) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 828737101985349640) (lf 10134560903)) (node (lf 56628540137479) (lf 1008913531397734458) (lf 891820483057057840) (lf 56628540137479)) (node (lf 663623) (lf 138550948364346) (lf 663623) (lf 663623)) (node (lf 1597603) (lf 122606552743972) (lf 1597603) (lf 1597603))) (node (node (lf 11745222795) (lf 3195211) (lf 6567788564747913576460) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 92368640737296) (lf 7305793462074738245692) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 981901273039798324) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958123) (lf 1099000916034355242) (lf 1958123) (lf 1958123))) (node (node (lf 1677910035) (lf 3506557) (lf 990873288056373268) (lf 1677910035)) (node (lf 31339772813337) (lf 819750793317302296) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 9298167939321234718810) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 882808887433527356) (lf 16712130791) (lf 16712130791))) (node (node (lf 778273) (lf 1008913529384468508) (lf 6936804524210208047140) (lf 778273)) (node (lf 138551351550138) (lf 9150512887853136592924) (lf 138551351550138) (lf 138551351550138)) (node (lf 53332555702301) (lf 891789698409218060) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 1098992666073096272) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 7231754255613330292744) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 12886237248) (lf 8707854084876131860516) (lf 8191210140627507527822)) (node (lf 96718788228421268019740704) (lf 7822203205952626606120) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9298167940976811344028) (lf 738671709124853780) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 92368641532038) (lf 3195179) (lf 7453313342881852227592) (lf 92368641532038)) (node (lf 26940786663433) (lf 117653516156963) (lf 1062970465587003440) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 119860995244116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 990896932388569124) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697043081) (lf 3359067) (lf 8707691942095406694412) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 8265006115321614434320) (lf 9003002007648207601732) (lf 8929061901273685835922)) (node (lf 133605092925651) (lf 1008911876090331200) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332435) (lf 122610311200816) (lf 8255332435) (lf 8255332435))) (node (node (lf 6107144219) (lf 981874338628845584) (lf 7453367392674450538516) (lf 6107144219)) (node (lf 136901614297257) (lf 119852807847960) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510272537) (lf 828737104602660872) (lf 6510272537) (lf 6510272537)) (node (lf 2056315) (lf 936856481008582724) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3162371) (lf 8707529810309797806088) (lf 1089541)) (node (lf 15100813457) (lf 16913031292) (lf 9002857875967457067046) (lf 15100813457)) (node (lf 1728707) (lf 11677564974) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 860290892853379092) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624500363) (lf 3326259) (lf 7674737322161552801800) (lf 13624500363)) (node (lf 32438747488267) (lf 981901280086278228) (lf 9002893911361545863218) (lf 32438747488267)) (node (lf 59928820162573) (lf 1135002771930906670) (lf 59928820162573) (lf 59928820162573)) (node (lf 2039977) (lf 891817740720455718) (lf 2039977) (lf 2039977))) (node (node (lf 12013707411) (lf 3514795) (lf 8707773006888699510796) (lf 12013707411)) (node (lf 64325255864341) (lf 8043744265628499492880) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045651) (lf 981902372551442508) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 936846585403932722) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569877) (lf 10939367448) (lf 9003074038853966594068) (lf 51131384569877)) (node (lf 138001394393267) (lf 92369446043676) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 1004423672310235144) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 936857580520210502) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11074117765) (lf 3326221) (lf 6567788562548890320904) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 117660831105076) (lf 846777889042399280) (lf 88255274414891845003001860)) (node (lf 56630687883271) (lf 16643981364) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3547567) (lf 7748299120674179547148) (lf 1171471)) (node (lf 61026184060967) (lf 1117015865977405536) (lf 9002857885863061717048) (lf 61026184060967)) (node (lf 131405532717255) (lf 105558217064500) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 882810541734133802) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3277173) (lf 6567788569145960087572) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 426008) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 9150566958536455831630) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863588) (lf 1004411580903374904) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121508719763613) (lf 89620667072540) (lf 936838887815643172) (lf 121508719763613)) (node (lf 33539064504349) (lf 954848888547082268) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 105012756086796) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 1004423676739420234) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 909801896485978120) (lf 13355835527)) (node (lf 100617059377319) (lf 927847087293972544) (lf 1062957271447273520) (lf 100617059377319)) (node (lf 565257) (lf 123158187999296) (lf 565257) (lf 565257)) (node (lf 7315693637) (lf 1004403882979688484) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892968591) (lf 3342667) (lf 846753699786522636) (lf 13892968591)) (node (lf 35737416572945) (lf 9664102416) (lf 7674737350748855124028) (lf 35737416572945)) (node (lf 6510223437) (lf 1008926169741606964) (lf 6510223437) (lf 6510223437)) (node (lf 16040943823) (lf 122607894986800) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838659591) (lf 3408255) (lf 7305712375291212873748) (lf 5838659591)) (node (lf 66524816023607) (lf 5100699672) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151175) (lf 134153237332063) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 909832140706365500) (lf 16577880247) (lf 16577880247))) (node (node (lf 778255) (lf 11275624488) (lf 9002839860469435924516) (lf 778255)) (node (lf 138551351550108) (lf 8265123215508996046876) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725718491165) (lf 1004413776973873164) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 1062964968028889170) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 8658034753) (lf 9002641686692668473352) (lf 1335429)) (node (lf 4362346525) (lf 13825761358) (lf 828753594659766310) (lf 4362346525)) (node (lf 1153027620231151800) (lf 954855485616848936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911))) (node (node (lf 5033271307) (lf 3359023) (lf 8707691939896383438856) (lf 5033271307)) (node (lf 31338833158153) (lf 123156241842252) (lf 7231952437086679138354) (lf 31338833158153)) (node (lf 44535388921869) (lf 123159664394326) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892519) (lf 1062939679261450276) (lf 1892519) (lf 1892519))) (node (node (lf 7674566190327676371080) (lf 3490139) (lf 7674692288364302270476) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 1008885487811264528) (lf 8707800062571324244042) (lf 64325255864371)) (node (lf 120410953375891) (lf 8265123235300205346880) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 860288695843356722) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 1116999919636250640) (lf 9002893894868871446548) (lf 12550643867)) (node (lf 136352328261814) (lf 954876376337989656) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 882810539452432392) (lf 794709) (lf 794709)) (node (lf 16980599027) (lf 1004418178778546244) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 738665108900970504) (lf 4630585349)) (node (lf 319523) (lf 981891932828155950) (lf 9002812842170206535722) (lf 319523)) (node (lf 125908377182341) (lf 123156980039726) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564941984) (lf 1004410478975811604) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 9002920909869565952008) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 1135023667417153620) (lf 7674755359649806499890) (lf 10994736881380117200906)) (node (lf 59929625468941) (lf 954863182198259764) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 990896932522786854) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3228003) (lf 9002956940865608237068) (lf 12013756563)) (node (lf 64324987297813) (lf 9150566924451595370512) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 1008926169741606988) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 990896933328093234) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85837127663780156267462668) (lf 116561319460888) (lf 7231871364596804927524) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 10469605404) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 1098983321566609416) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 990900776048754758) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 8117315064743311228936) (lf 13221798021)) (node (lf 125355399856260) (lf 864791194952532022) (lf 1062950674377408560) (lf 125355399856260)) (node (lf 1035945575865442498) (lf 12214435894) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 1062930883168428052) (lf 1990887) (lf 1990887))) (node (node (lf 5301723147) (lf 3293509) (lf 6789140486433576091660) (lf 5301723147)) (node (lf 96218744414351) (lf 79168327057424) (lf 8117450199120411656248) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1116998268757737524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 909832139498405930) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108525670533) (lf 3375481) (lf 7305676346494193844244) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 622616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 8265105231896812109908) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 945857083193573432) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 6789203550022498926628) (lf 121508719730829)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294605) (lf 828739303625916428) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104127525053) (lf 1098989372571549770) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1062924286098276360) (lf 1122313)) (node (lf 127005875364007) (lf 963877535526600768) (lf 990900775847247920) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 14227767372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6778560549) (lf 882795693293994020) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175837705) (lf 3457359) (lf 936825693676109836) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 9664299024) (lf 8707755023276515573828) (lf 1369129474381381648)) (node (lf 15101206735) (lf 1008906378532192310) (lf 15101206735) (lf 15101206735)) (node (lf 16040714415) (lf 107764957872176) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642887) (lf 89619861536784) (lf 6936804515414115024916) (lf 14429642887)) (node (lf 35737953542169) (lf 123151745187864) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 666607518017028104) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 1004418178241675324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319055) (lf 819747502097350696) (lf 7748515306650433257508) (lf 1319055)) (node (lf 516151) (lf 95668786282536) (lf 516151) (lf 516151)) (node (lf 123709890978005) (lf 945860934504169484) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105535) (lf 1062972122370768988) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335431) (lf 17249050849) (lf 666607514862911496) (lf 1335431)) (node (lf 6509830169) (lf 14362894422) (lf 990883183661023270) (lf 6509830169)) (node (lf 1597507) (lf 9150539916047970631720) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 81370236190740) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3244337) (lf 7674692286165279014920) (lf 9597722763)) (node (lf 11342766245) (lf 954876381639639118) (lf 9002839868166017318962) (lf 11342766245)) (node (lf 59929625469003) (lf 138553095848026) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577781927) (lf 860280998456541222) (lf 16577781927) (lf 16577781927))) (node (node (lf 936836693155217544) (lf 3277149) (lf 7674728317161321299980) (lf 936836693155217544)) (node (lf 29140480991253) (lf 8043708236831480463376) (lf 8707854109065387671632) (lf 29140480991253)) (node (lf 8929206032956583854226) (lf 1008919572671742028) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043618171440365453450) (lf 1597464) (lf 8117477200926966628372) (lf 8043618171440365453450)) (node (lf 1531963) (lf 963886874261880856) (lf 1531963) (lf 1531963)) (node (lf 696345) (lf 891787499385962504) (lf 696345) (lf 696345)) (node (lf 16846315739) (lf 1062957277017636932) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483200005) (lf 3408135) (lf 7231862342004387381256) (lf 2483200005)) (node (lf 1368227) (lf 1135014320159031342) (lf 9002902914162754109482) (lf 1368227)) (node (lf 1026937276495052932) (lf 12482723892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 909832138022010900) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3391803) (lf 9003001974662858768392) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 7748569357542543196210) (lf 1053944579064422562)) (node (lf 100948774286038799349235726) (lf 1116992771199516724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 1062940778773078054) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3178861) (lf 738671705970737172) (lf 1220629)) (node (lf 30239992635415) (lf 10469212184) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433477) (lf 1135030259721961548) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028083) (lf 1098983324385181746) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506572230805) (lf 123156241842200) (lf 6936741473815424745508) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 119857237147676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 666609717040283660) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 1062972120894373958) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 7305676339897124077576) (lf 4764803079)) (node (lf 56627600613383) (lf 1008913531129298998) (lf 936852081955274800) (lf 56627600613383)) (node (lf 8486466157489704943750) (lf 105565599039546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 1004393987374891044) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 3260743) (lf 7748371178268217606156) (lf 9731956875)) (node (lf 855780147877691534) (lf 981863889643962384) (lf 8117477220718175928376) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 117653516156980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554371817700) (lf 990885382885965866) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 116558232961156) (lf 3219847) (lf 846758097833033748) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 14630469656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 8265123247394833252438) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 1062972119954849848) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939724) (lf 954870333855924252) (lf 7453286336677250744356) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 7822347314543632957468) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 1004406080392364044) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 990906273606893648) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2751668233) (lf 3227941) (lf 7231925392399170682888) (lf 2751668233)) (node (lf 8486285992611741450374) (lf 1116998271643877440) (lf 990902974870536240) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 16912449612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876133) (lf 909832139095752740) (lf 1876133) (lf 1876133))) (node (node (lf 44533509398537) (lf 3195219) (lf 6936777489418304241676) (lf 44533509398537)) (node (lf 63225878470707) (lf 119856431841296) (lf 8117477227315245695044) (lf 63225878470707)) (node (lf 123159329751184) (lf 9298167919530025418806) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105581) (lf 111063492804656) (lf 2105581) (lf 2105581))) (node (node (lf 1677910037) (lf 13087408144) (lf 7231970434992514236436) (lf 1677910037)) (node (lf 66524279119897) (lf 1008906378532012056) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553853078) (lf 1004392885984198664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130805) (lf 1098983325056270396) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269903) (lf 1134999476013858856) (lf 7453376408669798318116) (lf 1269903)) (node (lf 1564855) (lf 105564391079976) (lf 1564855) (lf 1564855)) (node (lf 121510733455517) (lf 1004423672578670604) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 1099008064269221996) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 155655) (lf 1958079) (lf 630578717843881992) (lf 155655)) (node (lf 1826967) (lf 13087719478) (lf 9002947946860493013028) (lf 1826967)) (node (lf 96718788228421268288241712) (lf 123156577386536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139103053717661) (lf 1098955282677751820) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 79174032212100) (lf 3211559) (lf 9002812823478508863496) (lf 79174032212100)) (node (lf 31338833174565) (lf 113262784528460) (lf 1062963868517138480) (lf 31338833174565)) (node (lf 981897982089117834) (lf 136353267253326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547813) (lf 945860936114782244) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3211609) (lf 7453313345080875483148) (lf 114908697059469)) (node (lf 1089973376620322978) (lf 9150404794865009737744) (lf 8117513256112264724548) (lf 1089973376620322978)) (node (lf 102158438020455122562727954) (lf 954868679756578880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 115455096930352) (lf 1990771) (lf 1990771))) (node (node (lf 84626873552489231146975240) (lf 954852740864573456) (lf 8707709960891962720276) (lf 84626873552489231146975240)) (node (lf 94300641436780481642561560) (lf 1116998268757737496) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 5839167513) (lf 801715506838388744) (lf 5839167513) (lf 5839167513)) (node (lf 16712114361) (lf 909834889686761540) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1335443) (lf 2105569) (lf 7305577260705321746440) (lf 1335443)) (node (lf 12953329821) (lf 16644333688) (lf 9002812839971183280166) (lf 12953329821)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 860288693830090772) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3195187) (lf 8707745983091911983112) (lf 13624270987)) (node (lf 11342749833) (lf 1117005970372755534) (lf 7674728338052042227762) (lf 11342749833)) (node (lf 44535388872717) (lf 837765192095268910) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040037) (lf 860290894061338662) (lf 2040037) (lf 2040037))) (node (node (lf 5570453523) (lf 3408225) (lf 9002902897670079692812) (lf 5570453523)) (node (lf 64325524332597) (lf 8043735258429244735504) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433491) (lf 1008922871206674508) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 1004411580500721714) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537319477269) (lf 107214597963800) (lf 9002956945263654748180) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 1117010363385823256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 991257) (lf 945860934235734024) (lf 991257) (lf 991257)) (node (lf 9298289549712696230074) (lf 1099000917779185732) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 8707601867903835865096) (lf 11074084997)) (node (lf 10773132748219717271556) (lf 13086851124) (lf 936846584397054000) (lf 10773132748219717271556)) (node (lf 5302181895) (lf 14362001460) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 945860935041040404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 85771571798154) (lf 3473729) (lf 6789068428839538032652) (lf 85771571798154)) (node (lf 26941189349415) (lf 1117012567442522202) (lf 9003074055346641010738) (lf 26941189349415)) (node (lf 114912858300559) (lf 963872580610506804) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 860288695306485802) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 3285391) (lf 7674584206371291693076) (lf 46732801187861)) (node (lf 101717107957911) (lf 954855485616750616) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 8043744299713359953998) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 882806688410271800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506840682645) (lf 878294296783290396) (lf 846766893926055972) (lf 121506840682645)) (node (lf 35738222026805) (lf 819740897712701468) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029609626) (lf 860278797688422412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 945866978798223434) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 846751500763267080) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 1116999922454822970) (lf 909834881834975280) (lf 88858040197222780681601030)) (node (lf 581641) (lf 12885524544) (lf 581641) (lf 581641)) (node (lf 8929278100447367282850) (lf 860285396368900132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3244363) (lf 6936723446222775697420) (lf 13892706443)) (node (lf 35737416622121) (lf 7600815242275805528080) (lf 7453367414664683094076) (lf 35737416622121)) (node (lf 6510223439) (lf 1008922871206674484) (lf 6510223439) (lf 6510223439)) (node (lf 1958119) (lf 105015306240048) (lf 1958119) (lf 1958119))) (node (node (lf 1677910023) (lf 3539325) (lf 1098959680723877908) (lf 1677910023)) (node (lf 66524279136309) (lf 100059182432280) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 105015977697340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 1004410481660166204) (lf 16712130775) (lf 16712130775))) (node (node (lf 221207) (lf 1116999920441557020) (lf 7674674287159932289060) (lf 221207)) (node (lf 1135012671898730652) (lf 7896161312436369653788) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 1099000918584492112) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1106053) (lf 8658067553) (lf 7453115184498247565320) (lf 1106053)) (node (lf 1318945) (lf 13087801408) (lf 9003074047650059616292) (lf 1318945)) (node (lf 106115557171361) (lf 7895990182247599030312) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135030266232520860) (lf 1004392886789505044) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 92368641532036) (lf 3244331) (lf 7674674271766769500168) (lf 92368641532036)) (node (lf 31338833174537) (lf 117660831105100) (lf 1098999263142838320) (lf 31338833174537)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 990882084351082532) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817677) (lf 3391835) (lf 7231970430594467725324) (lf 114909770817677)) (node (lf 33538930286643) (lf 9150449830861283524624) (lf 9003074065242245660740) (lf 33538930286643)) (node (lf 118211795902611) (lf 1116998268757835840) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 129755190755376) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 7748515297854340235284) (lf 6107389979)) (node (lf 136902151184553) (lf 123151745384472) (lf 136902151184553) (lf 136902151184553)) (node (lf 991319) (lf 1004403881100640264) (lf 991319) (lf 991319)) (node (lf 8389615707) (lf 1004417079266902084) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 3187075) (lf 9002677715489687502856) (lf 872488965)) (node (lf 15101075617) (lf 107214061273134) (lf 846770192460939306) (lf 15101075617)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1004406080929234964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 3391797) (lf 8707754990291166740488) (lf 1155085)) (node (lf 58827831894059) (lf 1008922875703066708) (lf 7748524321546269409330) (lf 58827831894059)) (node (lf 59929625468997) (lf 9298023799943902789678) (lf 59929625468997) (lf 59929625468997)) (node (lf 136354878750888) (lf 891803992060379174) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161191059) (lf 3539297) (lf 9002920912068589207564) (lf 14161191059)) (node (lf 33538661720085) (lf 8265105194513416765456) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995624981) (lf 1008923970718318668) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329300533) (lf 1004417078058942514) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 51131384569869) (lf 13086851096) (lf 747687701318516772) (lf 51131384569869)) (node (lf 103916399583387) (lf 95667980976156) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 1062954524547579912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 1004417079401119814) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 6789149491433807593480) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 123158389325876) (lf 882806686598234160) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 16912449588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163))) (node (node (lf 3154255887) (lf 3178821) (lf 9002677717688710758412) (lf 3154255887)) (node (lf 25841409253391) (lf 1135030264486920288) (lf 7305793459875714990136) (lf 25841409253391)) (node (lf 113813078204559) (lf 954868679756480564) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441399517284) (lf 882798991828877354) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980840616371454885892) (lf 3309941) (lf 6936723450620822208532) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 12214255640) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785941) (lf 9298140911126400680014) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863572) (lf 936853738202202168) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914386137229) (lf 107212853116956) (lf 990882084149395492) (lf 103914386137229)) (node (lf 68723570860085) (lf 1134992876326256668) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 860285394758287372) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 1062960575552520266) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 936823494652854280) (lf 11208417415)) (node (lf 96218610196615) (lf 927848738507571264) (lf 1098986069003108400) (lf 96218610196615)) (node (lf 663561) (lf 136352327729216) (lf 663561) (lf 663561)) (node (lf 7315693605) (lf 860290893927120932) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842263877932630150) (lf 3375437) (lf 882782497342357516) (lf 7600842263877932630150)) (node (lf 1369129474381430824) (lf 100065222246416) (lf 7748542341442337062972) (lf 1369129474381430824)) (node (lf 5436448785) (lf 8265006136212335362102) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 105015977410608) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 3441023) (lf 7453286327881157722132) (lf 12282159251)) (node (lf 31339772715033) (lf 116553870114840) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 630578720997998600) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 936853738470637628) (lf 16577781975) (lf 16577781975))) (node (node (lf 86441664369572614215221262) (lf 13087604776) (lf 9002857874867945439268) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983244) (lf 936853735249412108) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105591) (lf 1099000918718709842) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 8657838145) (lf 6051198663690790535176) (lf 1597573)) (node (lf 6509830173) (lf 13826023502) (lf 846767993437683750) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 954855485617045544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3506479) (lf 9002839845076273135624) (lf 2885804043)) (node (lf 31339370061833) (lf 123158389325900) (lf 7305739413381651562546) (lf 31339370061833)) (node (lf 51132458688581) (lf 136353804124246) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911047) (lf 1098983323445657636) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3539291) (lf 7748479264659274694668) (lf 936828446616682632)) (node (lf 33538661834789) (lf 1116971880478769168) (lf 9002956974950468698186) (lf 33538661834789)) (node (lf 8929206034056162730178) (lf 954876376337989708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 107212852920344) (lf 7453376399873705295892) (lf 14698127515)) (node (lf 136351858475176) (lf 981897974504865816) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120967253) (lf 882780300131205128) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 990899682979577924) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 6567779555349635563528) (lf 1409392645)) (node (lf 352291) (lf 1008901984982138926) (lf 7305739408983605051434) (lf 352291)) (node (lf 125358554259650) (lf 136351119769646) (lf 125358554259650) (lf 125358554259650)) (node (lf 9445746397716005126304) (lf 891817739512496148) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9887797112474236461066) (lf 3506487) (lf 8707800026287440527368) (lf 9887797112474236461066)) (node (lf 90068884532267569981440010) (lf 981902379597906006) (lf 7748542335944778924082) (lf 90068884532267569981440010)) (node (lf 100344237589254090412032012) (lf 963870381587218484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 990883183862710310) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 3260771) (lf 8707854071681992327180) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 9298140877041540218896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820741) (lf 1117012562409111628) (lf 6241820741) (lf 6241820741)) (node (lf 112434528969722038816768052) (lf 990889780932476978) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663781805736230924) (lf 117658683621400) (lf 7674593222366639472676) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 113260167282716) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 1098953083654496264) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 1004423676470984774) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 9002758780282980319240) (lf 7231862348606289805445)) (node (lf 1368103) (lf 878307492667850806) (lf 1098979471933243440) (lf 1368103)) (node (lf 963883583311200390) (lf 116560447045686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892547) (lf 1098983322371915796) (lf 1892547) (lf 1892547))) (node (node (lf 3154239495) (lf 3342661) (lf 7231862344203410636812) (lf 3154239495)) (node (lf 131403384971431) (lf 819734300642705424) (lf 8707746009480191049784) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1135012667535654964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441399468108) (lf 936842187357421610) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 85771907383428) (lf 3449251) (lf 7748398204264028389396) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 13825064984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 8265123246295321624660) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 1004418177973239864) (lf 2023543) (lf 2023543))) (node (node (lf 6936696433977169445004) (lf 89620667269148) (lf 6936777502612443775012) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 981870486714155036) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605909) (lf 1004403881369075724) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 1098989367538212938) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 22541666230281) (lf 3522847) (lf 1098953083654111240) (lf 22541666230281)) (node (lf 127005875298439) (lf 981891934036115520) (lf 1062958370958917680) (lf 127005875298439)) (node (lf 99739700883462732043010058) (lf 14362001484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 1004410480049553444) (lf 1941733) (lf 1941733))) (node (node (lf 44531361882121) (lf 3490127) (lf 990868890009862156) (lf 44531361882121)) (node (lf 1466419) (lf 113259361976336) (lf 9002902928456405270596) (lf 1466419)) (node (lf 123709085573265) (lf 9150512902146787754038) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958125) (lf 107758515421232) (lf 1958125) (lf 1958125))) (node (node (lf 14429905047) (lf 107212047581200) (lf 8117396136133673811988) (lf 14429905047)) (node (lf 66524816023605) (lf 136347495333912) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951430) (lf 1004384089891045384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 990896933999181884) (lf 2039929) (lf 2039929))) (node (node (lf 1564833) (lf 878301994170105896) (lf 8117450188125295378468) (lf 1564833)) (node (lf 516143) (lf 11274715176) (lf 516143) (lf 516143)) (node (lf 139103322218715) (lf 945832893937762316) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 1098999268176199772) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 6567707497755597504520) (lf 1597575)) (node (lf 4362346513) (lf 14631067738) (lf 1098969576328527910) (lf 4362346513)) (node (lf 565315) (lf 8265105207707556298792) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 122605479002132) (lf 1843423) (lf 1843423))) (node (node (lf 10403029131) (lf 3260721) (lf 9002857859474782650376) (lf 10403029131)) (node (lf 101716168335497) (lf 954876383787122766) (lf 7231970451485188653106) (lf 101716168335497)) (node (lf 51132458688525) (lf 136354475212896) (lf 51132458688525) (lf 51132458688525)) (node (lf 15503777959) (lf 105014500917286) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3293533) (lf 8117450174931155845132) (lf 1204243)) (node (lf 64324987412517) (lf 8265069165716397735952) (lf 9003002015344788996178) (lf 64324987412517)) (node (lf 8929206034056095482002) (lf 1117005965339246668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 882803389875388466) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286173) (lf 107214061027352) (lf 8707773011286746021908) (lf 1286173)) (node (lf 33539064487979) (lf 981901273039798296) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120868889) (lf 1004411577682149384) (lf 8120868889) (lf 8120868889)) (node (lf 16846315707) (lf 1062957271447494724) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3457287) (lf 7305649318299359805448) (lf 4630683653)) (node (lf 1400995) (lf 100066497314868) (lf 9002956957358282653738) (lf 1400995)) (node (lf 1026937276495052932) (lf 12885426228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3506491) (lf 9003074032256896827400) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 8117504239017405317170) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 1135007169977434164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1098983323579875366) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 3244397) (lf 6789140490831622602772) (lf 15944596496403)) (node (lf 65424633258023) (lf 1008892084880637976) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704818709) (lf 7896161339924160348238) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320661) (lf 1099000916571226162) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914386186381) (lf 123158389325848) (lf 7305676355290286866468) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 123155772080156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 1098987168514957382) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 8707628889501600137224) (lf 4765048839)) (node (lf 30239724199943) (lf 1116999922186387510) (lf 990895278289027120) (lf 30239724199943)) (node (lf 5436399685) (lf 12482871354) (lf 5436399685) (lf 5436399685)) (node (lf 1925283) (lf 860280998322323492) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3293511) (lf 8707601870102859120652) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1008885487810838544) (lf 8707773031077955321912) (lf 1071961176664260774)) (node (lf 1712209) (lf 119852807847988) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 3375485) (lf 882786895388868628) (lf 954848892909928580)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798679) (lf 1098983324787834936) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 7674647265562168016932) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 7896134290838605381660) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767885) (lf 882810539720867852) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445872510601273245884) (lf 1004423677142073424) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 7305712368694143107080) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 1116999922857476160) (lf 1062960569982206000) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 116562057658446) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443613413) (lf 909817291058266148) (lf 16443613413) (lf 16443613413))) (node (node (lf 82209907356971112272592904) (lf 3227987) (lf 9002812825677532119052) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 123154966773776) (lf 8707773037675025088580) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 1941713) (lf 111057050353712) (lf 1941713) (lf 1941713))) (node (node (lf 31337759285257) (lf 878297594512916496) (lf 7305757411287486660628) (lf 31337759285257)) (node (lf 35737953443865) (lf 1116992771199516696) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 860278797419986952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 1099000917242314812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1564827) (lf 11678277678) (lf 9002902910864219226148) (lf 1564827)) (node (lf 1564847) (lf 11274911784) (lf 1564847) (lf 1564847)) (node (lf 139103053766813) (lf 1062954524816015372) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 1099008059235991647) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc4ca543188561b24333542f8cae007c13f43bf87f60efaa16c04700ce0212a15c6b50126191c159893b11272304449542980aa10faa13c12f0a39509600b801f0109508e033827ea84318843118516a83f1a7434c880a85ff08e417f451b885a04bc28d541d8f360efa9d8c81b2761506e40f8416a83310b428d48439246210aa0bc23d0d2a09eaa0ac0cf05a50f061fd83c0a8270fec3cd83c0a8231b2405682c0a81f203439487b485c70ffc171425584761a1c12a540d85be44ae37986ef0ccd335611b80930569106e415841a997b32f466a911f093244da66accbd19aa125c8904cd5893a32f6896912b095e446a07bccbd20ca03dc8754cbd81f603f48054b7796fe2ddc66a8cb3070632f266ac36b06e233525bbcb7f16ee2d9c1b68b6aa81701440ab534788461adc9a39404a813127c24d930aa80f00eca005405846e026c15a53fb84764feaa01c74f0e2a1582a00c66d0865222e259866d0d6a107c11b809300760ad4445843291ab248c46a53ff824600f419a853526e24ff69b4814c90b3248c42c49018ce608cc48088fb128e256c43f894b049a0e1439b53fb809a09529fcc67f0fa21d329fbc8d710b7230442d53f580aa4d329f9c6530caa1e9a9f8c64b0c9a1e9a3aac69f0ea94fbe1fc882b045e105a9f6c82b045e10629f5c3e127d3207c20c53e7902210229f2c22b08314f8e335803327454f8633587af0da94f7e33786b5046e024c9c682b327bb4d2c43c53db8e161504090814d05fe047442a53d9a62a2064405521b845a486a31cc82b0c714f5e3c0878910154f560c0854102994f4e04d82b2914b17d42fb8c92823b256c4524117823a07d408b42538476014412946398c3e08bc31c5219a43219cc337930ea43347e433591faa36b0a4c14691b4a39347241449218a7a304e428f434187ea0d029e7c5810b1a2e229e6c67d26994f2e214806d01da11729e4c3450ea94f1e33e93c5809a4d329dec0a3090d064e0cb8193090d06463119335005606441064895918625ac44a486392c6218a98ac7970f2a199a90dc0e10235032e8e6921b051241ba063c0c70022032a13ec23d04f94c1605184888eab08f43aa52f9a50e126493d513387f220941c5841aa25344a498293bd25f144a6894849b093244ca894d315096644a29e1c6c509121214011879d0ccd4f061fc841aa77f06342d953bd8942126488e44d98c4a03b426c53bb8146122a85bd0a5216e12cc808531d8d8a199a981d303260a12c48995303895e12d488e5131a2624c742599302a76f185c11193b70c564ee6464892b925a24aa9dbc22308194ed63c9818f07494ece1fd87a327631b9440553af8c3e180c31a53ad8c420fec3d2880a8877014c21d53ab8e4204e418441e181c208ac08941df83be07c40f053a986421524090814e908321ec4ae8840a74f043404453a58dd61c129d1c23327430cc4127539f8096055a9cec12d0096073c0ab539b8f36202a9ccc1d501914e5e40d87d6a72b24fc43e53938f5a12d436a53918c9e192422c538f8f5a151c39c538d846600e4127538b8d661b429c4c6b50da14e1e468893f92a624fa9c2c33127031ebc39c488ba702222a41ac835129a1ce29c1c77302ee0d62471c8e32703256c467537f80320044043537d804a004421d537b803200440868086a6f319c401f854908654dde37e86f710154dd638f87a506154dce29a8123029d4dc63398335049d4dbe3b981770af54db621287090246141a9b5c14f26d321fc42bc94710ad4d9e471895b10894d963be878310154d8e027843aa6c31ba4382535f83ea07cc17187ff06b54d7637582e282c31e642e2415b8cfa0942047c1610026056a046c08f001e02329adc61f0c714d5e21593568daf1a54150834b00de09fa369c6d70c7a1b4a9acd35502ad4d5e36480ad09114d5609581290419136637a84d8a6a70ffc37a82e2a6a3109c261843b0c961222170c3ff05c11f7e31286f509b91f763ee87ed0fbd4ca61209328a69f189426c48df9246237a46cc95b11c520be41788d8a69b08ec129443d884e10f29a5c95b11154d2624e926a91b720d448048319062236a453c6892671221e443895d114d4d1e23c883911214d1636a934391c6256c49e534192ba221a99fc6790cf647ea21ec68508794cf6213867b087510f62ae843c85bb0ffc16e48eb884e10ea41cc83911d54cee443895d111922164ad8884911f254c44753398476095299bc92910a32524428533582e205d4015416f82e605bc015441987f21062999c799032e1712998c0cf05d6040a678c6770e091d56039827e88170f6c113841881070fc420540818102020c015474f8eaa19343a74b7f96fe33c41be836716f533c65bf8cf106ca2e1a5bfc37706c20dd45bf532f8b32165c2c08ba6a65304b438b83089a632e4469d858d1a614a860c9819709154a7694e92df09664b4294ec4a109364b5a125c2330495475e94e932923ae47bc18892a0a53b4a74193830f0646478a996c7f50fda06541df51d7862a0cac8eb532ba38e0c7c9215329a6524a7694e831b0662475294ed1ed062e4a72994d1e525260c7c9664b1f89da13bc2708b1ea64f01ac037820ca64b013c21f51a58096057a860c5250a6e4692801d325200600bc01990c0a0074c9480b803920054c960188037007a4012991c2230811) (ReplayFast.packedGroup 6 0x2182431c86310dd21ae4358966a933019c13e5409a81218aaa4bc69504f952563408436a92708a43028636a92308a49ad548f8d060942a46c1970b8d522e34f845aa91307f408a5395a72a1b52a43c19b0f4a171aa42c8531191520e311850b2665520607082e0a8ff1814a35547d902e020aa3dc047269951e6070944ca8ef205c04193b9a77218aaa3ad26b094e43daa39c0a3019151c625290eea8df08b431a546d845a4d6a42fc85f119151ae1148634a8d34f9c044546791e2213aa26c6eb05c1510637a82e0a8731a54a11542b8d261aba945d4492515505633d8436a81b236c46954098f6e249e4a68926a80f0fe420d5401912621d29ffc05127994f9e031806504194f6e41b8872a7ab07bc49c53d38dd2136a9e1c01901094efe3c7895ca76f034408153b1808e4f329d4c6eb05bd4e9e09c872106150b6e1ff82daa72708dca15538f87fe5032480c32b12014e1611c93daa3935124a1c51b5a36a47229b8c03127a94d7e335938ea68f19cc9c253038cd64e4a1f8c3f1276d44c69819130a663187ca265323894250224b9c4b3280d1e5e3cb93b092e3026c9a3496f87ee50524b6c3f127cd25ae11993fe92d3107ca0049638d6e4f4a4b0c8290e09257630c93be92b707dc9af4953807a4dc24a4c42b278524b601f93a89247010c9d342478466091a206c3f108190ac611b82b0856b08dc15a42b7846e0ada159c237056511f6211847c922b087c998462b8c2e18aa1a1c3f5068509a611a826884d708d41354267846a099a169c3f705a511e62118478849b08cc126424984660922127c233049d0c0611c8300919b0fc4991440987e21022203c3f1080d10161f884048867107c2194505884a1412227c421089d140621285008a1310942844503884a140a2d8c6190b6116ce30c85b2897f187425f45af8c3216ba436c8cd10d9232e46688ca83df24b40f74869925a21a247bc92d11ed2306496891490a724b4429485f925a217a006c8c10019228e46088a291072304441484d91822132456c8c1115920de4918836923f248c48f490b9246242a425c9231095240e49189029077252441d48f5929223d24a6c96312c1243e4b1890e917b258c45e48af92c622ba49ac96b126920f64b5883c921b25ac48648f192d623c245dc96b117522c64b588b0928f251c4a6491d928e2472484c9471211246e4a9891a91cf254c473489d92a62272423c953108d241e4ae89069173257445c489b92ba226a43bc95b10ed20b64ad882c91f7256c47d47eb92e21faa49dc96d0fd524e64b987ea926f25bc3f5493592d21faa323c9370c8d24ce49a8646926324cc32348779262191a43ac93b0c8d21ce49c864683df21d40f7487190e607ba436c87703dd20fe43881ee907b21b40f74061907a018241dc83f00c1003641d800c906f20dc006483390660032416c82d00194e86119866b274150c60298559087d0e961f983a4874f0fcc1d344bd8c3a12f2260c61d098111de211847688f7108c23d4475884611d2283c4250a0d430629f90c0a85b0feca2041618c42058214dc29b2859506e1fc941a883708bc20d5423847a508a992c427264950a62139428a85f08fca18541d87f65072a13c42d284d4f2634f93c8a80b1adca0241938856064a9dec42b27794f4639093d0a77710ac9dd5379883e4de29c6c66f27194ebe11493aea6eb09049ba53b587e64ed20adc23b02b54c1621593048877109c21d5363884e4d8a9aec3ff26b94cce2ff9332a67f19f499f42df87fe0b7a172c3ff05c9094611d825089bb189426e42bb847e0aea15fc23f057d0af611f82bc8b8318842e04439884e10e221fc427087d10de2138436891b10ac24644878856121a242c42b0909135e31284d689ab189426a44db8c4a136a1abc3fd06ad0d6e1fe835a86bb0ff41ae4517885a145a1e1c3fb07850ef61fd83bc87770fec1dd427f847a09fa13dc23d04f50a0611e8280858308fc160430584820c12184c2410611147e216851e8a3310b428c4279847a09e222dc42908b515fe311857e8afb188c2be457b8c4615ea1aac3fd06a90d661fe835888170fec205430d84820c32183c241060d0c2e120830a858708fc16144598852116222ac42908a9115e2148456891310ac244448b8856122a28ec42d0a3915de31185768af3188c2bc441587f2105220bc3f9082d104e1fc84128c6b187c31a45c98c4217222e2c6210b89170e31085c28b8f18842e352a188564a82319c61f0c6518c630f86308c6f187c31b445d88521172a10c42d2841504611f94108ccb1994a1754658d0e094a9f5c22727d54dbe311936ea75709049d5538387fa4e0aa31c04f26791b5e11e86d6a8c3014c21e545f8cf21d324abc11b00d609f242ec95710b95176097815e90df21bc0f7545b8caa1d3245ac9571169515ea2b8736a8b301dc832545791aa253aa2ac2270831514e42c894ea8a31b6436d866685b7202c16d820c88bb01cc34f845ca89f03a4072802aa89b180431a544ba2ca497c0d490f6a893149c2a0853d231d511e1ff80e126b9511633b86aea887085c49781b110d7233443554418f360ef2a1fc6950d5d16162cf85970b0a2e92a1ec6e70dca199aa1dc499096644ba9fac68927e950e68ca8529261150de3f787f70fad50d621684270ac94a2e93791670a664a2aa19c9fb1386)) (q (ReplayFast.packedGroup 6 0x3a7621e8e5b1d7607dc0ff8ea71d3a075c5d84ebb8d064fea74ec3fb079230f25e7c43d1cb601445e794db1d752f3e74e95871d7e0ff41fd95071d421ff43fa83f90d9a562475387d906361ebc66b8bcf2b1f0f2466555899d3a0fec1fc83e29d3b561c1fe83fb2a0e3a8421e8e5b00a21ff43fa83ff07f24ce43258683057a3aec74e958903a656363eb83e4ab17534405c55898d9a3afc3fe83fb0fea3a9c3ec831b0f5e0e7c6655587887a396c12ac05104a93aa604980b8982300840ae443d98223a8421e8311063e3a8c75f87871d51211e423887c9d533044750843d0622560c751443d887a09141548d7f0066304475082831d52561c3bb87871d7e19cc385947b0499561e21e958387fa0fe41ca4ea9ab063aa4ac2c5212829560e21e8245055211b46bf55818cf21d42abbc7150f9e1d4aabac1d907c555be5e58bc907962f3aab2c0a105753ad601e814d26d20932756c69308b52de638781270a0910f67518245050608141fe880307f22ddcab2843d0d4a2de4754867508da11841268d7f1d5a2204034845b10b215ec75a8e11008a55b62aa812f02b93ad6aba81830a7e05325bcc679086e0ff41fc8b770ffa1fd40fb81ff0aba1d142ab85511c223ad431a85c503062dd45b9cb730ba22de221ec02d008200f4754843d1c2155961fe83f91d462ddc758c7f510061e2a608c24505060fec1fe83f9060e4eaca8387171d62384475f8535066a00f4339824d10fe251cabb8777072a2ddc7514245848a3a84ab28c10aad7093ca3dc7371827251c43f4245848a396c1fe83f92ade30461fe8c1307f232cc60883ff28f555a63d4819f07cd091660983fd07fe0fe4ab4957d1d424fd4754824518260ff41fc8ebf27fe3844aba803f0a9255b4659870b05fe22ac08e88591296053439b83832ad555f61fd83fd060e0c143268013269955b6ab283211d4109161228ebf0ce619c4abe4245aada396c33a82451d525184708556d98260ff41ff83f92ad355b46598c1128f755a46524245a8f635fc60983fd03022d141228b66a8f719a4a3d8e5b0cea3aa4abfc04911d555f672d93f51d51304e1fe83f90722304aabdc70b0e6d55e63e883e4aaef0fec1fe83070e0e1c5c39b8ebeaaeb0fec1fe811f02420c1475055718e2a509a609d57107f23a8c609836906de2daa609cb4306d6304aab9c3fd07f20e42ab8d5651d4255c472d956d1d7e0c849ff8e10aae3559475083fd07f255be188956aaadb559475083fd07f2519470883132ad70e44751556985ce3a7aab3c0470d0e4d32ab2c3fb07fa0c1c18295070c9a1c5c0098e11269a3afc19a8e5aaac713d4a6a556189f24f4aaafc3d512d955761f987911269556ea52824aaab308fc11e82dea9831c7ca6047b78f221edaaabc03d048d555605982130365554e3429362aaa3209ca37554f845a13eca6a554d83f61722a62c0db2989552e49588c10c56078c2d949278ba21e3c407821729660f64493554983361e942e240df90321d143c540dd81ba037c01554858c061036411946a8313521420640b1816206240d954f7845e53daaa3c77106b9551640785d10c55550e1159541871e5502377c2e30dde1fc42055541904a4f02a9fd3350af90e9e10b83a6aa7b0dc40b4875d068554ee2c78ba4aa7316442d38d5eaa6f327c2d38b5e974716842ca8ba2aa6b168c2c48b48aa6705dc2bf53198f1e502297eccbd26464bf42599318826f16946984133826e04cc1064bef8bc617942e78beeaa63142c2bb552f85421abaa95c21b2a5554b611486030c6554ae1ea881106ea102220dc3fd0712106aa94c3fb032a0832a93c7ed0f3e1e8c6788666aa4b1bd407684daaa4722f4462541387be504aa3ec22328f953c60ca941c874f062c3c985d3074e53c40d95521a2ca073c87b551f81d209cc171487190e20402a8ec0430181546e285857aaa3320fc42e8186aa2f19fc3a654fd8dea53f2a8ac20306b9544e4158634aa231b1c160550f90564ebaa86c143042206c2a85c31f20ed54260228086aa0f04b4182550582ee15f2493c9270f695026407940884df0b8c1378273072d540ea2782e2aa031fdc2e254ff885a10ac2e154fd81da0b8aa7dc01b02ad23e643688f8a9f3066410654f7905618daa7ac5c729e707f49a754ed87124f043f787f129d953c643488bea9df07f42e354ed84da0b8c101835aa9d709641b19214a88303b4a2054e9845218caa61c3fb2985539e02293e7005553960fe811aa9c7012421c54e18aba10fa0eec1970bf20772a3bc22328ed537e096815ca5f34be493454dd8d0e0942a6dc6832671536604181b329af21a44645493903a524aa6ac82726b5534e3c9895ca8ff19f435753e590524f929f4c81d28fd064605f8190921f08ac9f4487190a221c2479c90f11e5504e0ca9412a9a321344a254cf90220f2c43754cd853a5192a65c49b24d953263b5880aa98f11cca62c6e3097d530e3cf83bf29831c6c40554bf844e52f64148418a977014499c54b9807602e2a5bc7990bee1f6aa5ac7110ea152ce2f3880f0c5552c635f82bca95f020c3db94ad929a2312a55c079020552a602784388ddf0b7417186ef0581529e3ea93a4a94b220c46b54a38f2611cc2d954a181b61302a4fc4df0c6152763d285c8a9370bac067886e92cf012c061486f810652140804861921a) (ReplayFast.packedGroup 6 0x3a061fd83f9125a39f60cf83e296cf19c401f83fb07f21ce43d483e9033e07540a78e8d10ae4d7c4698e930866128c37f8e80915737044558e6716ca39bc187824506760ff41fc8cb30806398a5b2c3fb07f214dc74681d507c52d161fd83fd07f232c465983c9178d22ae7338245067637041fe8b451c162d9c65a8e67168a37047058b6716ca0d7c3fa83fd10060fe4455878b16ed22ae122833b0aaa3a1c387812705fe22ac4818bcf8b2214125b3c3fb07f20c3c21e8e6e96cb091419d83fd16cd2d1e10f94ce968b399c6e08b45048a0cec731818307fa0ffc1fc8b7b16ca0bac56b4b459cce091419d835f04ae0ff45a3810d1cc635e4155828b02fe2d125e2c2690c860bfa5a3ce63100e1fd43828e670626091419d83fd07fe579c72f82c7194920265a38bcf1b823a9c1fd83fd07f20c14a83830700421c5c5e283e51d0e39cc70585330ffa0fec40487f507f20f8c0ea93331d1a159c3eb95a31cfa16b46464bc587f6196c1ff82c31cbe3a5c7438e731c1614cc1228e6f06662f1460cc2c71cc52f161fd83ff07f232ac6538ca90ace0f2c1e48cad0c0e2f125e7c3fb07fa56e4183864d179e4fec7024bcf87f60ff418283070c9a196c1ff802105861c1c08f95f118320914abe95cb27f6377c6e58dcd058e152401f832d07fa0ffc1fc8ca5179e32a2ae5d3fb1b7555f61fd83fd060e1934abe93fb054a374aabac8591f01369e442826a9ae709141ff83f92bdd30665a38c190ce219ac7398ddf1d763e7260ccb4707f60ff4af9866d2aea3a5c7028ebb1ff92d1e17b8b470cea19ccae54b47968e369c6b995f92be22d1c6d38dbb1d4e37d40208c19048a58161428dccac070064062559f8086567ab00c0130042030aad6c433270e1b426d3c3fb07fa0c14698c013004203125a3d5f9008257c47538245168e0d7c1438da71c8e56e472b8d310a621c24126887f128e58026d3c245168e0a1cafc80410652093443f89471b4e580c1228041050e0ca4126887d113a091414395ad01e2091432d87172b923c4477182c705e1580e2a495ad0e0e580639b87772bb557fe3ea86dc9b4f091402082870652093444088591d4e37d409185331f012d1eafc80412be23a9caff8b471bea36ec60c8d73ab7238125a3c0411d4e35cc5a39601183211b46d35601ab7211b46da4b479ae6010475383fb07fa04345a38f53183255d47af4b479d4e56e410287f503ee200c154857b0aca4d6c5a34c19866a57ec1264b478a7e306460d858d168d35ce2368d73021a11a472055ff848a0a1414183fd07f20e4477555f9abe23a9c17b82451f2238c401e95f92be657ec12695fd850a3bd2afdc7090a6a048c43c888110fe23ec42c89470a0a05342c98736abf30cd4ae553818a6a1c249c055f78e6e57d62c98504abe70bdcae555f187f60ff4a8342af84c20abc43b55ef858e100c61555ed849a0a141438eeaab930fec1ff95c89fc736d40868fe2abd73b34af4c2c71de9579e1fd83ff0d7e5722981c6b52605569e2d6847a8493566c1244f81830605326cdcdcb2b8a37a2698c32b066a389a122c2451a62366c1fe83ff282e0a8cad38f8108ce3652af2c7770e6d578e0c2807e9b370ff41ff94170546569c23684611b35578635b94012809577e9a582b4abbb2bb461282eb187d576e1fe83f916ed57667fe85431fe120fe45a883eabaf2fd41758bfcabab074c0ac55d38cfe1f3c3a555d18cb61d32a0cc715025e1554a0c55cf801e006c0ae55cd863e3c72ae5c3fb07fa3e8caba8f1cab93028416155c7812602d2ae2c3fb07fe56ae36480ad058534c633d95aa826f34c469781371715570e009843eab831ddc1ca8f14ab7f20b443c824c9a6315ac698858b0b262e3aadec653091156ee00788eaab570914ad588eaab730fec1fe9574ab6f236c46e55b58b2616945974b3196622b842c68b38ab6715b45d355b18c3a036c0f755af95ae0db456c55ad87f60ff418355ab87fa0ffc0078695050156a63fe81ff0aa2155c2e255a787fa0ffcad2c69f00e60a02ad1c6bd2775568633d843aab3f021cacec0190185566e43e893f0da1566633d9430ab2f0254440884b017156562619356ab2716d49dd559180d2116aac4c09b0d6e11eaac3c0950171536e3ea81d507d13afe3428ebe9cb705fc72d4ebf8aae4c92753c3fb07fa3a8e09c872106193a8633d957e9d3f24fc3674e9d89f2046a72dc3f916a538461fd83ff2ac9371e1fd83ff296135fe3858121179e0bfc455811d10b2252c0a683830e6d2f3e1b6836b15ab0534a298736887b073c1f142459d3e2f3c7088ad51d4e3afc21e8e5b048a0a941538ea31afe0fe4201817f16d52b565e78e9d087a396ca6d8ad50ffa0fec3fa83f927f60f8c34381d50fad2b56708843d1cb6091456a8ea1054a3a8a56acdc71d3e10f472d824515aa03d41538d7e95ab10f472d8245054e561c7518e11041207dc6bf811302fe2b52ac3c43d1cb60a9412254db87f60fe41f24ea187f60ff4189832d1d413a761fd83f91d3a0f9474e843d1cb63aec6e38e1107f607dc0ff83f91d4e075c0d4956f1d7f0fec1fe8ebe9d3b384421e8e5b07f60ff4a6d8ea71d3a3afe19983191d433afc75095758e2e0c1a74ec43d1cb63aec6e38e1129b63a9c0d481f703fe075c1fc8e9d1795536e75d83fb03ee07fc1fc87d52ae9))) (q (q (ReplayFast.packedGroup 6 0x19d4020841f0a42091411a820510060bf421e80971c42385c7298e570d6a1c2c1278879110221dc46a868b0d1a10cc71b84a50932390471e80a30986121ca8d8454812f0bf421e8e11078a19d4020841f0a42091411a83ef0f5604844548ee31ada3ff412788791102216446a814f029a10cc0cf8211095e12947f1805b02f620b404b809910c602c2454c6750082315c12747ab887a19d40208521048a08d479d8f3d12a657ec4408f3111aa10cc25784a509323cd47958f290b6a4ef426184611e4510f67b68e21066a3cf217ec5211cde0bf419fc33f1ca60c7479d433f8cea010421e843311ae220c19f8e811c4110f6165833f863a3a5a17ec67500821484158888110b2235421982cb055a048474b8f3a859739342578e5285630fec1fe83f9049a0a0c1f2874507250ab629083fb07fa0fe40a7819f087909a61308521059a202412283fb07fa0fe478e8ddf1c6200f418e812104d20cec19e833f1e8a0ab415882fd1f3a093c4408859029e067c1658fa3087b0f9c3a28394859700f44048f1d02420c746ef8e111d9a093c4408859029e0534108887d113a21fc4a38879023a0f146b482450e160c0439c935f07420e8c3d58f771dea0b2c14282ee85fb048418e82451d963e8c38595fd05f50ac61fd83f90ce619bc7d195791f390ab678e82451c6209a419d8f4502420c7401e8f63055a093c31e863f0cde3e74af38ecd073e555c18082591152223c15842ad9ec63c747188121063a00f429083fd07f221e4440887f11f621644a3814f029a06b47cb82ad1f460e54339870b2bc90ab609085210a9a3e443878bce84d30914afe803d063a048412282fd04d10986166843d04c20ab2443c24d05fe047443c4269978a21e4126863f0c760bfc4438268978b221408e8bc485fb3844af542ad9bbe202478e8e31063a0ffc1568cab1c223b34af4824485f700f43398e4704990ab671885410a763e8c7378f9684c310f4166880905f636ec29f88091b9e0ab46e58121063a19d4020841f048a0fec1fe83ff196a331465582fd04b2093443c888304c1536624c8dfe855b048418e853f05594f5641e88c2855b09141fd83fd07fe32d466282ad19550bee17d853705f614fc7268e6f0a7a395a762c21529b10bee70882fb1c2e3844762831d1889391e1fd83f9110221fc42c8947029e55a439c42fb85f6391c7108f3d066a3b9c12283ff058e32aa7f1cdb51fc6567a17dce4705f53dde17f830106760e840d994d712d9315e3858121110221fc42c8947029a169c39b42fb9eda315c12283fb07fe318461882fb055b0ab412f4e0b8d7a19dc36e86ff0faa382c7204f6d863e0c7472b4e478cea01047238f6d1c4239bc72684970866235c4418e809edb026c12283ff1eda3ddc18e812118ae32ac12fc6750082107c11a825904be56fa62bc3fd18ad3dde1fd83f92af23cea7b6c6750082126421988d71106093c18e8e6f1d2d391e72386750082107c7948f6d1c793dce086959e9d970fec1fc95789c8f391c6678e531e7619d4020831d049e107c7654ccf8fa2333a723c67500823dcc7108e8110f2220447d88d5086612bc72681d50fa618442d585b51c8e32be0938cae9d0319d402083fd07f2093c125831105063a047134f738cea010420f8e6f1d2e3db618e824f1d970abc43c4e978cea01041fe83f91e6a12bc21988d71106093c125832905063c54740c787072539be1fd83f903aa33ce3e983e6995f1c3c283443d859a202421e8f191ec638b46ec80410cea0c740908ca91102216446a8caf1ef633cc4b4814f0932067c7b680a30192010c2368d9099e714fc7164caf808219d478c8e2d063a32a443c841f2bce3b2c15785330a8a15247b98f7718323df2656c7cf0cfe1d4a157c245046a0fec1fe83ff196a331465582fd055d32a6122824d050a3bba21ec2cd101207dc0ff843d1b9e075c18b8cac90eb0e7c6cd8dcb0242107c1fe83ff07f206b41e883c91bf21b546ff87cf19e632bc17e82608dab126435986d484c3091411a83fb07fe0982161c245046a0fec1ff83f905fa0f24654826184c2097c43a882d0d6202441614cad87f60fe461e8c3f07922ec221ec2cd101210f471888091e3a0c5c12283fb07fe32b4766839f2bd2329a656c121007a0c5cae295e72b923e1c7ce86b10c96196c211866f049e21e4441811d195a1ea47374cad848a08d41ff87531f461c2c3d7887505fe09846564e6f807a0c5c337824f10fa24fc7378ecd2b921ac43674e6f8d6a1b3a72fc0090601382e2518e4c999f19fc5e6c6bd0db922ae1638e1a887b0fec21e8bcd1c420c5c662839f11552f3633a804107f607dc0ff83f9065e331466783c90796093c5e68ce91102076c302885919ce168c0a8443d887a14fc710443d887a14fc4554cc3879630fa60cc67f2aed22ae7088e16887b0c5c1cf83fb0862330a166c8091ce622ac21e8e6b1cce0b34737831b1d2e2d9e1fe83f916cb1e1c1ca42cd87f610f473788091cce37047088e5f073e09141ff8c19194d0b2e12283ef05960b349ea443d9012399c7398dc107f60fe45b2843d1c152d966e08b6502423a044a7957d1d2e1c2c1908b66aafb250c1fd83f91c220f9472f87a90fa61f447468e93095e19b4a67c6b50da93a0601f83fb07f2216446a8e811d2e0f943e987d11d1a3a4c743c4af12d1) (ReplayFast.packedGroup 6 0x154824802d001e36426cdc87d127e2f126c8c095094219bc09186b304661094368893d11b220b419e84b91ada116422390b09adb1a54349905700be42c2682c6b32b3533ce185839d075233ca67ec69308b133ce21e9060999f4dac9c64ccb88ae40fa43ac66b064240dc185839d075240cc11b8874897712e425d8cc988b240fa180c39d075240dc1908300998f116c8134cc5ab6e140265fc56d204d32e635f8cb52a920b0265ac7d5195132ce19981a926e532ae3cc85c0979725ac5e5895299531afc36e4ca7ab8e329607d907698af0cbc0d4936b049d2f3e35e8488979721e443f88fb128e57da5e4cb890b4a349a5e3c6c909152f1635984a10da12da604a84a101692d1630481970c2522ae0cb85c891530ea4185433d812a1acc19e488786160e741d4843d203521d635a94010879218e1ce83a9087a40ca3d5c333270206a44a7885926e510f635a8cd487df0d1413f43a788b642c219fc32906120d1484b433d894211e217ec34506110bee482885b02990b2e9fe938c858706044b542b18ee654ca157c64b0c92130c22c82ad80321222134c041049d097e04a86b309424d1423c41a7807200cc80640998cea01043fa81f71b9e026418b83111bb2374c0588df90c6a14dc0d38df50e2a097c130888111aa10cc2578dff0f0e4fe2130c6750082092a12fc3fd07f20a0c1c841a78a6e0c5c6ec867500823b2c6ff81a7095e32bca068432834f0c5c6ec8ecb1bfe19d402085ad1b36069c21988d1127e4e220edc2850495069e1fd83fd095e17642e78dff0fa2341417c8cfc813319d40208245034e15546fa870f024e02646e9833b050e221a04cc1a70aaa37d4093870f0132376405881f70fea18d42908df90cea01041588879110223ec46a8caf0a0a10cc2e7859116e9069e04c8dd9016237e429b8c44827f4d0443d40b187f60fe40e98cf2813319d4020824f10f2220443e934b023a235449f8099016204fc6cd85370a4a37e46fa8715195a37fc0d1c499271505ee3508666827f0e7ca028de90a6e14946fc8df50e2a034e2da94268163010433a824f10f2047444088d50132107c15780410cea10cc6cd8499091e37fc37f8dee813314842aa855b086637d46fc870f024e125c180839f1b35025e166880904c2148413480410cea025c04c80b11b9e36ec6ec831d0242093c43c888110fa220c08e8859127e053c0d688751bf20c042a6870f1be902c606980b1062e0c7471640b181a619d40208521016238b46548121110221640a7819f08da11a46c88f731edd02c606986750082148412283fd07f2093c440885901620cec09f8121029e2d9417d413f848a0fec1ff817a81a719d40208e211e320cbc127888110b2148410283fb10060fe406981ad1e6a1534798857b024604fc6638591029904fe1e883c919ae18043a28cd30b423132069c3fd07f21eac5b28f1481630fec0fb81ff07fa0fe409f40998cea010429083fb03ee07fc1fe83f9087a02c404c8f191e7a093c440887f10b2251c069813f968a32c465981db0c0e0f2c65f40d3827e3c64710852107f2034c0d683d107923cd439d8cd70c02168466940d39e32388429081f703fe0fe40a880d31796076c30185a319a5034e1fe83f90796034a09fcf191c4214841fd81f703fe0fe466081a3027e05445e481db0c06168c664413f9c420fec09f8b6883470ff41fc814f029a0f5c069c36b2b821cea04cc6750082107c290824507f60fbc1ff83f90132395c7be8d6d0242093c43c88811106216446a814f0866067c0d681a703462d147fb833d055a330465383d704be332c069860110da332449784ed102e18aa156c19f168a0e7c1618ee2813309141fd83ff013238b40bdce111c2e0e7c4558ca681331c2c33a8041048a0ff41fc8121013232a443c887f023a251c17f873706761ddc1ca8f408133048438586750082026412740b1887a19d40208dcf1b7637647028121049e1c2c04cc879110221fc08e8859128e0c0449683d10e71025e13482610a420b34404809702f602646e78dbb0162381204cc17b087a0f1433a80410a420fec1fc82fd1102216446a843301320ab42e581d507ce1ea430085fb05960cfc7298c571ff90cfe44088d508660914252833f0676389c62b8f5e867f09141fd83fd07fe0fe46588cb3178e329465d8cb928ee0b1c1d342cb8cea0bf443f89471e7a3c543bc873a855b1ff41fd87f507f20b2c3eb83e7033e053c0908f35095e3cea04cc43d05fa21fc4a3888110b219d402083fb07fa0fe404c83e307ca067c3d4814f02423cf478a8b770eee1cea0bdc675008214841fd83f902f60ab47379579067d0ab633a80410a420bf444088d508660ab47378e4d0596125c6678e3c855b010417e888110b20fec1fc82ad1e2a39f43d5c5210306054217ec675008257b412242ad82420104290824510f2220408e8859029e053417d833b055a0bfa17dc19f08da11a46c58f731e9d0ab638787f503ee0ff4156854d0c6a168c65d42ad83063d4a0bdc521048a373c6dd8dd302420c74143824d2aea220204bc2cd04d219d402082610a42202404b8dcf1b76048418e80b11c0a0ab49b482b081631c2c18e8121048a581417d4097859a09a41308809012e3b2c2b483fb07f2536a04cc43d0cea0104127888111aa10cc7058e3d0dfe123c72040979c22)) (q (ReplayFast.packedGroup 6 0x92caf0889104ba20da06bc6530d62109447d8877105a14142b5844d198d0186a0a80b9024a194c35887090a4219ec0248055005a003c212806104720c8406b9041012a05b448288ff11b623ec42d88ad001a239c4a5814d05fe060c81c81490cd6411c37f9043092a12ec23c41498ca61ac4323873704ca1ddca97903081af02e4339941500c20c8411c87090a422f2a030c04900aa018406b81490342052433983350e12148448289510a0a1cdc2c9896a8343220c4a9414980aa012403080d7024a194c35887090a4200b4009800f084a411c82090370d7e0254819816d120a23f447f890310b6224c006890711ce32cc81d817d208a06840a4887304c640e41968f8084c7196c358830b06120e741a282b704c640c20a4c7d50d7635e46be865b0a420cfc2d58149030640e4184834926ed05260a681490e56067c2d486270c1d0cfe32986b108fa12e422c8447207d05f604a849f2b4d05b6290804900aa003c0d0850481af08cc11b90470d7e40ca030c1250cb6194c0248055005a004c00784ff0cd61eac03080d7046641048199037207612841d4830d26de068454640d78cd61ac4384842502da035c43b416d80c200b433587ab0cb6012402a801310f2254c8199037115240ea06bc02d024a194c384852100920154007842511f614142b5845b01ae20b4226903f066a164416540d7812a11248554061805a19ac3d586b10e121484212823701ae018443b40d7812608dc016866b0cb61ac4384852100920154009800f10f2254c06b903680c3024c11b934b19aa018415941258cb61ac4384852100920154029802d0026003c35e86c90e1a049480b90472066048c33582370126035e19f83a680c3109447d882d0a0e14140b680d704c611349da88bd00c1049638682f7001e004c016805300aa012433d852102fa1b2435e86b10e12109411986730e36093c091812510f221fc6ba8d71205a406c9a58877128e4d1c9ef8cd50e721cdc3708791101a1d6449d88bd07491c3602480530e1a1c6c0938123203d1c6e2908673001e004c016805300aa012433d817d0e121af4364824f10fe251c39b8739101a08cc358842510f221dc47d86530a0e141430c856b0f1e116c38d875f0ada41723afc75f0466024c9ef882d07ee1b840b680d704c6113441d87ea8e37417c8578093089a20b2386c00f002600b40298055009219ec290817d0d921af432986b10e12109480b9047206640dc091866b046e024c19f82b3058a0684282890511b622b4006864705fe098c19c8281206106862b5856d03410cfe32986b1084a22444478903106e24cc282856b089a06820bec17d034b069418f8321202d069680f8335206d05f636486bd0cb6194c384842506160c241ce83fb02fa405c823903302460cb411b8093087a40e44488345120620dc818850500be15ac0d0c45b207d05f636486c50d821af432983350ce60cac6bb902d2036408421e934b10f2092c1418dba817319ec024805500a600b40098011205e41246dc8db5017242d419f90bf0cde05f443c938d04960c741948283210e425c0d086530d821b146dd41a1850636d46dc848909161ba49ba93d7287e415c142907682fb01240168053205e048c02a9049282a148419f90bf0cde315c84f80b9216a004c008934b11f605f418e90870342122c2d585070e0e33ca0d0c65b0d920c2c830839d087905f647d934b009200b4029902f0246015482494150a420cfc85f866f18ae02e485a82331b6636dc0088425199e0b2c0d281a1035605f438d848b0d924184049843d27be20b406b81ef10da22fc48b870d29a6141a38dc5210b561644281433f809202e485a80552092014c8178123282a148433d802d0026004427f86bd091616ac19f934b11f6141c65786450c7e1c1c8438c57213e32e483083a799aa0e74185433fa82a004402480b9216a1af424585ab179e0154824823300a640bc0918db51b72148433d802d002a004c213842509fe21e41d3831d065e421c84f937519720cfc830863f0126141c482800d1ada199c38d9376874f21e442a8db51b7214840a7814d035642f42dc82470dd2060c141909726ee4f5c348944481730124029902f0246015482494150a4219ec016800f1b2242fc05c8ca5217a0e9c4228855029e06a484f8cb50dfe418485c8495194d36ee9eb86ae874f02541198123084a23ec4168d6d1b7618fc1d34dbb884a02540918233105a4d2c65290bd1bde36cc6db8c57049e427c4408cb510b241840a7814d19aa258c0d281a102ce035c0f788bf0dfe1c3485c84951b7537be31e86b718ae418465a909e994b025409181ab093e16b40a7885511b223ec23d870f8c8a141a386c70d0e1e0e9205cc0491b2242fc05c84950dfe42e205cc011009201548248053205e0c74843832f213e0ca484b8d91217e02541198123282a148433d802d0026003c05c833f0c7a18fc6528dbb1089329601680491b2242fc04a8ca501690e9e282856b0ada0e9a652c6ff194a42e26ddc42511b223ec41684790a0a35b425c856d08b242c205cc0951b6a36e443c88812696236442580b9016a067c0d580f1217a1f5465a90610d6e33544b1847908f60e7416284b90b560c141f3819d01de0d1c207820c867f0c748438db51b72092c37b86fd298241dc19f828520ad36460248053205e) (q (ReplayFast.packedGroup 6 0x8cc4a948cd902e23327a7c5552ae13cf607195609e6b18849994f3185d227b2795ca0d05ce27b2794c04f28e53c8e33a854504d13c660498ee58d6a0aca769c5b509153ae602895d49d2f1dcca824e818d1e1a444054e538bfa394a73ec75d068139be2fc94e89caf028404e82e09ca7142c726c1970b89391e0fd81f303b1390635c86770ccd38f6154808c963f1a5c22c4b1180da0832279cb1f09e62c542748d1c89e713cc2738b109c6f38dc18e8335258138de8d1831f22e138b6716831f063a4662716d16d066a4aca713c2a72761026604c8dde9c43091414482851b01385ea60830a9c171894071820c937326dc4dc86669beb1ddca9c953a9abf246c47f4baba65e2eac99785871abd0cde17c83369bdf1bb43334dbb8ff24d3a1f8c81707e136d6117951284d301041344db381420b026c8c7f10ff21f5a6b8c62129f135b611684fb023133ce1138416888b14a42a0853f1f4e11147ca4cd59fb212347724ccf866a0c847344ccb8e2e1d32664ccc91cd20cbc78d4cc9863a0c64738470f80224ce20bec5ad0e1e05f247cc6230c4a23e2663c685264932fe9b48ca49973571c7694cb58c3e189427e4cb3849a220442c8caf824614a47c04ca78a6a1cda652c03d0299315e0e8860a979f0a7ca114bcb81420afa598cb3106220c8c78d4b319e860c5c78b4a8d868a0c1a340c68126c525ae2a684448e671eb4399493b8042055a499c12d02ad1a263449428920f1f54307460d83a6187c310855b0c19240e35f82c0874f153c1d348f99cba117473d48bf8c461894add8456917b1f4c3a948ad91f212fa454c0670115229e31186251d8211747e0488f9d7211747db4887888a14947f54877825a0c2a43ac7cf0c1d21ce08684fc90c7236c419485b822613f241dc419073511ee24c86b311fe236c47388d308f600044b448398d6612742d68474906b1934ae147eb8c46189413147ab906a234a3afc49b086509a621994a504d11d663d4874c891b188431280ad0d921232306c7d30c191c6e38b830a8e1b16245ba46e180aa229a341c68727f514663118621067d12ee020955b086511e62588432889b514c39c444ba7822dfa224c6230c4234b42e88d32888f52b43da43a78c4618841d344458e2a50821d3c12f0a310cfe21693d086030cd412642ff8d0652ea15bc6210c4a099635e848484c701a422b425d8f4a066c1e0416d90221e3ca5741498d6619b4ad640d780e6522a05cc81b273501860f8948880170184024805500a6405c05c94150016035c1969039066640ec0d281231af235f438485210cf6004c00884ff0ac605248208489091616ac2dd85fd0b7217ec2838905112605b443186dd208d05b618283e706920d1c2078411041a1344405414980920154029901701ae0cb481c83332076069409187090cf600b4009800f084a02540a4890511fe236c45688e72bfe411c33586b3067a05b411a8237206240cc1a28301060905b625c800d04c6191a0a4c0550092014c80b80d7066640ec09187090cf6004c212816d0caa1a2c43a95ff208d035e02a804900a6405c09187090a4200440078149208e035c48188390a0e14142d5856b0916410419e856d0972332a06bc05500920524823866b00a6405c09187090a4200b44a7873704ba035a131c68b0896332212ec90510b6169c0a6414980aa01240299017024635e46be87090a4219ec027802d002a004421381492082122424585ab0a0e241442d9373029a06ac82285f50b72060c3749039206a1bfc9bb93d70d22410c08b866701f61dacada8b30829301540248053202e048c3848521005a32948228149207632cc42a88fb01ad052633d95fe81af14140b6856d0d2640fa030c061017250540a480d68343216448195f5029905263398521066a08cc3848bca824b017c13540d780c202e43398709282a1484024805500a600b400780d7034a049412740d7817219cc38494150a420124029802d01ae4084195824f10fe251c3bc873681af014c0248061017219cc38494150a4200b4009800f01ae092c092c87911f614142b5856d1d5a409a06bc283024a0fbc06b41258caa0c241a280d781ae4062030c0b90092014c016800f024e048c80f806110f219cc127832b2042092c141901d050a406434a83ee80c3004402980490016048c093901f017219cc1198709282a004c00784252696236447d80610662408c092902d110e19540a4848b20521acc19e887709721164222902682931c24290804900a6003c2d585010ad6116c65f41258246014c02480b9282a002c0308331204613fc09287d50ac5049633d86dc80c3004402980490cf61c240918673005a093c43f89470a4219cc39b87390f521b748168c41094212b42d090292056312c27a8488801702e438494150a4219ec024805500a600b4009800f084a1ac4329865b024a01840058009024e048c80f9017205219cc0a4887910fe4d2c46c8877128e068439b87770ef2408435782a120321a34813845909720cf423c902d092a1bfc81541a186620c2c811839d0752335480d41498ce6196c127832b061240841a290190496035e142901c80c3505405c81250cb61ac4384852100920154029802d0026003c2128061202e40a41198673012a035c43c824f034a0cc4195830b0612408c810839d07520d1480d901919aa) (ReplayFast.packedGroup 6 0x6c60d8886b281d58d60f9857aac6710b421482b1143958c62898f34a78b4f149a68047022d475e3a691d682e70d641ab817304f9046e101811aac5f080c08c56278ff21ffc181962706b950a6af994292887510c56955f3abe631baa14c5a5285158b61ee8c4eac5714342bd55d783e210622f5c5eb2bad58a6ada8b40ac4f07ec1e14bcb8d862f2ab12d3a726dd37be3788deeac472d642c18b5aac43005c01280c8ac3f0f645d9561d845e5502288c5111c99586e63183cb1941586661787ff0b4616542c48b5b2c1e2d64b0bc50d2c2b15ec2bb817508b1584e21684290aed58460bb835d26de53b6120842d0e42199a4adc591192909b61c494ed04da256ab07c99b133a199ab06ca271452199a512ca23144a199ab05c5a513355826021808aac0f01c41ae5605ac0a163c2c18c90ac0b322c2cd8c96abfb57f45b0859b16b157f62ce85a7192157262d38c08ab87570cae48b5e9ab7356cafe8b610b32327aafec59f0b2e2d7a6adcd5b16b157ee38a8750abf31f4c3a755f78a1a15daafac50d26dd57ce58082eb186d50a6a148afeabdf553c63655b7ab6e301aaf6c2e915e957ae2ef85e118f957a61ba8c4cab3b15f4ace8576abcf029415f4f6d9eda23ce4798f6eabcb17240fd857ea29b09648a64d5b8b46169c6ad55e18f1e0634aebc7b510d606c2ae5c731189952660078019044a0322830c5a71a7530be617954f293241843538b60a0c352643539060ab9316545ac55c38b4616746474c7398e632142708c7898e713b46395057a0ae0e0c1bb8b4cab830f5c5df55bf8e521c9c6225499985e553ca4c4c7389ce31caa9bc4e71885526699987770b4a54da4abd49912ad30be3548c2ea773205c10d85e3277254aaaddc5ff2919534e63382eb1859510e5a582eb16a550a663682eb18695026a698b00a6eb13a42778c72a6d7519c07f53198042006c0774c2f8dd630bc97ad2f526322bcc1738aeaa6332b9497ad5d705da0ba4615501182ee0d72617c6eb0fe24044a5f840b27d60f1497a95b5285230bc2d195b7275e167457c4c2f8dd21bac3f886df05d230b42778c2f2b6e16749d78c30a5eb1fc45a092f5216f4dd45a050118dd6023437480c726d656d4a21901115ee2bd427093190df619ec37b90b6a0231bac1748077185a13bc808536b818e02343748b4115ca30045ff8bad263213a4808c0b30df64042617c80f043a0ba403b8c2f185a30a406885e30f2218aca048925125223c4428936aab6f2bfc1748c34ab6b2b4c1748b4aab632bb45fb82e9184956b658082e9186d510e57182e9175d50a658182e91871481e3ea94f6a28f510c3154e379c6e481c8a3832123bd06960d29428ab4f07c42e24e0b844a382aacec1710a3955f62d09536aaf307ec1ae557782d239f2466c81727722332a45ce2d291555d62fb85c6aae30104219556189ee51b2aadcc930bc631d2a9dc591192d4a765a985a718dd441e94e910d220612648835539aa6e16842d18b60aa6719e433d90a8aa5f169c5a550ad88c242b2a93c68d089d544e1638962aa0b12644b454ada95a2d4a9b5d36b01fd53e60bb835aa9b701041264da79b4e21e2a69c5a715a53a7e74f887ca66f4cdc07f41258d1a0492855d0ab18114f7e09a93dea98f226c43d824a92db08541eb896ca95b168c63652f58b3a52b2423c0392b8e211c12550afa5ea42bc23090a6a5eb11b423392f483c7050c0c341a584860694817831d210d06d60da81e3036d52ce26f935aa95f02cc5ff54ada75e300aa51c45901d20b72a4dc06f04fd40c614b828b2061522e8ff91450642476aa44c0a30189480e9d3835ca3f347e486f849b240548360cd83c2816f02dc90191f9092e4832a39c07304f90d2e037834aa8a7417ca3580c6a853069482450b98ff21fc485c54218336065c1f553df87560c2a5d1c5a3174537d66fa8d5aa7a3004400c808aa7631b5c106539b80ce01941ae5393801e56729c2c37517f94e069c0938516be162c5ad53858b4a164c64a538196c2327c2c68c96a6eb168c603533b8b4231ea135d33b04d54dce163939286970d2c13f531980f24c6281fd373207a118481f537388ce11b48f8536b894212fa9b4c0f515e94d1e2c78b5aa68b01cc67e53338b422d7a997c1d3011d4c961ee830aa63301f457252018406044a85cc6010fad42d611593c0a157301c2d28b40a0c3168c64f505f83aa031a82ec1330a3d415e61f837d16a541064258b688177118c8ff40b7816e47dc24e91f2816f12642579200800302ec00080b6a06f01a467e50338b4a2bfa632d03307aa0f1c632503398ba0f3c638502d98de31341ba8b60a057089408d5029a05247cc25090d6a05312cc24c90daa0374c3c98d849b227540660988308a02f043402180c49fef01a422c42498cde0922165c03905953f8e2498d049aff0cb46bf4fd98ff2549a137c0e904dd21be10f886e8133202404c47338cd61cca7cbc3332701052624c81489f03174498c4f7d843e526a798c32127093906798897a97571a3c72045858b0a2eaa134c67504d13dde01c824a8ebf00ec3af40b987f602e223cc03b08f11b5633686d49ee70fdcad84f6f81b6531a7b6c18f294530662a68c189ebf20a49e044458a4211120d3c041034d077611481dc9ea7085ca594973903a4cc220fc41f12e5258e11b896292a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5413f528185be0b8403582a10d2a5b7c1c5827ea4df20a4b7093a509ea5b94325867b0cfa19e493791d3252201046da96db0bea1484242814925015b9641494070dd608bc30f83f92dca1e1cb7193318e9a4cc43a856e590525b849d284f5280e1bac16292912dca0a0c15282a90d5a0a8435191d320ee09bc90f84590cde00cc93c8125110a21e412556e590525b849d284fb2dca023483b56e5adc220a49d284f508da49bc475800f19fa119c93c56e38e261c4440556e18dfe18e2b6fc2a1287d5b6e9f6940710524e9427a96db2dbb1e1cafc56dba82a49bc236846120ee40dc93c56d98d0e1d4ab64c79b0785513e0a98155289d58c641093a492df1b8c12c896eab471d943b186668313087c0c455298c0218c29b3c20309b52da65b49367067906260c48102a54320643eb49f1844a13e407189f1023140ae3ea81d89ca7008c24549f1a05613e40718f3d08521ba49a786251036181411280af017a02fc9f58cf10e0a4d8c36c95a30d26389c9508f350bfe1e64ac896d71ca658c428a9529041a5144b6482cd012e073c4f896c38d5a356a4f8c2452d863cac14289f0ad873bd47848eef0a6e5b0a815c4f901c640aab6bc57100e2116ab6ac551087d5b4e3b3857c925b20a437484f901c633c43828bcd269d1136338892d0e1611326b6c0e11ad95b3e329865b2d9d5b46324864d2c2a5674b67c51d00361162b66c69b101554fe06b82e30dea54fab65c8230c695b26aac802b289e019c17156c7802a007404456c5843e020ab57c6e3298a5abc16956c398d231141e38c60ad83160c55951658caa592a8afd15f24d64a3c2a49164ad7f116c036934e998730f46618c4ead7b01a404456bb80a610e2b5cc3d51022111ca9556b78d8a1212b5ac6070fb9480e0bb8e9726de51cc90156b38ff21fb438256b18d4e1a8498a56af91ee225ab56c6a30d524c52123c82326b5054633a853302463ad20a5c0f5048e01fa001c1510006052ab55c2932d455aa60fa935cad4f048c09092a8ad4b06ac0d7915ca25b10a48964f978cd63e5ab41c1d12d0559f6366967cac571dacb1555758f3255d2abbc3712aed57de3b595f6a9431b8ca5056a38cde3dda288c79d0a2156ee3cc95baa9f31dcca7c54738d3e51caa78c3df29e122b630e88ac8343048c0d040c98086043406456a189922c7a064d493019144b634b8666a25344a489684a5095a124c88d569f894612449334c8b96b2323c2c68c8aad3b5a1429e853f22cd5a6e2c0859916b55a66333960f144a163450d52ff8d82121262fcc6718be2ed2896d12d092a129c97f512da242123c8965449802a007404551c980d22c7a8d3d1c9289214fc29291a690bf217c202569780ce5a22b4ac1fb0b895a4e2f7969192362342b47c4ab096249a28afd68f22ce150c8af568f8a8e151493756238df6045aa00c59f171d1a6634c827a92c71adca008962ac335864b1151b7a36e2d62604cbfd16820e0c60453db8a8610ca5dccc6917720f24630484180be4f6a123c841048d5a3614a904aad1719cc94856898d3209f2b43c70b0e715a16937854122bd5a0e025854f28b95a063848738acff59fc237846920d159fe837846d24d13086610858f0b42307ab29c6ed2776594a16bc2d72c9156be39095aeacfb19b490c567b89261294933563d9a7658f45c74c5f8792317ab2ec01500460322991c7ff0d2e5854a9f4a57a64659741c18a56822b07cc1018114acf310b400b84270052596e0ab8560a647596c4e152fd8d82131424241e79cfa079c1d24cbd997a4bf499184b509624bfab3bc5f928d5442688480f5211d59d60f9863497ab0f341e78bd4ace717e4a4641b7828606dab38d17525260c748f25337a66e18aab37cff7055559b62d38adeacd758049cf55af82721472a93c5f70fad2c3e02f9526960f010c0434b05960e56bc1c1837116092c1e5878ae106d62c1ab34c1f10c6d599e9c98458accb04bc2af5663802a008c0615661a78207cc1ad565fac5e0d72af2c7f90ffe5792b2eca5706da269ab2dca7f06d6297ab2cc5a116e9595e11680e309ee0462b2ad6550b4e16844de56559596168c4e0565381c6135a4b8c39f12e158ee74b9380aa7f1a5c22a520183e64802830d061171d37d6b09953e97a70f1c1e983d517a5046e0f9811a974716145d18df4836f0f4cb1d94d7036d59462f685dd1a69593e3608488ac9b027c04e820c81df003c00880eeac9701b422c56498d860afa610cc230b123082b23c0a9041953960f894e4ac8b1b0498241b1828606c2302c6052aa1590e3009550ac5f07ccb17564180321162b1fc16306b906c63c785dd031a06c2b1ec59f1a4d4d1e0e98db48a2317f42884a5793560dc452b498393060dc44bb4c2fa68e1ab461756298b46583ab0cc59d236f16446454c2f8dce1ba43728c2f0ffe46dcb0c96292a9e2d7c512961712b558a6b0c91b72c52553c5af5629ac3246dc2ce954f191d586637386e90dca5862adbc7d10ea546de37587f125ea46dcadb822f0df64d6a8dbc6eb0b4658a2829d053052646daa69d4d315e958ee10a83d3081158e611e823b05554d1eb1c8b612bfa1ba4617899d133650f437387ff2c2e4d1ab1cc5a72bfa1ba46178a29144e50f437387ff2c2e54eab1bc2c7185957b6af68c2ca81f310c2398c4890d731a461882eb15f1) (ReplayFast.packedGroup 6 0x1a443b586669a43206c3824d1f9a421c9c68f52819a9a1c9c6a7526f8a82149ca188e48a437152c21b52058a723e628d4cc99035623a48cfc91d0be1450e4118630a1631504727507f8d7a199a04dc61d0c32026c35b847c8bdf19ec2f7496388ea258c64e45ef8bde3222824d3e31ec9097e12f8731271938f60cf80c69933187430c8c989ae307444b34d6d8a920cd40014d5f8a9e034a64ec6190c2e35b2334c6190c361c2428045ef8ca2193c32586490cee11a46b48f9f0bde12b425484931bc23e647c480a32b264c149dd8f930cd223ec4a58c9d08de11946cb8f830086133c0349591018600ac99a810b1ae132760e881d51c663e5c7b246698e12186430d8e3c8bdf11a433484651f0514b630c861b0e1214b42f78d5f0a0117be30c86170f5a14b42f7466988d219f473a86691f2632747198535178e395e482888312a5327623486691f26137c64e846f1b2d327638486771f3e19f473a8d690ca2193c30c86150c3640dc0348045193a3784824802b023e142447f88e708ea3e242678e5726a9412603490370c2e039c051934f0fe22c1cb04946d0d5641827f1c0a30055327638486190c36327443c88fb1c7b149c28046698cee11a47cf867d1cea35a4328864f0cd2192430a96d708de365c0348e3d1c660114097802b2092378464e8fe310fa3e2449f80ad27123b3a64ec045193a5a8a824d64d1caf042c5834e3d88d219f473a895308d219dc7cf85410c32185c4408e3d123e35b47cc4e3d8cfa11a473a803d066a19dc7cf854108de365c3258879110221f446c884b127e11d47c495931bc238f48c985a70ef20b2c7a38009055202d4078808c9c7b11a433b8f9f0cd219143684ca98c32186c2988709195225a26b6c7ad0bdd32a6a06850099470274051934e88eb187430c86b308e93276141808a9933025423b4c89991211a47d24c899d4211bc6db4c47835617c25e3c6190c36048c2814a8d88ee258e46c8918928b07cc2bc48cd904e18c2452c0690115228e295826883b719d40ed486781b65aba432c23712c5088e11188cc90c31cf43a18dee90bb0ff43b4880a86871d5c3ff834304ae0b8a064c82728f213ec6b693a519e2486c72b80c9195118de0568bc682f71a9c0bd41eb904e1ba431b81f509b506d600a80230189061e9938280819b033419a831f22d503fe10c8143016606d4432886710ba21440c381eb01fd1cbe9ee824e8e571dbc2be42f385e60692392c3b12a2103368a1832123b101fe1fc861f0dd6501c9f68db500fe18043e180cc85df1bac9ae80bb81760b7a080c6530c961aba03fc07f1b6a4fb43759407045e187c41483f907d64ebc0e185f921c2039417782df02020b02177c2a105aa228a080c3f90d8e03369eb95fc80ff0fe4414861f0dd6501c9f68a8d1b6a18e4aa7905f045e5b94ab18f230b961bfc26f894500fe0f14162840107b60f74623935d05be03349ab83b127ae0bbc080962d18822bb45d88c432b7e17d4624878f08e60634430895c8203172c395872d0e52229463e8bc31606322464e8101016611cc750867b2862412486d42ef8b96137c6268c7b19462c045e0872521621cbc0808ea10cf650c40d2904905dd311e9f683dd07b60fe4414861f0dd6501c5468db52a9e417c11796e52ac6251403f86d7188e0ebc16a820c988f1a541508f230dd60b1420082e1250207f4074867b0d4e0f0c13f87a51d2e184471e85211932311c626872520fd311e3948c470b262d32546ca8d07520eb416f82e11d020a8407483ee951b530470b8a8d060e008416f834905821b1c40550dfa9820c1a44fc46120d50bbe86f82ef113e251c39b82f388ce522a177c2f300f60bba86fc4672395228e34a83f905c24a0407493f104fe0d34405486190c25552080c2130166437c19a81b510ce214407f88a30201437e81490dea0ff40fc33981a723260c7c83f88a308da49128c9c6732ad541fe83f846120f944ee89d8ab515a21cb4529513ba1622acc3948a4aa1c34ec49ae50bda352464c24b919ea1770064072827f26b942c639395caa1534d5c44c8488a093069419a831f1146456264ccc9916c6164c6514e2d8e3a1c644054945a80e1bac117861f10520fe4b7187870cf24cc2450c6bb0db9226607282e08283152ca4a40bb81ca0b0203fc0bb24de501c37588292dc24e9427a84fb1e464c4c03f84631c7a42fa03fc421280e0b14200930f1d42518c33d894522764a0421d88eb00ba00bc07a9357235a015498d920f012a08cc14982ef1132228444d882d108621ec03f81412aad02ee93794070dd60b1441484010d9a4e9427a84fb017641243378e2ca093501cb72933f23f64a04750946326ae2514870920509424da2716c8a31c7a2516a9990a928c610dc4759015001642ec2a58db4914700cc45140bb88020b1493788290d9a4e9427d84f5280e4fb4b72861f017625147918e2d08c242c2791ccfd0d26592c039935c9c5b20a436693a509f638f4a0349458cda00d445190e109664da2451c293298e0bba05dd6e50cda10bc41486cd274a1bac20083f91cae417c06380c5202e102c0e7800f002600b467e88a30176385c4a2829317ee118c7164945a17a40bc0d284af1e4502ee05d904891471b34162828305420bbc16f88a311364d5c6d9894510f61ac412580b70da15b96152815aadb7)) (q (ReplayFast.packedGroup 6 0x37bc289857a8e4f4ec4405934f0ed611fc33344099672120c26f94d50c6217d4a36861d08122c642778d1688132ce426f94d526b607cc24186310bee172ca48946d27e218e4644861d16463a5cb698b211a3e10246a8859f1735102630e81e903ca1f8c3938d1317ca2e6467b83d706d61022591cc890bde120c59c84df29aa18c42fb946d27e21874214926f164613bc5904b239672137ca6a935b03ee120c31885f527e217bc30a8767163a16dc21b9377164549be9ad81f70c6217dc30e86151a3e2a143b38b1d0b6e144ca1e880a964732242f784831672137ca6a863127c616d493794308927124c2528f8896432c8c3938b20aa53514481b9280a9df195432c84511b754fc659c882709be2ce430e861b28da4fc458d84ef1a314fc659c848309be18c42fa946d0c364fc498d8d22a7e32ce426f935b03ea120c31885f50bde322421b943126d14f8e9f193f11f1153564138b38a16350c4290843f00a614e485885b50a82149c72454c78a7242c2a18c53d0a72149c7cc85b51f2524ee008893a967317bc59c94512afe11942378d9ca6cf144c9b34b398d262ce29b3c76b2c292ce659c85ef08b23fdc9b34dbb9bde135426d847f04061cac3334b399672120c6dd850b0bde50c421b945188ca11a47c154319672120c6dd85130a1610b42f78c890c2e1144a18847f0b6a10dc3338a95155e10c490254319b762ce4241850b0bde10dc26f8dbb08a22ce42b784830a1610b42f7846925021ba49a780e31ad218546ad88210d5a202cb6393b0a7a71a4cac892809b77186c30b8ab9167210b499393d30ca650c259cc4830c36185c59c8abb157236ec23f932727a650c632a817b27014f4e2f7845b2b224d9e00788eb250311bc2348d969b772ce424184df1b7617240fe9431269d36ee26f861b0c2e2ce43fc94c699f707ec1018dbb0b912ce624184df1a222ce43ff87f9099a55342bd4b3989be34442288429090617bc30b8cfb04064d3c59c85b9276200544de88eb0abe16745574b3989be344467d85750c2a0814405848304064d3c240817108a610a4940802b0bde1854102880b0c2e137c9b393632afe0454410906109de59b459c53679042185c98ec6fd20c211a4b5752818c2e26f441085a7159533ee26f8d11090615ec3fb850d269e137c68885ef0af6120c23f87670852185c9828acb0c2e2f862d389bc8a1b07f426785c88907187430c86170a1a352c5f0957509052f8630b850d0c3218743748d4a8907185c286861909be120c30d8d5d0c3a352c688845119f62b0c56285ef269e4a042bd87ef0ed62f8433352818c32185c5628ac30c36357430e8d4b08a21854102857527b23532688c5790aee080c3ff84da99f7322428686190c2e35946888cfb1ac61ca46764d4f8c32185c6a6cd630b4e2ea267dc6170a1a186430d8d5d090617bc3b3857b19f604f42b286170c32137c69a93632afe13bc08a8b3299f717bc2378cfb087655fc6ba4cfb8c2e143430c846908de120c30d8d5d0ece2ea42bd817526de33ec2b28d97008a021c0459543055234541b58f469a23186430b962c8a1b1434596c8270c32186c26f946d16592c7612387672c69143628684df090615ec0f994d48a1b143426f86390fde1ffc3b3863128da52449ad85cb03ea34449a78b1c9a23120c26f87ef26b607cc2bc84290ede1dac3ff85ef1ca62f8635e8704963b187430c81e903ca1f8c6888be1163a346c5cb8d4d1a9e0e0c1eb8409aaaa535c2044e539ca6199a69bcb8d09de2b72696cd3709de2cd2286c4df090617bc6448619131a524c40e946d26b607cc696850d0af610a43ff876b0ece1dbc21b9281173e35662d38d58a50353bc98794510e0934b630c861b165b2cb42778d2c931b2074a94450d8c3a186428681f303ea15f4b6987ff09b635046a6859f172d1436123935b0fde1fc440e857d26ce1432241c483104e120c94084df085a17bc30c86150c3651b49ad81f727a61ba4716934f09b626342778d2d15224c724c6c6151c5a10b430c861b131a2cb498ec56f08a24c744055511ad62202a9e9c61d0c32346c2778b1ca503137c0fa94d48a1b187430c92811a81120e30e86190c2e352caba96690c32185c30d8d5d27a615bc30e8d4b08a2114c561842d0bde322426f934f1a6a13bc599850d0cce1af424195111aae143c01584692d5e4d8cabf8116ad5f3e7c23784ad1b2e010c6f055118a4210c4a1384370a8238ca286c6190c2e34d430d8d5d0c2a143438e96af1aae10dc6b1843110425442b57c6190c2e186c6ae850d0b36355ab34c6190c2e186c6ae8ac30c3a352c21685ef1bde1434b16cd572b9716745d453d38c2e186430e8d4b09be4f4c30b86190c3a55d46a555bfa69e55d60718b3309de34d2a77d4ef1f26152472454ef8a6253baab5c2030afd54ce0fe85c8a9df14d471944d789aa135c3fc94eea9e717042e187f929e552760cd949caa2335a4405498f931e13bc54a54c7a69e038c59784ef1a5d50c630d86170c3a1ba46a4540d903a5032940c61d0c324a02a06c5f72cd255d29f8c4931f3d4f8e2518531094e123c2a48fcb1bd638fcb418fc6a7bb579426a53b18f3a1e8433353698dd24d3a99fc0e309b54cc6029843ea64f187430d86171a5e35242778f3d165d4c6e2778b24a6271ffc266857ea61f00540138158a60b) (q (ReplayFast.packedGroup 6 0x6cc3f684090e2a0b942e281fb0fde186c30b857b1a5d133e0d984df0fda102438a82e50b8a07c431944cd89be18cc20487410e2e1fbc30d86172c5635846978beb19d6340c2f683d91e6e3de417c83e719f210441ac42e589be06cc3f687f108121c5422984810cc6198430b82e50bea155c39f84832c564c7499a44838c36185c64a445389aa14349a742e5836610243e387f50fe21fb430a93650e9d06ce20484df05ca1c9c0d984530e2a1c4424184cd19f615ea266c4090c32185c6ab873f1a9d120e20484530e2a06cc30a84df1646133468844538926137c0d9848309a2114c39382e50812185430b84cf002a2abc28585571a224a0445286ad0a211346216842b08524f72267cdef29de36ec9d8866708fe4d3c1048b991015120e22981b30e4e0b9420486190c2e137c5628d57158615346888451092637bc9b085132b7d114e0d987270812186430a861709be114c5618483099e11442668b230a264d82267c1b30812137c26787151a21133e26f86190e4e185c2298ac5158606cc1728d57092637bc26d820309061024688872b0aa2144c2f78d3489071c9c229861905ca185c6ab840909061cfc6a644838e4e114c24186170c322b0c5628def099d120e30c8617090634d2267c61708a61c9c30c84df2b7d114e0d9872705ca102430b84df08a653cc26b87150a1615bc55784cf16724d3a267c4090dda19e4896445383661c9c17284090c2a185c22981fd0412134426796e316721fdc3b785c50a162abc5908d2688a711fc0d987270812185c26f845312ca1fdc3fc87130f322ae400a8651152a23ac36e86f0957310ac20486790ccd259630a840903662ae426f845308fe10ac39382e50c2e2cb456586670d0a25942f78d2695971c9c172861715952cb630a840903662ae426f84530e4e0b9430b8513159725945574ab98e2a17140fd81ff26265b8a4b2c1b30812185428585c503f607fc98996e310161d9c33c81b309be114c23f842b0e4e185c2e3c6670a232f8456541b38e4e0b9420486190c36185c26f8d5d15762ae46aa81b30a2235843a087990e9237bca7a847f0cce171c34984da8b8f185c30d872715762ae41728d55081214446b087490e8218646ae84df03661e646f794f5099e4c9a288c1b305ca1c9c30b861b1aaa18646ae840912ca2fac55d8ab90cf214440cb85c70f521a843a64987871633ca2e3d3b10cce11fc2e349658f5206cc39386170c36067c4b2898707d6186c30b8f790bda34ba56ed557007a04849fe49878c2e186c20487270c3235743d486e9033e261c33c81b315722aeca4393ad08fe568c3a641b385ca1c9c30b861b1aaa18646ae85fb0bfa35845f581b312cb0f6467541b388121c9c17286170c36355430c8d5d0bf617f4374898717d634bc6b085570b962ae439187e703d207943f187b512ca21a4aaa81b3165e129c25684951e7a3e7c7c486930a25261e30d861717d6358430c8d5d0c2a1c44b718ceb275a0fe41ec83e71acd1c9ea4f8727130e17d459649878e4e0b9430d84df130e51b459249878c360b943938d2301e24c6a393c4df26b607d422981f7130e527c17284090c2a13bc56e8b3515162a2437486790e4d2cd6a4f898715ba13bc17286191a492b7607884090c32137c2a685f5163a34dc2d38d2c930f527c204861909be261c2a685f5163a51b459a85a715b9261e17284090c32185426f935b28da07cc0fa81f7164e19e44c34b9b8812395425684a51b7a3afc719498f83361e941df41b786ea06da172c2e50a42102451b93d328a1134e349959085cb134c172898f0c32185caba498f85ca07d4a5944d385ca07d426f935b05ca082430a840909a65b8c071861709be2ce45cc84d50856263c2498dba964310ac20484df164236ea5ccc7f70ade143259cc0e30412080c30a84df10162ce421484510812185c4c7867927612ce62bf85bd09a9134e17282030ffe134c2be4b218a261a142f7c5ef16411bc630a85ef0de2202c2dc8b219f3212947f946f19ad212946b545ef894612a47cf44538de2114426d42e58812186430b84df05ca17bc3ff84530e2a15ec0f9935b2b95114e3ff96130dda1484204959d08a62c84342843f002a44b2590c409164219e46f745ef85ca102430a84df269e136c59184510812148451b85ef0d9a137c9b04b218c32185c26f801515864a04a368086946f1a1421b45ef885610242f7867f0d7a394a2f7c5211f3e14fc2928e55284e3fb2289c42b0cfe41fa172c5210812185430b84df0dd24d3c26d842b08fe11442498437164217bc2898b230cce50bc11e82e508623b3c7558b39146e0b1c77b4b398c6216d458e95d296475b8c38a8b388bdf1ba426f84930a4210dc5908409094a17ba590c4df09b6114c228934f08fe10ac20486150c2e2c8459186670e4e2ce638882050af52c8e30b8015152a553c0439280964310ac38a85b50cce18c454a45efa69e136c29084370c2a35a42f78f930ade16f440545ef8c2a35a4b7185210a463e642dc880b0ece1d42289cf9f0a4a14dc7f685b51fe5124e33c84088907102433f868509263f442478f9e8813137c64485ef09062ce4a6a935b03ea102428990b126d1144e2048b3909be53549ad81f703ea07cc24186310bea51b49f885ef0c2a261c2778a8b1512144a4c3c989130e144ea7787270ffe) (ReplayFast.packedGroup 6 0x12d425084ad196a4adc24484c308ce4aba31ec4b5094212b41618cb52572122426182ca858719ec25684a1096a0b0c95c92bf091255fc26190830597119c95842c3a82a155c091867b0a4204f425686e111d6002c16191df1c6e060416542c3a82a155c370867b11d6002c23384a119ee0b0c95d863d256533de8ee863d23b533ce19a82ca996b4afc95a8ed32579322638a8c398b6a14725f2c6790cf64ab241fc169107e55da5f0c8190df654425e8d4030e992e6e1638f18973355bc5e98bd517a111e62a18478967316d47a74b3585f24a4a597c62329912cb632a864d0d5d032637580c8964710046268b772abd2b56384812315a92b2e33993a28a5714ac5654b2187d61062565c67508f12b0e1fa816910d92ae61228d79051a398a557c811031a17747624a6b89324d22534c07b200d26be4148414935b0c848e94987905242d21e7c2271ebd079e1e781e692cb20944c3495985760294b234955850e0a2483248bfad1a4852447c5b70a2d221e5358a6900550e0e4d789ad00550dde1bb95e917210dde1bb838316d921ce25584a92241211e35e848a908b1a943558666813302646e048418cbe194436e4615894a1852121c243019a4ab418e9194905b4dbc3aa47e99d2e51cca7c477b87fe209c375880a8ebb1da41ac47278cf650aa388c4f529d11bce26190368c6719bcacd96a285ff410444042499dea0bfc7ce82490e2218cc379471187f650447088f870942377a124cef504923d14122828b17fe1ab41fe83f90c833154633836d18f5092617f8f9d1dea0fec32094111c223e1c6ef84a10de61c441738bff07f63bd417f8f9d0c8250447088ddf1f0e1284379871105ce0bac1ff82bd0cb60ff415d8021061a3c74358820903ee5b941548e730226092457882f915dd1c461fc82ff1f3a19047088ddf048a1bcc1fe8c5304b22ff41fd8c5d07fe0af432d82bb00420c3478e82f928223e1c25086b104920a9473946f385fe3e743208e111bbe0feca088f8709421bc61ff8c2c8c830bfc77a83fb07fa0ffc76686331852309c3208c252a0e0be478e46418c823d8c1fe83ff184e0fec6148e310de23c7417c8c248de31ff41fd87f507fa0ffc1fc8ea32b723e447d183e507c614d43eb8607186119061ff83fb18520fe461587fd0fea0f141e5839f18723c74adc87d885ff3bd41fd83ff07f20bfc6e38633185630a41e38c248c7700440ab42ff9dea09143208d95051a016c7b18dc70c663b347658fa305fe39cc019863b0a22025a17fc3fb03ee07fc1fc82ff07ca0f8c75d902a8c833bd46e38633048a0ff41ff83f91c4e39cc1428bf51856309c1548f4506d62d2a31ec4c3091118ee1fd83fd07fe3094a8395cc8c6709141638ecc8c2b10bc89884a7094644da2e3c04502b91466b5290c3035a43b203ac5c71f3601d47488e270a3117be33e94ba8bdb08d442045c780ea1b8474842b78c4618942044075856e3e6ca318074856f0adc28cc5ed1b590ade03a861f0c4a21cc2e340759bfa01d47cd82b7007214640788dfd041607e42f78ff50dfe04622f7c4b3083e052446b8fcd109a1234ae38ede8a3332d42e38f9a80eb01d47508dac856f148429e88871ff501d603a8fcd0c6618843128485090e192c9be407580ea3fec3398dfd056e0a4c78642b7812a108c2f780390466092c2f688791f3620b428c95a11ca101d603a8dfd007208cc105861f03f218947868113052603d430a8fb7084219e415b8fcd012a17b47cd863b016a125427e8fde8c7717bc422882d0a32394402994e0856f1884312848d056e3b7c423866f04ca3fd230ac6150c6717b47cd46158d0a22fa2f7c6230c4a016c02e888e856f188431282b7090a121c7fa864b002212cc4758f9a8bdb188c312846308123eda2f4c61f0c4a21ca2e3c6251fbe117c2358fb7206e36b228cc12302423ce428c8fea8b0b048c29a85078e12141a289c07f09f91446049826a8333066409d426b8a2218f431d826b05651446125850d10f219049a582b28a1b369c12541e786ce0be43ae8791101a1ca40f389550ef5079e45888bb03cd135ea3980ed268913463b38576899f1d1c39f866689270ffc379880a88a7402480a831f20091026349845480c3114c204806105cb155c51b406189be233403041b3903a17dc318411580863f8a030c45305ca185c0d9861d0926186c6a486191a96102426f850b0aae13ccabf9363022a0184a80951a899b014c0ac4453836654a2172ca37081106ce24984df03661fbc2689613099e53bc26682e50fe21fb420486171042135c285845308fe171a26bc82110361d2a268c1b3103606cc26882e510421d3420444d1899a133c204861b0c2e1a1433f8d2f0bde13442ad85fd19d62e6c5f5814317491346266861b0c2e06cc6aa88210b09133e0d988270c2e186426784d11752185c30c837d19d9134626784d7099a06cc30c81e50c2e206c4148d6509a2345226bc4090e461fa43f1877a89a32564465955f19d9133e26681b30fea1fc43f684090c32185430b93651ac5133641381b285cb06cc413861705ca186426f81b30fe2102438a861b1aba196c69a84ef1666038c9a793bb0fde137cb17857a85cb102438a81b30fda1fbc30d861705ca55242e28e4d03e207ec26684cf09a215ec6aa8beb0bd23fa429485251c9e51847cc44d1899e)))) (q (q (ReplayFast.packedGroup 6 0x1c02f922301a61a548b5803704923c842d585b50b725a9c9548109098a1c0c405834d10ba4a54357867d17ca476429a87090a0e240467941098b7616e434a93572c9e13f417087030c5e061c40583530419034e11e916b085602bc0fe820300d6029c263826b19fa16d495192a9027600ac06984fd0bea17e42bc856d0a522f9c0598b2481a701ac34a80e1021209f414e805680bf08dc259800722d600dc25692a7096a4aac25092a5046a034c05384c704d612249ab85b50ca648ccb5392a92c96024c21292a300be20dc448879c81a712cc11b8257055e034c91984a1254a1b240569353057d034e25984ad046e4a9c25092a5055e131425c80d32546017c3468421046a001c8b5803704923c8425a92ab01261c0c9228b9b1122237c41b844f023e5a9c2b585b51c5a147a157c4b3046e034c95182370966128495293572466024c02f8421046a001c8b58037095a4a9c1248f21096a4aac37d924517360b1c448888d106e4d04b5381250b6a0a0c14584852d6e4a549eb810081a708d411b84b3000e45ac01b84ad254e092479084b5255612849529595055e130c349845519fa48cc4a4856b00b200640388093090e593c2d585b50b765a9c954820d084a18bc41b883305e2224446d936517365a142814007896608dc25692a709424a9400382f50d9e034c95184c319fa0064243426b814e131c24340d3846e12cc17a9223096a12cc11b92ab095a4a9c1248f2109424a94280862d0d9e4bf406992a90ada18dc9198843090a194c325826b1137119c83e484380be1a3425982370972113c67b88e08f3b2e6c92246cf846e12cc25a92ab0a0214162fc808e85eb08dc25992230a0212b495382491e4212d495584a1254a0bd42d585b50b724aa437d850526ca4f5c95692950e12149c367935709fa48cca3c86ad248a0a2c1638c0c8d9f12e426192a30d1a017c2b68cc5089d14162808d5a85e312cc2568237254e1284952935709fa48cc0789245058e2e6c446889b05e20a0c14286af0cfa476217ac4b3095a08dc953870305ea08dc25984a1254a18dc91986b5096a4aac280860b03a6182425692a725fa08d41248f2101a64aa4212850510161eecb5b92ad0972130c335870925461a3402f89310ada20c422745058a021b343fb87d90cf252d217ac4b5096608dc95585010c16074c30486cd10320bd43fb877d0fb10bd6259823709424a9425a92ab1e42092428084ad254e4bf430488190856202c362848b00462f82069ce2d01a5001e25982370a0212b495382491e4212d495584a1254a001c95485b501a64bf43818e2c800f12cc11b8c0f0a02141417a80070ad6035c2b692a28c8b16e4b5b42f5846e12cc25092a5096a4aac7908249095a4a9c34a850105ea1b3c3ce84b30c891b3e25986450d5d0bd625982f50c8b149c5f242f5850612cc11b829d23b25a8c43e893f113a21e49a584a1254a12d49558f21049212b49538c0f20fa491407a82a1252a1a5411e842b0e061bec17a840108064a7c0e986450cce5b8c29392ac8c8b12cc11b91d90cde128495286b10d921b3c91987a9087a0e741f44505896608dc34a823d0a021284952842b04923c84322863f0e0e1c245f292ad0cce533436086c523b24d94357874b05061ea474f96a2800f08dc259907d005e32d4141829d0542476492292952d5603d443c888111f6210c28280072bc532d634a84b3095a08dc95382491e4212d495584a1254a32d4a1f879d8e061bec3ce86c50d92217467dc27f282e01ac170479d8df61c0c34a823d0856568c3338be110161e744a484f50c1132d611b84b3196a41f2280c4b3095a08dc95384b52556128495285210ab6153c95692a90cd61c2467d907d0de64a8c2b692450a02303c91145018d1a109425084b3046e4a9428084b926ae4dcc9194c0f808a022e03382a30115140625084b3046e4a94346805f089e238446e889311b62e6c28092330b5618da135c2370966128495284ad254e1bcc95182491e424d5c4a49233248a09ac35787030df6202c42e93d70ece50e494a922305be0a2c1638c0e84d7024c14182a3054e488c8ec805f058e00e41354cfb896608dc25a92ab0a9e4aa42ad92ad0e12148425692a709424a9423392a32b2a130c349923319fa4d1422a8019244615ac24385ab0a02241467bd24511262e6a65ac4b3046e12b495384a1254a0abc23392a2846f08dc67b8467196933dead08ea1203d32d611b84ad094212d465a8cf70c7a4afcacc917099ef45b4acc92b0996b4ae4acc916e8c7b0abc26188eb001e0044ade8458846f08dc008933c8597119c750908685871a144754237a82a12b425084b50586194c31e82370a964ae495f8cfb059508de1618653094233dc11b92b7196a4abc67dccfb26a132d6233863c846f18f4161864b0ca6505425084b5046e23ac0078467196a116426192b90aae4aea65ad2b10aae4aca11bc63d0302048c16194150a4200dc250870919e6340c37091dd23b61b248dd8237012632d2681c64b0ca61b8447591dd19f7003c67cc4c308b133de31e94150a4212b425a92bf257a155c09192c1030233cc37091de996b109402e856d001a2414282463da82a12d4161864b0c7a152c2ab957f2102002c475463daafe420a161d415096a19ec161957f0c7a420c2a590808c7b0b0ca0a863d0a96) (ReplayFast.packedGroup 6 0x9432e8512845b29d40d8881d045a18d43008a710b3a26aa1f7c1b1141e198401480250cba0fbc18487eb0a250fbe012865d04da0fbc1ed8513858251e21f7c0e1004a1bbc112801f0cba195c20c84130fe20fbca4087eb058106c650781b10cca144a3f5c3db0fd5199619c807f12fa19944f289c7132e169435689e68ccb20a432e822708163d7c1778e4d0cc925f6414801f0cba195c141827f1bde007c32b828304fe4d740fa8f5f0c9e005c9a6866100520c244be89cf132e50941cb815700ee1e1c0d245138362283c28989cb133927461a6827e9397272c50385932c65272e4e5826d13a2297c11395409397282c4be9425139601dca1989f7138d272e4e589c713f627de4fb82272265272e1bc864f002e4ce433080291396281c514838b12ca40e40e983db20420c2c18e9078941710a421689cf1482089c1588a4d0b2644cc62641b1941e144c65581b093df18744d941b192fa084c37a86610c9e197432b8a17145a187406889ef04da281c0d88a2509d63d4c4978a0b15862672505c42b085a06340c58a21293a282a0d8ca2d033e1984327865d0cae10ac216822f105658749f68b212c1e58341e2949d140606c451049ef92fa172c4f780b3142527be4f786f5142e034451682130cc2193c32e865700fe2894275880f266e01dc4ce4dad8b4626ca655ca0f0a26067c012865d19563d7c4d781f507ba0b04a264cab8cc200a432e8cab04da0c246d68e4c9957207c012865d085610b4655841907ba1f0c1608e512a665132655c6eb07fe07d40fc8cab26ba202c1a686649bdf102c1774513941e37bc2894e5f8cc2193c213842d0e9a157a729c22707c2506a6f7d3eb1bdd393615082ee9bdf193c012865d084e005c21580c50dba37ba289ca0f004a005c06185129c631fb420c4dfd8b1a265a655c0250cba1fe43cd82c105c1144e6fe85131c6232ac40f801f0cae393472883dd1b5a26bca5e83ef2d513946014801f004a197432b82ef0582067413f944d03ea082c10193c1069a0b6a726c0250cba1e6c3e082c11bbe52f2655c42b085a32aa718c64f0cba1b726fec427085637be65e8a128a271bd4289826d0cc200a432780250cba1b741848dad05820bbca2681f505423d7a6efc1f52899144e375851312c120fe17c883e9b5b207c1ee95d7283917ae0a387310bd529fe2fc8dac94eb29ec53a85a114fd29d62c48dc114e91bd637a8429085603b426e4dc18ece584a6ddc6e909a936b60cb94fe9b4f16942c68da715661d9c5554da78b1a584c55547df81da1f7a3f5d32d28a91a7e24d8a8a89af548c9da411187161da41ac81f32265015e0888cc507fe1fac34f87551a2a015c405877b104254e202bccc509ae1b1c02b4d95a05247e234fc11129fa40da02bccc509ae3654aac83ff0fd610a402b44d7a752135c170405789ae1a7c3aa817727a20b047ec83b900ad308e5d982ed15c530761eb8b9897a72e645e9958e98373074611859b183530762d085951839365606b94fd04c535ae8fd92d9065246526b4cc790b462d526b3c5a31699358640585bd1a6d1f2e3e587bf1015354662685a72cb1353e1159132822304440464d379c5a14721d9d42107664fca696c82728d5347e1cb90b49a2b1a6c3b995909a2754bc61b47b787961eda08cc0e309f20462088c1110d2640dc66286af09f233c4413882921564a74173957d186d3446259849b1f9d340e68190db007647ca681c0390082446a67fc69b0ece564267bc5b70f4d044608884f9206d33ce258849b1f9104460348429104233143828693206e56440718110998b1ba48e4411185ea1af44109609289258bc08c817b05e207dc38e8b2e819b03340884cb580d2582235cc6b90d76202a281c503083132ce3b99610991330fc57682ed17ed303e89586670d7e0b82606c76901bd2f9e35c86bf29012f960e894e8913b53f4b27889c97c3122c9a74b25a67631e24a4c64b2ba124c639284111015237e0cc813926dd22769ab82de9137208ca48488d8a1e05c417848438e2a147239ec73d0e86199a419cc75105b31e42cc8b548f3b0f6467f475d8fe25202367c7670ee60e5a2dcd1950a724642283c76906b912e635f84b88a0707d4171450197fe319c1768af4834314a40d044c7873e397c15a44b992060af405282e286a72bfc31c8af285eb038c37484f9269d0bc63b3857a855f085c2e9862a8487208cab04237846e2b9403e8ad2846f01ec03c8b4083331dcc808414ba4960c748b34111848647ea069c5b52b5d019e416845c80bf15346444057841a04440464007846e12cc25092a5095a4a9c02f9223046a4a8c25a92ab000e034c34a916b248a052c02b8019015a09f461782e080af12cc11b805f2446128495284ad254e08d4951805700ce226a084c6c50b72122a02bc4b3046e001c8b5805f2446128495284ad254e08d49519245029612d495580d30d2a08f401b842b04923c84057827d04fe04ec2da85b90b76042495482b1055e1b5c0cc820d0056044402b86fb0cfa4f5ca1f42afa48a08f48b5842b04923c8494a82af022208340b7804723b219bc148832919650abe08992010c5e1d749c0414b806e0a0c151829d054241f48ec929500ba052a11ac4c32689052e194817f0295061e35395a2827718dca208486821312cc11b84a1254a12d495584ad254e)) (q (ReplayFast.packedGroup 6 0x5c4f58a1302be45f2273c3d31499135637a80b509ce135434f8a0f07a6280a34fc19f0cc200a400b93ef1152057c289830907165b02289c99d065e26aa26ac4e70dea067c0f080b50c021f8450793ef09aa0f6445444d58cc200a400b8ad107162714529815706121352273c0b50052007c01280170bd625b44e3849b0d3e144c2ad8a4709ce10a42168a168d3f067c4e38a130d3e17aa50bd17f0ada4612509c029002e10b429089eb0a4a057c8c24a0b93f62ac4503cda7136927ee2c08587137d27de5558abb0b3226e24f5c427085a14a429f92e8939f4bec2b692f08a27109c2168565033e144a4e3c427085210b4974856d25c91bd60f089c715760bd62c889be836310ac0d882f5131506c637a8a3305d651dc26f81b0938f0784495496d885210b4888856d222d24ae2c488698cc2193c32e86570b4626e23f0c3d7145917ae214842b085a4bac2b692ee83c302d42e58429085610b415896130af237043ab87ef0fee1ffc0b181fb03e6080c2e484dd0bd6249c1a088b71162230c43489c3158e2a9c49589e7042206347b98a3b019225b456887e115322b3423984e303c124ae6e08429085a15e4101842b2c261ffc26e8aa703f61fdc2e48ac713861d5c0b18927068222dc49588c1159a180c2ce8ab29183166410e8da70c0e2a6456884e32a8921a605a88692c2610a4216857903e610ac0fd87f70b9200a400b87e11182271c308815d03ad271e30185a7132d2306b0987ef085210b42bc81f30eae0ac46e085eb02c6249c1a088b1118622dc0fd842b0fee172410187ff118210a421584dd0052007c012801707062a4c5438211031a272c7b98a2e8fc318043f048c1ac261fbc214842d0af207cc9ad84df0eae0ac46e085eb02c6249c1a088b1118622dc47b88c104061ffc0fd87f70b9610a421584dd085a17244e589c7139e25b44eed3ed141d273e5548f6f1591272e064896d1459271e51e8a31146a25f623993be924f10a42168dc10562269c2d38a5e8bd70d7c2f541e1925623040f04869901a1984327865d0cae1694512480d9b82270c2d089be8fc337043f087eb8b3a166c4e147e19b822acc2d389b4816b172c2138429085610b41e287eb0fc202d415896130af237043fb81fb124e172440687d30aca296455989b5155a55dc6d388b7156221a49f489dd031a5432406c6610c9e109c216874d0aca296455989b5155a2ad489d95770f1e20343da894d116502d63f580b5155616444da475d85120a1483140b58052005c3ae80b50cc2193ca1a87d311231e1c3a646b78286453226ac9eb157e050c4ce42b58cc2193c32e865713722adc55f878f2d7102d63f087eb0cc2193c32e865712fa271c4dc866100520c2c1d4839d0852273c3e984d5139602d415a86b7112227dc882832921952246214842b232e0ca496d46b7a46e0ca48aa42b5884e10a49678329231502d600f8427002e10a4215914523e247f48df90d9007e025424d86b7056a224442580b501e2021c81f49cb8c9e1974213842d0ada272c4fd91f521ba470444586dd241127ee213842b085a0ca4866918f233627dc8ab49cf8cc200a418583a9073a109c215842d139e27ec2b69317226a482c91f89f7261127ee213842908564c4489392f723fe48f44fbc095093600e433a86b7140e10ca4e7c427085210ac4e789fb0ce60cac96d9105246e27dc9674a07abbe233a4fdc427085210ac8f891fd237e436433889f78ebe233c9a59404939f193c32e8427085a15b44e5832b23ea43748e0888b2bfe48224e5c427085a118496949c78fc210a421689cf139626ac2ad89d50656271a4eac429085a4b0c2b692b2939f25f4330864f0cba195c4dc4871816621c24e5c429085a26744d58329138f4a5c2b69298935710a421691e10ada476a4bec6610c9e249ca1a87230fa61d342c8897c933b10a421691730ada45b24bec7e1078a172c3308029085610b44be830906163034a4e8abf156e1e3cb5c8a0f07b6277c0a182112bc2203ca038aba92fb1f84213897d23b24a54956832909aa45aa4bec7e1078a25f44ef948503a617f455d8a8f156e08743038abf133a43ec862832921a5267625384b31f0125f601480170852067c0a1815708c245b23f0c7e1124f074c28947e1924e1fac3f049278cc2193c3e9874d1b822934454c59113451fae2908029084e005c21687eb2baa469a3f5c5210cc2193c45e42018402202a3f0d43514951d760e9815689ab156c26a46ef8cea536a332c76906ad17ae20b8a56897719d425d45ad983a2f4a289c029002e055a288c74d290a1d4a273c1430705135601480172ba9104e01c851087df209420a429f853a09fa136c7f70fda1e2a116c5ad2b1107864ae87e1055d06c6214842b1b7505e6214842b0dd213d426a40c983620fbc1168179148608b40d883ef02f21bd453780c914f6139c0d883ef045a05e44ea842d08560784a4e8a77031a2a0c3c780c914f6203c1ec82170bd629c42ee9147124e04f43919434819303240d841e18a2606c20bcc22b03c209b437594810cca03841ff829f08260ebc0bc429f83c20384375829f05c505e6014822b003e4f043f787f302f208320f0c0e10dd60b8c00b88a903c105e6b0981788ccb08ac012865d07d60b043ae8418845b06c4332822c853f0a7c0f0d62103c1199648783dd0a27) (q (ReplayFast.packedGroup 6 0x3220a2c0b5085210b406a857903e60034b0987ef0c6a1ffc215820309ba009430e87f70b82058c3ab82b10b4a204c4d389bb134626a41fa879305f239f445988b5115e24dc19b86e3078e08e205ac429085a03542bc81f3001a584c3f7863502c637041588029084e005c4df8acd14ba167c1b880b50abe1584391813d265205145678157149e53c453282f91cfa22cc4578337078e4fac5074145801a10b421380d5085215e40f996130fde18d44df8dc1159a167c05a855f0cc2193c3ac4127a1824644294930681ab0034330864f0cba195c49580d513722aec09393e9081a397c55e859f1555049e0068029084e005c216965b125603544ef865d0cae193c33089b9001a00a42138017085a2aac0ac81452182464406cc523231d035600680d52cf21ada06ac00d01aa06249f48e5f05690356006840d05e900360db81b10b1200340db82f5036100966d68aa4801b0034aa7802501aa0362012c025002e180c06140d9836e08440d840d5836e06c42c1954f104e05e400680af004a005c061819f03aa072c3018a7f292252f406a80d91312137c507847301a2110c10f8127097a11b49b542b58b1e5b020dbc1b7033e135427341b1836206deb10800c836306c400681d513ba0034330864f0cba195c4dc81b703a2107415a859d15550ad62e585fd286a293439182b4883b144c0dbc4e3157e06dc20e8aba836f277c32e86570c9e19844dc821b001a02bc2e58817036d138e4ef865d0cae193c33089b90436003405785cb102206de0db8a4c883b00349f4962087b3166437a400d801a193c00b93388313163c566401f90220622006c3d9001a007c17a43d98b120032157c443294108e6064899e803f007c00642118b062a2a093c427085210ac21689ce81b32a7c30189da81ab2784301869e803f10a421581792a9e1adc30185f5003e16444cb89bb136625dc22184730166449200fc029003e009400b85910705003650e800d0052007c0128017070637042d38a98816b369c558400d88522874b0987ff085610b42bc820309ba07ec3fb85c9124e0fd40f981630fde370415880b50b9617ac06a935b2a9e137c1ec80d9136a26ec4d989770c02084c00640d9943a10a4216857903e603541ec96130fde4d6c26f954f016a17ac49383f502c6370415885cb04220364093800d0c02169c5594127885210b42bc81fb0856584c3fb85c91b82169c563400d884e10ac2398d030019036621496130ffe10ac2168579040613746e085a7154d00360c68619083a0034489891711ea232c43694c501a225fc4ca89831395035605a8a1d0bd6067c21496130ffe10ac2168579040613740fd87f70b92249c1fa81631b82172c20e84270c161484157821101aa2b345638aa709c611cc681800d1226243447a8925298a18ac51d8817019103560b18427085616945628aa508e6340c06a84df09ca58bc4c840d5831a186410883f5083a00344888913122e22d447a886d2a7a531406882571472511c4c8400d831a08e44ae85b10fca049c5bc88ad120a035406c800c855f08e420e8427085626fc4e189bb136627bc4098217031a138c23982af1a062494486883d0b62035406c812710c62de22f5cdc109aa17ac2ce89bf0deb165c4e145eb8852584c3ff842b085a15e410184dd03f61fdc2e4892707ea058c3ab8dc10b9617ac4df8997136a270c4dd89b313de204c30384e308e627143c7954b116e24e4371899f01920db41a145eb885210b42bc81fb2c261fdc4938dc105ee198432784270bd616944f28ab10c0e1d34527856505f2074c1df8a648bd710a4b0987ff085610b42bc820309ba07ec3fb85c91b820ac45598acd13ce2b1c553821d0c0e2304271847315a2249449788f11196531451d8b230191139e6e0880d0b46169c56644d59b820f6426a85a7132e180c4da44d59566180c4f343d99b821faa0f0c3d72a1a535ca9541b190d22aea05ac6610c9e197432b80b503c20f6426a89df0bd6180c55d81b109ce2af20d8c5eb151e180c55d8513157e172c330864f0cba109c32b842d149a1bd42b281c713721f841ea81b12772138c55047e18cc200a400f84270cae10ac0648a0f14662594412841714b60c24140838f13f2096491192250936439237aca4d0bfa172c39182b5141e2094a2a45eb95561984327865d0cae16744dc45138cc2193c32e86570c0e4fa44fb44d587b213542898029003e009400b8a970b1a0e0a289c3d909aa27ec3f080b507b213542f586f5115216344da80b507b213542f586f50fc2163c454858d13861f8405a83d909aa17ac37a89a30cc200a4289830912ca283c1ea89c48a2726ac28983310ab62752454cacf149e0f54a5f8a0e8fc30f6426a86f50c0e282a37acdfd13c9135626a86b78b22160c4da469f8b062ab226ac6030b22265a1ecc4d50b1e0f622f5c5eb12da126c4e343d989aa078405a86610c9e197432b83d91576139e2d289b887b31984327865d0cae0f6455f86011556167c4dc43d98d3e0f6454780b3084e10a48888461221d13560f080b508561bd426a8abd09ce2aac30085f5151e2afc55b83d902f22a84239911301661a7eaa7898a87b30f6452644e7833e1984014801f0c9e197432b80170a421a7c27380c9141e28cc9f7838f071626e40ac89f904fe293452d83090d6d1a7e2908029084e) (ReplayFast.packedGroup 6 0x197c42085e328ee283449682c905a2280424480af03aa548405b831d24910b460b68841044a008c32f82c9023228542448163225232f423984fb143e288c2fe859514310b26328801511d5085e10b82b5aa9e288a10bc4ed1421083e107835482db03241e284bd07c205b430289f1141a288c50a86e301b6085c12c868d140905b60648a0107c20f1425e8a0d12f6087c1b984051192214c0b6807b122905b626f9493144613c450840c9801a0ad4064816d097a198c328865f0cb20b444f882c9144628444bd84f1297e283417594770bbe173c50c8a1f29065a62168c16d0192197c01184892b760ad425e823d047e284450a8a1f08e648e491582c724b50b2627a9492856b03240b693eb048208fc0b6942d141217ac50640c9819227220f7c027002a055a064c2c912f60ad40f78241047e05b4a1684bd0cc6009c32880230cbe0054b2e8a09141a284428c9657142a1224b21955109f6286421f85cb0bee44a450f851d0f9e11cc7b692e701924bba164c1ef27da0b220b5c241047a0b4c502819902d50b26168835705922814169c16913350b26506818b05a212f417582c90426033c07883f70482008c11e80150182281450880b321fa439c6ed833b07750b4650682c90426090411e819905a605ac168861b143505ae50d816b13350d5e0b68241047e50b450442d382da090411f942d03162822168c4bd05d6033c1fb8241047a20f446196c5080a20541af8665144d0b3e40e94b685930ad416483c914190b26120823f02da50b415a851914c50ad69f681ee842f51f444a82d2841f1da41cd41ef841e090411f816d285a12f411e82c914122724511818b042e0ad41d0921707460b44167838d140a07bc506890f06ae193c4f6438d85f2280215ac241047e05b4a1685ec83df185c25e83f7048208f440b947d1192230c0f782b512690b2625e820f0592090411f816d285a28244e48a230316085c30b840712f6243c5068f2b0a320e8433186510cbe19644cd85a52c1a0e3450282f91acd101e120823f02da50b450484bd07ee03c41758e41141a0d5c3568a050bba266a107c241047e05b4a1684bd07ee008c00a8407103e243c20c841512f60304107899b1412272451180cf0316185c2c18e4106ae0e3c50285dd940220fc5134583939208fc87480b31421101e120823f02da50b411d8a0d0a3248c48de8027002a280418e81570d6d0eee9ea840482db1974120823f0bba28ac0b6858307ae0eec0ca89c882db1774515816d0e5e198c3288a010e9a1bd4203472f94020f5437a8787080d05b60b686ad1402198c120823b0ca2475a203c4bd047a08fc20346f5874212f4120823b047a08fc995831f237a0b1c8d946b7897a08f411f915d22a60b1c8a7469f904e4eba2eec65d14190e36120823d071a1992203d263245a0b1c91d43a1897a090411e823f2462490c163922085cf01847b8416d8cba283425e89ed05ce05b432e86630476194432f823d0cb228ac50485831022485c77891c7050e101c46488c30742086cb0745838b0628321d0c4bd07ee090411e823f242e48bc921825905a20b3c1d08a052aba07bc15ac7572c7d05b60b689fd0d3e2984120823f077606544f484bd04b2197454082e7047a485c1e98a5082db090411f83bb032a19740b682b513a60f544e643bd80763aa215ac65d02da0f5c506416d897a0ad40b6825913d90ad634f8a0482db08f411d91b30482488411f9211077606541de878d03120e7432e84bd1e5628344f68a1f13920da42ee8215155e0ad40b68039063e19cc397843c8cc3090411e86608d3f090411e823f077a0eec3fb957883cf280451381e714110d5e120823d07120d5c1aa87ef03e6105a346c00d0cc60904328865f047a19640cc96988cc30e2c33245138a2601ec4f645138a2625e232ed3ed0caf288c33186510cbe1964b14464f803a08ec11e8015238e485c042862b8512419a2f6ca0114120f344e445eb878e28022d8d6c907c5160e1e58a088a3327241e48a088a2701ec03e89748a23261405989d889cf198c328851089c71fb4a3544d5903a194400a85f70f3232f42e096d50fad12f64ff8447847a08fc9d4442d8c32063410988708857205c068886e88531794a3b4427877607c471883bc8313066c0c4441d8d2a0a8ca1143f581c63a721ecc0a312cd01260248088856b2044223840684730ad411c846921590dc61b8969f24fa123c9354371a4f64a1424b9268868300343cf87a302f50cde34685ec85eb0c7c8c942b58472428423290a48473119c237846d25e5087629e8527260d084629c85370a464c220dbc519289506c61e88cd68313090411f87a5078505e62e485c30f32184a0b1d0f324ce12cc93f415992aa22fa0a2d4a128ce245206ac8b910f503262538531225d02d69468a6b24f900a680d943b2602128489140258166447200bc379070a3132006c029084e005c216800d016a03245038561027a055c216800d084e02d406a80c9140e15846e080251cbd032605a80d51b820f62012c0d51b8210a421682b1001a19840148427002e0574184855f29e21c8c012835f1ca62dda012c0b5085210b406a857903e60034b0987ef0c6a1ffc215820309ba00943fb85c102c61d5c6e082b1028a270c52f8ac7189a299c10e818f05f20d0445b88b31ee622bc51d8337078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c25787ad0f5625a2011c6790f0e332a00eca01003a5b1c289801d00461a34042401d8d5a0072044c4b524d900760f080c1003a00540f38395010e05ac04482210b4226f427a8638844301e44bd408980460904013823b002a02220b5c015003a021c0118241004e08ec4e0816b1325079e00e801507ed07860f0823d0482066400e8015010e008c06081e71326169c4ba41e783ce01e44e0858f136d079e06484bd0482009c11d8015034a02140ab81d305d61c4453e8a730b1629e20f0c01d002a0e241fb416b80f202260d2808902ad057e19a9168828f06641ca408981920f841ed816a810b090411d81b48047021401182210d19008e49280c10046198c328865f0cb22892011c4f50045021606086e9010a08840a3808903ce0212044c4f514450216460815f011225e400e80150cc227d4042899906ca1e1c03c90648113007411d823d002a230404486610f0e05643f091c482bf090400e823d002a27b446080890f0e057c33281e114a9057e0af878711810fde04396388443007411d823d002a021c3c382aa8047032433180230cbe1ba4413814726c2245c31882470bea07d45f041e1897a08f4a75415f847608f40ac83732389051e06486630ca24fe4690874c818303044bd814702be10b20dad0352a16418a0afc4df02be18e4536415f8046137c013801d002a139431c8886828f051c4bd80c109be1944011865f002a12240da842d292654b4420843f225228420a3c97b018210b44bd84bd05d60fdc11080c1004e0054b31814702be078454285111362055c1c1c1432185078641384df004e0074011801509ca0e0c4c686311536172c2fa81e1031a2a420afca8909ca2a720a3c4bd05d6009c00a8521028e057c3318241047644f48ac8311063e456c0a587872b010fde4bd83f7018110b62168a8509d62a52216c4e509e22a8a110c97b044203021fbc9d909ca275a110ca4909ca291210bd4cf268656220f7c2410476050c0c4d16722b20c7c89e40c18182062434681e7144506264bd80c1144606245008015004e00744e481e713da055c4cd8085028601dc80e41e78d5a24920c4c0c903de0f8451581ef031203044bd8a2301920f841ed8a09142a1e444078617097a0fdc120823d0dc6079c44b8939042e286c0cc8a0502d61d8c35689ec842f198c328865f0cb21d6c3b0960d0cc228120f3c4bd0442214c47b81e7276d07be0c480c112f628345118a15097a03241e2947d1192214c48a88f703cf119ca504189897a06244bd82eb14190626064822707b60f84414868d27821ab41c4816b9456079c50240c1831207bc0608023042e197c244940d097a0fdc4bd89c91422287c067816a81831bfc00a865111d6008c060821709a905ae0b5842c89ab197c01184891422058c50a84d508e6287a10bc2170ca2008c32f801501821e4c24488eb0dfe1ab45088a27197a18042cd8a188f27209c06484bd12f630bc1758705240e283210bc68d12f65b1c0118015018227b450889c9016629a20f7c189097a08f40f78981042e1e4c33086ad147e5b1c4f9825905d201ec825479387da032210bcc4d0b4e26820f7c1ef0192085ca0383ec83df07bc120823b003a196422c948b002a194447580cd010e118c0d2473191e61eda273c32b1899062632f80230912139c4bd8a11142a28340c493e91455062625e82eb01920f144088f7d2d8a232446288f7129a3dbca628a1f0942127c0c487931411139e0da80c90ca200541f0882b1082139c5088a2b14021cc4a87843e8e6300a49d7873114312496b058a26922f19fcadb46c98cf21d4a2c3cc8b2d362d7c2c38c94857f01c458840ad815a1b2415f4911aa6a4fa460f490f81d600aa024c06900910bfe07a803305fe5aaa129c2a504a5232e33c85550e2a1e1c3a848c18cb2194435748bf8f321f6245cc5f50c6a07cca8d48b780a604bc2a9815c916b1a5411e86790f064d94b7188b38d8e199a34bc6972d9900360068c0e8e7b003439e48af801a540a0c3c00d030d21160068844899f00342674115801a0452456c00d276122a6006930491330034a274191801a064244ac00d2d59224600696b0911f0034ad14861801a21820bdc00d02f521ee0068baa81bb003406e4871801a44aa437c00d29cd21b6006943c90d300349c74863801a4f6241fc00d262905be006816e907b003499a4081801a0202015c00d0055199e0068666903f4d5c09d92ff1131205e38e85b70a3d205600693650d8e133a409c7ad0da520364d691c285eb1c2c17a47eb82c20f9a3f0c7e1134a0de451f47e186de0d8c4d0420183fe0802283c241047a141a10ec53904391ede2ec897c8f2720443db45ad880216b230ac4df0c291e3e14289548ef719549b341db8082076a3b1c2e912dd0b463b182d08ed71dac16847598e3a223a3abce2115711cbe01c8aca88f319c423c46f590524e9235bc61f0ef507ae27a81ea8d1b390425e465d9e5612f2327c0611c8517b60308f028bd701847c645dd80c2368a2cac0611fb9160e0308f2c8a3301847a8440780c23b5a1e3c0611d050eee0308df0874701847f043a180c23f0a1c6c0611fb50d5e0308fe486ab01847d642d3aca64cfa168c6552c2d0b261e38bd4856b05648d791c5051e40d210bc6630ca222420b6ca1102da085c15a8a2b01920f14120823b0046) (ReplayFast.packedGroup 6 0x5b9417587d32dba1e1c33c85570e9a38d421c844b85522cb221cc46d1aed100e1038403087217bc7364439826e01d420181d3023a4cbc2ac8e770d1a107600794fa882f3d8408e8e9a880704dc03a81d30c1a0bdc18f932f0ab23e9c2018439273e006c31484611f81100e09b80750c1a15647d386750a42074c30f86210c1e1ea43ea90010966107c468893f0daa533c66a4359826e01d430f8621120d0c561038f431c5e0c5426a811d1ce10c5671782071e8604dc03a861f0c46156c3c38ba2840f04dc03a8417062a389c1038d8506b23ba438b84031c3e0c9477987d32db2155c2368ef8880701442ad94de86b3081c20b813700ea0c4c1878e1f0c1a3bca103c7f303f20d7c9e083151c4e082c10388010806112c089845d06b2144c6bb8dbf083a061407a836115ad144e103835f10020d6420b83151c4e0c4c32c8d8901ea05fc56b836115b1117618a867d08ba0a74128445d882e1c5c0fc8315040e0d7c3f993c10cfa20041ad8b7f0612004c356934c8897105c3418314883b35dc0fc835f0fe64f04105861f0c4636fc08980f5161a2c2c2c68ad888071fcc0fc835f2782105c18a8e27026e01d4105861f0c4601442ad94df083a0c3c2018d890896044c6e880f516122c342c08b0a889704dc03a855b0c3e188462b441da99a04dc03a855b06be2004103835b0c1a5194713861f0c42315c6c987f303f20d7c9e0820b0226377407a86ad1609105e0fc820706be200420b825706b61fcc9e0878b16fd105e18a867d02b652ec14e8ec1065a385218ac13700ea0c544b5841d06be081c31188010c4a105c22585130bce0c8c330860d1eea0d6c2b6845d1ed5179e09b8075062a25ac20b841d0896144c19486230c4a1b8c22e8e4b0ada38ea225c625051e0a1c7458d7d0ada40dc73d4417883a0dcc1bc835f0fe6188c0fc93c117050c563328315089601141af841d06f20dcc1bd88010fe61e2c20b89328a273a2c2b688f8882f04dc03a87f303f2074c20b8b86889710742258d7d051e23e409b80750cca0e9c745837b06f20d7c3f9862310021e2cad9444b86560a546dc441d883a199409b80750a263a6c1938e7103a6112c47c83a71d160c541af87f30c4620043c5856d0ef2179c6be8185174d144e20e8665026e01d4225835f0fe6200419588a70f16144c2ac84611f4d179e02289328a27187c3118ba2862b0c542f38f3e883b112c09b807512d60d7c1038623100210741ac835b0e2e1ce409e83290ca23a2c47c87d3030615b43648b490aae0a8c2894739826e01d430f86230e72383c3adc55b0b0d1ce6311862506be2004103841d06b611741ac8717026e01d419187390eb61b242ad85571c76118471a475b826e01d44b586230fa619447b58f750ab615b4488808e8e730c8c311862506be2004103841d06b611741ac813700ea0a8c39c87d31b26119c7b547398e2e04dc03a86c90ab6155c2e98e3a883b112c31186250cc21b8c22e841d0e7238ec2338d768e73112c33086e3083a0ca447c871188ce35f2371ce1506523972225c35f026e01d4103880104ae0d6c22586510cca1f4c37183290622389433c87170ea60c242ab801b1c6a18a42308e3a8dc70d7c400820704ae0d6c2258651026e01d433287d31c1e0c4c73487170612006c36485571cee1a36314868188c239ea332c6651d360cb4707466586520cac72c444b86be2004103825706b619843f9878b06be2004103825706b60d7c3f981f90895198e09b80750ab23e9c23082b71f8119861af813700ea4ca43068b311cd20c3c73846598d0637420bec8d911f605f2328c6510cb238ac1918e2e8cb30ca41978f428ca339b470783251ce118a6311862508ad0a7e34a829e8bcf0cac7344315862a0c4474d45e186ca33ba26ac4d51efe0c5c79f45d388ce11846cc45b388ce11946d2451391f235f42318e768a2300e48c944d5863e0cc478d44c78c42188c175833f0712392a25fc673063e5a1a226c321089912f63778675294a55c225bc1810306363a255c67128ae55c2248cf330ada3c9a21cce09063e3742129cb270bc22cda09bc61f04a604dc5c78253026e188c30f85911a5d0dde1bb8d0f17020df4666413784a6172c30f86230c4218a409b849108721fec3f986231002188431280df0e8a1a9c35096e50fae115437f8faf1d0a3f9c255831f066a3cbc722833f0876157a255c6230c4a33742218cd889234f3c5c585991a4511261fb8bdb0ba22f5a21cc4490b1a2e4c2e88b8c87ef174c2f38d3887133fbc19a8e8a85d70bac72c8e0f063e3892175cccf1e7e0c7474d425387ee18943108253090a0baca3183891f163f4c25186ff1f890bae1758ded0dfe12ac7e243f78c4a188412984850922127c24e849707ee1bfc17594631f410fde40287f3096e1c12129c25307ee10e4248849f092e12de7c786811be510e612986bd07ee3f142558ded09461a047c5442d801e580a1fbc6ff04a7094c175946307123f4c24b8fa0871312bc24e8f8a85d70bac701849f1fa50bae25a849d1bd9094e32586210c4a4ef4243937d04a63e8425a8de284a712bc2588e02844310e421b800f272106360c68473096e23bc478890d097e1f942d941e780224f0a0f0c957293209f20b5ccb328e63a5a08ec67d04a50306385866b0f5e1ad439c894b2696047426340858ce2)) (q (ReplayFast.packedGroup 6 0x203e20b827e831b176c0c645e199a617845c2480d8f3e199a2e8cb2f0ede199a129c2530b9a1744595480b8f46199a402c7cd0419200629f85410a764c323b8c60d08b11db63b8876d0ccd1fee362820c8fe70c7494d4785989a2dbc2d28ce68eff1dfc3c2820c897312e416f40fb81f603f422947e5875e082a3f0c5d30db91e5636e87950ccd16062e985810db91f2e34e89d08f8b20643ec408b8086022a3dbc1cb0382082a3d9d2cd066a45d23d5c12d0d191e5e44783888f271f1425b4791865a47ba386c7ad0f66498a0a5c14b10191b8e38686e28ec7206441f87d68ec30ca419691d28eb70ca48e64753997e555a39cc7ef0ffe1c120a5c33502950c06339803d06011c4648f89428dc733445b8836b196d1ae641e85788d2f1d9cb0a468d88960c221dcc3b9058106763cc819c82fb0fec1a0820c806f048c0d5803702fa21540a74681865e0cc48b34665a1aa47a40d5913e8cc7154451b4495a1de49a424a92668cc34be4b3d927f091e49b232cc4f926c119461b28b348c5311fc3d0953309b918961d493a68c4719d4ab8406f80de01ac10542fd82721c8417e46218372082a116c497045903861fc822b130e038426a9479130e4f9437583f9075e02a42b682c10f02040210ac0a90415078e10a837503c50afe24484870d8a1712088c3f90222123422588b280eb01d415f461f80ea22d2306c0750d2d17a603a88148bcf01d486f45d380ea1ae22e3c0751ac116ce03a8d368b0301d43e5456d80ea24c2294c07512b1124e03a84928a2701d470b44d580ea4382266c0752c99131e03a8e2c896f01d4b71449180ea51a2246c07510b9117603a8e80817301d405c444b80ea5302099c0750265112603a886e888b01d4a61444380ea4f9a16dc07505b510e603a8796882f01d4a0f43a780ea4f5a1c4c07510c50d6603a9364867f01d49bb42eb80ea4eca15bc07526a9083603a880a841701d4106420780ea38b482e41f980ea06e49ac414980ea0afc22c413780ea1b0c40a40f197de112203ac20708d2081c23081f90c4a40dc7d78075040e18940fc9037026e379c01d861f09fa03c437f8fbd0966107c0a488d71f5621342468cb8826f17a40fc4075840e10bc09b80750416149415b426384b2219a103c2071d4207e2103c1f9040e188c31282631f0a0bac18ac5890b462dc215bc96b1f6507e61ac83151b320adc0fc85b31b3d0c562178461067d082e09b8075088a082c7d38e590a4a0e9c7f7420b888a04dc03a853d0a4e38d41d38f9483f3082c30f81f90c4a0c521acc20b0c3e07e4312846708de0cfc15b8faf062b518c42d42eb840e187c311862519c6110c6754207840e5b941c482eb056e39ea175c2eb07120adc1ac8e3b066a3f02175c2eb07120c5409b8075265e156419f438987120bac09b80750ba6119ca0a855906b236e419a8d7687130bac388433f856e367c2368f8485d710e41c4833f06b20bac2638e590a4e3a842b2841685d70c54175813700ea188c31281d3008a4cbc49985591e4211841318f2688730cfc18a82eb026e01d431186250872074c0228933083a115c248443987120d6431284c70ada40dc71d4389867e0d64312813d071240dc7508565087215b47e083351cf510e61ac833f071214a420bc6230c3e35542d18b9c86b30d641034315840e0c541acc7870c3e188c9c04315862a0bac09b807506b23a6c79f8f7f065e396409684170b8e36e423695991f4d105e1ac83151d363dfc19786631cb10d661ac82eb1e360c5473883351c5e04b409b80750c4a105c02290371ed605742ac84611ecd105e1ac83151ce20cd4717813700ea105cacc8f66882f0d642368d9286b30c5419883591cee189420b90370d01105e19883151afa0d642368e7686b30cc419995a11c1d0cfe09b807509fe25ac1d384c6862b5b94103c207062a3d8419f8f4306620ccc73685ef1c550cfe10383151ec20bac78b813700ea105c73683351c5604b40e9833f1e921564266433f840e0d647ae87f303f24f0421c8ec9026e01d418a8f61082e39b419a8e2b03a6188431182eb1e2e0cfc7ab85310896375c445839d07c5112e10384171cda0bac78b83151ec20cd49ce8e2a86b3081c09b8075062a3d8420b8e6d066a38ac0e983588873081c18a8f61082e39b419a8e2b05d63c5c1d4813700ea074c3f981f927820f8a20bc20705d63c5c402820b0cfa105c1d4815b26720a7400882e30575105e103867d27f63b241038dd71c4e363c402820b03f2056c14e8ea505c63bb408982c701ea2baa201c3a907d50c56103813700ea189418a85571e92100c81b84611e99100e2368d8e862b081c310862305d63c5c19f8f57062a38ac29486790e2e04dc03a861f0ea61f4c3288e27096e2e842c48b9c862b04dc03a861f0c461d6a175c20705d60c6c18c831708060c5471582551cd9100e20b8e58862b1e1c1e287f303f20c54152883a862b1e1c09b80750c3e188c707855b17450bae17b8207062a0c841758f4319923dfc3c382a50fe607e441d42eb862a0c7410382eb1cda081c7138d8f056e119c7a642eb862a5b9418e813d05ee04dc03a82eb0fa61e1c33c874d0806112c6e287870416187c31181f91afa0604732811301ea2b7c56d858b15c1100e09b80750fa6187c31081d50c1d0c5617b8207026e01d418a84031c56) (q (ReplayFast.packedGroup 6 0x487414491ce89f30fe41c944ed902e15a2232c1330b650fd682b902c804f2594aa780270d5a42da1eac5d104190dee44883a68607313c4b78c3e85a33194661414b827a052a131c3d52c3e31c211ec7670b1108ae0ac91c520720a348d84225a38e18ac90b41ef893234120f0c6eb0d3105660ac878f05260a4482741959dd60a14735416d875a0c1a0b5c4651299055e0558486817f01bc13e40bd817a02fc015411b916641541429044804f009c4b241178e96323a070d5371895037e1d68512804f037c1fe828310421da46a786a70d42038421c8117004e1fe437586f70df6588c49a94e502362f2c283873d10da4e5c0ea83e306065b22013c0df0ed20ff407084390d421a9c6a7828310221e5c064865d0f7a009a08bc76907fa10e435086a71a9e20849e8944902ae1e5c39e889110da24d437596972c924e5cb1383e30c0e1814ae140e181be20840b68659022e13ec0b5934501c105ae08b80df09f6511c35086a710420a0c0b58588822f208414180df02da1a849d281ef022e078406f816d10421c1437281ef0236141c0bd86590ed20d743909323032907be06f816d10421c146628195aa9e038406f416d8d4e1da441083fd0fc1055e410876907fa174c37b86ff0d421a9c9e8944902f6223c2258903273651e413e96092cbd04660cb819481c33a5c2c440df81c2037c141837a81bf038406f8b5318de1694af74027804e055c500411384b230ea070c82101be0a0caa7811909f21624a56876707f24f9485a822b02b61a9c35086fb0f0e1a5c9d580e10322195c1c4954f0b1213e435086fb0ece20840be83eb02da044a0c8cd67189505b6aa7858927a23a8402b822481c3208406f954f023252b485a858909f2570c9f286a10d2e4eac285850f0f0e1bec353828302b6038411583f90ece137c1318d6702ae0e240c84157802a266c0b689c902ae07ba0c8c4f90d422084aa785890ece1bec0be83eb047a044e089857d040648040ba8190847b553c2c484f927a23a8481b82259bea0114066d48b08c2033208cd54f10421ddc06f8283047a1a9c35093c52b8616242908767295a0fe485a822b0f0e0464b0a82d1275631cc1128c2f12c2174c328960e844b0a0c8e680cb2512491c9e89449206e0bd40168df481bf2594aa7822508020a0cae185890ece0e4406f4225aa9e54e446884fb09f2208411283690506570c2c488550ece0fd42f1878b0d421bec1f586971e82056c2768c4b0bce1554b3848d1aa9e0a0c11e83f50d4e4f1411283690802570c2f1885507ca48a4926828523c908f6410823d282e51e4375963117ce33c444788d090ab21542d189688ca3168c512422592ca553c32895c30506089408c858905a216243b38821078a03240bd82eb12d6168cb0d45898b12256c5af43f5850610041c8411982323cf465a83f48ca3553ca9c954f10420a0c20083690722570c2f183e5249a3d0461785e709da2d7c62c8c4b0ca2318a276c5a309d9178e41085e314462d7c4ad87670f160bac35084ce8bc720842c487670f160bac33c873f0d4258a21b4c37f06d22d3a276c5e316aa13b4111497787a231724bac4b72b0125be1eb8bb092db1e6c486495b8b12256a3edc7f90fb5178e5b185e316a925ae5b183cb16a125a6ae08ca090ab2d8c1eb8b3c832b07fc100819510a90f561ea83d3178516262c485a316b52596aa795388d971fdc365476d92ca11bc3b64965a13a119c97645b18b620fb2147c24512ca0a3c1438d7892cb09146c582891cd525765fe8b4106d62fe24acc25704f6105e122841692af51cc349960708b5098e63c8c35180e3164642826319351d2eaf5955a8a5f2d5463b859318f50e163cb9444806f14bc01b40998132025a089d64b029206fc0894381896e1d2a1bdc8291a3d005e00b838106e60dec5c34381989a0e141c08b6a92ab1bacb4b488f911e05f24a6d27108c249a249cc3fb041524de8da906888cb11a42329264926b032439e87d892670adc099856492632f24694476d88ca426a210c489225105ae3b9816b05d6480a0b9c3fd0cce1db42258172866f108419b492fa4b211b4833426388e6098a496d0f108ce401a488c8bf0c250ec612893cd0c96004424443af876224441fd860d12220ebc0a4492b8ae6159240bc8170ac9249e3488774924b42ec15e49178c0e15a2488c2bd0576194cb20490d90361f62450d15d066a498a41dc6d90db620fc41d47c18f822282247c495094e123c8794907a4ea119c83948f98cde5a2a47bc6a30dee1bfc33b801d0cce1af49a784f291e7080c36b82e291df1a9c41086a10f020e240be83e491a30b04177869521752316a8a935c918306942369463019922d605482c091670a4c14691b8914f50fcaa34897898e1e9a405c6710cea59f490743c387861e7c405474d8cf212dc3a6488b900246aa443c0a309b921be42e83ea90cf1ffc3f8878a90c736441c4472b8d261caa42ec3fb041a2036175880c90b7200c102857c8d971b2c45447e58fee216a294c7e50a51064605e819087631b1c1d8485b8d961db23d2c7a5241921562e987a6908312dca8b43b187620af2402c06f04f1043e3e18804820f043c083820a907b1b6440d86db0f8220ee3b6820c90570ffc16f82e100d6203a13fc06b04fd20568f691d5064244fa3f9d1eb0fe645e2408c8190919) (ReplayFast.packedGroup 6 0x144a156c45508ae194c15640f781ee04dc356888d280e0fd207bc46b026e1ab437f888d004e102407b940888131bfc41380272922031a075c40908b600640758847269d11ae498846a8b3716742cd8b90912b30bc382446b88d657f2387c895272d11ae235888d09ea261c09b86a90556262c4c9870f16ee53e42c7470f8a2e441c2fa870f090d264e5aa89918b4e31ea4c5c88d104e009c273446b930e262c44688270e0a30bc34c837724a6493c235906493172234a96863e931321b43824987a80e22324c2ce6b062e3c5239dc3b50e75260e4108027003a05f42894981a4c649843d6925e92b71b049dd49318d5a04da443c09d110d0d9e5a78b6106ce2d3228bc517126212c425992e292634434257910a8caf243445f96b68bc324c42f084af0cad24e60a981b900ea00aa498d2d725c6125c96f488d826e219e35695388b2f24c4b1e85990b2e2e42395c7410e92199a2f0d2d5093a4b4228bd2d725aa12d4881436b8e56199c454836a899f19bcacd824e852f131c28b427584ea1784844418985220a5c82141879d2e133a0b9d6bf081104ee74f824a826f219c013801d026e209c09d86770d421bdc37f9407048e08dc0fa81f7030e0b8497a906506d206240b94867826e209c013813b0cee1bfca1f940726b6005c11b81f512d64192273d3af018d04ee09b802709ce19eca03823728c650544758011024e501c832909520164bd428084b50942424c84685f50275139e09b886709ea009ca038237024e501c8329089212a14042598499095e402c846909309ce031a433c137104e1c14617967e89cf17e49de40299b2a00a43bc84e6888b50bc22294108017401c0059070870f18cc80340d5870e0354126423d8ab608f41ac47e9904e009ca2947a7892e49fa39dc6c70f4d02fe20b80be8bd3074406344fd804e13f20c3c6bf10421a9c35081870bd21e2a39ac4db09e517a62f4826c8e2701dc57a42b581d6525a115d1cd20de0a549294159856a08ac0ac903081ef03dc88492528d3b1174333463f804e031a2c4c69519f5133ea4d857c86f31cec31f873486df01bca4b43638eaa526cb69426d8f061df41c484b70d9104dea9c90b7032204dc2c495c30ece20843c5815b0a9a4dbc1168363045508f638987bb0d9104de09b9538845b4dbc3aa85770af21a74a4d413784da08f4a6e87830efa009c350801d046e40e48498d8b0b12570c0c884cf111a1ac417585d3026e1b0438d909520b6423483c866f093a0c743689021127a15742aa88d9211208b4848427588da1184845426d847a009c00e86790f061df42c495c303220d8c39f888d0fd24e0ca7c827510e2217438d423daa723ac4136836f047a0cfa1b7c36f04da4a840138237212e424c84a87ad18162d8c2d1807d1942425c84987ad21290dbe1368867024e2094246836f06c724e41bc8363169d24e65a0836517f10dbe5a68bf706de30ea3d9c7b323c921ce098830a8eb72d3403e8bf6824f24e44ad875a81b34304093853b01b1200640085b88c2b02cc5a344ada2621854439930b095a447a4bfc97f23ed0fc663483f1191d25fe986831f25550eae1a383ab041525f60e681c3041525eea008d3a92f3072c9c9496f8192073c98747e58ffe1f924a6c64928b519464a6913c826304c4328496ba6ba4bd24b4c2b702b92596411881d0e9d163e2c7953b16c1163e2c785a716b52586360848492bb3b4c32d8c38927330fc5a6837f17ed04d609a813112720c1a3b0c761238a456c19a925689171b042454321a2b6495c1909240915f0cbc457408992ba43bc044926a92bb257425784b121f1257694684b321ed256e1bc837316a522be18e924282c722bc0b147fb86f20dcc1b18b7a8d831b043fd45158a2a0bc23b0c761227a0cac8b3494d8666474a3add3851681124e3ad916285b7124c1a582da901f123440748a19142471a432c8250ed221920c4c3fd0ed2174a0a5c14b031124d66e984b31eb1234626195bd1fed22ce4c78636915f22bca6590f8915f126425090ee914f5104a0887de86d30da44ae4869808221a21b4c36918a60dbc5a9488f8afa15dc0b8805e866f1c2c09080930d6a0cda276c4ed074d222e43882e290d300ec8684315862a312a432c38b2cc105f6410817c81830c6c060400d888e00321fbc5e507ed1c7eaac88ae8ddb111c44a444d8a921132315c44710d10656315819482db1c7c0b646298dda18a2325c5b50a96192c24580210c9a147242ac6db0db2009c00e8666882f095c20b456d87f215b229ac53515a913561ff84d4905b108c432449598d2300c1768af8891f123c24a927b093643d240bc32f066245ea00bc017181120469c095f71ab5200629b881089d7349c68b84eb162516e640085b8902314f4445479d804e023222fd251249e117c929478f9a4e168c5c4474b895e4a12390c8a70d5d1a6634c90f928e243d234cc69924d212cc9434699895a129c936465da11e0a4c8f34659803209f22f0c467259d0dae263857a86c317841b58b7506c22df21b5c36b06ea32ea32bc49925b9194609a820a8c570914143828b1cc5181630284af096237fa302cff1096637e22f1cf0f096637320cac195048917468b084a12185143e4168d268a0f1d2443641b183623302164c2c90f3913ee27d900f0932404a27dc4b3093642ca08dc11b20e6)))) (q (q (ReplayFast.packedGroup 6 0x2be427780b308821ba4ab180b909ea07dc1178bb9119a043c88a444190461d9c22085150dd2558c27a81f503ee2c742e3934e8883184427a914285c757f4ae188232c3208a4206889b2cee172c171859d0882558c3fe87f9104659dc11493e90ece11cc9f99615098e1194b25959c88e71d9c41196772da228643cf87a32b3a1a4c33344418b3a323426f88230ece558c63f86fb041a0ffc1fd8c311eda3182171d5c32bfa208cb3b82292c321d9c5ac843105c6558c5ae8b572da211cc21b8249041a2584617926685c72d6421895c32bfa208cb3b8b5d081a58643b3844116ae5b443228473086e0b8c85180270d5a0232220d5c30452558a1dbc69f09f90b8e3568027046d05160a28b3c855f0ffc40d820d017220fc13882ee828b275c0a28591177505162d38bc10ece208c157802715c6086403c83b709be13d45db8145098236d431a8bb303e607d4b698441268a16bc42788f129420b8a2d7c2af122a0b8e1718bae828b009c57182af041a1adc1fc885b175e2ecc220814489830edc27a8767098213fe350961489831e342e5802715c60edc27a8bb7176a137c27f85b7177a11cc2d7891310a223d49db8f6f175e01fc35689ac876f272415787671046091c3188b1d03ee08340be83b70e090abe1578bc10b4e2cf2157c2af09821ba45db44c189d2274a157c627177e30bc36f80270dd21bac5718bb7175e034459e807904324edc42788f1055e13045dd84412da607cc37d82468c4f189c59e89d78b462efa4eac79d026d274e0138ae293a3074408349cf8b462d8a089cc2502262fda4e6cd1129b237a24e5c24909760b324e3d24f097647123edc7f10fb5271637d835912e9270e046813693831a4c67c48b98bea142c45c86350fee569a4dfc20d0692179a4dec6ad2c0926ee14e82a701ed26e601380c726b607d4a268993091f26cc24749b781da1f7a4dac48f059217dc13249b3abe6169ca2149b180d254224d6cc23175926ae4b38d7128d526a603787ca934f05545d149a59d2e163a4d1c6010fb9263ea0e898f0c1d179669485a7171114762f2851c8e1b1ec4386929092234a343d7928e8e77112c39d820c8eeb15bc34d87190ee9182e488860a82630ea4098428d851a414a4d0c66f272a5a8a27cc3fd09f1183636487bb06b1116e306845a91ef365414984fb89f623da405c80b24310bee17d936c879b2fdc1e68bac860703b4095426384c60c0a4cfc4af097500a6014910682af16ec0ab44ed8f0e13b23f5d5490fd5262e8429047063e42fa28ecc9b0a3a31e24c2c94f10b2329244fc85d08110386070889e8a3f081c98c851e8947128c93645bf8b7e121a49bc937236a40f41429050921f12bc24c919c91ef429c85184a120190c5e18b915887ef34c41fb48afa2ba22bc8e3468d93161a3244fcc43188230946248f6d18790afe15f85c285bf513413f82de81b7033c06d8af6870319fc1c0488babda2ffa3d2cbff17ea2fec6008f6d180919763d2834927591766934853f22c508ae30b861b0c3a35220c4c22b031219721fbc04b02b903c61fb80f117b22fcc2ec8bec8f230ff43c841af83fe06ba41dd393113d0fde1fb890e87730ee44c24447888e222a06fc7ed01bd0ede35d83b6902f156cafc451582e2145216cc6c305b11ece013801c870b1bdc1c24111904a0442365c7ff0d951e4640d883a83f3009c47b41af83e207e206fc7f901bd06b62ed81af035a431a1e6c3cd17f505560aa81530055176e8ba92cb0356440228ec5db177d105e0598af885b30b64af3436786ce105c6734333873604da193c5ff0a390c6e18d91c2864b0ccc4cf83250f224502192c327064a4522199c7b3102e47b4199913e933f0ca4191832b231126763f79674826304c4182490faca2243a4cdc3fd0692174a4cccf31248d18ae9d385628baf4d1426c862a84a7094c2eb499785521e724cacc4d19ba164c5b643ad86920eb4106498b87f60c124c3c0692d41227e00e9601022921de0348b068c9321dc0cc45ad8b5a11b444f45ada0d2119c9324457a88216b2076d53f01d203b422b4427884e0f043cf83088b5b16b49a2864929450a268e9921f051241da49cc1c51271243e69e85db1ac90a361468285208521ceb328568908f07ec2e445d796522cec2eb8b328f7f16b4a394567a74e159a38ed3cb05c50c6618e90628257510431b87de82530c6445791c2820f4e7cb3581290256041a315c0d726de56922efd14b0352438a2d6d441268a18ac8b282dc85930b24a3a928485935a3c87784a321e905be2e6815d02de04b41ae421d868e0d2410e8201041506c60d88b990b5a0b220d8c5ad03622e622ead32927561582073c0e7121d173e26d80e7108d09e613c857a837b071c0de820a8b9b004460843b78f7e1c7467b421d84160edc43942118422087220bcce50b9e336a1b3c36719be1734670437d8fde0df210ec21d261a149498f437d8fee1ffc1ea43678bbe175467642798fee1ffc40183d4826b04d4184419d84f6105c3cd8257048a09ec13c8805082e006400d819c86cb0d9c1b2837d18b50ee618783231ccd02a605483b892631acc26745c9915a1722446c01912051f6657f80b3177d14a607a8b6888d720fc3ec436d80ea082c0a480e700550096277843100490856615836d184d0296052821488ab579c2944409825a) (ReplayFast.packedGroup 6 0x5cc35686ff2a7218e41ca400d8cee1bfc12688cd0dfa4d6c0fa86f701d6136c0d9803303e6009ca4880c70c7205cc35186ad00921604131865b124e00342bc8141091e06ba131c6770dfe093437e935b0dee00cc0f980270092007436e836b131a26f20d9c6bd04ca06cc36e40eb80661bfc12688cd050a1bf49ad81f503e605cc35186ad00921bdc33b8027003a16043ba82630d7a1b741b585f701d5098e9b485d72cdd09364338032835f534c320845e81d703ac2e7826482e7009c00e86f700661a8c3c886ad00921bfc37e8677035e1b7419f86bd0d7e1dcc0b98263083652441f682b31d420932159d49113710a16370849084c71ab4b1d424d84c61db2104c37d0aed06be35d879480671bfc33b81af0dba0124013801d070a1a4c019808d047106be02486fd004e174c0808781138500ce02486ff0cee3a840d788cd292a180409b86dd006604020fcd6db111a16220d7cea1009252540d7813703f24e04019c6fd0dee19dc013801d0f0200ca0fcce97072e012437e86f7004e00743c083a709a20d041bd85d32a62225a024c6ff07fe0fe40fc81191e021bf40fb935b0dee009c104824d08d20124124420987fe0fe408c8f0104121cd20fcc6ff0dfa07dc9ad820504120ffc1fc80270d5a50a478081f9270258ac6ad41af8dfe009c0d783f907fe4bd4126cd8108de3c020d7c6930cee1abc09b87810dfa1bdc013801d00670dec3f040078ce600cc19582950499001600381af000a11a49604007a10e13fc002d24b06a6489c20091e3050a1bfc963800510f2076cb5192ad28c643fa002c2cb2576001c20091e30dfe4b1c3378353244e0a149a5888511f60494959863d2b2a130c956923500821ad478c82b321fe001400493bd0a1a16ac15686430ad6142496185b5258a14dc4cf42cb859643fc20091e306a6489c1d681db08950eb616590ff000e0d4c913840123c60a1443c8885024a4acca3192ad075a15fe086887685971bfc963840123c619bc1a99227050a366cb5140078802478c37f92c70cde0d4c91382850afe43fc00396a310fa24fc165938b25750b2e1a99227058e48d4aca92b30596118495641ef8cde07bc0ed457f86a6489c1639235014215fc80b90868aff518c956857f08c64aca2bfc40123c60d4c9139463255a076c43e893f058e48d437f92c70cde56540d192ba86a71454843835308ce4aca1a9c515210e0d4c27fc46f25810d4e1a992ad249613fc87f8515210e10048f1863d25760bfc37f92c68a2b0a8c3ce44ff86a6112ea3192ac86a70d4c15183ac86a711b41a944018dc24ab471383ad88da421a1a9c79d210d085610a95f283871c4c5aa41af9d424ab209ac41d00c6003c0d781c50885046601392f481fb2284340865081f701bcb6d40ef8f3a0e2c41483f9291e30bc07d834501fa03bc0fa94bd075a0faa07dc6ff09fe0fe44148c2f071621043ce8401291e03ec113945501de0dbc1a6947303860464a7b881081fb19dc37f882907f21ecc0138c2f08960d144cd81350196199c11786930e6903ee37f80272b621e74a4780fd083a24eca4b89670196066407d8afb1602164c56940fd8dfe1e7401381a51c6e03f45808ad30b4a0d4a27fc38b00fe54e227dc0950daa5344a5c44f189663dea277c71729e111ae06488190d4a1aac23544c1ad662432248c2a5137511ce04680f6827719bc09d4465a17a243c8c8849d23191106021810d0921105eb488432882300e4acb8f76881300e4019900685b31c9416c820c87b713c4620438195da01ec5fb435d882e31d210ece9716ed04d610e8134868f1f3c1c042e3903619e43dc86d90dee1e4c34e4047804e011c15396bc851b009c00e88ee837753f479140efa97e0564141839701de06640dd8411051903be0dd94bf02b20a0c1cb83db08220d241a393a701de1c9c2bf828da75e4e02077d4bf07b64e9c0ac93eb004606ec07785648487470c3ae9212837752fc0ac8283072e0f6cb029625033105be27a936081df52fc0ac8283072e0f6c20882270376009c0e9801d02de1734ae780ef0ee636d44d3416fa97e0a0c0ac839707b605bc9c095f50c9105be9a394be81df00740ac8283072e1d5c0b780ef1b6a090a077c20b06ba102416c93a90dd203ba0b7c16f072d090e0ac8283072e05dc5d140cb851a032a110c2a10f9505c685784fb08ce11b497884a12231009601282e32bfa570c41196190ece009c3d980c7048605c412381b303e607dcb68843912c210dc1b59129185e26d20b8c823044217dc37d876708825b4c2bb885b02e216ca220c7672da210dc23286ff0ece5b442b896cf090a0dac4e682488443208c3b3863503e607dcb6982f10872088422084c702f5110661786f90111090e1718027018e1ecc01295fd2b86208cb0c87670486110431a81f303ee5b4c17884c10df611ca260c2212da22584b6786dd197911ce411863503ee083426387a102f51106b0c95fd2b860b8c01287b3004e031c12181450ece184422084fe88cb1a4c34b444189be009c41187670b6e1adc37d820d275a0fe442d8221049210c457c8c7f192631a4630886b01a21852121c8230ece091c4668b1d03e607dc30885b52da61dec2db8221041a21ec8944025abfa570c12184410b3a2b4c17180c7028a13d4a0a802488830b8cafe95c32c32090c06381450ece)) (q (ReplayFast.packedGroup 6 0x386c78496cb06c20ca40c18b7280ab576c02c867b040a07dc1fe880307f2015475095b91b023b9c0c29461087e386c2ab855106265b2c2bd86e281233a841554059812201641248093012e376400684f0812f3bbc05780490246025a049c00d07f60ffc04980af009255944048097048a0fec1fe824b02463b0c0a78ee68127024412483fb07fe178c4e695ab024610c404988091b9e37fc6e5809901823812049c3ff048a0fe408c828307f62734ad584b31dc23a4c6b982c7126a104c154805b1b5d0246058809300b2092412283fb03ee07fc1fe83ff1dde3b0cad58efd2962384415e82bb1e1e3734358865b004219b41868ee702fe0cec775811d03ae02440a2411d87f60fe408e80851cc610444d083d712ed05fe1fd83fd07f2314462983c9079613ea049c093035209a470d824b1dd6389c6c0817f16a906a60498059048a07dc0ff83ff012e02bc0eb81452c6e0242049c05904920fe402481a9010a09a47318dcd04c2024c440884b2972067c2c8426984d209120d4c24500b206a4134c2c70de106a6af8824507f60ff47778ee70496053e1cf8eeb06760c3c65840918352386a02cc09100b202c601383ff07f2534a02cc0910162092412283fb100e1fd41ff83f9029e025c05784b302320a0c225800d139a3a4cad581db1dc221e416388850826049402c89c11f71053e048812387fe0fe42488118812302c41248e1b007e02440918dcd1012025c773868304963c447138eeb0ce215246bf8e5b1b01048e12480af094e178c37f8f00812302c412282570122092c71380f68123386c0488ee704d20922048c24907f60fe475395b91e0a024478881230ce24de44698947077a053cab49680877b0cd41968e6304963baa134ce63063a164c134424b854a55ca058c0b104960034787424b849202c42f78e630cea02140248dcd0076092c43e893f07f60ffc1fc84b3077a3b0cad58efd082255a436a43bd8cea00ec125887d127e174a058c5ef001a02c41fd83f9077a074c1f143bd8ffa0fec3fa83f92b1902c60248249048a0fec40383ff016202642eb8e8d03b619d443c888110fa4d2c425893f0bb60ef47f88b9b1db656ac5e28fc8877b08141fd81f707fe0fe41e987d11db60f9c0cf83bc8bb719e43028cf30fa22f322ebc249013202141fe83f90962175c25d8b6507fa0fe473583691cd60ff41fc86ad16ed175e29b82488133026402480968ba712cc9c445cf8aa257ea2e3c7030df61d322dfc8b3282116c6152947e8b5f01ec00f42fb82460bea2d5c5210eb2469a2c9c53f049116461fd8c5f1ddd06a60d48eee8b0b1c5c45e45818cd603b44a945638c96152c21f801100262572127c66f120a220c127455d8a42009229ac0a12731000e44088590006067cacf450d8c0e17fcad745098c5a1f1c3094135826a542227fce570b0906862a594a881db21fc4a38881007a0cd438481a101d913e6af887aa89b701244e84135809204d211ec803135102c6058823c8973009c4b54455903a11520b7c82702dd05063ff8140815702ac2df40df8ffa037a247c1c500921882136c67904d911a60258938847f206c32b4111847e0442083c049020d04a61e28128847b08f440b445f8e8a4a8222ac7992a4d112e0068704888b1ba427e405380a6154ca2e441b8dd231ca201c145295e2b92200d289239a49a4929832b097906b60d685db221606a48bb43d38d7e371c22a421b8af615e434d845883c7086c1e9885f03c50f56006936087730434159436b89863fda19fc36b205e0cfc1b5902f0772119c8cc43b9a2ce00348d683b9219e0dac81786e122920bfc8d0863d08de468a1dcc3b928c646521dcc36b08da40ba1d6c02708590e161d3813686fb0a0c3ce436b9d4246541b5846923450dae750919506d611848cc436b8dfe46b48b3804700ae1bcc8a482a3234207bc8a843538086522219fc46d23290c96af288ab09ba1fdcab542cd88a21342165c8272a710ace583959f00c601943db42af866a12f2147c689092109e60ef814483f307e425c4271809603120d1c9810e1a24420cac4af0f4d024678885311e090216141879d0ead0126006819500920fe41ff81191e224ffc7318027015e3c3ca31824910120104773870b063e02142f48f0880930a141418027032a012c057804928c60924166880b04c221e443e80c50bd24d2c49f80a304e2009c122809103463fc47878d710142544c7704091848a3f3c7e48efd1ae202440508ed5058e3b92138c0af059a0924130887d127e21fc4a381951016202401382711ffa3cecaec84bf13961ec424b8f7b1f9e073c1ec4271834612bc40993891faa5714771419584aa009c0ca8787051e091412b946101ed065613887f5009613e413c88a510b606540f389ab18410a3e138879c84f309c427c87f503ee0a3c13c855d1d7e18d460d4279848a095c07b42718d5a2d9c1fe93291c220fec1fe83f904e22ddc78a8f411d8e0ee41cf8c3c84e338440ff83f9039e16c20a7c03f029e4fdc21942658cf21c5443642639b6622d40eb424d89424e2c04a958a8367060429a41af84f208141ea419b88060c920b9c7450c0e158a0a0c7ef06921a32076c709194d03ae1ff86d90db6009c00e86f9055e0df40768701288253f418189b7114e09c40cd844507be21543ea83dd0e321faa006c033001a) (q (ReplayFast.packedGroup 6 0x12dc90d8ff28a53154c998451f801a0bfc338853d08c63f44289c4611f761bcc2368db08a2312d464e45018a523bda27dce7f1d1e158c74444f18c3a186430d8d191a36142c68b44ed823a3bda266c11d0bd9131e1dd85eb0ce214f423144b78c32185c24f8c46894f060c48485a88917234c0d5919e88f31bfc1dd44758c32185c6d08dab093e46a2237c6190c2e11e425885432d2511a630e86190c2e320c27a8c9a88c7126c64c88e30ebd11762308fb488b70eec2ca84b10bd511262938f9281a7034c2c144438e0e357a1abc88312410bfe1ab82ff0dfe3ffa220c4fd0c8a18b416742ff88820bfc74c83570c3a011c6db84431f4a518c31e8e071fae00bc2948f1288833efc17f8e990cfa110470393631f4a118c7138db688833efc17f8e99088236dc23186e11f490bfe17f8fa5088711b42214447893211d217fc2ff28c6381a17fc44305fe119c7df42ff88860d5c31e8fd705fe3c4a221cdb70886381c220cea11f4a12cc220444388863f5c2238ff9093a1102223c04906ad110e1ab810d06a5110608e8f1287e321ac1f844399a62031cb3b829881832e0430b8d0d0c36342430c8d0b104e22e406044138f5a14e425f4307895e204a182c305106a0c1a208c53709664c821ffc11d0b590ff6617844a87f701d467e43a589ea1ba4413844a867f32f408e431d90360d820afc31d15b900de97192e1221a4b7c8bc87f3006d001640a815f067e0c74002415f863e057a0c5c18b07490ee60528724809301241dc43f98092171a1f3c0491c150f8602489688567012415940a5809202921e9c04908810d1e024834684130124104428d80920a3207dc04901f50f2e02489be8793012422d43ab80920eaa1dec04913890e9e024873a873f01244314399809218321c7c049113d0e2602484ec870b012428f437b809220f21b7c04908d106f602481bc86db01244c1429780920a5a1b4c04912b50d86024897486bb01243db435980920db205fc049017d0d0e024836e84db0124136433b8092122a18cc04912650c4e024897c861f0124360430d80922582171c049101d0b76024837a821f012408742d980921d32167c0490ee10b1e024877e857b012440242bb80921e5a037c04900dd081e0248206829301240a44075809201d215bc0490c3d0ab602485e6853301242d9428b8092144a13fc049099909e602484c684d3012425b4133809204ca12ec0490891096e024844284af012421c424b80920e9a124c049071109160248358842b012415b420d80920832105c04904150816024881b0f3211720ffd51b0a165a520fbc049004e00749cb84390e5507be10c94aa83bb2ff41118c06817702ec22341d784ba0b3c0ee81b0836f498487684b324b106a6024838482871fdc406406780ce0e3c4c9406780ce04c65ff807d80fa2d52033c79d00920474b7290350262009c6208bff1422019c5aa81a90f520f8417187d3018e051483a811b200e050c369901d1286232ca3088d520e214ac49b41a98f0e2cb4a2f413197fe019cb72840f023a1e7482581a9036e315412c8c2d02620b720dbcbff00ce5b9408e904b051206a462a825904b630b4072889d20da047481a8673188206d419a93ab203a41c4a838709075220b482c41a9adca2ffc08e8067051240d44328c7b188206d419a8729203a31f40968b2d264904c6024811d188204c40da406785422ffc36b96e5081e04740138af50f3a2d5403b9035036e44cc1a683450352310480e81b5164a14bc465956300ce15f20dbc11d06be0a845ff825716aa009c57a80770532222445886952db63154a0b827f03c200640b482df068615b20d4c11d068a0c64620411d93261ab408e418596aa167463a417f8cf650fa0a7c04910521bac9ae850301ca0b62092c00d274904760138501023a01fc6b441118dd644cc0888dde82470034b18411d96aa168c091811d16aa31e4b0e89908247009c445411d804e534a060c59d1a0d02c635488eb001e209ca0a86ad0cc6155c31a88cd03e613d410d858e8133155c35688cd2a71025e0db82788127012422e409189860ab2042c08508ce118484c4085a5ca11b484d405780ae45f4a31805722fa43240428ea1204502160429141001a461c04896ab22b90246048846f2305024602b917d10fa24fc0069187010a4504337846722fe18f45e29180810b015c370917c80af015c23685152045015e8ae846d20460214154805701210216042809188c245fa042c46d2046453c8ae9175051602148a081db10f22214048800d230e134ca7c8093058e454c05681ef2301024e8ba89af22ba11b48118057004e1ab410a4091a29e0b14a7e8125206e45fa042c46d1c4e408a02cd2fd098a17dc27e405586ba0512024c05500b2091412b804901220fe402483fd0d5a0e52024c3ff07f2046402440558dc20162024c0551dd6092c0248777012501260248e1b1cc6015477580851e2256e4773831d0f0e3132042ce630092386c19a867300aa3bac1fe83f90a820214180888110fe03b442c89471e0a3a9c77381212af64dc43bb8d8105520e62024ce6300aa3bacaf88ee70092373402c80930eee1e1c788831f0e16144429096ba81270154ac18eea80ab576c02a835f1d6101561fe83f906d2015473195db06be0164122825703ee0ff41fc82ab29c651842ab87452b52) (ReplayFast.packedGroup 6 0x19ac01c83bb0c3207a43f18617009a0f1c02080d3071a020421988cf11ae2364441844727420e8417385b503aa04745eb8d351d8a18e4060408181a60e34040846d05661772040c4990742564c32f86530b6a4ef416980e32dae0d7423680810bb9034e02086190cd213fc127864f063e0cc42c1939d05cd0136026846d0bb9013601c83bb009a08ec02a82ff001a0e8c33586190bde193c069838d020a067c0e581c103aa096c17387af089a160c09c802b022a02841d084070932085a082c23b099a020624c83a1014620ec082810b0f3a04cc04040d3809a186433488fb08f6252c1d08f9701464e64173405585fe00341d18595096e01542f584af193a2474469862326f20f1c2f7864e80ab00e4a3183ba8073015417f800d074600e42ca80d3078e1eb423786e10bd5034e096838d0a721444490891d123e220c4a0894f0e5e4c0c20982e7080e18942c1403980aa0bfc00683a3007217ac069805380a60f1a069c0390bd614f401d866b096610cc46b8883015e131c1d0812d071a254c9c6864f063e153c069405388da11842ee804706a900e6096838d0ac6152c1d080390d120f1a01cc61d067a23b4441884d094204b41c6803912a6561c029864e825b04b42f582070b2a097c2ac864f0b021b841e3425f825a17ac10385950a4e19a448288830d120f1c4a9872f0c9e4cbc1734207896a14b2096c03b0ad9015617f82fb00aa00ec2598ca90aa6097c02a82ff05f619ac2598463040e04b414e8e3f007619ac259843311ae220c231846d08c236847d48045004e011cb5e8e7f0506098214ec6190b6a13c469284c30a9e118471c412d807619ac259843311a6247428888d71106233c417934b025a4e34397831f1ef23cdc9d38625073a10f476e420785fe0bec12f8055007619ac259843311a6247428888d71106233c4178953025a0bfc17d825f00aa19ac2598463040e047477f42078c32185c2da84f109ea34d2096ce8f00ae11b46d54057808e009c14d8fb50a523ada02ac12d00aa097c17d82ff0dc215ec45b82071c1a393c3d685111242247448f88831282253c3979303097e015c70c86251c45081e17f82fb04be15f402a86e1025a15ec45b8207053a18f47da8ea108ce36aa14ec25f05f6003417f861b0c2e1eb425a851112422474441894112a64c0c73086370b2611542b942079cfe3f2c71f851106ae254a096c0550afa097c17d82ff025a3f1c334890511fe220c48d85111f9656643708e3f12a639fa096c0550afa097c17d82ff0c7a04b41039415053a13f4240848309fa18a4a0a84d12caa082421a86b8853b18f414e95310fde22e214ec61d0c3613d464042078c3a186430d8617040e357427a8d46840f18dc31e861d0c3201bc1038b970c7a13d40374207853a3b6410393030e22144214ec6e10e1219a448288830af215dc0f987ef0ede18d4acc829d1c1a38e401c89012d4614a471482830696384a14ec669120a220c4a98e7908ce3a846bd420785623fa47d895990a5239242bb8eb30302060c3b78da9179e3d52096c6e111c2237444188db123a19a428884fb1fd2254cacc8e4880df186430b84d11a9901562be825f05fe0bec33586190c36185c7c4812d040e3e4c21287090cd2241447e88db112620c402a84fd09863e0c2948eab00de18dc5608d5d1d9e0ac435a8f190c8e0b14345829d04f501be2be8f8900aa0bfc17d82071f2613f4261825f0cd223fc48d85111f3204b42dd861b0c2e32547c18f930cd223f441882b1128a14a4755806f053d015617f82fb04be081c7c9866911fe246c2888f990afa3e2402a825f040e15f47c4861d0c32186c18c8d531a82130c5cf84d11ab10c6617d825f05fe081c7c986690afa3e24135812d11fe246c2888f990c5e159430183192815015630e85f50bf2164402a8bdd0166009c58c40558bf217d427b80548b23187430d8d231a2e130c26885e4840f15f47c4825f05f6003417f861b040e3e643d684b5193a24744a093031d9e164431b84550b2734ac2858d328b23185c2b9c5911a4d08ae30e86170456142c6a14207825a15f47c4820709fa130c7c184671c4e365a103c57d1f1216d497e826b0c5a18bc10384f5015702ac1868573041504b617f8e7505f6097c2be8f8909da04b47c984b51f3216d4234412d8072186433484ff049e38cc18f833106563c7c7b28f47025a037c0a087030df608322bec2ff0afa0bea2c8c6190c36185c697850b1a6915f630e833d11b224f425086b30cd61b422bdc54b2829014e0cf805284bf0bfc29084b704be14f4a6396bb1f31097e29082fb05fe15ec29e857d2b3204bc12f8f891abe196c2e68ed284bf148430e86b309420cf446c893d04be39d475c93e11ec9097e19e88ed110619ac12f457d8a4214f42a094151c6515eeac2853d089115b62598ca88aa70474783452b8c36185c69745298c3a186c587451f894212cc7c444b78a720bfa23bc0950c3a186424f8a8d096d0bee006851f1f3e11dc006851f1f3e14a417d84671f7514a600682ff0a8214e472a95991fe50bee006851f1f3e18f47e882fb08ef36c433d800d0a3e55fc7cf42fb812a003428f8f9f05fe187430c867b05f611dc47488db123a19a47f685290a56395217dc00d0cf600bc17f8619093e1b8421b843b1fe63a5472a854b03020cd417d8fec8a57))))) (q (q (q (ReplayFast.packedGroup 6 0x10dcabf933d002200540328489021305bca9c40658f0e1e0c3be873f061e211409b400181c6012403283a11dfe000407ac6ff1fa1000601c94611c7e0b947e581ab0c32185c25a8ea11b4203d400088491096247444085f12d5614843448e7e80cb00e4a3080651c3a0b940998e4e80cb00e430e810905ca0194290855108ee3fa45e388ff11ce0cf437f8ff2821300e451b80390a42155c23b859481c7038c7cc85eb009213b425a81088267127c08e41158fda07fa071c5eb01c6042637f8f9e81c717ac024802701c6045473a81330272365c0f38109098a593a084c5eb004e079c08480390cf21c0c12280930d5d04e601385eb0c3a185c77b829301ea2b9c27a8ae88267012408a8e7501c6009c366861d0c2e0a0cb518879105e04cc6cb8ef701ea2bfc0b78af6826717ac0968f830a520a8c755412d898601a422041158092038c01c81151b2e1244ab3411580721a1c2f584910df604542338f82822b130c3498645048a1aba071c0270c3a3e2407181150679038e7c4851f01c504564728e75106204b408a8d96825b0a6c7558529008e3e0a08ac02f0a01038e30e833d11b224f4337938a81a734942ce8b8c8137358c2cf8ba880a32f7c68c80b31635013ea308f82809b518401c4049807201246de804d28c23782026c4611bca01340698dfa809b01342308de5009236f41dd80390c3a186430b855b009e370c028808f02ba071c10a84cb1a8617e46a0404f809236f401c855b009a11846f2842f0082026c027404d88c237940248dbd077600e430e86170a4214dc2928dfb1bee506438a8f4f0ae2357c6f58cad011e38040de85f90099034e29b846d1ade04b402380411b85013624c84cb1a3901260268deb0092378406983ba809b01246f0803f009a1484040800d1c0101260268521077600e430e85570aa237ec6fb8bc711fe239c0248deb10720452024c0390d0a0eec31e957f009101360328de1007e01346fd853b026604b4071413380ca013c6f0412d87761bcc6f58081022b1bfc7004065946e00e2026c039009a0b946f0404d8a7e01346f0803f00ca35bc071809b9bc20eec4c3861d0c2e11e470080811bd60dac261869b1a861914316820c80cb01342368de0809b0b9401c40499ade119c6f240398092505401c8065001a3804024804d05fe148404d8df70a9637ec08a8deb0c7a37942338ea11add026e01c8065013636f417f8619025a13fc6e1412d8dc2012204dd5a100910196a31804880bb5a0c7da404985fe012402e80652409017602e806588da019202ec027009200e400682ff0c32185c6f08f9f1f321eb402e89190135017601c8de105fe00347cf80491f321eb401386190c2e017404dce3d0be5017617f800d1f3e01247cc81151f1200e46f08065004e248448f8883129e01742f783d9039e067a02ec2ff105e01340068f9f00923e6408a8f890f5a019430e86190c2e38cc02e8f83098615a46a18d4108aa351202ec61d0c360174227868b0c864d7c3998335065a1ddc73a85b11e8d019601380490072003417f80651bc23e7c7cc8d97013604541a98f88822b12744b1409b80ca012409c406585fe14f404d406380ca018c247409b8136009c00e8049001a0bfc08a8ff31b5604b472785ef1d1e01040408fcb01460f640e781b9038a1f747bc825d0f5e0cc40a98ce8825b00340248ff3009a00fc0408fcb0146234422e41158136013400682ff025a00fc08a8db1008611847dd86f3008e22947e88e950506125c157412d8136013400682ff025a39546d885ef1d2a022c4cb84611d7a3d6c7dd828706561bcc25e84971fa104b617f804d0266045448c804111b2111c230812d1aea17bc6bd412d825a39fc3798e78825b17bc0238e3881370bfc0138049009a00e40068e011bf635bc2578543193a04b448c8041105e23646e184471bd60a6c6e485290135067e8248e748273481417f41158ce20452099c4af193904b617f8671007200347008dfb022b12bc20b8c9c80ab36ac2578db08093013417f86190c36185c02a8049025a04cc7198541022a04346cb818102722e845d4850b174904e630e861909ee2e5c2fa8b94822b04540638054826704b4b418054825b0154024812d1c66136c026412d85fe01242248f930cd223ec4a5800d1f3e3e5c7b28055004e417a08ac2ff001a01247cf805503aa3d943d781d11c66150408a860327d2324a08ac6190c2e326c2ff8ca0820b11b42308d9d09861a4c0ab814880930124026810508da36842308d9d0217130c4e0815709fa18bc03a410588da00346d88499023a360a024c04d009201560268039001a0bfc7008de100aa36f401f8549010237ac069c46d01a635ba071c4611bc9020622388e32a09015601c80551b8600e4027803905fe14f40408df7001a380433589971baa1de419580e3119e234c46c8947088e1cdc2218dea81c700e417f80410a7a0034700804d2a0a37ac069c46101371bcc6f24081808200e40068e0105fe14c4334824f0656375423689971add015601c8e27009f11b46b7404d85fe01342a0864f00720eec026805505fe149cb41838c809b015401c83bb001a0e8c17f804d0bd6013c040838d0cd223fc47d88e7129652a42ac864f1f2e0b9c29a81d5080e026c79483a08103015401c83bb009a06842f5404d80aa172c17f800d0746) (ReplayFast.packedGroup 6 0x346d8406580320192030c0492a1201a4030835480cb00744b3806380e2006c02581b9038a0d62030c00126f65474031950880af00042928537071a36a47f4802726f635c2029c03900a609541e3405380a6015c02cc46d1af5015e0248001021a014c4d88e7880a7095401c4049808e012423085ea80930124013937f202e0002028c0010d0600e2024c04708c2119c6cb404780721a149b18001808e11840004047808e014c02b80590c5e01440008049020a04b471c853f00c217d42da86ff0b2212cc7dd40618002011c029805700b218bc082812d009201bc259800d1f75015e024800100c212cc02c805309ea015c0288001085e187468b84f10ac10186023805300020034289405780a2015c000404780a20004041804700af14fc29b8e4e808f0124041808f00c2326446c88cf11ca20c402880010c46118423680571c1a38e40238d7480af11dc032805708e90186041808f00a2000402486190c2e3f2c71f8061035617c448e88d30c4611842368e7f1f52011c23a408380b2020c2fa80510002012404d849b023a026429f8e1c81330124000849b00b2014c30e80988137016404185f500a60004024861d00c2038c7e884b3013313d468b40838092000404c806f80b2014c30e861909ea346a030c051000214fc71f40598002186430b80610136186430b80611aae186430b80610002012469a84b100de0164041406f80a6186430b861d00c2352c261861b1aba000401c845d0a9a01ba02cc06100b200e430c86171a6a21d404740838c32185c30e806101a6352a030c61d0c2e030468e861b1a5e020c03085cb00b2014c01c87230fce1f8c08a80f50992054ca4e936f1a0233d409c85fb1a7a0f443da895f1176062c17c8ce0827300e4029805900c2186c30b80c11a5e03d430e8d1d0992054c08a8d270c2614240bc8799027208020a9c54d0b6e15bc284820c81eb187430b80c11a3a2a54030805900a600e407a854d0b6e349c309850902a621844bd41538c2e186c697820d02731d9c4bd40f5822a187430b80c11a3a186c69795e509ba080cb6980f4822b185c060861d1a3a186c697806100a616d426184d120c103d630b9060818301640248617004e1f6204cc4b3093600347e8408380c2016402980010072187430d861717b22fac5f189e3167e10c45f4854d0b4e2fc43a384d105e20b34261884680c301640298617013201840418bd88133014c0138617162a020e37f809880c30124059811d010601240598060810706ac7854061823a014470e405982720144030861903ca07b43f1861700b2077c72383c501ea026469a811d032e0f9c0ec8b8f162a089c06080831192214c0f740f580a201640ef80390c32185c33f87d10dba1f0435e948d01e9016602c80e38dfe014a02cc1390c2e034c2fe850f00a6000402c804881a7014c00080490c32185c69a8059893612cc7e884c308c23eea028c05300b213f408a805900a2054c04780390092000424d84b31fa21f3c5a2861301a6038c0e980c90cfe30642e484510649054e02c86170a1e0456069805900a200e430d86170ab6155404785c10b861fdc0fd951b1a5d034e02c80510072186430b80d30ab603d60478d3481a7186430b80591aae000404dc4311a69016602984f500a200e402c855b011e187430d809b022a346204dc051007201642ad808f0c3a186468d408f8002012424d84b11f95016602880530002012402c849b096603d202cc0590a0a014404784e32ce5016630c80d280a3026c0288059007204ce4b2946b011d026e02c800d0132187430b8d1d00a6131402c800d0132014401c809b1e9e16f412285968137014c2618059001a026429580510c32185c2bb84d10af21fdc0fd85c50136355a08ac8b90fde045203ac577133a15e2028c059001a026430d861700ea34bc413805080eb0164006809900a6187430c807509ea209c45c8d1a80eb009c00e80390aaa0164006809900a6187430c86171a3a34d4261847f0cf20822028c02700a6012430e861b09ea51ac02840598072014c03a84c5026618b4134855b00b104ce01c855b0002038c02980750986131401c8b390ab60004024888f09a21fbc3fb8817068e032409984b30b2d04ce02984c5000200e430c86171fda19e429281af08fe355a03ac0390ab62ce403a81330c3a134463f8c870b3e2d5a03ac075027313f4029407580a6055c322862f0c5a01d416741338002187430d8d3f08623462071c61b0c2e34bc2188d548133000402484b309623fca02cc6c92b0201641cc405380a6193c000846d08c217741aa805f804e26c2029c049000200ec30c861700a60e8c259805f0b2a15142458e8680bf000429f803901320e342a680490002014c1d184b30cda186423183a10b6a3492029c03901320e3438a80010092186c30b80530a9a017cae983a10eee1e1c24d8c990a3223a429f84a680a70124000842f0c32185c22d85950a8a06ac2f8891d11a6188c029405f8d7a3b4c010805e8133012400080390a662f1c46d88d3083e0e8c33f80990f9e133424d8bcd074102660008533178e23fc48d842f0092186430b845b188e1652032ce8f08ee39fa000c03901c60004342861d0c3610dc331933d2afe155c0078011002a01940998101013211a423f82bf190207ec10d41338072038c3428001001a)) (q (ReplayFast.packedGroup 6 0xcc3a293e92a7100ce019801710361ab41b04033809a00cc34787f90ffe4fa402981f7185e0224419405380661a3ca0a87f90ffe07da026c0330d1e1fe43ff81f7002e00cc37487f90fe2331c1de87db039e02bc1e28c2f002e009c9f593e9005634c4b2295bb108603642758d171a0e349c2158b1280671ba400b8679185e1fc43ff802727d2172c2ff86070fa60c34019868303960744698804d28261c6c01886eb01c1013600b8027003a2f2c361826309de21c2019cc2f10660b940b14031915e04a418b913c805700ac94384a3251900ae0159269095249aa015c4a50e95005e026801703a600c200bc017009a181c147802b002e1ab402686070066009c9f593e9282a014caee95f3023a21ac39684311ad5014e3b0969d0f09013600b8027003a003438740338066005c00686ed272d012628b811c806700cc40d81248073503c62040338066005c9f484fd01d61bb4486403380661bac08781cd0f861f342ff93e909fa5104a7e812b060615d401c40338f9a529a015c00d00924fa401594370c0e356a015c03107be0134019835f002e009c00e93eb27d2014c6178d910dd21bac2e585ff0c0e31cc07083f1029650540154053821e1c3a015c02b22bd0146944916324d20abc8e6404d854a005a024c6ad002d00ce0068017004e0074019846b0d561a943c081d3073d00ce00693e900665ad46ad4033801a005c013801d03a61c3a00bc033002e01240e98d9113aa009c00e93eb07220e6c40c804e809327549f5839b004e007444887c4808f092c1cd403987be029416a890306261f5a00bc0490072009c9f5881b02b6322461792f500620f7c1e2801d27d2011c00b8891009e4a8410681a919fe0ab430394e30199005e40d889509be4bd400b804d0b9650dc12b82ef02fe15a46ad404d83ba088c1768afe8093009c01c881b185e4fac01883df003a4fa46368049274e0a2c156804d009f2244246404d98de162c635822d11bd01269f58bfd0072009c0ad8c89185e4bd40188049009a12e44628203041d01369f58031004e00e46178c891036056c5fe92f500920074139804d002e0e6c002404d91220b8a024c7fb000a0a341c9404786f607e201cc039008e056c0a5404780620f7c9f493a7008e1484945830526de161a023c03107be4e9c02393eb009205cc6344049a7d24fac0138031078a0f7c17b93a71e6a01240238039043e013c46188bb02e60132027c40528fa0dcc603404995e62bfc5788afd09ae51f2023c039009e4fa40248047191d013e01883df0a42013c9d3814b0dc24f34128915f00261934193404fa7d64a2c370839b0ec101269f5804918d2011e01c860700620f7c9f580170736011a024d3eb002e00e401883c528fa230c45d8049009a0e6c190404d87be31841e282f7274e4ed479a8c8c809300c401c83df0c0e245c370862b0295011e3b083210dc2159a01cc02727d62bb45fb812700721e745a6839b28b100e601883c527d630fc0138aed00722fdc3d48777008e523c3ce8b4d00ee407483b903520e6151c1bc8c1312a5011e40c8031078a4fac61f802715da00e400e88910fad00e69f48c4b0b960f6ca3b4031801a5ad49f495c280571434945400986ba183a000c001009a00c40288058800301340238d830056011c02680011b1a0ca40c180490d2600e433c85dd006214fc217861d0c320a440af955702a21d4c6c388791b520024a7688d90d6211f46d0823501ed0006024804d008e1a4c01c86790bba00ac018853f007e00043c386af0dfe009c1418db10976020402a8da1138225e4082404d809201a40008043004e021a024c02b006214fc024800106aa011c6ce810d01163abc026804f1e9602341538efb1cf20ca400181da809f012402389971b39013602480471b3a00ac0c189971e95011e23680318092000401c80312aa63e0a018c001008e17ac018857f1b2d00c60238ef7008e014473a80390056060401887871e8e0a5419487770c36185caab8881121616a42ae811c80631a4c01c8679006217ac37f86af0e061bec7cf82830f6609a433386b102761ea41fc402b800200e4015804d2aa638ca026c02b009a00040e2804f00710136015800100720134051809f1276074402985c328c211a42f5404d80720134027d4610bd6041c000404d809e000402580390c3a185c0e781d101920dbcab683e1009a3e4c2f58f990996148c0998d42809f0124027803880a700e438a85550a360124000827f0ae2013a015c049000200e4029871500ae012c2aa851b00ba0194015827f00da15c47b481cf28b900ae000804b0072155438a851b00c2007409795cf005501b600080390aaa1c5428d804b0092187405180a129be09fc2b896831e4a3ed47688fa9092e25c2032c22928b9017600080390aaa04bc02e8065038a469202ec0010072155438a851b00c200740978f4f0096012404e80e7005608ac036853700b9019600080390aaa1c5428d80610096019404f81b90185019600080390aaa1c5428d80490c2e082c2b896831f6a14dc6474061825e012ca2e896f0372071405e80dd02ea082a02bc0010c9e018402b80491c7221dc0004053809200040298e3900ca21dc029805680cb014c327800100c3043402bc46d1ae9014e2368053004e015c0208049000201842ee8d9d0d2601944e08da10102) (q (ReplayFast.packedGroup 6 0xe6356800d00720124413800300524ebc0b786a305520ffc20e84588093020c01cc003023a000c356802900720aa400686ad00060a1401986a90d460a0c592816f004e0074297876b0cce1ac45aa85a7162e01e481a838720e900e63568003164a0a1429080330506501c01b803901620ddc4e340398ec2265201bd407001a05bc14280030d521a8c3568027003a0a0c3b586670d620ddc87592550c664712019c0030d5a00a43568003164a209c01384e7164900a62cd85e4800b0834456833a80071ab4a9c80270d5a000c00688270d524d8c047870502de012406340038052000c006802702de00140b18033010e17d40364033801a000c0028163004e007435180290d3200cc2d64005801a05bc0148003050a1aa4750933d087650542ab854b001e00442fa8cfd090e002c00285d108ce472c93c858124e500a64138003001a009c466946b09ea031c0448ea1267a003c67e8029120e12d44964029a0ea001623392768007001415480370542000c3568c2f001a0174433816f010e00a447981bb26ba03a42c781710a96086a014c8670006001401480370072017404386010bea1ab441383fd0c5e137c006816f028a0aa461782850d521a8c013801d00c226cc9f683eb05b22174059858f0d960ebc1d4817105e610bc6218c4901a20632030cb0315d62bf43988af680bb1ab4006810900ba000c35680870bea54e202ec0030c8a055c0028039050a0aa4014803720061ab461786a9001a1a8c1418487090a004400c80a70d6223ac22c903f215e08e4a9c813b0e0618bc3d4820d041618442c782d9125500e643380030d5a180cafe40378006001415482a10052009c063905f0d524d8c3568285007208e401b94fd00930edcafe4037855240fc0428037065e52fc01395dc80730034013842d0d5a042467e4037811a11b4233918a8053000c01385e900061ab400686a300521fbc4138d5b270204242a796148053000c356800d07fa00a4043810909fa18bc1db85f504d6121c10a863a806702444e084c3001e006c0ba84fd02ae18bc1ac4029801a1ab4084808707fa0edc00686a9087600141548171083a33f2002c6ad006e1c0c0028003001a021c2a580292a72163c2da816f0c5e09ac05540298d5a00dc3818087001a009ca9c858f02de501c9d7808b018e53e45bb9106800b00dc3818003050a1aa4356800d0092021c0198005010210ec07b802900de54e2002c087050a1aa4356800d0d46009c00e85651d424cf4155800f002254e42c7816f280e18049d785f526de5854454848716ee0a0436582b9000a0fa40d88039259100ce354936300661592024c087006e1ab400188670c020fe201bc6ad05960ff2019c6a926c6009c040813501ed000e00186a9087600cca0a933d005a518c14286ad2a721aa4356800d0d460a0c013801d104e05bca3586351b6a05140f883f50cca06b41f683e30e1e01741e1855101364d5c01b40338d5a0a84a9c8db5004e54e4413863503ea4d744d94003800601c435686a9006601245e84033804e0162001c00305420aa435682850d5200343518033095a1c0c03085692bf9018661780612a72163c6da81468067000c35680330093009cb358d2d2a7100ce2b489bd1ab61ab40068027104e05bca358db527260e5467e8e9680071ab401380a10092027c09a80030b7215a405e8d5a80071ab46178069004e012404f81350d521ab40068003006620ea001c0270092027c09a8521050a00341418465016e17840c183290006555a04fc0f70102027c07b8081014a02ba024c0a100e2012407b80810181012600686ad05460122060c5b90ad20302024d5390b1e53e402440a1804e030c04080f7026a01c4061808101ee01143568c2f001a009c06680c110e61c7c05040cd8a6e14f420891388187027c2b4880101835b0c05ec00d004e209c0b788cd0c6a36d404581f526ba21aa057c5692d850296006816f0116233204fc0710d521ab40068027018e00ce0198bd080e31ab40068027095a01c404f93a9014354e46da89b2813f1ab400681090115023e00687f10df61ba40474061804e007427c8061071d019681a91d123a600d42578307270e019204dc027003a1ea439586b10275026630084f2811f0ff438296450cc102368128461204d022e35686a92dbe0a8c04584fd268a501c5bb827481174d1435689a48093501c5bb8048800b0d940cd8004810f1ab4afe40818d5a1aa4b6f82a3001a0202041c6a908750206a9c858f280e05bc21d9345043a09d2038c00d0d4619e404484ad197a30bc3818269285d01be01385f509ea01b69bf848680d30c743a740658ce24f6a030c349069e0aaa02ec7bd00ba01843e4848d0e2e1d0c120886c80c31f4c3de87d100ba117c9d5871720320bc43a18309002610fc99480d9236d017603087170fa61f243e880650ea2175402e946f2a7101963a495fc80c3163c9b78773009a0904132405d8e2e0174030830a80bb0174030c013058501760308717061201741ee83a90d0a4f7c3e987c90f7a005c120886d091a01342e783510fca05841358487041613d411840618d0a1f2438b824113110176342937c80b3005c0634053804e00744364017a7d6005c029879d026e1e1c1cd40578062311202ac7670491014e006803280030004a8c404d8f921ef41064033802e) (ReplayFast.packedGroup 6 0x92c350800300820b7c363878102fa00e2020c6eb004e007401b878102fa0b74001838b0f3a000414682d1046e419a01bc00313a900ce067810328ce5312000c0330082501c01b8397006601049f683c5280e0d7c11780011682009c5728829046e2fdc123863509be172c08e802501fe52140a24041800242da01bc00100662d044ea838b2b91000601980010f6600dc0a28027008256c403f8d50808300cc0008027008201fcada85a72b590106019800100824ccc5b04041806620a461783cf00020e5c00b80ef0e0a0fe40ad879d297e009c11380411602327c17480770b32163461b8c91192e23cc367820d00de0ee41a282e111320692020c027206600cc4148c2f079e00041cb801701de1c141fc82e900ee4e0401994bf1052056c1e783970f3a089c61786cf02ee08341dc85a5079e30bc61a826f00de0b842cf834501ca323c0aa81a4806f009c019882900020ff426f8037045e01fcab186352bfa17d408e860100c20ba4689403780660004a9c4033804e00dc032879d006630bc40d92f52a3e01a409b8221041a1e6401b8041020205fc37f8017023a031c03684f519fa12140b8406d8066005c063811d185e206c97a951f00d20884106879901720d7c01b8041287e19f40bf86ff028a137c27e851d0256130c47b83cd03b901a601b8101097207d497a94fd008200dc0198c2f05de02e43b984fd12e65812032c39313a900de019881b00824bd43d98c2f002e1bfc35386a11122013c15d824510561f1415c83e280674bd43d98c2f006601a401b879d00c900de410848d0f3a0d0416883e5010a00dc22b4069985e1e7409b93f5006620843d986a70d42092c3c0878706820b441f282371912427c81d831f066a41ec1c7902280cb208435386a103520b7c0a1807080834bd409180328077108408e40338f3a0cca00dc08900cd00263ce967e800b0014141879d0036056c004816d007606a2004c283000a1a84353801b00661e042078001104a002402080270f0e056c3ce8237036a0642020c027003a18e431a95630df610dc08783b710dd0026141879d02b624dc004803b8df618e4020400985061e74019815b00021e1c144853d0486003401388250eee1c14004803b10d2046c17a806480831bec20d80ca80771e7482f8869046e418c17a9034800b0a0c0f08283104a006c019840f000a03ec01d824a800b001400b819c807707f40fd87f907720b82019c28313a9006e00d83ef104a51549f6828300021e1c0ad828300661a54b6d8363083a03f418a403385061e741128289032203f4a8383310635006e412841903e2032400d83410781006e1f78781019205f414180010f3a0fbc0ad801b044a1e1c4129455006659245e5893b01fa051408985de80670fbc141801b0f0201ba00dc3ef0f02209420c81f101925b6c00c801b084e0b5c0be400584f60af41d989588003009c00e800105061e7401d8227045e010422286a70d421bfc025800507160b7412588ad0c1e03c401984c30eaa0cfc9fa811a80670a0c095941702b6046a002c041004e00ec11786a10d4e111400e800105061e74412803300d2001407b86e102b10016a0b827d0ed200640024069904a105435086a700020a0c3ce811100d25102019c6a10d4e0a0c3ce803302b21d54088947280671b840194041800220941ea403b800220941ea9133104a10649e0811d004e0004141879d185e08dc0ad81a90dfe05b43c38781003a13d4353804b05ba05f40c883eb034a262c229843b03a612cc25a897e806b00ec01a804120090006412800100da501c27e889480d342ec0344001804e0074350828307161e0400081e1049616240be80718d8e00e2000c7870f020e2c1af86a7004e007403686a105061e744128c2f112a002411b815b035205f445682ad00de56c40d28453027a00045778aeb15e2096417c904c80030ba407c80f318522d2c6138c3307e605a40c7800080df053c9d4406d8dfe20941fe406b800604da034c7250351018e00180270cf611ca02bd26d14d6499a025c6ad001300244108027003a10b469893c700ae01ac35086a728c6248c0d488ad107e13f409b87f706d204ac44380690f0e1374062820300965b4c1c4860900c501ae22280578df6009c063948507ee270ca54882128d61fa49e38d31001210e4268824b0f021e1ca2a85ab06da125402b406989ba1f7c15a406380060a5c1088c311806009c08d825305d216b2002c06b04ee001426e4049a97a0e6a004c027001259ac37d8027001204d44109463000600cc3c380490d420074353824903a207140dc81cf081a52f40a484cb04161354b6b82370232157c108811720e5012600e87650092018c9c940098d4201a40138009290a13d4b3340098d4201a4013801d088a13f435684cb0d4e518c02180330f0e0b7412585690aca22b4b6b80088067208407b803300e61fdc171406980d2009c6984069a95200344108027003a0eb400186a10d4e1bec67e826d278e248c7568049041a05bc1b68249115a0a64304822d0422230460a83670235010e02196bc80bb273c65040498fee1d9c1e44039924a0b0201bc027003a1a843538821091a22b43b4824900061b1c1d3817b04f24dbc4ab80d70e3900ce3538003104203dc3c582b70f7d000e00186ad164a00cc00186ad023a00a401c80370a5d)))) (q (q (ReplayFast.packedGroup 6 0x15a00ac0030046208400a402380060e6c0018829002b0f54639803c8017009c00e878102f900260138025018e000c000800d0012004400a80730016058c08589970b59002e0058027004a031c0018001001a0024008801500e61bec26f814500920d7c00e8c2d15ea2ffc03d8213019e040c4288929118e008c63c85a11ea631ec16e8c7c80474fb43008c6718fa0f5c202400b804e0094063800300025b9400680090022005403985cb0e06137c024835f0c1613d4020802f001608fc4b688bf02c601d40e187a480174fb406380010c22002c6168af517fe31f463380db0b5d002e9f68163036e02b40eb40098006000400594150011002e00696b3004e009406396e5003a000c03480511d4219ec47595a100461e1c0054051800600040044023adca000c000867b2b42004c01188271aa1009600b80030002009c006899700a21e1c11b907520ce41dc3d7805d004a34b2028d4bf00a10126001803900f20204381807f2dca003402080390dd6000c000802700924fb4281869502fe0054017805b2a3e0d349c08187138208dc0b1807480b700043aa85ac809301fc020800d058a000c00096e50092419c93091c721da01dc19c8083044a485cb51805b027e099a041c0410072000c000817f125d01de00180390725012601c80030726012404087030dd601dc0418349041a1b1c1da82ee810701dc9ae81fd00fe00340018001118a1fdc1df8015121a06c203bc6eb2a3e0124040870300fe00340208039000600040bf834d068a005410680770b5a33f4aca807309ea058c4c78c5e809300e4375800305c207d40244081801a000c00080072d661ce435b8c7300065494a2094fd09b24f242df407f8072009c00180c700f352fc1cd401580f219e43c3881b002a1eec009401580fe1e1c04b88cb005a54e4349801480ff206c33c87870f7a004a03cc78728be000c59640778d8e02a2026c6fb05b9012e4a686910d1e0132018c003006100160028390806300c402581c5039e0122018c027132e00c45f28271013a028c9b48c72806300c40038079185e01da03cd463047101de0e780c9037207141b78ca307f500c601383f6804700c401180fc80eb40d483a907720ce41b4198893080e71f740d1808918f901c611e82db017d01be1ba81e280db1fb422540699036130438287410a0d0196899800480bf000c393403587ca005c1f1402f806a069c81e802f21ad015637586e70dd21964b27405180060e6a022c4df1b7613ca021c0030001009630181850c06009201fc3cb029500f60008006805b19e403040078006001c7508137000e3a84837803d25121e1c34284670059001e00391632cfe00fc0c1879d0552494a01fc045239a59fc003916324d200fc2ec806924a6124c0218857029a32bc0909283248e4eac0b58d1509a615c428a835a808721fc1be86ee807b017cb3f837d007a017c934800722c601542a0872300a211b4837816b004e0aa4021800d0d3100f602f926900aa4734339800722c60cd401e85410e46494c3bc818308da41bc032840106020354440887f02d62164485894709a635b41bc856b07ae10a42d4406580be49a4236837d20dd017e7508055239a001c8b1833520de060402f818900062d0a02fc00722c601548e6906f0cf6060433983350a82017c065846706023ad493880ed023e04843499283248e01849d394ed02821e24175405f800e458c02a91cd030200f434a82a100be1ddc006806506720d144cc406584f61bd41c9405f800e458c0c08055239a19cc19a803d0a8206cc94182fd248e04844c2957a80ab1b84022ce272cfd001e00386e100bd001e0369283000e1494291806524d1001e0369283239a0154942806f24a601c403992890e1219cc3bc80070e6e41bc4a88045004e3a8444192690dde05ac14196bc80e701cc02fd26908c249c4236805f20dd01ce02a92850ab619e4998407186560c441919289248e497433c855b0b0901be4cb967f00aa0196acc928480ab56840328054805b00b49384055ab4259fc929806f2b4201b48e680550622491c994936f09a605aa02ac0272b4249a40369283239a172c02a88a280df4734ad092690b9601b494192890e1201bc929832b0ef2001c255906f05920dc40228027291101be4cb95a12cfd001e339832b0ef251ec003406d916e009cb3f89b102d501a6934899708da41ba032c9972cfd015609a82c8805b1a4c030401580ea163a009c09300c10046008867b2afe01aa008c055002a0fe400180270cf610dc37088eb2afe10eca31800b0cf601540308703012623ac00980df0006009c34996df0dfe00b400886e12afe10eca3180010e4a08dc81a9075203a401c83b904b20d6418c82c88f9066d015633d84370a4223ac01680130dc255fc21d94630eee1e1c01380030df600040d4800b01be01540a583808017000404b80fd0a960e040054055a06a41dc17a9062802b19ec4758015001e019434996a11d5a015403040658cf623ac00a80650cc61e1c03086530412163a032c67b11d6005403282dd00c21954001867b086e23ac00a86ff00ca0b74a3180610d22009cb6f82052a72207410689a30ca61e6c05d801301be1804abf8397000208dc0f587210332002c0f9838480cb1bfc33d843721721112030c0030d5d0106001879c80731bac013801d006e) (ReplayFast.packedGroup 4 0xc023402d969a3094621802f0eb6310410c84e5006500a600183b0803f0104035801f005100ae001839b07221a9c005962700a500a6004806a804b4dd401484e10059008e1638948803f010c31f803128c6005c006800303aa457c0df81c90ad234b400f8025004600ac26183d30b59009e01380448073009c201402f804e2bb2016c02715ed00a60138af4804b31cc27e8006803b1fe4036401b82ca059c41b40078086001a00bc0090f0e19e40258060801f009434a800d001e009c00e801b005a1b94014400f8006000401280171036003ca1f867b005e1c12007c0030002009434a8017004e007435388910ec601040d486eb2d1200bc003800f087e1ba404c402f80062554b3f4025804e01640124029804e00744488244804b0094006801710361c149b08029282a263400a402980821b94b3f82390076006458f4025801a005c013801d10361c1439c86e50dce006c3c596b300c6004a00dc73d0059005e00b863f006e000c000802500120e5c00880170dfe1bec2c787730172043c00d83e2804b1bec013801d1036000c027803905ba1e74a0b801101ed00160028396803f000c60b807d0f1e00a460b879d16aa007c0138b12803f04740128d0706fe419454483a51a2e13a40688007003e01346954025845e0192011c0b5032a)) (q (ReplayFast.packedGroup 3 0x1bec0038e6f18e5002e0018471001a4d5c014801f0002002c00281931052089c00793a9005a52fc03380170816112c00880890c8a074c01f400f8006015403883430d8a42a2005d35700060024005839b00aa0a32002c00326ae00141cd839110421a843b4830f09120064053944d04fa002e015803500110016010800326ae00a4000847100161bacb27802d014e24ec011800f0009008e0a280030002007c01c83831681003e00780030002005c004814b07d6103c1d5400b801e20a4001800907d6002c32e83968043000c014800108e21214b5b848725fe207c010893b005a00bc414800f061a008c0a0814a805f) (q (ReplayFast.packedGroup 2 0x9a001c0010022001c41083d50049000600680030002001400f816302b600246338b550262002a004c03700ce0022005c01f001a41d48369007206a108c35980950466102433784cf0da20934037801b1285001601b800b002200142618041000600042d6400b800a0e9400a400580062754002800b25fe) (ReplayFast.packedGroup 0 0x20800100220074003867b000a000c02f8013104e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3258 127),Z6712,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4258 u22 22) u86 86) u90 90),Z7268,(R u79 Z750 79)⟩,⟨Z1606,(R (R Z5200 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2386,Z6095,Z2386,Z2386⟩⟩,⟨⟨Z173,Z3495,Z6812,Z173⟩,⟨Z969,Z4550,(R Z7545 u88 88),Z969⟩,⟨Z1912,(R (R Z5391 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2573 113),Z6206,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z377,Z3703,Z6971,Z377⟩,⟨Z1260,(R (R Z4797 u22 22) u86 86),Z7747,Z1260⟩,⟨Z2104,(R Z5676 u102 102),Z2104,Z2104⟩,⟨(R u120 Z2899 120),(R Z6374 u88 88),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u44 Z580 44),(R Z3994 u90 90),Z7120,(R u44 Z580 44)⟩,⟨Z1412,(R (R Z5003 u76 76) u102 102),Z1412,Z1412⟩,⟨(R u44 Z2243 44),(R Z5974 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u116 Z3106 116),Z6534,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u120 Z3295 120) 127),Z6736,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R Z4296 u22 22) u86 86),Z7321,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5301,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3550,Z6839,(R u65 Z226 65)⟩,⟨(R u116 Z1005 116),Z4628,Z7587,(R u116 Z1005 116)⟩,⟨Z1934,(R (R Z5414 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6242,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3749,Z6999,(R u1 Z414 1)⟩,⟨Z1298,Z4881,Z7851,Z1298⟩,⟨Z2136,(R Z5795 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z676,(R (R Z4066 u76 76) u90 90),Z7151,Z676⟩,⟨Z1464,(R Z5038 u76 76),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5999,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3164 127),Z6564,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z6756,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4372 u90 90),(R Z7489 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z6142,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3613,Z6884,(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),Z4693,Z7617,(R Z1074 u86 86)⟩,⟨Z2002,(R Z5521 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z462,Z3814,Z7042,Z462⟩,⟨Z1364,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1364,Z1364⟩,⟨(R u44 Z2152 44),Z5818,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6450,Z2997,Z2997⟩⟩,⟨⟨Z706,(R Z4114 u76 76),Z7196,Z706⟩,⟨Z1497,(R (R Z5086 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2342,Z6034,Z2342,Z2342⟩,⟨Z3212,Z6600,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z113,Z3451,Z6792,Z113⟩,⟨Z935,Z4466,(R Z7520 u88 88),Z935⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5356 u22 22) u86 86),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2537 113),Z6175,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3651,Z6916,(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4749 u76 76),Z7676,(R Z1179 u88 88)⟩,⟨(R u36 Z2031 36),(R (R Z5555 u90 90) u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2824 63),Z6342,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3874,(R Z7087 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1395,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1395,Z1395⟩,⟨(R Z2184 u108 108),Z5859,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6492,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z723,Z4172,Z7221,Z723⟩,⟨Z1542,Z5167,Z1542,Z1542⟩,⟨Z2360,Z6063,Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z6647,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3262 127),Z6718,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z4266 u22 22) u86 86),Z7281,(R u79 Z754 79)⟩,⟨Z1629,(R (R Z5206 u22 22) u86 86),Z1629,Z1629⟩,⟨(R Z2395 u102 102),Z6100,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3508,Z6819,(R Z190 u100 100)⟩,⟨Z973,(R Z4594 u102 102),(R Z7551 u88 88),Z973⟩,⟨(R Z1920 u102 102),(R (R Z5396 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2577 113),Z6211,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z386,Z3729,Z6975,Z386⟩,⟨(R Z1285 u90 90),Z4852,Z7758,(R Z1285 u90 90)⟩,⟨Z2109,(R Z5719 u102 102),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z6386 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z620 15),Z4024,Z7127,(R u15 Z620 15)⟩,⟨Z1425,(R (R Z5022 u76 76) u102 102),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5980,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u116 Z3115 116),Z6539,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u120 Z3299 120) 127),Z6740,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R (R Z4308 u22 22) u86 86),Z7332,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5315 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2465 44),Z6123,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,Z6847,(R u65 Z237 65)⟩,⟨(R u116 Z1016 116),Z4648,Z7591,(R u116 Z1016 116)⟩,⟨Z1938,(R Z5420 u90 90),Z1938,Z1938⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6254,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,Z7009,(R u65 Z434 65)⟩,⟨Z1302,Z4885,Z1302,Z1302⟩,⟨(R u44 Z2140 44),(R Z5800 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2978,Z6418,Z2978,Z2978⟩⟩,⟨⟨Z688,(R Z4076 u76 76),Z7168,Z688⟩,⟨Z1478,(R Z5047 u76 76),Z1478,Z1478⟩,⟨(R u44 Z2265 44),Z6007,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3177,Z6571,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z6763,(R u65 Z65 65)⟩,⟨(R Z886 u22 22),(R Z4390 u90 90),(R Z7497 u88 88),(R Z886 u22 22)⟩,⟨(R u36 Z1773 36),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3618,Z6890,(R (R Z298 u86 86) u102 102)⟩,⟨Z1132,Z4708,Z7635,Z1132⟩,⟨Z2009,(R Z5528 u90 90),Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6304,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z481,Z3830,Z7052,Z481⟩,⟨Z1371,(R Z4931 u76 76),Z1371,Z1371⟩,⟨Z2156,Z5824,Z2156,Z2156⟩,⟨Z3008,Z6456,Z3008,Z3008⟩⟩,⟨⟨Z711,(R (R Z4126 u22 22) u86 86),(R Z7205 u88 88),Z711⟩,⟨Z1503,(R Z5103 u90 90),Z1503,Z1503⟩,⟨Z2347,Z6039,Z2347,Z2347⟩,⟨Z3216,Z6614,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z6796 u88 88),(R u65 Z118 65)⟩,⟨Z939,(R Z4518 u102 102),(R Z7524 u88 88),Z939⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5366 u22 22) u86 86),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2541,Z6184,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z343 79),Z3666,(R Z6932 u88 88),(R u79 Z343 79)⟩,⟨Z1188,Z4780,Z7691,Z1188⟩,⟨(R u36 Z2037 36),(R Z5571 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6352 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3880,Z7095,(R u15 Z518 15)⟩,⟨Z1399,(R (R Z4967 u76 76) u90 90),Z1399,Z1399⟩,⟨(R Z2188 u108 108),Z5915,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),Z6499,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4186,Z7234,(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),Z5174,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2366,Z6070,Z2366,Z2366⟩,⟨(R u63 Z3242 63),Z6659,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),Z6724,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7296,(R u15 Z759 15)⟩,⟨Z1645,(R Z5222 u90 90),Z1645,Z1645⟩,⟨(R Z2399 u102 102),Z6106,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z194,Z3524,Z6823,Z194⟩,⟨Z981,(R Z4602 u102 102),(R Z7566 u88 88),Z981⟩,⟨Z1926,(R (R Z5401 u22 22) u86 86),Z1926,Z1926⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6220,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z397,Z3737,Z6983,Z397⟩,⟨Z1290,(R Z4868 u102 102),Z7775,Z1290⟩,⟨Z2115,Z5727,Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R Z6398 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4036,Z7133,(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5027 u76 76) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5986,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3128 63),Z6546,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z6748,(R u1 Z37 1)⟩,⟨(R Z810 u76 76),Z4340,Z7412,(R Z810 u76 76)⟩,⟨(R u36 Z1723 36),(R (R Z5320 u22 22) u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2501 u108 108),Z6130,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z256,Z3572,Z6855,Z256⟩,⟨(R Z1045 u22 22),Z4660,Z7601,(R Z1045 u22 22)⟩,⟨Z1942,(R Z5509 u90 90),Z1942,Z1942⟩,⟨Z2700,Z6270,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7018,(R u65 Z446 65)⟩,⟨Z1306,Z4892,Z1306,Z1306⟩,⟨Z2144,(R Z5805 u102 102),Z2144,Z2144⟩,⟨Z2984,Z6426,Z2984,Z2984⟩⟩,⟨⟨Z694,(R Z4090 u76 76),Z7176,Z694⟩,⟨Z1482,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1482,Z1482⟩,⟨Z2317,Z6023,Z2317,Z2317⟩,⟨Z3196,Z6579,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z6769,(R u65 Z69 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4418 u90 90),(R Z7503 u88 88),(R (R Z912 u86 86) u90 90)⟩,⟨Z1808,(R (R Z5340 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,(R Z6903 u88 88),(R u15 Z309 15)⟩,⟨Z1142,Z4732,Z7644,Z1142⟩,⟨Z2019,(R Z5536 u90 90),Z2019,Z2019⟩,⟨(R (R Z2776 u22 22) u56 56),Z6315,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z485,Z3849,Z7067,Z485⟩,⟨Z1383,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1383,Z1383⟩,⟨Z2170,Z5837,Z2170,Z2170⟩,⟨(R Z3015 u90 90),Z6467,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z715,Z4140,(R Z7213 u88 88),Z715⟩,⟨Z1510,Z5127,Z1510,Z1510⟩,⟨Z2351,Z6052,Z2351,Z2351⟩,⟨Z3221,Z6623,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R Z6800 u88 88),(R u65 Z129 65)⟩,⟨Z950,Z4528,(R Z7532 u88 88),Z950⟩,⟨Z1871,(R (R Z5372 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2549 49),Z6192,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z353,Z3680,(R Z6950 u88 88),Z353⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z4787 u22 22) u86 86),Z7733,(R (R Z1205 u22 22) u56 56)⟩,⟨Z2045,Z5606,Z2045,Z2045⟩,⟨(R u127 Z2849 127),(R Z6359 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,Z7100,(R u79 Z551 79)⟩,⟨Z1404,(R (R Z4973 u76 76) u90 90),Z1404,Z1404⟩,⟨Z2230,Z5957,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6507,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4194,Z7248,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2370,Z6075,Z2370,Z2370⟩,⟨(R u127 Z3250 127),Z6694,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3291 127),Z6732,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R (R Z4286 u22 22) u86 86),(R Z7310 u88 88),(R u15 Z763 15)⟩,⟨(R Z1656 u88 88),Z5292,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3545,Z6829,(R u1 Z211 1)⟩,⟨(R Z995 u52 52),(R Z4616 u102 102),Z7572,(R Z995 u52 52)⟩,⟨Z1930,(R (R Z5407 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u113 Z2633 113),Z6231,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3742,Z6992,(R Z403 u88 88)⟩,⟨Z1294,Z4876,Z7813,Z1294⟩,⟨Z2131,(R Z5790 u102 102),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4054 u76 76),Z7144,(R u79 Z657 79)⟩,⟨(R Z1445 u76 76),(R Z5034 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 Z2255 44),Z5992,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,Z6752,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4356,Z7436,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5326 u22 22) u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2505 u108 108),Z6135,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z272 u22 22),Z3582,Z6868,(R Z272 u22 22)⟩,⟨Z1064,Z4678,Z7608,Z1064⟩,⟨Z1977,(R Z5516 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6280,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,Z7033,(R u65 Z452 65)⟩,⟨Z1341,Z4899,Z1341,Z1341⟩,⟨(R u44 Z2148 44),(R Z5810 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2990,Z6436,Z2990,Z2990⟩⟩,⟨⟨Z702,(R Z4100 u76 76),Z7184,Z702⟩,⟨Z1493,(R (R Z5081 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨Z3208,Z6594,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3418,(R Z6779 u88 88),Z88⟩,⟨Z922,Z4444,(R Z7512 u88 88),Z922⟩,⟨(R Z1814 u100 100),(R (R Z5348 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2533 113),Z6168,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3642,Z6908,(R u15 Z318 15)⟩,⟨Z1171,(R Z4740 u76 76),Z7651,Z1171⟩,⟨Z2027,(R (R Z5551 u90 90) u102 102),Z2027,Z2027⟩,⟨(R u120 Z2781 120),Z6327,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z507 u76 76),Z3864,(R Z7082 u88 88),(R Z507 u76 76)⟩,⟨Z1390,(R (R (R Z4945 u22 22) u76 76) u86 86),Z1390,Z1390⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u63 Z3023 63),Z6486,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z719,Z4158,Z7217,Z719⟩,⟨Z1519,(R Z5161 u102 102),Z1519,Z1519⟩,⟨Z2356,Z6058,Z2356,Z2356⟩,⟨Z3225,Z6628,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3488,Z6806,(R u36 Z159 36)⟩,⟨Z964,Z4538,(R Z7538 u88 88),Z964⟩,⟨Z1894,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6199,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z367,Z3688,(R Z6957 u88 88),Z367⟩,⟨Z1236,(R (R Z4792 u22 22) u86 86),Z7741,Z1236⟩,⟨(R u120 Z2066 120),Z5639,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2888 120),(R Z6364 u88 88),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3982,Z7116,(R Z562 u76 76)⟩,⟨Z1408,(R (R Z4978 u76 76) u90 90),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z5962,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6519,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4232,Z7255,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5195 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2378,Z6086,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6699,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),Z6713,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4260 u22 22) u86 86) u90 90),Z7270,(R u79 Z751 79)⟩,⟨Z1617,(R (R Z5201 u22 22) u86 86),Z1617,Z1617⟩,⟨Z2387,Z6096,Z2387,Z2387⟩⟩,⟨⟨Z179,Z3496,Z6814,Z179⟩,⟨Z970,Z4552,(R Z7546 u88 88),Z970⟩,⟨Z1913,(R (R Z5392 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2574 113),Z6207,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z378,Z3704,Z6972,Z378⟩,⟨Z1274,(R (R Z4798 u22 22) u86 86),Z7750,Z1274⟩,⟨Z2105,Z5694,Z2105,Z2105⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6375 u88 88),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4000,Z7121,(R u44 Z581 44)⟩,⟨Z1413,(R Z5006 u76 76),Z1413,Z1413⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5975 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u116 Z3108 116),Z6535,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3296 127),Z6737,(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R (R Z4298 u22 22) u86 86),Z7322,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5308,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3551,Z6840,(R u65 Z227 65)⟩,⟨(R u116 Z1006 116),Z4634,Z7588,(R u116 Z1006 116)⟩,⟨Z1935,(R (R Z5417 u22 22) u86 86),Z1935,Z1935⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6246,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,Z7000,(R u1 Z415 1)⟩,⟨Z1299,Z4882,Z1299,Z1299⟩,⟨(R u44 Z2137 44),(R Z5796 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨Z677,(R (R Z4068 u76 76) u90 90),Z7157,Z677⟩,⟨Z1465,(R Z5040 u76 76),Z1465,Z1465⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6003,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3165 127),Z6566,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z6757,(R u65 Z62 65)⟩,⟨Z864,(R Z4380 u90 90),(R Z7490 u88 88),Z864⟩,⟨(R u36 Z1770 36),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2515 49),Z6143,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3614,(R Z6887 u88 88),(R Z295 u102 102)⟩,⟨Z1075,Z4694,Z7622,Z1075⟩,⟨Z2004,(R (R Z5523 u90 90) u102 102),Z2004,Z2004⟩,⟨(R u113 Z2739 113),(R Z6294 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z471,Z3816,Z7043,Z471⟩,⟨Z1366,(R (R Z4923 u76 76) u90 90),Z1366,Z1366⟩,⟨Z2153,Z5819,Z2153,Z2153⟩,⟨Z3002,Z6452,Z3002,Z3002⟩⟩,⟨⟨Z707,(R Z4116 u76 76),(R Z7202 u88 88),Z707⟩,⟨Z1499,(R (R Z5087 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2343,Z6035,Z2343,Z2343⟩,⟨Z3213,Z6603,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z6793 u88 88),(R u65 Z115 65)⟩,⟨Z936,Z4470,(R Z7521 u88 88),Z936⟩,⟨(R u36 Z1822 36),(R (R Z5359 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2538 113),(R Z6178 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3661,(R Z6918 u88 88),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R (R Z4752 u22 22) u86 86),Z7683,(R Z1180 u88 88)⟩,⟨Z2032,(R Z5562 u90 90),Z2032,Z2032⟩,⟨(R u63 Z2826 63),Z6346,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z3875,(R Z7088 u88 88),Z512⟩,⟨Z1396,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z5864,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),Z6494,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4174,Z7226,(R u15 Z726 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5168,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2362,Z6064,Z2362,Z2362⟩,⟨(R u63 Z3235 63),Z6650,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3263 127),Z6719,(R u1 Z15 1)⟩,⟨(R u79 Z755 79),(R (R Z4268 u22 22) u86 86),Z7282,(R u79 Z755 79)⟩,⟨Z1630,(R (R Z5207 u22 22) u86 86),Z1630,Z1630⟩,⟨(R Z2396 u102 102),Z6102,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3517,Z6820,(R (R Z191 u76 76) u100 100)⟩,⟨Z975,(R Z4596 u102 102),(R Z7556 u88 88),Z975⟩,⟨(R Z1922 u102 102),(R (R Z5397 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2594,Z6212,Z2594,Z2594⟩⟩,⟨⟨Z390,Z3730,Z6978,Z390⟩,⟨(R Z1286 u90 90),Z4853,Z7764,(R Z1286 u90 90)⟩,⟨Z2110,(R Z5720 u102 102),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6387 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4028,Z7128,(R u15 Z621 15)⟩,⟨Z1427,(R (R Z5023 u76 76) u102 102),Z1427,Z1427⟩,⟨(R u44 Z2248 44),Z5982,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3120 u108 108),Z6540,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3300 127),Z6741,(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R (R Z4310 u22 22) u86 86),Z7345,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5316 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6124,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z238 65),Z3560,Z6848,(R u65 Z238 65)⟩,⟨(R Z1017 u88 88),Z4652,Z7593,(R Z1017 u88 88)⟩,⟨Z1939,(R Z5424 u90 90),Z1939,Z1939⟩,⟨(R u116 Z2688 116),Z6255,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,Z7012,(R u65 Z437 65)⟩,⟨Z1303,Z4888,Z1303,Z1303⟩,⟨Z2141,(R Z5801 u102 102),Z2141,Z2141⟩,⟨Z2980,Z6422,Z2980,Z2980⟩⟩,⟨⟨Z689,(R Z4080 u76 76),Z7169,Z689⟩,⟨Z1479,(R Z5052 u76 76),Z1479,Z1479⟩,⟨Z2295,Z6015,Z2295,Z2295⟩,⟨Z3188,Z6572,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z6765 u88 88),(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R Z4396 u90 90),(R Z7500 u88 88),(R Z887 u22 22)⟩,⟨Z1784,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2526 113),Z6148,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3619,Z6892,(R (R Z299 u86 86) u102 102)⟩,⟨Z1135,Z4714,Z7639,Z1135⟩,⟨Z2010,(R Z5531 u90 90),Z2010,Z2010⟩,⟨Z2750,Z6306,Z2750,Z2750⟩⟩,⟨⟨Z482,Z3842,(R Z7054 u88 88),Z482⟩,⟨Z1375,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1375,Z1375⟩,⟨Z2167,Z5828,Z2167,Z2167⟩,⟨Z3012,Z6459,Z3012,Z3012⟩⟩,⟨⟨Z712,(R (R Z4128 u22 22) u86 86),(R Z7206 u88 88),Z712⟩,⟨Z1504,(R Z5104 u90 90),Z1504,Z1504⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3217,Z6615,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R Z6797 u88 88),(R u65 Z126 65)⟩,⟨Z940,(R Z4520 u102 102),(R Z7527 u88 88),Z940⟩,⟨(R u36 Z1831 36),(R (R Z5367 u22 22) u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2546 49),Z6186,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3668,(R Z6947 u88 88),(R u79 Z344 79)⟩,⟨Z1190,(R (R Z4784 u22 22) u86 86),Z7697,Z1190⟩,⟨Z2039,(R Z5573 u90 90),Z2039,Z2039⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6354 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3881,Z7097,(R u15 Z519 15)⟩,⟨Z1400,(R (R Z4968 u76 76) u90 90),Z1400,Z1400⟩,⟨Z2189,Z5947,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6500,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4188,Z7236,(R u15 Z735 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5179,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2367,Z6071,Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6660,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3270 63),Z6729,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7307 u88 88),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),(R Z5224 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2400 u102 102),Z6107,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3525,Z6825,(R u1 Z200 1)⟩,⟨Z982,(R Z4604 u102 102),Z7567,Z982⟩,⟨Z1927,(R (R Z5402 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6226,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z400 u88 88),Z3738,Z6984,(R Z400 u88 88)⟩,⟨Z1291,(R Z4869 u102 102),Z7796,Z1291⟩,⟨Z2121,Z5730,Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R Z6399 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4042,Z7135,(R u79 Z646 79)⟩,⟨(R Z1442 u90 90),(R (R Z5028 u76 76) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 Z2252 44),Z5988,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),Z6547,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z6749,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4348,Z7413,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,(R (R Z5322 u22 22) u86 86),Z1737,Z1737⟩,⟨(R Z2502 u108 108),Z6131,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z262,Z3574,Z6861,Z262⟩,⟨(R Z1046 u22 22),Z4668,Z7604,(R Z1046 u22 22)⟩,⟨Z1943,(R Z5510 u90 90),Z1943,Z1943⟩,⟨(R u49 Z2706 49),Z6271,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,Z7020,(R u65 Z447 65)⟩,⟨Z1307,Z4894,Z1307,Z1307⟩,⟨Z2145,(R Z5806 u102 102),Z2145,Z2145⟩,⟨Z2986,Z6428,Z2986,Z2986⟩⟩,⟨⟨Z695,(R Z4092 u76 76),Z7177,Z695⟩,⟨Z1483,(R (R Z5077 u22 22) u86 86),Z1483,Z1483⟩,⟨Z2319,Z6025,Z2319,Z2319⟩,⟨Z3197,Z6580,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z6772,(R u65 Z70 65)⟩,⟨(R Z914 u90 90),(R Z4420 u90 90),(R Z7505 u88 88),(R Z914 u90 90)⟩,⟨Z1809,(R (R Z5341 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2530 113),Z6162,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3637,Z6904,(R u15 Z314 15)⟩,⟨Z1154,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7646,Z1154⟩,⟨Z2022,(R Z5538 u90 90),Z2022,Z2022⟩,⟨(R (R Z2777 u22 22) u56 56),Z6316,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨Z492,Z3854,Z7071,Z492⟩,⟨Z1387,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1387,Z1387⟩,⟨Z2171,Z5838,Z2171,Z2171⟩,⟨(R Z3016 u90 90),Z6470,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z716,Z4146,(R Z7214 u88 88),Z716⟩,⟨Z1512,Z5137,Z1512,Z1512⟩,⟨Z2352,Z6054,Z2352,Z2352⟩,⟨Z3222,Z6624,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z6802 u88 88),(R u65 Z130 65)⟩,⟨Z960,Z4530,(R Z7533 u88 88),Z960⟩,⟨Z1873,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1873,Z1873⟩,⟨(R u49 Z2550 49),Z6194,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z356,Z3682,(R Z6951 u88 88),Z356⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R Z4788 u22 22) u86 86),Z7734,(R (R Z1206 u22 22) u56 56)⟩,⟨(R u36 Z2048 36),Z5607,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2850 127),(R Z6360 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,Z7101,(R u79 Z555 79)⟩,⟨Z1405,(R (R Z4974 u76 76) u90 90),Z1405,Z1405⟩,⟨Z2231,Z5958,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6510,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4198 u90 90),Z7249,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2371,Z6076,Z2371,Z2371⟩,⟨(R u127 Z3251 127),Z6695,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u120 Z3292 120) 127),Z6733,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R (R Z4290 u22 22) u86 86),(R Z7313 u88 88),(R u15 Z764 15)⟩,⟨(R Z1657 u88 88),Z5294,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3546,Z6830,(R u1 Z213 1)⟩,⟨Z999,(R Z4618 u102 102),Z7576,Z999⟩,⟨Z1931,(R (R Z5408 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u113 Z2634 113),Z6232,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3745,Z6993,(R Z404 u88 88)⟩,⟨Z1295,Z4877,Z7817,Z1295⟩,⟨Z2133,(R Z5791 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2953 113),Z6408,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7146,(R u79 Z660 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5035 u76 76),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5994,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3154 127),Z6556,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z6753,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4364,Z7443,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5327 u22 22) u86 86) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3589,Z6873,(R Z273 u22 22)⟩,⟨(R Z1070 u86 86),Z4680,Z7611,(R Z1070 u86 86)⟩,⟨Z1978,(R Z5517 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2731 113),Z6286,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z455,Z3774,Z7036,Z455⟩,⟨Z1343,Z4900,Z1343,Z1343⟩,⟨(R u44 Z2149 44),(R Z5812 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2991,Z6442,Z2991,Z2991⟩⟩,⟨⟨Z703,(R Z4104 u76 76),Z7189,Z703⟩,⟨Z1494,(R (R Z5082 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3209,Z6595,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3420,Z6781,(R u1 Z91 1)⟩,⟨Z926,Z4448,(R Z7514 u88 88),Z926⟩,⟨(R Z1815 u100 100),(R (R Z5350 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2534 113),Z6170,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3644,Z6909,(R u15 Z320 15)⟩,⟨Z1174,(R Z4745 u76 76),Z7652,Z1174⟩,⟨Z2028,(R (R Z5552 u90 90) u102 102),Z2028,Z2028⟩,⟨(R u120 Z2790 120),Z6334,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3866,(R Z7083 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1392,Z1392⟩,⟨Z2181,Z5848,Z2181,Z2181⟩,⟨(R u63 Z3024 63),Z6487,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z720,Z4160,Z7218,Z720⟩,⟨Z1529,(R Z5164 u102 102),Z1529,Z1529⟩,⟨Z2357,Z6059,Z2357,Z2357⟩,⟨Z3227,Z6631,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3489,Z6807,(R u36 Z160 36)⟩,⟨Z965,Z4540,(R Z7539 u88 88),Z965⟩,⟨Z1896,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1896,Z1896⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6200,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z369,Z3697,Z6959,Z369⟩,⟨Z1247,(R (R Z4793 u22 22) u86 86),Z7742,Z1247⟩,⟨(R u120 Z2076 120),Z5643,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u116 Z2891 116) 120),(R Z6367 u88 88),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z567,(R (R Z3986 u22 22) u86 86),Z7117,Z567⟩,⟨Z1409,(R Z4980 u76 76),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z5963,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u52 52),Z6526,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z747 79),Z4248,Z7256,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5196 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2380,Z6087,Z2380,Z2380⟩,⟨(R u127 Z3255 127),Z6700,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3260 127),Z6714,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R Z4262 u22 22) u86 86),Z7271,(R u79 Z752 79)⟩,⟨Z1627,(R (R Z5203 u22 22) u86 86),Z1627,Z1627⟩,⟨Z2390,Z6098,Z2390,Z2390⟩⟩,⟨⟨(R Z188 u76 76),Z3498,Z6816,(R Z188 u76 76)⟩,⟨Z971,(R Z4590 u102 102),(R Z7548 u88 88),Z971⟩,⟨(R Z1918 u102 102),(R (R Z5393 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2575 113),Z6208,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z380,Z3706,Z6973,Z380⟩,⟨(R Z1282 u90 90),Z4827,Z7752,(R Z1282 u90 90)⟩,⟨Z2107,Z5704,Z2107,Z2107⟩,⟨(R u120 (R Z2909 u88 88) 120),(R Z6378 u88 88),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4018,Z7122,(R u44 Z585 44)⟩,⟨Z1414,(R Z5008 u76 76),Z1414,Z1414⟩,⟨(R u44 Z2245 44),(R Z5976 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3110,Z6536,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3297 127),Z6738,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4300 u22 22) u86 86),Z7324,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3553,Z6841,(R u65 Z232 65)⟩,⟨(R u116 Z1011 116),Z4636,Z7589,(R u116 Z1011 116)⟩,⟨Z1936,(R Z5418 u90 90),Z1936,Z1936⟩,⟨(R u116 Z2682 116),Z6248,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3758,Z7001,(R u1 Z424 1)⟩,⟨Z1300,Z4883,Z1300,Z1300⟩,⟨(R u44 Z2138 44),(R Z5797 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2972,Z6415,Z2972,Z2972⟩⟩,⟨⟨Z682,(R Z4070 u76 76),Z7159,Z682⟩,⟨Z1470,(R Z5043 u76 76),Z1470,Z1470⟩,⟨(R u44 Z2261 44),Z6004,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3166 127),Z6567,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z6760,(R u65 Z63 65)⟩,⟨Z879,(R (R Z4386 u90 90) u102 102),(R Z7491 u88 88),Z879⟩,⟨(R u36 Z1771 36),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2518 49),Z6144,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3615,Z6888,(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,Z4696,Z7629,Z1129⟩,⟨Z2006,(R Z5525 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6298,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z472,Z3817,Z7044,Z472⟩,⟨Z1369,(R Z4924 u76 76),Z1369,Z1369⟩,⟨Z2154,Z5822,Z2154,Z2154⟩,⟨Z3003,Z6454,Z3003,Z3003⟩⟩,⟨⟨Z708,(R Z4120 u76 76),(R Z7203 u88 88),Z708⟩,⟨Z1500,(R Z5088 u90 90),Z1500,Z1500⟩,⟨Z2344,Z6036,Z2344,Z2344⟩,⟨Z3214,Z6604,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z6794 u88 88),(R u65 Z116 65)⟩,⟨Z937,Z4500,(R Z7522 u88 88),Z937⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5362 u22 22) u86 86),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2539 113),(R Z6180 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3663,Z6919,(R u79 Z340 79)⟩,⟨Z1181,(R (R Z4768 u22 22) u86 86),Z7688,Z1181⟩,⟨Z2034,(R Z5567 u90 90),Z2034,Z2034⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6348,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3878,(R Z7091 u88 88),(R u15 Z513 15)⟩,⟨Z1397,(R Z4953 u76 76),Z1397,Z1397⟩,⟨(R Z2186 u108 108),Z5865,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),Z6495,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4176,Z7227,(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5170,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2363,Z6067,Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z6651,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),Z6721,(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R (R Z4270 u22 22) u86 86),Z7288,(R u79 Z757 79)⟩,⟨Z1631,Z5215,Z1631,Z1631⟩,⟨Z2397,Z6103,Z2397,Z2397⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3519,Z6821,(R (R Z192 u76 76) u100 100)⟩,⟨Z976,(R Z4597 u102 102),(R Z7562 u88 88),Z976⟩,⟨Z1923,(R (R Z5398 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u49 Z2610 49),Z6218,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z392,Z3733,Z6980,Z392⟩,⟨Z1287,Z4855,Z7765,Z1287⟩,⟨Z2112,(R Z5721 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2929 49),(R Z6388 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4030,Z7129,(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5024 u76 76) u102 102),Z1429,Z1429⟩,⟨(R u44 Z2249 44),Z5983,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3124,Z6543,Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z6746,Z35⟩,⟨(R u79 Z793 79),(R (R Z4312 u22 22) u86 86),Z7352,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2494,Z6126,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z239 65),Z3561,Z6849,(R u65 Z239 65)⟩,⟨Z1037,Z4656,Z7596,Z1037⟩,⟨Z1940,(R Z5430 u90 90),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6258,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7014,(R u65 Z440 65)⟩,⟨Z1304,Z4889,Z1304,Z1304⟩,⟨Z2142,(R Z5802 u102 102),Z2142,Z2142⟩,⟨Z2981,Z6423,Z2981,Z2981⟩⟩,⟨⟨Z690,(R (R Z4086 u76 76) u102 102),Z7172,Z690⟩,⟨Z1480,(R (R Z5057 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2300,Z6016,Z2300,Z2300⟩,⟨Z3194,Z6575,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,Z6766,(R u65 Z67 65)⟩,⟨Z888,(R Z4400 u90 90),(R Z7501 u88 88),Z888⟩,⟨Z1785,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1785,Z1785⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z300,Z3620,Z6895,Z300⟩,⟨Z1136,Z4716,Z7642,Z1136⟩,⟨Z2015,(R (R Z5533 u90 90) u102 102),Z2015,Z2015⟩,⟨Z2753,Z6310,Z2753,Z2753⟩⟩,⟨⟨Z483,Z3847,Z7055,Z483⟩,⟨Z1376,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z1376,Z1376⟩,⟨Z2168,Z5830,Z2168,Z2168⟩,⟨(R Z3013 u90 90),Z6460,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z713,(R Z4134 u90 90),(R Z7208 u88 88),Z713⟩,⟨Z1506,(R Z5108 u90 90),Z1506,Z1506⟩,⟨Z2349,(R Z6046 u88 88),Z2349,Z2349⟩,⟨Z3219,Z6616,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R Z6798 u88 88),(R u65 Z127 65)⟩,⟨Z948,Z4522,(R Z7529 u88 88),Z948⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5369 u22 22) u86 86),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2547 49),Z6188,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3670,(R Z6948 u88 88),(R u79 Z346 79)⟩,⟨Z1199,(R (R (R Z4785 u22 22) u86 86) u90 90),Z7698,Z1199⟩,⟨(R u36 Z2041 36),(R Z5577 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2846 127),(R Z6356 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3882,Z7098,(R u15 Z530 15)⟩,⟨Z1401,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1401,Z1401⟩,⟨(R u44 Z2191 44),Z5951,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),Z6502,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4190 u22 22) u86 86),Z7237,(R u15 Z739 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5183,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2368,Z6072,Z2368,Z2368⟩,⟨(R u127 Z3248 127),Z6667,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3271 63),Z6730,(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R (R Z4282 u22 22) u86 86),(R Z7308 u88 88),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5228 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z201 1),Z3536,Z6827,(R u1 Z201 1)⟩,⟨Z984,(R Z4606 u102 102),Z7568,Z984⟩,⟨Z1928,(R (R Z5404 u22 22) u86 86),Z1928,Z1928⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6227,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z401,Z3739,Z6985,Z401⟩,⟨Z1292,(R Z4872 u102 102),Z7801,Z1292⟩,⟨Z2122,Z5743,Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6402,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4044,Z7136,(R u79 Z647 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5029 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5990,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3151 127),Z6548,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R Z6750 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4352,Z7422,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1758,(R (R Z5323 u22 22) u86 86),Z1758,Z1758⟩,⟨(R Z2503 u108 108),Z6132,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z270 u22 22),Z3575,Z6862,(R Z270 u22 22)⟩,⟨(R Z1048 u22 22),Z4672,Z7605,(R Z1048 u22 22)⟩,⟨Z1944,(R Z5514 u90 90),Z1944,Z1944⟩,⟨(R u49 Z2707 49),Z6278,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3769,Z7026,(R u65 Z449 65)⟩,⟨Z1308,Z4896,Z1308,Z1308⟩,⟨Z2146,(R Z5807 u102 102),Z2146,Z2146⟩,⟨Z2988,Z6434,Z2988,Z2988⟩⟩,⟨⟨Z696,(R Z4096 u76 76),Z7178,Z696⟩,⟨Z1491,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨Z3200,Z6587,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z6775,(R u65 Z71 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4426,(R Z7510 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1812 u100 100),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2531 113),Z6163,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3639,Z6905,(R u15 Z315 15)⟩,⟨Z1167,(R (R Z4737 u76 76) u90 90),Z7648,Z1167⟩,⟨Z2024,(R Z5540 u90 90),Z2024,Z2024⟩,⟨(R Z2778 u22 22),Z6318,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z503,Z3858,Z7073,Z503⟩,⟨Z1388,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z1388,Z1388⟩,⟨Z2172,Z5839,Z2172,Z2172⟩,⟨(R Z3017 u90 90),Z6471,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z717,Z4148,Z7215,Z717⟩,⟨Z1513,Z5147,Z1513,Z1513⟩,⟨Z2353,Z6055,Z2353,Z2353⟩,⟨Z3223,Z6626,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R Z6804 u88 88),Z141⟩,⟨Z961,Z4532,(R Z7535 u88 88),Z961⟩,⟨Z1892,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1892,Z1892⟩,⟨(R u49 Z2551 49),Z6195,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z365,Z3684,(R Z6952 u88 88),Z365⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R (R Z4790 u22 22) u86 86) u102 102),Z7739,(R (R Z1208 u22 22) u56 56)⟩,⟨(R u120 Z2064 120),(R Z5621 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z2852 127),(R Z6362 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3974 u76 76),Z7107,(R u79 Z556 79)⟩,⟨Z1406,(R (R Z4975 u76 76) u90 90),Z1406,Z1406⟩,⟨Z2235,Z5959,Z2235,Z2235⟩,⟨Z3068,Z6512,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z744 79),Z4202,Z7251,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5193 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2375,Z6078,Z2375,Z2375⟩,⟨(R u127 Z3252 127),Z6696,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3293 127),(R Z6734 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R (R Z4292 u22 22) u86 86),(R Z7316 u88 88),(R u15 Z765 15)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6115 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3547,Z6832,(R u65 Z221 65)⟩,⟨(R u116 Z1000 116),Z4622,Z7577,(R u116 Z1000 116)⟩,⟨Z1932,(R (R Z5411 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u113 Z2635 113),Z6234,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3746,Z6994,(R Z405 u88 88)⟩,⟨Z1296,Z4878,Z7828,Z1296⟩,⟨Z2134,(R Z5792 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z669,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7148,Z669⟩,⟨Z1447,(R Z5036 u76 76),Z1447,Z1447⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5995,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3162 127),Z6562,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3342,Z6754,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4368,Z7460,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2510 49),Z6138,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z275,Z3591,Z6880,Z275⟩,⟨(R Z1071 u86 86),Z4688,Z7612,(R Z1071 u86 86)⟩,⟨Z1999,(R Z5519 u90 90),Z1999,Z1999⟩,⟨(R u113 Z2732 113),Z6287,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z459,Z3810,(R Z7039 u88 88),Z459⟩,⟨Z1355,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R Z5813 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2992,Z6446,Z2992,Z2992⟩⟩,⟨⟨Z704,(R Z4106 u76 76),Z7191,Z704⟩,⟨Z1495,(R (R Z5083 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2338,Z6031,Z2338,Z2338⟩,⟨Z3210,Z6596,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z6784,(R u1 Z92 1)⟩,⟨Z927,Z4456,(R Z7515 u88 88),Z927⟩,⟨Z1817,(R (R Z5352 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z6172,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3647,Z6911,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4746 u76 76),Z7663,(R Z1176 u88 88)⟩,⟨Z2029,(R (R Z5553 u90 90) u102 102),Z2029,Z2029⟩,⟨(R (R Z2804 u86 86) u102 102),Z6335,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3868,(R Z7084 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1393,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1393,Z1393⟩,⟨Z2182,Z5853,Z2182,Z2182⟩,⟨(R u63 Z3025 63),Z6488,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z721,Z4164,Z7219,Z721⟩,⟨Z1530,Z5165,Z1530,Z1530⟩,⟨Z2358,Z6060,Z2358,Z2358⟩,⟨Z3228,Z6639,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3491,Z6808,(R u36 Z161 36)⟩,⟨Z966,Z4546,(R Z7542 u88 88),Z966⟩,⟨Z1897,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1897,Z1897⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6202,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z372,Z3699,Z6960,Z372⟩,⟨Z1248,(R (R Z4794 u22 22) u86 86),Z7744,Z1248⟩,⟨(R (R Z2078 u100 100) u102 102),Z5649,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z6370 u88 88),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z3988 u22 22) u86 86),Z7118,(R u44 Z569 44)⟩,⟨Z1410,(R Z4987 u76 76),Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z5964,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3099 116),Z6530,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z748 79),Z4250,Z7257,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5197 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2381,Z6088,Z2381,Z2381⟩,⟨(R u127 Z3256 127),Z6710,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3261 127),(R Z6717 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4264 u22 22) u86 86),Z7277,(R u79 Z753 79)⟩,⟨Z1628,(R (R Z5204 u22 22) u86 86),Z1628,Z1628⟩,⟨Z2393,Z6099,Z2393,Z2393⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3500,Z6817,(R (R Z189 u76 76) u100 100)⟩,⟨Z972,(R Z4592 u102 102),(R Z7550 u88 88),Z972⟩,⟨(R Z1919 u102 102),(R (R Z5395 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2576 113),Z6210,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z383,Z3726,Z6974,Z383⟩,⟨(R Z1283 u90 90),Z4836,Z7755,(R Z1283 u90 90)⟩,⟨Z2108,(R Z5718 u102 102),Z2108,Z2108⟩,⟨Z2912,(R Z6379 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z586,Z4022,Z7126,Z586⟩,⟨Z1420,(R Z5010 u76 76),Z1420,Z1420⟩,⟨(R u44 Z2246 44),Z5979,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u116 Z3112 116),Z6538,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u120 Z3298 120) 127),Z6739,(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R (R Z4306 u22 22) u86 86),Z7331,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5314 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z6122,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z233 65),Z3555,Z6846,(R u65 Z233 65)⟩,⟨(R u116 Z1012 116),Z4644,Z7590,(R u116 Z1012 116)⟩,⟨Z1937,(R Z5419 u90 90),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6250,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3759,Z7008,(R u1 Z426 1)⟩,⟨Z1301,Z4884,Z1301,Z1301⟩,⟨(R u44 Z2139 44),(R Z5798 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6416,Z2977,Z2977⟩⟩,⟨⟨Z683,(R Z4072 u76 76),Z7162,Z683⟩,⟨Z1471,(R Z5045 u76 76),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6006,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3175,Z6568,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z6762,(R u65 Z64 65)⟩,⟨(R Z885 u22 22),(R (R Z4388 u90 90) u102 102),(R Z7494 u88 88),(R Z885 u22 22)⟩,⟨(R u36 Z1772 36),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3617,Z6889,(R (R Z297 u86 86) u102 102)⟩,⟨Z1130,Z4704,Z7632,Z1130⟩,⟨Z2007,(R Z5526 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z6302,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z478,Z3823,Z7046,Z478⟩,⟨Z1370,(R Z4930 u76 76),Z1370,Z1370⟩,⟨Z2155,Z5823,Z2155,Z2155⟩,⟨Z3005,Z6455,Z3005,Z3005⟩⟩,⟨⟨Z710,Z4124,(R Z7204 u88 88),Z710⟩,⟨Z1501,(R Z5102 u90 90),Z1501,Z1501⟩,⟨Z2345,Z6038,Z2345,Z2345⟩,⟨Z3215,Z6607,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R Z6795 u88 88),(R u65 Z117 65)⟩,⟨Z938,Z4508,(R Z7523 u88 88),Z938⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2540 113),Z6182,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3665,Z6921,(R u79 Z341 79)⟩,⟨Z1187,Z4776,Z7689,Z1187⟩,⟨(R u36 Z2035 36),(R Z5568 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6350 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3879,(R Z7094 u88 88),(R u15 Z517 15)⟩,⟨Z1398,(R (R Z4966 u76 76) u90 90),Z1398,Z1398⟩,⟨Z2187,Z5911,Z2187,Z2187⟩,⟨(R u127 Z3050 127),Z6496,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4184,Z7231,(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),Z5172,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6652,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3267 63),Z6723,(R u65 Z19 65)⟩,⟨Z758,(R (R Z4272 u22 22) u86 86),Z7292,Z758⟩,⟨Z1644,Z5216,Z1644,Z1644⟩,⟨(R Z2398 u102 102),Z6104,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3521,Z6822,(R (R Z193 u76 76) u100 100)⟩,⟨Z978,(R Z4600 u102 102),(R Z7563 u88 88),Z978⟩,⟨Z1925,(R (R Z5399 u22 22) u86 86),Z1925,Z1925⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6219,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z394,Z3735,Z6982,Z394⟩,⟨Z1289,Z4857,Z7768,Z1289⟩,⟨Z2113,(R Z5723 u102 102),Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R Z6394 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4034,Z7131,(R u15 Z634 15)⟩,⟨Z1438,(R (R Z5025 u76 76) u102 102),Z1438,Z1438⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5984,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3127 63),Z6544,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z6747,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),(R Z4336 u102 102),(R Z7400 u88 88),(R u79 Z794 79)⟩,⟨Z1712,(R (R Z5319 u22 22) u86 86),Z1712,Z1712⟩,⟨Z2495,Z6128,Z2495,Z2495⟩⟩,⟨⟨Z247,Z3564,Z6854,Z247⟩,⟨Z1038,Z4658,Z7599,Z1038⟩,⟨Z1941,Z5463,Z1941,Z1941⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6259,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,Z7015,(R u65 Z441 65)⟩,⟨Z1305,Z4890,Z1305,Z1305⟩,⟨Z2143,(R Z5803 u102 102),Z2143,Z2143⟩,⟨Z2983,Z6424,Z2983,Z2983⟩⟩,⟨⟨Z691,(R (R Z4088 u76 76) u102 102),(R Z7174 u88 88),Z691⟩,⟨Z1481,(R (R Z5073 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2316,Z6022,Z2316,Z2316⟩,⟨Z3195,Z6576,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,Z6767,(R u65 Z68 65)⟩,⟨(R Z889 u22 22),(R Z4408 u90 90),(R Z7502 u88 88),(R Z889 u22 22)⟩,⟨Z1791,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3632,Z6900,(R u15 Z308 15)⟩,⟨Z1141,Z4720,Z7643,Z1141⟩,⟨Z2016,(R Z5535 u90 90),Z2016,Z2016⟩,⟨(R (R Z2775 u22 22) u56 56),Z6311,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z484,Z3848,Z7057,Z484⟩,⟨Z1382,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1382,Z1382⟩,⟨Z2169,Z5831,Z2169,Z2169⟩,⟨(R Z3014 u90 90),Z6466,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z714,(R Z4136 u90 90),(R Z7211 u88 88),Z714⟩,⟨Z1507,(R Z5114 u90 90),Z1507,Z1507⟩,⟨Z2350,Z6050,Z2350,Z2350⟩,⟨Z3220,Z6622,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R Z6799 u88 88),(R u65 Z128 65)⟩,⟨Z949,Z4524,(R Z7530 u88 88),Z949⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5371 u22 22) u86 86),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2548 49),Z6190,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z349,Z3671,(R Z6949 u88 88),Z349⟩,⟨(R (R Z1204 u22 22) u56 56),(R (R Z4786 u22 22) u86 86),Z7706,(R (R Z1204 u22 22) u56 56)⟩,⟨(R u36 Z2043 36),Z5604,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2847 127),(R Z6358 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,Z7099,(R u79 Z550 79)⟩,⟨Z1402,(R (R Z4972 u76 76) u90 90),Z1402,Z1402⟩,⟨Z2229,Z5955,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6506,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4192 u22 22) u86 86),Z7247,(R u15 Z741 15)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨Z2369,Z6074,Z2369,Z2369⟩,⟨(R u127 Z3249 127),Z6672,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3274 63),Z6731,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R (R Z4284 u22 22) u86 86),(R Z7309 u88 88),(R u15 Z762 15)⟩,⟨Z1655,(R Z5278 u102 102),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,Z6828,(R u1 Z206 1)⟩,⟨Z987,(R Z4608 u102 102),Z7569,Z987⟩,⟨Z1929,(R (R Z5406 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u113 Z2632 113),Z6230,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3741,Z6986,(R Z402 u88 88)⟩,⟨Z1293,(R Z4874 u102 102),Z7807,Z1293⟩,⟨Z2130,(R Z5789 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4052 u76 76),Z7137,(R u79 Z648 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5031 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2254 44),Z5991,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),Z6554,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,Z6751,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4354,Z7425,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5325 u22 22) u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2504,Z6134,Z2504,Z2504⟩⟩,⟨⟨(R Z271 u22 22),Z3578,Z6867,(R Z271 u22 22)⟩,⟨Z1049,Z4676,Z7606,Z1049⟩,⟨Z1946,(R Z5515 u90 90),Z1946,Z1946⟩,⟨(R u49 Z2719 49),Z6279,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,Z7032,(R u65 Z450 65)⟩,⟨Z1311,Z4897,Z1311,Z1311⟩,⟨(R u44 Z2147 44),(R Z5809 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2989,Z6435,Z2989,Z2989⟩⟩,⟨⟨Z697,(R Z4098 u76 76),Z7181,Z697⟩,⟨Z1492,(R (R Z5080 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2327,Z6027,Z2327,Z2327⟩,⟨Z3201,Z6588,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z87,Z3417,Z6778,Z87⟩,⟨Z917,Z4428,(R Z7511 u88 88),Z917⟩,⟨(R Z1813 u100 100),(R (R Z5345 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2532 113),Z6166,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3641,Z6907,(R u15 Z317 15)⟩,⟨Z1168,(R Z4738 u76 76),Z7650,Z1168⟩,⟨Z2025,(R Z5541 u90 90),Z2025,Z2025⟩,⟨(R (R Z2779 u22 22) u56 56),Z6323,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3861,Z7076,(R (R Z506 u76 76) u90 90)⟩,⟨Z1389,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1389,Z1389⟩,⟨Z2179,Z5843,Z2179,Z2179⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨Z718,(R Z4154 u102 102),Z7216,Z718⟩,⟨Z1516,(R Z5160 u102 102),Z1516,Z1516⟩,⟨Z2354,Z6056,Z2354,Z2354⟩,⟨Z3224,Z6627,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z158,Z3467,(R Z6805 u88 88),Z158⟩,⟨Z963,Z4536,(R Z7537 u88 88),Z963⟩,⟨Z1893,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1893,Z1893⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6196,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z366,Z3686,(R Z6955 u88 88),Z366⟩,⟨Z1235,(R (R Z4791 u22 22) u86 86),Z7740,Z1235⟩,⟨Z2065,Z5630,Z2065,Z2065⟩,⟨(R u120 (R u116 Z2886 116) 120),(R Z6363 u88 88),(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3976 u76 76),Z7114,(R u79 Z557 79)⟩,⟨Z1407,(R (R Z4977 u76 76) u90 90),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z5960,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6518,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z745 79),Z4204,Z7253,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2377,Z6079,Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z6698,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3294 127),Z6735,(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R (R Z4294 u22 22) u86 86),(R Z7319 u88 88),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6116 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3548,Z6838,(R u65 Z225 65)⟩,⟨Z1004,Z4624,Z7578,Z1004⟩,⟨Z1933,(R (R Z5413 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u113 Z2636 113),(R Z6238 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z406,Z3747,Z6997,Z406⟩,⟨Z1297,Z4879,Z7839,Z1297⟩,⟨Z2135,(R Z5794 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6411,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z671,(R Z4064 u76 76),Z7150,Z671⟩,⟨Z1452,(R Z5037 u76 76),Z1452,Z1452⟩,⟨(R u44 Z2258 44),Z5996,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3163 127),Z6563,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3345,Z6755,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4370 u90 90),Z7478,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),(R (R (R Z5329 u22 22) u86 86) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z284,Z3595,Z6883,Z284⟩,⟨(R Z1072 u86 86),Z4692,Z7614,(R Z1072 u86 86)⟩,⟨Z2001,(R Z5520 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z6290,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z460,Z3813,Z7041,Z460⟩,⟨Z1356,(R Z4917 u76 76),Z1356,Z1356⟩,⟨(R u44 Z2151 44),Z5817,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2994,Z6448,Z2994,Z2994⟩⟩,⟨⟨Z705,(R Z4108 u76 76),Z7193,Z705⟩,⟨Z1496,(R (R Z5084 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨Z3211,Z6599,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z6791,(R u1 Z104 1)⟩,⟨Z934,Z4464,(R Z7518 u88 88),Z934⟩,⟨(R u36 Z1819 36),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2536 113),Z6174,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3649,Z6915,(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4747 u76 76),Z7665,(R Z1177 u88 88)⟩,⟨Z2030,(R (R Z5554 u90 90) u102 102),Z2030,Z2030⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R Z510 u90 90),Z3873,(R Z7085 u88 88),(R Z510 u90 90)⟩,⟨Z1394,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z5858,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3035 63),Z6490,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z722,Z4168,Z7220,Z722⟩,⟨Z1536,Z5166,Z1536,Z1536⟩,⟨Z2359,Z6062,Z2359,Z2359⟩,⟨Z3229,Z6640,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z162,Z3493,Z6809,Z162⟩,⟨Z967,Z4548,(R Z7544 u88 88),Z967⟩,⟨Z1911,(R (R Z5390 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2572 113),Z6203,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z375,Z3701,Z6970,Z375⟩,⟨Z1259,(R (R Z4795 u22 22) u86 86),Z7746,Z1259⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z6371 u88 88),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z579,Z3992,Z7119,Z579⟩,⟨Z1411,(R Z4989 u76 76),Z1411,Z1411⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨Z3101,Z6532,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4254 u22 22) u86 86),Z7264,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2384,Z6094,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6711,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
