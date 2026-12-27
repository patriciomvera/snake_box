import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s34739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 1098989367538040844) (lf 90117)) (node (lf 1564815) (lf 9150404794865009737744) (lf 8560235117180634153034) (lf 1564815)) (node (lf 125357547602052) (lf 8043645207327418089526) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314358860) (lf 105015708942378) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 684626317392527492) (lf 3285391) (lf 990907376675209236) (lf 684626317392527492)) (node (lf 10920940896786378424328) (lf 8855256894083166552088) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405532717255) (lf 9150548943038434689100) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 122610312069190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 1134996726496591896) (lf 134155183489060) (lf 10403094675)) (node (lf 16443154611) (lf 963856087936303132) (lf 16443154611) (lf 16443154611)) (node (lf 794649) (lf 909801897895477256) (lf 794649) (lf 794649)) (node (lf 16846250171) (lf 7453151213295266594824) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094462601) (lf 1080969474624847936) (lf 8560172053591711318066) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 837765193840148526) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852597349) (lf 1004413777510744084) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8560199052099731406856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1044916484390027284) (lf 1335443)) (node (lf 10805780625) (lf 1080943082922999824) (lf 10805780625) (lf 10805780625)) (node (lf 4765294601) (lf 7896071256936496496698) (lf 4765294601) (lf 4765294601)) (node (lf 16040911023) (lf 1004411580500721714) (lf 16040911023) (lf 16040911023))) (node (node (lf 42332338626571) (lf 3187075) (lf 120957419438116) (lf 42332338626571)) (node (lf 131403384938639) (lf 9150503878454858579992) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 117654187327572) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980596) (lf 122609103372362) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46731190542357) (lf 102265520603176) (lf 7453313359374526644262) (lf 46731190542357)) (node (lf 135802102669491) (lf 864790088797028392) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 105013292728332) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050869) (lf 1098953083654012936) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959644179) (lf 131948912214051) (lf 7305793459875714990136) (lf 3959644179)) (node (lf 16980074677) (lf 1080959575597416494) (lf 16980074677) (lf 16980074677)) (node (lf 7047274567) (lf 105015306240036) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 882786895388639244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 107762072748165) (lf 3539279) (lf 1044916484390076436) (lf 107762072748165)) (node (lf 1368103) (lf 702645111196188696) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 927847081992372288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974505) (lf 120959098355768) (lf 1974505) (lf 1974505))) (node (node (lf 5301723147) (lf 105564055560256) (lf 120958224842788) (lf 5301723147)) (node (lf 63225878454323) (lf 1080947480969609240) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158293) (lf 1117012562409160794) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 14967079020) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 120957420011558) (lf 99516071190661)) (node (lf 35737953558569) (lf 927847081589604392) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135028616763637916) (lf 122608700391436) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 1098953083654062088) (lf 2105583) (lf 2105583))) (node (node (lf 1279038238836817932) (lf 1135043456478969976) (lf 990907379091128376) (lf 1279038238836817932)) (node (lf 516151) (lf 7600923348458071916596) (lf 516151) (lf 516151)) (node (lf 66527500754985) (lf 14764728356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 134148203511820) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 1035927981061849222) (lf 7895990173451506008088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8855419045659984740416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 120959433171012) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 734172511369134104) (lf 107759387836452) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 810733701276532764) (lf 31339638579237) (lf 31339638579237)) (node (lf 712789) (lf 666607518017028104) (lf 712789) (lf 712789)) (node (lf 1121531563521933496) (lf 801715503818178568) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429659287) (lf 981884785264377910) (lf 1098986069003108394) (lf 14429659287)) (node (lf 94298575369917379513745432) (lf 131948912214056) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 942147) (lf 134155384815628) (lf 942147) (lf 942147)) (node (lf 8658034785) (lf 828737105475076104) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 819734300642836496) (lf 9002920942854914785348) (lf 188431)) (node (lf 17248559289) (lf 98962489638964) (lf 17248559289) (lf 17248559289)) (node (lf 136355549880548) (lf 891817740720455718) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359023) (lf 909828284765110284) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 127550597431308) (lf 155655)) (node (lf 2214830097) (lf 7527136352371890192400) (lf 9003056054142271029322) (lf 2214830097)) (node (lf 47834057990151) (lf 9298023804341949300790) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211023) (lf 122608700391466) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572548509828) (lf 3482023) (lf 120956212051988) (lf 83572548509828)) (node (lf 10994736881380318601250) (lf 9150422813661565763608) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16107815116) (lf 1135019264605683788) (lf 16107815116) (lf 16107815116)) (node (lf 112434676543674628493180980) (lf 122608834936902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 801731996492840998) (lf 14161207443)) (node (lf 134702591025301) (lf 963856088607408156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1004418174752014344) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 9002677715489687502856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715631349897) (lf 1135012670153392192) (lf 9002902918560800620594) (lf 101715631349897)) (node (lf 67623924949035) (lf 8043645202929371578414) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 120956211945492) (lf 7315693637) (lf 7315693637)) (node (lf 3408135) (lf 8560235080896750436360) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 6567788569145960087572) (lf 1409359877)) (node (lf 303139) (lf 963849491537641488) (lf 303139) (lf 303139)) (node (lf 860229) (lf 9150449853951027707962) (lf 860229) (lf 860229)) (node (lf 62129856946281) (lf 1044940128856637490) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 97859890659364) (lf 9887580933094851559428)) (node (lf 1974447) (lf 981868287690965016) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 1117012562409111636) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 120960373481554) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 5637472291) (lf 9002839861568947552294) (lf 46732801187861)) (node (lf 135801968418983) (lf 98962489376808) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 6375637004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 7748380183268449107976) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 136352529055828) (lf 8560172056890246201400) (lf 12550643867)) (node (lf 1581237) (lf 9298122879135705120814) (lf 1581237) (lf 1581237)) (node (lf 6912794663) (lf 107764957872164) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 81371108376588) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 7231925398996240449556) (lf 4764803079)) (node (lf 30239321546759) (lf 810731499300388888) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813212455051) (lf 9150512907644345892928) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 122607895412792) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 882806686598234148) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 783712100156768284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 9298276037806919712880) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 127556167499880) (lf 8121032761) (lf 8121032761))) (node (node (lf 810731505810817156) (lf 927840490224205876) (lf 1098969576329019430) (lf 810731505810817156)) (node (lf 66524279136297) (lf 105559559241768) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 111057050353676) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 7453286321284087955464) (lf 2056431) (lf 2056431))) (node (node (lf 14832345243) (lf 684626313834856464) (lf 1098999267706437688) (lf 14832345243)) (node (lf 1564855) (lf 864790090944610356) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 12818677796) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 891803990382395404) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7453367392674450538516) (lf 1122313)) (node (lf 57727112241189) (lf 7084360455804573614104) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738507) (lf 1135012667535917120) (lf 14832738507) (lf 14832738507)) (node (lf 9224480056519836713138) (lf 1044957722250641476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 837759151089598488) (lf 1044943972181000228) (lf 1224996691971768328)) (node (lf 64324987412517) (lf 819740900531290140) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967255) (lf 860278797419986952) (lf 8120967255) (lf 8120967255)) (node (lf 8389615707) (lf 909801896485683208) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 120959835652138) (lf 14429642887)) (node (lf 101717107974297) (lf 1117010363385823272) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 7748515291257270468616) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 79171279978512) (lf 1044956072983199812) (lf 1319067)) (node (lf 680003) (lf 963869282746941492) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 945860936248999974) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 1098979471933243404) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 81366679322644) (lf 1106053)) (node (lf 4362346521) (lf 8855301925681393827856) (lf 9003056058540317540434) (lf 4362346521)) (node (lf 118211393151111) (lf 100062001266742) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 14967078954) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3277173) (lf 1098959680724369428) (lf 5033271307)) (node (lf 1433647) (lf 864774697781821464) (lf 1433647) (lf 1433647)) (node (lf 16107798672) (lf 1117005965339295822) (lf 16107798672) (lf 16107798672)) (node (lf 139104933028069) (lf 945866978798223434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 89620667334684) (lf 1098969576328478758) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 837765192095219752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 1044940126038065160) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711438235534573684) (lf 828737101985251336) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 828746454143238280) (lf 1135020366734786638) (lf 8560235103986494619698) (lf 828746454143238280)) (node (lf 12550824091) (lf 918829987132964910) (lf 12550824091) (lf 12550824091)) (node (lf 6778560549) (lf 1044957719029415956) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1098999264485212168) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7748380189865518874644) (lf 2483134469)) (node (lf 1368227) (lf 1116971880478933008) (lf 1368227) (lf 1368227)) (node (lf 1477237857080344584) (lf 1080966172667183162) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1657395039200723052) (lf 882806686598291512) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474035109892) (lf 3539325) (lf 111055640805412) (lf 9887797112474035109892)) (node (lf 1974465) (lf 1134990677303263256) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 1117024657037197396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 1044957723190165586) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237074) (lf 10939531304) (lf 9002893904764476096550) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 100062001020968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 12818137100) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007727) (lf 9002758780282980319240) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 1080981569252753494) (lf 990900782021263416) (lf 14698111115)) (node (lf 1482909) (lf 9298276001523035996206) (lf 1482909) (lf 1482909)) (node (lf 15638257831) (lf 122608834625572) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 97859890610188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3293529) (lf 8560090972305744085012) (lf 4764917767)) (node (lf 56628540137479) (lf 83568521183256) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416439435) (lf 1080969471202066496) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332435) (lf 891820484734795844) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 1044936275599491108) (lf 11745222795)) (node (lf 100617462112403) (lf 85767544438812) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 107764958093380) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 1099005860212703327) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 981883685752750132) (lf 882806686598234154) (lf 5838675991)) (node (lf 66524816023605) (lf 112155823800360) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 14764728332) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 801715507710803976) (lf 2023615) (lf 2023615))) (node (node (lf 14832345237) (lf 6420169578360718196752) (lf 7453376426261984362564) (lf 14832345237)) (node (lf 1441222253865320504) (lf 918833285667848244) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 108807751488355205487820840) (lf 105014500868134) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424553) (lf 14764294156) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677795335) (lf 3260771) (lf 882786898073387028) (lf 1677795335)) (node (lf 31338833158153) (lf 810731502253277208) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 927853679062138956) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 1098986074036666436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187977) (lf 107212584943640) (lf 1044946171204288548) (lf 1187977)) (node (lf 64325255864341) (lf 7527136358968959959068) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120885273) (lf 1004400582565707784) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 1098953083653816328) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 7231952437086679138354) (lf 31337759285257)) (node (lf 136901614297241) (lf 138546787385384) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 9002893888271801679880) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 783705506442493968) (lf 9003056050843736145988) (lf 1826977)) (node (lf 1728707) (lf 1116991671688233012) (lf 1728707) (lf 1728707)) (node (lf 137454927306954) (lf 1044940128051331110) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424565) (lf 107759387836428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 891794094777729044) (lf 1138823)) (node (lf 6510092321) (lf 9150503874056812068880) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 963870382258569270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 1004403883919212594) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3424633) (lf 882796790993436708) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 918817892505059352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 1080977167783559246) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 122610312101962) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190509587) (lf 1134996726765027356) (lf 8560090982201348735014) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 95663149137960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 122604674187272) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 945830694041714696) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946378259) (lf 6443139107) (lf 1098999267303784498) (lf 1946378259)) (node (lf 1126004372998078618) (lf 7896134300734210031662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134155989721284) (lf 1099000914557960212) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440913) (lf 81366276538380) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 9002758786880050085908) (lf 4630814725)) (node (lf 10773348927599102173218) (lf 6420169582758764707864) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 50033081278475) (lf 7896125303430559924288) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 3539327) (lf 828760191729549348) (lf 1140973575)) (node (lf 32439284441139) (lf 9150548914451132366872) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433491) (lf 1080981565830070358) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 127558113624159) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 138546787147816) (lf 9002902911963730853926) (lf 86321931657363)) (node (lf 35737953558581) (lf 102260219002920) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944780) (lf 101161445556236) (lf 138553297944780) (lf 138553297944780)) (node (lf 909407) (lf 909801896485928968) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 136350381572192) (lf 990902981044551736) (lf 15944730714125)) (node (lf 1135012671697354908) (lf 819754094670823476) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 111055640756236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 7305739396888977145876) (lf 10134560903)) (node (lf 127005875364007) (lf 1134990677302902808) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 963875879816708160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 909834881834975268) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 783712102706954268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 105012487356424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 134155384815724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 891820483057057834) (lf 5838921751)) (node (lf 35737953443865) (lf 1135019264605519912) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 127558314950668) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 7453313342881852227592) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 8855139796094808195088) (lf 9002902928456405270596) (lf 778273)) (node (lf 17248559289) (lf 927840484922605620) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465828) (lf 1004403883113906214) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 1044932977064558604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751602697) (lf 3178861) (lf 9002902902068126203924) (lf 2751602697)) (node (lf 10920724715757726105608) (lf 7527091320773662916632) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040714443) (lf 112156629172300) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 1004413780866187334) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 107212585041944) (lf 1044950569250865188) (lf 5570207763)) (node (lf 12416622771) (lf 9150449837458353291292) (lf 12416622771) (lf 12416622771)) (node (lf 991317) (lf 882780300131205128) (lf 991317) (lf 991317)) (node (lf 16980598971) (lf 6567707497755597504520) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410057) (lf 981890282822516800) (lf 828760195219259442) (lf 3825410057)) (node (lf 864792845495992472) (lf 810743596075876398) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847))) (node (node (lf 1826971) (lf 7896017190651223769104) (lf 1044956073117417542) (lf 1826971)) (node (lf 125907840311429) (lf 9150422830154240180278) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429788193594314408036) (lf 1098983323579875366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 108858899480588) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 1044950569250865164) (lf 155653)) (node (lf 8191210140627507527822) (lf 7084387473004291375120) (lf 1044956073385853002) (lf 8191210140627507527822)) (node (lf 1026932878448541828) (lf 864791190456238134) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 122607894986794) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 3375473) (lf 8560235087493820203028) (lf 684626317392527492)) (node (lf 32438747488267) (lf 9150404799263056248856) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 981896875395989580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 1044943978019749958) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 89620666974236) (lf 127550597431332) (lf 12013707411)) (node (lf 134702322573461) (lf 85768350105628) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967193) (lf 1004413776705437704) (lf 8120967193) (lf 8120967193)) (node (lf 16846119099) (lf 990873291008933896) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520954912905) (lf 1116998268757737507) (lf 882803390747803698) (lf 88520954912905)) (node (lf 1116998273120764056) (lf 7527136368864564609070) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 909801898767892488) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 81371108507668) (lf 7158066364012550996100)) (node (lf 12953329817) (lf 1116971880478834704) (lf 12953329817) (lf 12953329817)) (node (lf 860231) (lf 8043645209526441345082) (lf 860231) (lf 860231)) (node (lf 16040714415) (lf 120959098306610) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 3219847) (lf 1044926379994693668) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 7896134288639582126104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 1080981565829988436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 1098989372571549770) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29138736029701) (lf 105564055535656) (lf 990893084231794726) (lf 29138736029701)) (node (lf 101717107859607) (lf 918833285130780712) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 81370235961356) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050845) (lf 747672307753074696) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107389979) (lf 131948912214083) (lf 7453367412465659838520) (lf 6107389979)) (node (lf 1532061) (lf 1116988373153251374) (lf 1532061) (lf 1532061)) (node (lf 7047274535) (lf 122607492284452) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 909808493555515404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3162451) (lf 81371108556820) (lf 1105927)) (node (lf 30239724216359) (lf 8855139800492854706200) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 7896134310629814681664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105585) (lf 1044940129259290680) (lf 2105585) (lf 2105585))) (node (node (lf 3154239495) (lf 113260637044803) (lf 1044932977064558628) (lf 3154239495)) (node (lf 32439284424723) (lf 1116976278525444120) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433477) (lf 1117024657037197408) (lf 7852433477) (lf 7852433477)) (node (lf 8121131113) (lf 134155184103540) (lf 8121131113) (lf 8121131113))) (node (node (lf 6641530511650192507012) (lf 819754092724666420) (lf 1098999266498478118) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 105558753935400) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297830044) (lf 108864469516300) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105567) (lf 6789203534629336137736) (lf 2105567) (lf 2105567))) (node (node (lf 1279039888305586188) (lf 5756068777307456864272) (lf 9002956965054864048184) (lf 1279039888305586188)) (node (lf 516143) (lf 864790090139303988) (lf 516143) (lf 516143)) (node (lf 7047274537) (lf 14967078948) (lf 7047274537) (lf 7047274537)) (node (lf 3227941) (lf 801731996492808204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 828743702544842772) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 783709904489005080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 9150566950839874437184) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 122610312052804) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 89620398538776) (lf 1098986069003108388) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 8855247889082935050268) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120885333) (lf 1004384089891045384) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315186360) (lf 828737101985054728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 100066497658934) (lf 909835981346619434) (lf 12282159251)) (node (lf 94300641436780481776877608) (lf 136347495596072) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 106994141370981130044981282) (lf 105013292859412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 9002839845076273135624) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 864770297587630096) (lf 990907379896434756) (lf 778263)) (node (lf 565315) (lf 1080962874132299828) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 120958627545100) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1099005860212703244) (lf 155659)) (node (lf 4362346525) (lf 864770298930003984) (lf 1098989367538319434) (lf 4362346525)) (node (lf 56630687883271) (lf 918834385179476022) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 122608834625578) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3506545) (lf 1098999265290518548) (lf 1138699)) (node (lf 10994736874783047434250) (lf 7527136356769936703512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13826097296) (lf 9298276018015710412876) (lf 13826097296) (lf 13826097296)) (node (lf 112434676557187076642734132) (lf 1098987173548294214) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 828753594659717158) (lf 12013756563)) (node (lf 16443154581) (lf 1116978477548699676) (lf 16443154581) (lf 16443154581)) (node (lf 67626072694859) (lf 120959097962504) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 747672307484622856) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6789122479188201341064) (lf 112155823800355) (lf 8560199075189475590194) (lf 6789122479188201341064)) (node (lf 11585104751532957909034) (lf 864786792409727022) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315693605) (lf 122610311659540) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 9002956938666584981512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 6789149498030877360148) (lf 2483101701)) (node (lf 319523) (lf 9298122862643030704144) (lf 319523) (lf 319523)) (node (lf 565257) (lf 918836584202731578) (lf 565257) (lf 565257)) (node (lf 70926084186217) (lf 1044957721042681906) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 101158828195876) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 83569326850072) (lf 12953444497) (lf 12953444497)) (node (lf 133605361344659) (lf 131948912312404) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 120960372695122) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 10939433000) (lf 7305793449980110340134) (lf 46732801122309)) (node (lf 135801968320663) (lf 864791188308672552) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 14965571596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 990883186613731336) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 138549404860500) (lf 882806689282687032) (lf 14698127515)) (node (lf 16980123829) (lf 1116988373153349678) (lf 16980123829) (lf 16980123829)) (node (lf 16040927463) (lf 107758515421220) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 1098959680723648524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 7305712375291212873748) (lf 2617368583)) (node (lf 56628540153895) (lf 819738698689347608) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221707) (lf 963875879145603136) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 1098983324787834936) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 89619861667856) (lf 891813885987192868) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 819740897712603164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 12818571276) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 127550597431391) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810733704834072708) (lf 98961684070435) (lf 828760191729549354) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1080969471201902632) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 115461539381260) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383))) (node (node (lf 10805813397) (lf 7895891089861657165840) (lf 1044936275868319800) (lf 10805813397)) (node (lf 1564847) (lf 8855301945472603127860) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 14966161444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 1044926379994693644) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 7748515297854340235284) (lf 13745036271623)) (node (lf 31338833174537) (lf 7527082313574408159256) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 9150666030031676768320) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 107764958199876) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 864780748853870616) (lf 108858899480612) (lf 9731956873)) (node (lf 64324987412501) (lf 9150404801462079504412) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272537) (lf 1004393985495842824) (lf 6510272537) (lf 6510272537)) (node (lf 8389615675) (lf 120955405959176) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 1044946171204288554) (lf 14429905047)) (node (lf 136901614297269) (lf 119853210615848) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 1004393986301149204) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 990899679288393736) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 1116971880478474256) (lf 120959433277508) (lf 1319063)) (node (lf 1614019) (lf 8855401024664405458996) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1004418176765280294) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 891820483057057804) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 801722100888141844) (lf 1138821)) (node (lf 6509830169) (lf 9150449830861283524624) (lf 127558113656936) (lf 6509830169)) (node (lf 1035945575865442498) (lf 1080963973643927606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 127556167467050) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3309941) (lf 91262283989028) (lf 2885804043)) (node (lf 25841409253391) (lf 8855301930079440338968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 1004418179181199434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 89620667432988) (lf 6789203551122010554406) (lf 1220629)) (node (lf 65424633258023) (lf 864786790262095912) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1044957718224109576) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711438235534573676) (lf 882780298319003656) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 828750302635278472) (lf 117658683621460) (lf 9002956961756329164850) (lf 828750302635278472)) (node (lf 16845856947) (lf 918829987938271278) (lf 16845856947) (lf 16845856947)) (node (lf 16443580645) (lf 81371108728852) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1044909887589253128) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 990883187419037716) (lf 4630618117)) (node (lf 1466531) (lf 1134986279256850448) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 882810542673657912) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474236461060) (lf 3359103) (lf 127550328487972) (lf 9887797112474236461060)) (node (lf 1974417) (lf 8043744270026546003992) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 122609640243282) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 131952334995496) (lf 990900780813303846) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 1116992771199516712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 105015306240012) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007711) (lf 828737101985300488) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 1117010366271782998) (lf 8560181064089500958776) (lf 14698373275)) (node (lf 2072757) (lf 6863008549512073887796) (lf 2072757) (lf 2072757)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 101158828146700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 801722104780570644) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 963853888912687128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456770) (lf 1116998268757901376) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332403) (lf 1004411581708681284) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 101162317971492) (lf 13892706443)) (node (lf 133602945179827) (lf 85768349745180) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 14967078975) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 1099005867393450088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 98966986031156) (lf 120958627545130) (lf 3691175955)) (node (lf 31339638497305) (lf 963882476215304232) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 14967078924) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 9002812823478508863496) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084564) (lf 7084252365015470014480) (lf 990900782826569796) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 7896125296833490157620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 860285396503117862) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457321) (lf 828760191729549324) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1140924421) (lf 3309923) (lf 9002893894868871446548) (lf 1140924421)) (node (lf 57728185999397) (lf 8855247886883911794712) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 927853679867445324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 1098986069003329604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1319057) (lf 963859940656201752) (lf 111057922768932) (lf 1319057)) (node (lf 64324987297813) (lf 864776895999770652) (lf 64324987297813) (lf 64324987297813)) (node (lf 794709) (lf 860288693024784392) (lf 794709) (lf 794709)) (node (lf 16980599027) (lf 666607514057605128) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893641) (lf 105564055699520) (lf 7305739413381651562546) (lf 1677893641)) (node (lf 106115288703129) (lf 6715425586424339398702) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892515) (lf 1004403881905946644) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 7453376393276635529224) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1098986069003436100) (lf 1269911)) (node (lf 1613893) (lf 1135006070466150452) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 1044957720237375526) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 1098986069003108364) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 909808493555646484) (lf 1204359)) (node (lf 10805813401) (lf 7896134284241535614992) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 1116992771199860790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 882810542271004722) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3449251) (lf 891803990382395428) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 7896125281440327368728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1117005965339394126) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 1044946171204460618) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801122323) (lf 98966985670696) (lf 801732000385220646) (lf 46732801122323)) (node (lf 93696104730989123407757334) (lf 963865983540641832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1098983321566609416) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 120955406155784) (lf 16980599029) (lf 16980599029))) (node (node (lf 1946378251) (lf 10939531348) (lf 1044932977333436466) (lf 1946378251)) (node (lf 12953542837) (lf 927837187193028654) (lf 12953542837) (lf 12953542837)) (node (lf 1892455) (lf 105014500835364) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 747678904554258444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 801722100888190996) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 6715317487938654404632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385855918146) (lf 918839883542921280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 89620398759960) (lf 882803388063301668) (lf 3154255887)) (node (lf 30240126951443) (lf 9298122867041077215256) (lf 30240126951443) (lf 30240126951443)) (node (lf 5704933397) (lf 1117010363385905238) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 127558315901032) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 95668451049518) (lf 9002920926362240368678) (lf 99516071190675)) (node (lf 31339772813353) (lf 981886979388424232) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510666272924) (lf 122607894986764) (lf 121510666272924) (lf 121510666272924)) (node (lf 115457138689183988937637950) (lf 120955406204936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 136352529055840) (lf 8560199078488010473528) (lf 18143888187405)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 115455096930340) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 14764245004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 7453313349478921994260) (lf 11208302727)) (node (lf 819750800901554310) (lf 6862972505321892069400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 945863680263340100) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 89619862126608) (lf 945863679390810148) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 9150368772665060474908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 74773166129160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 666607512983797768) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 909834881834975274) (lf 10268893331)) (node (lf 66524816023593) (lf 113256140750888) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 7248535564) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 7748461248061741924360) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 9150287701274697891856) (lf 990902981849858116) (lf 221207)) (node (lf 1581217) (lf 927840485727911988) (lf 1581217) (lf 1581217)) (node (lf 131957033582820) (lf 882810541465698342) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260715) (lf 1098976173398310924) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 8560199058696801173524) (lf 2751668233)) (node (lf 10920940896786378440740) (lf 819738700702728216) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13893197967) (lf 1080976068271833164) (lf 13893197967) (lf 13893197967)) (node (lf 66528306044981) (lf 945864779774967878) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422740499) (lf 1080953530968047640) (lf 1098993765584617508) (lf 3422740499)) (node (lf 101716973740181) (lf 918820091528314908) (lf 101716973740181) (lf 101716973740181)) (node (lf 696345) (lf 1004410478170505224) (lf 696345) (lf 696345)) (node (lf 16846315739) (lf 6789068426640514777096) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 105559559241763) (lf 9002839868166017318962) (lf 84626873552489231146975240)) (node (lf 1116998273120780468) (lf 810743596881182766) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8929278100447367282850) (lf 891794096455729172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 891787500258377736) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 810727104206766096) (lf 1044943972449714246) (lf 1237135)) (node (lf 125358017388738) (lf 7527136373262611120182) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429734148749317144652) (lf 1098969576328912934) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522871) (lf 1098987168514752524) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 127558113624076) (lf 286725)) (node (lf 1318945) (lf 837748701165731856) (lf 120959835930698) (lf 1318945)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 107764957872170) (lf 7584211051) (lf 7584211051))) (node (node (lf 79174032212100) (lf 3441009) (lf 9002956945263654748180) (lf 79174032212100)) (node (lf 58827831894059) (lf 9297978751853001097240) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932173) (lf 1080976068271931468) (lf 16174932173) (lf 16174932173)) (node (lf 112434676557187077582258228) (lf 1044957722384859206) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 85766403588124) (lf 1099005860212703268) (lf 14161191059)) (node (lf 12416622741) (lf 1080949679992766492) (lf 12416622741) (lf 12416622741)) (node (lf 991257) (lf 945860934235734024) (lf 991257) (lf 991257)) (node (lf 9298289549712696230074) (lf 8559955857719852957704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349909) (lf 1116998271643877440) (lf 9002893911361545863218) (lf 101715631349909)) (node (lf 1531963) (lf 864786791604420654) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1004418175557320724) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 9002920909869565952008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1098959680723779604) (lf 1089541)) (node (lf 864779649611399312) (lf 1134986279256752144) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 581641) (lf 864793389479493690) (lf 581641) (lf 581641)) (node (lf 8855513644349823500462) (lf 120958225211442) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 3375485) (lf 91266713174052) (lf 15944059559941)) (node (lf 1581231) (lf 927825092565123096) (lf 1581231) (lf 1581231)) (node (lf 102158438020455122562727954) (lf 1117010363385823316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 1098989367538212938) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 105557613084712) (lf 8560118003799113007142) (lf 46732801155093)) (node (lf 135802102669479) (lf 98961684070440) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 122605478772748) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549853) (lf 6789149491433807593480) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361555) (lf 136347495596067) (lf 7748515317645549535288) (lf 10537361555)) (node (lf 2072763) (lf 1135002771931168814) (lf 2072763) (lf 2072763)) (node (lf 7986798663) (lf 105015708942372) (lf 7986798663) (lf 7986798663)) (node (lf 3293461) (lf 120956211331084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 1098959680723828756) (lf 1543577607)) (node (lf 25841275035655) (lf 9150287705672744402968) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410416455883) (lf 8043708263219759530048) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 1044957721445335096) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 10939433027) (lf 97863783039012) (lf 5301723143)) (node (lf 63225878470707) (lf 1134990677303361560) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 1135039055815114848) (lf 5704818709) (lf 5704818709)) (node (lf 66528306077753) (lf 134155183489119) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702645114753925252) (lf 837768497676632116) (lf 1044926380263669798) (lf 702645114753925252)) (node (lf 66524816023607) (lf 963875879145439272) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 108858027065356) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 7231925392399170682888) (lf 2105535) (lf 2105535))) (node (node (lf 10537361557) (lf 6641512492847125954576) (lf 1044956072177893432) (lf 10537361557)) (node (lf 1581247) (lf 7896071253637961613364) (lf 1581247) (lf 1581247)) (node (lf 66527500738601) (lf 127556167467044) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 828753594659684364) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 31338833174565) (lf 9297942723055982067736) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 1080969471202164800) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 1044942878508122180) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 810737553325326360) (lf 909835981346619428) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 7084369465202851627036) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167513) (lf 105012487553032) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410180968632) (lf 882780298318807048) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 1044943972181000234) (lf 14429642899)) (node (lf 94300641436780481642561560) (lf 138546787287080) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1892581) (lf 81370236092436) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 7305793433487435923464) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 918813493921382416) (lf 8560235113882099269700) (lf 778255)) (node (lf 581699) (lf 1116991671688134708) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 909832139229970470) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 1044936275599491084) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 134148204101644) (lf 548883)) (node (lf 6509830173) (lf 7896071233846752313360) (lf 1044956073922723922) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 9150503894947532996662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960495) (lf 122609103093802) (lf 7449960495) (lf 7449960495))) (node (node (lf 1006739467) (lf 3539313) (lf 1044916484659019796) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 864774696976515096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131955221430416) (lf 963883575726997582) (lf 131955221430416) (lf 131955221430416)) (node (lf 139104933028083) (lf 1098987168514957382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 882796790993469478) (lf 14161240211)) (node (lf 1098979476296319124) (lf 1134992876326617116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 120955406639112) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619436) (lf 74769609555976) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 720660063086346376) (lf 112161125564492) (lf 9002920932959310135346) (lf 720660063086346376)) (node (lf 11585104751532957909018) (lf 9150449847353957941294) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564549) (lf 1044940126843371540) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 1044956068956667912) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 352291) (lf 981863890047156240) (lf 352291) (lf 352291)) (node (lf 7046995977) (lf 927843784262795322) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242088) (lf 122607492759602) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 107756703268900) (lf 9887797105876965343236)) (node (lf 16174817455) (lf 1080947480969510936) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970954113218) (lf 136347495694420) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 122610312167506) (lf 16712130803) (lf 16712130803))) (node (node (lf 83417800140907063963435012) (lf 5637693480) (lf 990899681301659686) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 918834384642424872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 105014500835340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 8560036922513145774088) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 117658683703382) (lf 9002893914660080746552) (lf 12550627475)) (node (lf 1581213) (lf 1135002771931267118) (lf 1581213) (lf 1581213)) (node (lf 16577798375) (lf 122608700391460) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 91262015537164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 7453286327881157722132) (lf 4764852231)) (node (lf 30239724199943) (lf 864774695634141208) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206375243915) (lf 981890277923520576) (lf 129206375243915) (lf 129206375243915)) (node (lf 7986896979) (lf 1099000916973879352) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 810737552788455440) (lf 909828284765110308) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 864776894657396764) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5839151175) (lf 14965792804) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554793) (lf 127558314983528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810733705035423876) (lf 98966985932852) (lf 1044932977064558634) (lf 810733705035423876)) (node (lf 35737953542185) (lf 1116998268757737512) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 115455096930316) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 990889783683596296) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 684626314640162832) (lf 9003056044246666379320) (lf 121506840682645)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 134148203995172) (lf 7584161833) (lf 7584161833)) (node (lf 3211559) (lf 1098969576328445964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 990899680093700116) (lf 22541129293831)) (node (lf 57728185999399) (lf 810731501447970840) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832738501) (lf 9298239982621621616704) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867123) (lf 107759388057668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187983) (lf 89620398899224) (lf 1098987168514752548) (lf 1187983)) (node (lf 31339638464533) (lf 837755298235498524) (lf 31339638464533) (lf 31339638464533)) (node (lf 991319) (lf 105012487602184) (lf 991319) (lf 991319)) (node (lf 8255332411) (lf 1044909887320064008) (lf 8255332411) (lf 8255332411))) (node (node (lf 1253401) (lf 102265520816186) (lf 127550597431338) (lf 1253401)) (node (lf 106115288719513) (lf 131948912312360) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876131) (lf 122605478952980) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 8560172030501967134728) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 6862972500923845558288) (lf 1098999268511744068) (lf 1319055)) (node (lf 1630403) (lf 981883681256456244) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 120959098208294) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 120959432949772) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 828743699055018004) (lf 1204357)) (node (lf 4362346513) (lf 918813494458548240) (lf 1099005867192123496) (lf 4362346513)) (node (lf 963883583311200390) (lf 1116992771199762486) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 127558314950698) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3342709) (lf 801731996492808228) (lf 2885902347)) (node (lf 61026049810471) (lf 9150449835259330035736) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 963883576398102606) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 120959836610634) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29138736029715) (lf 1080953531236483100) (lf 7231925408891845099558) (lf 29138736029715)) (node (lf 65424633159703) (lf 918829986595848232) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 105012488142856) (lf 138003542139091) (lf 138003542139091)) (node (lf 1711436586065756268) (lf 891787497707962376) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 828750302635262088) (lf 117653516222531) (lf 1044956071775240242) (lf 828750302635262088)) (node (lf 16845856923) (lf 9150503890549486485550) (lf 16845856923) (lf 16845856923)) (node (lf 15638241477) (lf 81371108990996) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 9003056017858387312648) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 8560036929110215540756) (lf 2483200005)) (node (lf 29139809902597) (lf 9150666003643397701648) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033081294923) (lf 1116994970223116346) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 882806688410271800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3383707) (lf 7248101412) (lf 1171471)) (node (lf 131954281660560) (lf 963853889584152600) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 981902372954128470) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1099000918718709842) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 136350381572136) (lf 8560181054193896308774) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 1135007169977434152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 122607492284428) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 882780298319052808) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 1135026963804553306) (lf 891813888537444408) (lf 8043618171440365453450)) (node (lf 16980025501) (lf 7084369478396991160372) (lf 16980025501) (lf 16980025501)) (node (lf 16040911015) (lf 111057050353700) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 107756703219724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79187223900077411688054791) (lf 3391835) (lf 9002812830075578630164) (lf 79187223900077411688054791)) (node (lf 88859811120682653817520134) (lf 83569326489624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 1135012667535818816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 1098979471933243428) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 1116978477548240924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 14765514847) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 134153237332076) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175943) (lf 1080962877555081268) (lf 1044936275599491114) (lf 3691175943)) (node (lf 66524279119913) (lf 112156629106728) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585337444088922144) (lf 127556167467020) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 7231952413996934955016) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 702640712344371216) (lf 8560181070686570725444) (lf 270363)) (node (lf 1441222253865320480) (lf 918833286473154612) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136905372803301) (lf 1004400584578973734) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506473) (lf 882803388063301644) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 8560181044298291658772) (lf 22541666230281)) (node (lf 57727112224777) (lf 9150395792063801491480) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 963882476215369804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 1099000917779185732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1098989367538040868) (lf 1204243)) (node (lf 11363716797751741530148) (lf 864776896805077020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120967253) (lf 1004403881100640264) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 6124985639985762959368) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410069) (lf 105558753960000) (lf 990893085037101106) (lf 3825410069)) (node (lf 136901614280857) (lf 7527082325669036064814) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7748524298456525225992) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 7084360451406527102992) (lf 8560199086184591867974) (lf 1269903)) (node (lf 5704884293) (lf 7084387493895012302902) (lf 5704884293) (lf 5704884293)) (node (lf 68727060930661) (lf 105014501408806) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 120959567183884) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 945837291111481364) (lf 1335431)) (node (lf 10805813393) (lf 963849490866536464) (lf 10805813393) (lf 10805813393)) (node (lf 581701) (lf 1135007169977778230) (lf 581701) (lf 581701)) (node (lf 16040943791) (lf 882803389875388466) (lf 16040943791) (lf 16040943791))) (node (node (lf 111061010333835) (lf 3473785) (lf 909818389160312868) (lf 111061010333835)) (node (lf 11745419407) (lf 8043699234030272217112) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 1135020364117311566) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863540) (lf 1044957722653294666) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944596496389) (lf 98960543219752) (lf 9002812839971183280166) (lf 15944596496389)) (node (lf 101717107957927) (lf 95663954444328) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1098953083654496264) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 1044909887320260616) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 6443139139) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 1581243) (lf 963865983540953134) (lf 1581243) (lf 1581243)) (node (lf 7449944167) (lf 122606686879780) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 801722100888010764) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 828743699055067156) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 7084252369413516525592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99739700883462732043010058) (lf 9150503900445091135552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952553) (lf 1004418177973239864) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 10939293736) (lf 891810587452260388) (lf 5301739535)) (node (lf 63225610018867) (lf 981868288093667352) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158341) (lf 1135024762163822678) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 14765514860) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 95663149309998) (lf 8560235097389424853030) (lf 86321931657349)) (node (lf 31339772813337) (lf 102261024309288) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553297944732) (lf 107764957872140) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 1044909887320309768) (lf 2105595) (lf 2105595))) (node (node (lf 1279039888305635348) (lf 1117024659922944112) (lf 909828287046959160) (lf 1279039888305635348)) (node (lf 532543) (lf 837768492375031860) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 122609640030244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 127550328438796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 7748461254658811691028) (lf 13355786375)) (node (lf 1035927981531652258) (lf 7084333434206809341976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 9150548936441364922432) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 120959432949796) (lf 1187857)) (node (lf 8929061901273685835922) (lf 7084360458003596869660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 122604673400840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 74769206706184) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893319) (lf 864791188510081078) (lf 1044942872669356074) (lf 10268893319)) (node (lf 66524816023577) (lf 117653516222504) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 134153237331980) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 990893082218528776) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 783705503087001616) (lf 8560199085085080240196) (lf 221199)) (node (lf 2105537) (lf 963869282075836468) (lf 2105537) (lf 2105537)) (node (lf 136355080093924) (lf 882796792805621798) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309867) (lf 882806686598234124) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 909808495837659156) (lf 79790579942186610048679940)) (node (lf 10920940888539839889416) (lf 7896026202248525037592) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040714439) (lf 1117004865827668044) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 1004418178912763974) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 1116982327987077144) (lf 127558113624100) (lf 5570453523)) (node (lf 134702591025331) (lf 918820092333621276) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120868889) (lf 891817738707189768) (lf 8120868889) (lf 8120868889)) (node (lf 16846315707) (lf 7231790284410349322248) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 105564055797824) (lf 7305793456577180106802) (lf 84122774184073)) (node (lf 9150449853405433594008) (lf 819750795330633774) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 1004411578487455764) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 9002902895471056437256) (lf 3260675) (lf 3260675))) (node (node (lf 1564823) (lf 7084369458605781860368) (lf 9003056051943247773766) (lf 1564823)) (node (lf 112163408068740) (lf 864791189650931766) (lf 112163408068740) (lf 112163408068740)) (node (lf 13429788193594314408012) (lf 1099000915765919782) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3277113) (lf 120959835652108) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 14764834828) (lf 90119)) (node (lf 2214830105) (lf 837748701971038224) (lf 1044946171472969802) (lf 2214830105)) (node (lf 5839052807) (lf 9150449851752004452406) (lf 5839052807) (lf 5839052807)) (node (lf 7584211047) (lf 107758515421226) (lf 7584211047) (lf 7584211047))) (node (node (lf 83572548509830) (lf 3457393) (lf 1044956069761974292) (lf 83572548509830)) (node (lf 10994520702000933650442) (lf 837753099212242968) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214353) (lf 1117004865827766348) (lf 13893214353) (lf 13893214353)) (node (lf 112434528969722038816768052) (lf 108858899685446) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 810737553593761820) (lf 134148204101668) (lf 12013723795)) (node (lf 16443187381) (lf 1134992876326518812) (lf 16443187381) (lf 16443187381)) (node (lf 12691900407449786155032) (lf 945830694914506760) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2072701) (lf 666607518889443336) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 1116998268757762112) (lf 8560181060790966075442) (lf 101715094446217)) (node (lf 32439015923739) (lf 7896071250339426730030) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 120959098060820) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 990907375869902856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3342663) (lf 747678904822841364) (lf 872488965)) (node (lf 1335331) (lf 8043744265628499492880) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 8855301948771138011194) (lf 7047012361) (lf 7047012361)) (node (lf 1974385) (lf 122610311905330) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3391869) (lf 1098969576328445988) (lf 42333143965709)) (node (lf 1433745) (lf 963853888913047576) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 119853210615892) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 113260637044776) (lf 828753598149492774) (lf 29139004465157)) (node (lf 100617327796375) (lf 963869282075574312) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 12818087948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 7231871349203642138632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 136350381572180) (lf 990899682509619256) (lf 10537361547)) (node (lf 16980074653) (lf 963865984212058158) (lf 16980074653) (lf 16980074653)) (node (lf 7986798631) (lf 122607894986788) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 1044916484389896204) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 56628003282983) (lf 783709901133512728) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509478091) (lf 927847082797678656) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986913395) (lf 105015709368376) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301985295) (lf 734170311808974864) (lf 1098976173398310948) (lf 5301985295)) (node (lf 63225878437907) (lf 9298275989428408090648) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852433429) (lf 1135043453861691488) (lf 7852433429) (lf 7852433429)) (node (lf 8121131065) (lf 134155385667700) (lf 8121131065) (lf 8121131065))) (node (node (lf 810733705035423890) (lf 864790095440904244) (lf 9003056034351061729318) (lf 810733705035423890)) (node (lf 31339772715033) (lf 981890277923356712) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 122608834625548) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 7305712368694143107080) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 7084234350616960499728) (lf 120958627971128) (lf 121506572230805)) (node (lf 1564859) (lf 8043645206227906461748) (lf 1564859) (lf 1564859)) (node (lf 7047258153) (lf 127558314950692) (lf 7047258153) (lf 7047258153)) (node (lf 3309861) (lf 882796790993436684) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 22542605918217) (lf 6715425574329711493144) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 1116998268757999680) (lf 13758980293) (lf 13758980293)) (node (lf 16309182643) (lf 1044942872669577284) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 819744752580083736) (lf 120959567183908) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 819740899725983772) (lf 29140480991253) (lf 29140480991253)) (node (lf 794711) (lf 122604673597448) (lf 794711) (lf 794711)) (node (lf 2056315) (lf 891787497707765768) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 1116992774085738550) (lf 1098987168514752554) (lf 12282159239)) (node (lf 106115288719541) (lf 117654187327528) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 122605478903828) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 7453367386077380771848) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 79170474672144) (lf 9002956971651933814852) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1135006070466052148) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 101162317971468) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 747678904554389524) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 864770299735310352) (lf 1098999269451268178) (lf 2214797329)) (node (lf 127008023109831) (lf 927841585239539766) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 14764728362) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 3178869) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 7896071238244798824472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107815056) (lf 113256140800078) (lf 16107815056) (lf 16107815056)) (node (lf 136905641320629) (lf 1099000917913403462) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 1044926379994726438) (lf 14161436819)) (node (lf 1499191) (lf 9150666010240467468316) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 122610311561224) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619436) (lf 801715503818375176) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 828750302635278484) (lf 113260637192270) (lf 990907378688475186) (lf 828750302635278484)) (node (lf 11585104751532957843482) (lf 9298023799943902789678) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564517) (lf 1044916484390510612) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 120955406745608) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 7453232284685629177876) (lf 1409392645)) (node (lf 417827) (lf 1080943082923098128) (lf 417827) (lf 417827)) (node (lf 860169) (lf 102261024522298) (lf 860169) (lf 860169)) (node (lf 1657386792662171752) (lf 1099000916571226162) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236461066) (lf 3506557) (lf 108856349114404) (lf 9887797112474236461066)) (node (lf 1581201) (lf 1116976278525345816) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 138546787385428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 1044950569250971730) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 119857706909736) (lf 8560172046994641551398) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 100061195714600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 122606686879756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 747672312182259720) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 117660831187030) (lf 7453376419664914595896) (lf 14698111123)) (node (lf 2072769) (lf 9150666020136072118318) (lf 2072769) (lf 2072769)) (node (lf 15638257863) (lf 108864469516324) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 2818867212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 7748434233061047418900) (lf 2617434119)) (node (lf 56628003266567) (lf 918817891967893528) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314800843) (lf 105559559405632) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 891820491177246788) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 120958627545124) (lf 13892722831)) (node (lf 102816619602099) (lf 927827290380107804) (lf 102816619602099) (lf 102816619602099)) (node (lf 5839151127) (lf 105014501302310) (lf 5839151127) (lf 5839151127)) (node (lf 136905775554745) (lf 1099005865245966440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 963869287243235380) (lf 1098976173398310954) (lf 3691192343)) (node (lf 35737953542169) (lf 1135012667535654952) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 14765514764) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 8560090965708674318344) (lf 2023647) (lf 2023647))) (node (node (lf 14832378013) (lf 702640709391581200) (lf 1098979471933669432) (lf 14832378013)) (node (lf 1441187619047669792) (lf 9298023803242437673012) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8121032745) (lf 134155384815652) (lf 8121032745) (lf 8121032745)) (node (lf 3326247) (lf 111055640805388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164743) (lf 3228003) (lf 8560172037099036901396) (lf 22541666164743)) (node (lf 57727112241161) (lf 7896017195049270280216) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027460) (lf 9298276011418640646208) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306159669) (lf 122608700719172) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10805715081) (lf 83568521404440) (lf 120959835652132) (lf 10805715081)) (node (lf 64325255864357) (lf 837755299040804892) (lf 64325255864357) (lf 64325255864357)) (node (lf 712729) (lf 860285394489851912) (lf 712729) (lf 712729)) (node (lf 8255266875) (lf 74774038544392) (lf 8255266875) (lf 8255266875))) (node (node (lf 31338296188949) (lf 1080966176089964602) (lf 134148204101674) (lf 31338296188949)) (node (lf 136902151184567) (lf 136347495694376) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 801722103908155412) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 882780301003620360) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 783705505637187600) (lf 1044942872938086468) (lf 1564833)) (node (lf 1663171) (lf 1080962874132398132) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 122610311807014) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 1044942872669356044) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 882786895388770324) (lf 1335429)) (node (lf 6509830161) (lf 918813495263854608) (lf 1099005860212736104) (lf 6509830161)) (node (lf 1035941177349128326) (lf 1135007169977679926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 860288695843356722) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3252619) (lf 828753594659684388) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 9298023787849274884120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033483997203) (lf 981897974907617358) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104664461493) (lf 120959835824202) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465171) (lf 1116982328255512604) (lf 990889785696862246) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 927837185984806952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 74774039224328) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711438235534524524) (lf 909801896485879816) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1269787) (lf 117660831105108) (lf 120958225317938) (lf 1269787)) (node (lf 138001260109979) (lf 927837186387722286) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 122605479493652) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 1098953083654602760) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 747678909252026388) (lf 4630683653)) (node (lf 10773132748219717271556) (lf 9298275985030361579536) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 58829979639883) (lf 918839882737614912) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194345) (lf 1004410481391730744) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973579) (lf 3506559) (lf 134148203560996) (lf 1140973579)) (node (lf 1466419) (lf 8855401009271242670104) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 9150566962934502342742) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 127558114336872) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 138549404860456) (lf 891803992932794406) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 864793387331960872) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 105015708942348) (lf 139103053652125) (lf 139103053652125)) (node (lf 974943) (lf 891787497708011528) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 131952334995552) (lf 9002902921859335503928) (lf 1286173)) (node (lf 2072733) (lf 819754093865517108) (lf 2072733) (lf 2072733)) (node (lf 16577781959) (lf 122609103093796) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 108856349065228) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 7231952420594004721684) (lf 9597689991)) (node (lf 100617059360903) (lf 1116976278524985368) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 8043744292016778559552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 963859940119330832) (lf 891820483057057828) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 7084333436405832597532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 127558314950719) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 134148204101727) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659591) (lf 1135006073083625524) (lf 1098979471933243434) (lf 5838659591)) (node (lf 66524279119897) (lf 1117004865827602472) (lf 66524279119897) (lf 66524279119897)) (node (lf 876645) (lf 127550328922124) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 7305739390291907379208) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 702640713149677584) (lf 891820485607211076) (lf 270351)) (node (lf 1581241) (lf 8855355988668131672116) (lf 1581241) (lf 1581241)) (node (lf 1117024664621465828) (lf 860288695038050342) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 120958224842764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3211625) (lf 891794097328144404) (lf 1677860873)) (node (lf 57728185999369) (lf 7084369463003828371480) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893198023) (lf 981896874993287244) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 89620398997528) (lf 120960372588580) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 8855301932278463594524) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510256153) (lf 882810539452432392) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 666607514460258312) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797321) (lf 963875884313002048) (lf 8560118010396182773810) (lf 2214797321)) (node (lf 136902151184537) (lf 7600869301964008489006) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 990900778800037896) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 810727103401459728) (lf 8560235114981610897478) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 837769591886659638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 122606687453222) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 1044943972181000204) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 120956211462164) (lf 1204363)) (node (lf 12953329821) (lf 79171280338960) (lf 12953329821) (lf 12953329821)) (node (lf 7047012421) (lf 864793388674187322) (lf 7047012421) (lf 7047012421)) (node (lf 16040911055) (lf 1004410480989077554) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 3539321) (lf 945847186716147748) (lf 15944059559947)) (node (lf 16040452263) (lf 918817893310365720) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222141603906) (lf 981902372551442516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 111057922941002) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004497941) (lf 100066497314856) (lf 7231952430489609371686) (lf 29139004497941)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1099000913752653832) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 74774038741000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 13087014996) (lf 1098976173398786098) (lf 6107144219)) (node (lf 1532085) (lf 95663954755630) (lf 1532085) (lf 1532085)) (node (lf 7986815079) (lf 12818137124) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 828743699054886924) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 882786895388819476) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 702645110390882328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 9298077853035035983936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952553) (lf 120958627602488) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239499) (lf 100066497421366) (lf 909824986230177828) (lf 3154239499)) (node (lf 32439150206995) (lf 9298140881439586730008) (lf 32439150206995) (lf 32439150206995)) (node (lf 46734814781461) (lf 1080983764853325914) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 14764834911) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 95668451147822) (lf 1044956070969933862) (lf 99516339658901)) (node (lf 66524279136309) (lf 918839882200645672) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763637916) (lf 107758515421196) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105591) (lf 74774038790152) (lf 2105591) (lf 2105591))) (node (node (lf 1279039888305635340) (lf 1135039058432458864) (lf 9002920936257845018680) (lf 1279039888305635340)) (node (lf 516155) (lf 7527136372163099492404) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 14765514788) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7248052236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 990893083023835156) (lf 11208351879)) (node (lf 1035923583015338118) (lf 783709903683698712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 981890278326222912) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 120959433957444) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 1134996725959720976) (lf 1044942872669356068) (lf 18143082815497)) (node (lf 1482805) (lf 810733700471226396) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 860268901815189512) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 747672307484426248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282175639) (lf 100066497560630) (lf 107759387836458) (lf 12282175639)) (node (lf 66524279021593) (lf 6443139112) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 134148203995148) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8560117987306438590472) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 810727101253877776) (lf 909834884116725828) (lf 778267)) (node (lf 12953526433) (lf 981883680853753908) (lf 12953526433) (lf 12953526433)) (node (lf 136355549880550) (lf 1004410480183771174) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326251) (lf 891813885987192844) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 9002920916466635718676) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 819738701508034584) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893165199) (lf 963882476886474828) (lf 13893165199) (lf 13893165199)) (node (lf 68727329300533) (lf 120959567388742) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 14764834852) (lf 10134659219)) (node (lf 12148170901) (lf 927827291588378652) (lf 12148170901) (lf 12148170901)) (node (lf 991329) (lf 1004411577682149384) (lf 991329) (lf 991329)) (node (lf 16846250203) (lf 7305577260705321746440) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462613) (lf 105559559266368) (lf 7453367409167124955186) (lf 101715094462613)) (node (lf 1116994424628740248) (lf 7084387489496965791790) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 990902977823326216) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 819734303461523472) (lf 1098987168515063878) (lf 1826967)) (node (lf 1026932878448541828) (lf 7896071254737473241142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590604) (lf 105015306240042) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359035) (lf 1044946171204288524) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c296521f87de487a06ac3ed01a94cce1b89332a61b0fc4986525f8aa2497a944c233251149d61e492748bfb08c42fe5343807e49029a0c1d101111eae44d87aa84bf16ec12f47b78f6e079a99fd32f20724cf62629130a67715c434d47d191361f4298cc161263206323fbc89b0fed4ce63d28892a66f017c06892a0a66b16e42d886dc85431d4c150820281ab019c2dd841a81a303540688022a6670f24359815f06614cc625c84c7098641aa258c3f109614cbe26384c320594cb6105932b833a06f2994c20d10d606f43d9c8190f654c9e0d186f1092a143a982d30521b9138e27a84e318b1100601e84008c2b13f427a84e31569184e30a86130af54c961e4815f0659226644d8898a6474c8c9928a4d068a292a992c35d06962caa991c35f06920d6c53b53218b62176298fc05b263b00ec040500188be1194800531ba0e612ec8f34b338e7e1d1c39344b18cce12c2541cb3315054c662a8922d261e1ae426d44b1821e12c298bc1e903e6062a3efc80b0fbd2cce98b835906862cca98bcb4d068e301a65bc1f103fe062a541ca8314ae0d0454a4a23944632dc24a8cbaa62b04142595313a6164c3a988c01b01014c3e02d8260a61b153c2a884aca61716e42da8752859308bc16453098436062a983c3f1020a12c2982d01f097e43da946c76d25194c0e1f884b0a60308840c952ff87da16bc20b5255846216c412e47e1a4aa1f8297ec0bb0535169e2d3864f06264bee2b182550f0e21d297ccbbb244d0a1e116808f050d4bde310861d0af5489e116808f05193fb67fe8fed08be401a5e6c08f08c649225ddd24f0f1929d69138a75179a2ed41ae8bba979b0d0c1a58bcc94eb489c53a8a67068a29a297ac7470e7a1b8a979c7590e214bc60b084d8a4930f9c2f5924925d547ae23091eaa5df00cc97452ed83d207cc0c652eb845a025c14652e98b120fda973c4650b1217a41f1822d011e00cc14687d707ed208642e8820a5cb07a40f98192a5c703e401a82f309824984970d25d02651e9642e87a4a5bf18fc31c8752a5bb08cc0ae810704c215c416c52db86be1a1a96cc7250d394b5e41187a790161e9a7c3cf871f2212f47b552d58ade15c4382522d8b7648b2969c12903794b4630583c301760a621eac75b077a08641ea52cf8eba0f4a966c5470eca1552965c58b0bd208b4047823f05164b2692787bea58f192c26380f702660b243f487a0a58b4a943b58752a5870fb42a9855108354b0636886d90ea54afe0b984c702654af604b828a8fd322843f452bba57609c41359098a577447c13390c8832b06542c7858b23e50656870858721c506460c881eb03294ae608784b486330f0418c52b789be13ac54c5219877a486212fc23100ce0a7c12f52b5863a48b2959c80d256322d43f052af90c24ab645487aca557088c954c16103254a9e319925510714a9637a86f30af54a8e2f68624a54308c412f522d846248b294fc5930dae176294ec1dd01c94a6e0cf8510a533182c31952978c16090c14d52958a8e086490c8555102a219e4348866a5270f041a09218a523057c111836d03254a3e37881a307191c061e38701251b184c3a9528b8a9e0f1c381875287ff00fc1ff52898cce043c16c527d8ac649f42ff528785d6132407b8134a50b0d641a38bfaa507161411e478b8f82228c3c546e58df21d4a370c6e50e7e1b82940c87b0f8549fe13a823a8ad715ac2b28416a4fb21e4450886c847f08a4018823ea4f7179c2fd52798bd217ea93bc21b031d49ae40e887b912e21ea3ebd26b0fad49d635e816b066149ce0788084a4e308ec937c5cd0bf549b6114823e905f20bc935c8a1103549a600c80130109499e0c1817d040549962c6803709920fda931c4c101f204d2930c58f05e608fa92fc6bd02d613623cbc8a711521e5a92ec7c50f4722043d14601905e22843c6414d8d9a1b4c3a941478dee14aa044c14d002a051a043c0890022021a2fec5b10646018c13045578c02155c2fe525ba4b606140a1525ba4b2080c0bf8142a4b3040407f8202a4af1fa4450888ea44b154c31184828f9f08cc18192248f0f1e1c3e7482590ba209292ac8b51105494e450882e88070fac201524187d64902928c5e90bce42c2927c8a10fad0ff61f583fca49b0f5c1c1524b8bd2492a002c005000217a4145487782c2080a424c5e90bce456a3bfc77f10911de63bc88768fd71dfc3f5524b90f217fa924c43f248f1e0c3ee52458bfe490e41788a110f11f3645187cca483165c201523f8c82176a41ac10302951e0e3c18834a47b0fac20047cb91421f2a3ecc8970fb148ee082814aa47303a491bc8650f3722243cd523582ca05a4011523382ce058c011523182ba056c011522f8176039a916c06704c148ae1de83d48d470bec08182d88d3b1a8c2b4869ca45348a41a88339069a2cca914d229180e0cec5a65229867e0d545955227a44e48a41ab833f14ed48a69138c07067a2a52913c35106720d3c5414a2389ee13d426f8ab8943b288c50f84e914394896081865d05b1488e5508c8709d63202910c21b02be064a90fc1a7035611628ded21f237a11948d1521f88c611848d5423b845208ea65bccb709ea138c65a4cb79982137c65b521d896e420290dd21b243a009c0158f98a43b486c77980311db5486e014802f006a3b7290cc21907a5) (ReplayFast.packedGroup 6 0x4fce2c9869ea7e3215443053efa45606fc9f6c7b110294fae30592970fc218c29f4c1a5034e008a9f3c65b260d1ed63cd87b49077215441d531b8b9a01e498d53e58b2e1a7a9f1c5ff27c31e4c43f53dfa7964d329eec6b50ea54f6e3088472a7b319843a953d78c220a629eac7790f814f4e3c187b8a7a31dd43df926ca79f082435493cd8eb60f029e5c86511021e6c42f92b10176182c94c88a704de039a9e4c19d0dd60e3a9e3c597247921de2a88876a78b1d749e1d22b0e264f0643a880ea77f04f409c8022a77b01dc07353bb8dee06ac9c153b984324b1a9d1c76727454ede3e48822a76b4ac43ca53b3a4660cca9d8c0c708e94ebe10592c6a75b1c0c29753ab833206f2924c5430a591aa6375819d077e1d6c106854710be21843ff92ad10ea0e3c1c681bd037e1c4c3889249011e17a432580f7014e17ec43c924f0fd21ef414582c90d52183c43753a982be0cc29b3c60926cd4e9e05e8475084e18ca9d2d22b26e203929d1d37727432fc4318539f8e261ece3d988b0a73b07b40fd818ca737057c19953998b624e5e02d92a0a5c74b8c1e053958b624a82416c7b310594e4e3ae922a81c34c4c0705391835614b29c7c60908e54e3603c80e6a71716ec20c5389833e1ba42885387901622ba9c2c0bd0c12039c13a8632a707111429653818b164d249bfd2810bfd4df64458632a6f711149bcc1b30e0614b231ac121037918be31a872b0c5d4dde10593758ece48aa9b9c0bd2456039c9b8c79d10294dbe3b4922aa6db17343b2935725314b1e3b492c6a6d706449b4c15f06f54d9e05e8472a6cb164c2ee5363910218ca9b0c19d037d4d7e0df92af07814d7637b852c97e3205c44647a9a55a1ea25f2cbf109e62f929adc05901094d662e686090c654d5e1e0935590ce222a9a9c8390f294d460788086a66f173494c53278c220a6a991c5b1261d4c6e07392950c654c660df80e926271e6c3d752fd8efe207a977c6e90a1d4ba60fd8192a5c71c4c96ec87510c14b3e9a6923701cd4b1e915881510ce0f0295fc7df0f75016602b805904054af63c087b8a53b4a740df5239a4724d3294dc1e710e14a563cf888ca52702f4073528d910218c2943c80910d54a0e087866705b54986008801b0295492638885870e250a861e582a0944708c498c46158c2a288a2d3c22b0b4d48be1189312a43b08bc96351eb84624cda541d331263522e601492be877b0ef494a48b78a924c9a45ac46323d522ce23292ee8deb1bd494648a9812e4922453c3c325f9228e9918a829143057c96e489b877a4b3a44bc22925c522461f192e8911317ac95e48878a924a6a434c03524c12176114928290b31da49494819806e4a1a11bc229046d0a661e18298851308b4144428d845a0a32147c22d051d0a2e116828a88870f9c2214555842a48ba1e0c5470aa90c6e1e0831a84ab08ac12a42538456094a14dc3c305350a5e1e18296887f0f9c21f431787820c5a1c5c3bf071508f6114823c847308a411c42cd845e0b32165c22f05950f4e1de83d287a30ef41e843cf877a0f3a1fbc3e307ed128e1f484a2881b0f94206449f87d2127a253c3e9094d12861f484a08a23152428844738a9a11ca3c4c8190f11205e40c88169013206440447fb90321fea3cfc8190f3d079e43481e68f6321a43d8483f90d220fa405c86910b11e76434879c801f202c00747c990161f223c9c80b0f251fbe40587ee8f0321743c0485190ba21423c8c85d0f21212e42e884a91032224443483d911220f2415c88910551f9644487e48fa722243e947f191361fc2414c89b105121d645488a690ab22a442a480191522002437c8b510dd1e1645a878490a722d44294839916a20e23ffc8b50ffd1fce45a87f290e7220444847fd91021ff2418c89710611e3e44b878e909f228c42747bd91421ef23bac8a10ee9210e45088428e7722e439d4871916e1cea437c8b30e75158e438856290db21bc2b147bd90da158a3ddc8750ac51ee6439856283cf1eec0f347b58f72079a3c4c7bd03cd1e163da81e680ab1e2402a400f8f0a003a3c0c781001d1df63be800e8ef71dec00747778eee003a3bac775001d1eb610685470aaa218445487ad033a06f445386eb0e22217c45a87ff05d60e361df838c871f0efc1c7450f8a92143a23ac54d08e910f61f3843c88830f9c220443b87ce10ea252c3e909491006262921c87d70fac20041478a9e051a987c231261d4bc62a892f0a62b0fc498a534f8b2a438295ac5bb25694d3610b92cca6971da490c52eb8bd64baa95cc667257149961f19264a693162c11f534780ba15aa947c3bf251d0ffe1f583fea68b165491e4527807e0ff2151c3cb0545120e2a9848288b7153c29343fb87d60fea1f7c3ef08b511561f7845488a70fbc22946a384661a8a197c3c9065d0cce1e48332866b0f2419a44ad87e212b21ccc3c707310986118826084bb08c412e42638462098a16ac23305a90b6611982d8896b0fc425a44af87e212ba12dc23104b510661f6841889bb154426e44db8aa2136a26cc55109b10cb61e4832c86630f2419842dd84660b7216bc23305ad0b6e11982da88370fb420d441787da105a209c3ed082510561f6841488af0fbc22b445987de1162259c3f1096513562a884d489af154426b452f8a9e14ba295c54f0a5514a62a785288a5b)) (q (ReplayFast.packedGroup 6 0x10b4073879725e50d965d98d69060a0d924bac7c510e61a0a1b2cbb30616366c05f8df11bae09cc3a28751078a37e436e86c516990d2e05f8df11b3633a413a811303fa07bc1e28dd703164ce205fcd9b28c6366ca44803517660b7c93687c7069637e4a4d80bf07660d9205fc7a52942366c01a822917660b7c66783c707760f241e583c5026604d41038c55183e2e145fe89750d2606740a78c5328761fe40f380c3017e1e02a4dc70729360d96a44834b1bf213146ed85931b362ecc16f803524da1f143fe87c70f220fec22e8d2d06ca52146e854a388da0fea1b2c5932912366c5d982df02420c1c6eb84bb098a37a46ed865b0d321afc1b2827128ea33a2a4dc34b1bf2366c5d982df291200d493687c70f4a5284099830702ea375a1a5cded292a366c5d982df291200d493687c510e61f1c41087a5293649946ed94a30695525632594951ba5528e23694a686975224a5083c9078a0d2c5fe54a181f203dc6f4949f1ba50d2e5d982df0d0e366c01a813329460d2c6eb549b9b362ecc16f9489006a49b43e288730f8e1e9422e949b2942374c07b864b2946529e2648ddb294b16541fd54a39b3600d45d982df07920f1434381330d7e05b41c054a185f22ecaa4dc66b1b362ecca4481131bae0c34a4f8de9112e05c4674949b1a59527e1e383c9293b043c33382dca93737d422e84651bb652662ca9497807a100aa4ac3c70792191432482dd021e37a2a44cd2d1ad22ecc6fa94911b360c2c6fc858f05fe374c16f934929121f0c43d85fb1ba24d243e387910f7e493c01892cb244e023ca4283870c1602b410488a7037a1ec43f35493807e4d12a48c5e91ba1523ea4080aca91311946ed8595291152361e583c528e14ce60b88a4ca5b7192c07b933905921fb43f487a5111e4b6c0995339868e0d2409993390d0d522e32e82d6a913117423283ff1bb5521e9f080b0a90b023c05854818f1e1f0aa3dc6c317c95186099925d10b9517e01a813324ba08f2a2ec5af08314876082814897670f1c1e483c528be366c5d98dd305ae4a24a0a945d0cba37a46b48bb5163e37e444b816d06b252025d9cd9b28be1d141e48751078a2ecc6fc82e9176a2c7c90e8dd706b61b7c5f2521d8792517c1e28d9b176637e4174864b28ce0de41bd816d28ca51840c38d69006a4872a30c6bf03fa07bc674818d005651ea5d9cd9b28c2366ca2f83c9078a2c7c5d985970b26376c6f8827304ea375c6748379030e35a42628bb697670f24a2f83cb16e60f1c5d98d9b28ce34b46fa8dd100624d2414282830f8e1f0c3c8887b290a117423283fb1bb552161e383c50bfe02c438381b7077152061bc8dd6a8db51941bd54679b36518e2c58df4a8bf0f241e294671b3651b41bc9481030e35a4a4294630b0a163ca2f5485898a131c6ed8df92907165c1f5546387920f14a3683792902061c6b494831b3600d40b6946302661e8c3e2926ca9070f1c1e480f501ee0b546e9548187920f14a3683791b36519c35f946303fa0f1c0f78ce9031a00aca0a8dd3085e37c436b8df90b1e192ca3dd47b28ff1a1c44a947d8f9249b2a3dc4c31bb637b4a3cc59508da0ffaa3bcb2506822f0aa3ac59507d551b66eb8d9b28da09cc1388df119d251ce1e583c501e251c632082b4a8db518ca368b28a8df196c98a546da8c651ae2798b24a8d351a41a0834714d151a652483431641519ea3183c9078a2f941bd8dd7068a0d2459054658e8a1d4436d54639b365186a2e8dd307920f1417082e705d2375c6b48df906f20dec0c386d719d210bc6f8545d878e0f24a2e545f9be21b5c6fc545d85ae505432e8d691bf20bcc6cd545b87920f2ca2cc05b04b51aae3058630877f0efc375886e82b3056435582b906720c6444d94578fe62032a2ac767274b08549d25453a76e08ea254c571082e12a426e53d98cca4f62389c6eb0e254f6e06393daa8a305840c6544f83ba039aa26c6e90eb6083496ed2dd2799512e0d987030a55512606480cb00454dc69b883d2a88f0674a22c6eb0719510e35d8334a8831aac0ac831aa87f1fdc401543d8f921eea168d23300460b4419847af91021ebaa1dc34b029e1a9c18d5439a872472c3639216a8731b0c36491cea86f50d456184ed156950d62778505197550ce27f84f3155d3fb62808feca863139c529542f82d613728edc6e925c53fb627f8ab989ce2ae245acfed116a476c2329204821304340848202a85b0f1c0d48202a81f0564a07542b871e50a6400880ea6df08649b753bb8a624eeaa13c65d0d3d4a360cf92d28bc317dc3ac820d279a4a3497145df8bbe15942f0529d84121e743d8929ca7bf08243b293dea46f48dc0725425808e0952a11c20d279950863748712a83f50240de483d907a2192a0ec32d0d6e0b6aa0dc1dd0719506615c928ea82f0ae41c6541582060b52a09c16b09b550460b084daa5bb4b7438847fb8ff61cea971c75b25c5503e3558318a81b006c0a1540b8d0204a48455353a6a6039a619c6eb0dd230ca989c0e7262606f2a04c7b1100d4e7e0ce86eb273e06fa946c8650e624a32a03c0470b464af2239c47508e616849e9d3d30881501605694038f26208aa00c28d008e4ffe3c087dca757045c9d553fd8076016401153fb830e00ec02c8080a7f300f41fe53838dee4e0a9fbc15f031d4fd62b385750d3d) (q (ReplayFast.packedGroup 6 0x4672a7bc0f90c92128c42687a702660b7c17582f305b2430aa7ad4f521d247f47bc8173112d53d607c84cd084a53ce7ca8f1d0c9208a42518ddb9bb621a2a78c4bb0972423aa17c6bd285d53be2b3856508ee105c00c8456a9db00e493652458122179c2319245087d53ae018802b1dc9509e1819426a92302fc1e483c504d2099c1bc837b030e1b5c6884d338f9a1f02698c65b1a43144c98a4ccb8ed20f025decbbd1a79305e2c7864b047a2fde16487e90f7d2ef6693949f1a6634845de8d3084970c1c34e42498456092412592bc977b03dc1738ccb0b2200e41f184c5177a2fdc69b830729d635725fbc0bf04560f1c1dd83c907960f14188826517ee2df45fe823d070e0a4c14183b107661f1c3c08ae7182e013c10593930f0a20325dec0bf078e0f241e58bb7177a52445bc53ef84164fbaa75c591007202fc11588690c9603dc3e387c50f4a21cc09985050d0d5246141859100720f8c1158243049a5242a73c0fd29cd53a63928542a9cf195425254e588be179c2ff489f902e227a049c76307a5012e11580930096003aa71c72529c30c2c34e549fa93e349aa6fc477091952de1e383c9296d527e15b949f0b22163ca5c83011ce153762b885690bb953661fb926b0bf5527e7278d2129b234f405f803904ca0bb411e87c70f4a527c6a580f9097e3992a6ccd3d1c9e348405f8039293e08ac6a58d3729b6357417994d910d1536e1e383c90cba0bf416b54d98c92130407c87bf0f8e1f1442187a510e6535e2518133295713c43434e4f878e0f247274e838566176a727c2ff282934b600a801b267133f61e583c505692ece94085fa817f02fc5d983c90796534a67bc0110aca48f25d9c0bf19fa33dc5d980bf1a5a393a67eccfd176702fca2d8bb29ccb05d40994bb3a95634445d98eb708da3a0c73254d590fa1e44a584e4f884e393aa69c25d0aca096c008923ca9a31f743c8948499fb33f405f4e83a95602fc696842d08423a0aa67c0352942337aa62c65b260537462f394c4976702fc5d98dd0a99b00e40168ce4a99703dc07c8da1293e36e2a64c08f1c09531e2f592bf25d5531631385faa95f52bc2c285831b5152be73285911b8937466e894af017d530e3bc85d09d53527c75454c1878e0f2408182dc982b0d0460a54bf836e150aa34d469163d29d63628be486fb1afc53a837d1c6552f62ba869aa977004400d8148a8db0f241e2946c847308e49ead3d50ba133f62168cfc84c70b5c16a85710036098aa5cc3c7079239c4a458e1aa96f197418082d6a95f34b4a578e651d06516c2108d10a96b052ca59c3b70d4152c604780aca95f52bc67e8cf7a8b633da67ecd2d083e516c67e54af9a5a109c2168e4e9ba302fc1e483cb1ba2159412e54ad8bd21ef2a55cbb3017d52a6008840291470f241e288a2a94f17ac21f54a1805600a46b1549b802a100aa48c7750f7e08f2911c4cb244613a42788a9ea8c315bc22b4dd19ba202fa6f4c58105d637a23c5c78b047537e62a680c703cd37d607b82e728c137c62388ded81ba189c2464de98c96333a6f2c58f1d9d37863df87c70eea1e9405181349bb7212c3e34dd187920f2c201801104b5366e3c087c69a5b0f241e585bb00ce098a674cce90d921b1c7674ce99c861b0c7254bb387920f2c92a4365806a0bb40b89460817f37b41b280bf1b362ecc16f8ce908ba11b42348ddb1bea34b46f28591007252449a480910f7e1f1c3e192530f2221ec22080b10bfe067c10593931ad34fb40de4ce986ca35a46f48df12912376c674841d1bc133a61b28d691bd237c4a448ddb1ba201742158ce89ba337a46f885af06ca35a4a448ddb1ba2130c6fc8593247d37466f48df10b5e105c23b8de506ca35a46cd8bb305be52246ed80390b2249b43e388211ba20fdaa4ac641091152262ca83fea8cf0244a31c7c70f2202c299cc0f1010537a61b28d690852149c6ed4dd188be37d21b2c3651ba2131c6fc4dd19ba237b26ebc05d0831374e04b85eb088137461b284c51bb62bc62cb94a28f2f02440584365a942366c01a80bf17660b7c1e48ded0f2e1efc3e387c50fd21e9443981350266519c5788df90e4a0c1c6eb834306ba305434a836495e302fc1058bb305be525434486870eba0d741e98dd710220be43fb8dd328760b221b2c36519d2519ca508bb305be366c01a8ded0f2e1f1c3d28135036e20841f58ddb07ee11742a143659b3600d4a508bb305be0d943cbcd9b006a2ecc16f946324d90d963e387a5026605c41838dd686970f942d087bc817f37b41e28bb31ba20ecc1b282df1b3600d405f8df10b0a49b43e387a51bea1e5c6ed8d2d069611b46fc8af124c64ce46f44af187622bc299cc4631bca144c29c4dd19bea1e5c6ed8d9b017e37c42c28bb305be0d9401a926d0f8a21cc0db8ded069637e4a4a846d1ba24ce43414dd1836e37b43cb8ddb069637e42368dd117660b7c05f8df11b3616141b2803524da1f1443994950d124ce638385429ba31e5c6ed8365069637e4a488d9b017e37c42c28bb305be00d493687c310f619dc2e485f8999f1b0c263868686972ecc1b283070b2e0fac1a547979a5a366c05f8df10b0a2ecc16f8365006a49b43e1887b0f8e20843c887bf249e528411483e31ba2023c3c08df529224b2c4598465244e030c26485ff290a17ec05686eb0376) (ReplayFast.packedGroup 6 0x19246ca8d9301220fa43de859f0b3a16842d19077082e11c42218509092e142c3ba80450a721c1c360854120a51b0617482c90d061b1436087fb0635101e3d0901f080e20dc929879310f2118c2f380910bfe02c438394be880f0d942388417080d1e8623185e7012209d411d87bf0f8e1f0c929879110f60d9405687879be217ea038c4b91f55001e0128015002653cc003842f00e11dde83f845708ee109c83c45418a7214ec1da83a705b5101e213901886cb02442f391be80e315a42b3857d07d23c1c7798f091db6192403893490f7e1f1c3e2924f10861e4443986890d0e1c1c3628f031df60d9477c94e70a1211642a08f01036e024423180b086cb0be416d838502e23bda038c2290ad215f416f82e905de3be477d82d905b60c741c28ef51dee168c2f492bf02e1001e2b485670afa159401280150026004407c80070c9201c41b28f1f1dba101c42688430f4e1f7c447877705be0bac78782db070a05c478647778c92498c34481b70e0e150c78d440787d2128c25284cb0a12106422c8f151e2e168404885e708c6262c20392bc86cb192407c83e904520bcc1b28eef0942128c25284cb0a12106422c8ee71dd216842f385631dd621cc3d1868924c61c1c0db8540894308a46ed436585e619241b2884d10861f24447885d0b9e1a1a1b2c3650c9203e425184cb083213347bd436585e619249a480a38f8a21cc667407181f215a42be856506ca01c405182f30fdd028e32480f90afa1594250878705d61ddc3d2884b24c606dc21380a28f0f159c2b287a1108e20c44a58463217e115c23b87869297159421390bd082e53bc23890bf0122224e2f3843e8f43128c26584190f0f109c85e47779126252a250c649218a0bac2508893199d128607c87a080e315f42b284a100e209dc137877721a61f34852477784de09dc32480f90ad2159c2be85651bc2109c3bb82db0f0e0c7495090cb05221064a7790ab0996433411688890946212c3ee4de18ad2159416c82610f0f0be484b477784de09dc21383e90eee1f7442584a3094a132c284841908b21e1a3bbc38502e2378418e90aa80e315942be84a10c9203e42b4856707d201c416f82f105b20b6c3bb884d094612942658509083211642138787870a432c87590e5063a118c84d90af1316168ca634777870a0c3c3ef87870eee378418e90d302e242aa6f0c385214a424c0b8c5e9244d028e25184a50996142420c853b21cd01c62b2857d0942192407c83e91bc2223c449889510861e9425192630266132c0b88419084e01c486582f9014537862be894b8c92333a051cbd11296028c00745c1884e43aa250c0f907d208a417982751bc10d9632480f907d212842e083650fdf09d411e87c70f431e9445c436586ca1e8413b826f1f663eb43e6c31d04c10d9632480f9109a0d9425147a187d219242e080f90f4e1e1c09981711f6653dc187831d1f5a1dde2d194248b830b7c17982f105b23efc7d9830f063a3eb47d7822b0b4609bc02385e925f5128625082eb05e63ec2250c64901f20fa4250826f04ea3eb47d88fbf04c208bc18782c91f5e1fa43f785e9111e1eec2e086868943192407c817302661e843d188430f8a128c42e8365899610642138fb6800f03e42b4857d0aca009400a8011000e3f04778827506ca3f6c32a82e7047a1efc42184a3099610642138ffa86cb03e47e0827506ca3fa425082f91649128613a82df05b20c3c18e8fcd0b46011c12a8d330475001e07c85690afa009400a83e9000e441c7cb822904ea0d948e784a1233e37d416f82d9061e0c748a4916f0b46011c04782550f9a1dda6fad10704523e5c6f0d4f50479128613a802502e637d2003c0f90ad2159c2be8565004a00540098011000e3c8489c93490f7e1f1c3e188430f4a21ec09a81b71f2212847a994e70a1211642a08f850e0e179c23185fe894303e479093490f8e1e9409a8f91036e1efc421822907d244ec17c8f6304e637841d985410a121284265840708323df289dc1b705b60e942a1513985be0b9c7a9913905b63cc41c2826929f63d0289cc2df05da0b6418e8f62800f15a42b3857d0aca009400a8011000e44e423190f529de109c876513981f20fa44c5842721da105c20c847708e2132c87a80910bce10fc41b88330f4e003c3bf8071094604cc32a90c705be11c416d8385216e2f3423b90f4800f03e40128015002600441f4822904ea08ec1b287bf24a6210ca7a82df05ce459c0038047009244e420b841908e2132c25184a10abe142422c913b237f118c21f5139a36e4624a7c9138a27746fc8c6913b29f30c7416c516790861f2c0128015002600441f48775011e0244a7c82d9061e109c8b384190996128c250855d0a12095422c913b063a46faa7cc0130022463422c85090942132c20c8427231153d63e387a5026601c46f0cde116a153ce2b4857d0aca009400a801129e6423484790211e0a3e9ca7a94f9099610642669074a9eb0b7c17482ef29ea414483082db063a0e1481a904104ce53ee2f4823b2592489aa7cc64926921efc3e2884310e6127c34485090e0e14e484354f785f20b62a7ac2df05d20b6482854f3892653d420c84cb24be53e4a798f9329ee485aa7cd00b1dda53de0b994f6a9e703e4a7c817329e553e607c94f7220a53e4970d2e1269153e616f82e705b2)))) (q (q (ReplayFast.packedGroup 6 0x206c3f48823018a335c2a885450a9e3ac41f892b91c56391432587a70b1a0f8c175881901ee1a243438207033e194c16582c90a1e053c42b885b0fee20243c4943b00964f2262dc5510a9e4bec64f40c5818a3aea4cac05d258503160628e690a9e3a1429e899518b607446c849958a9e3a1429e81b7018a39a46ac8033132a3a74766845f0aa2224441187a703a23644621812f1d6203d42574e85818a39a46ac8033132a3a74766858908be179c38387251da610d4448881d10f617fa21ac4c9097a43946c840c58a9e3aec236853b03a24f0c75880c5086a07fc0f8818d099a4e2c74253c38aa2153c257930d002a15a491e53c18b2e4ede01f923ca71715442a9884a953b2a7420e8e84a6c711841fb52fb8a9e329c3a1874f0db613a465452d78ae20b6295fc3f7276e53b2722cccf1b2138562a8854f0aa61154229801f0aea12d24cac5510a9e265475885531c2a0fbc00f84ae9c2b26547588575261926564ca8d5895530e141dc4995932a371a506c4690a7526565548d910a9e283422e89951d7528365548d91141a074475d4a0d95523644766858b1c2a17a4506878d0f261e44927887f0f8e05c42ff9349070a3912506c031155236447668553296203745068e6908ce122a506c3e90a9e4afc25e8a0d1d754afe2f4858b11664b9c411881d070a1f2443d93490bfe391616f870707720f5c72282ef05c23b4c71592638206488e32e82da95533b345548c43215e39a290cc46b157d42be2338abe988700bc07c83e9097e42bc4594a0d941a3b4a554cebb036e153c29d84691d751856383853c818b486462180c5086a2aa490c866b0e861d3c30a86e3066e12545558df107ae2a32554c54f157a137c55452198e861d3c91186db1b221854872cccf1d612a762a885530856105402e8d12818b031475d84350aa2153c29d853921ca2a7454c84951d624c342588ccf0cb638ac6c88ed305d60ed45354abf8a9e154c22a84530026159c20140c59d762afc6c8845d1d9a11a42368e9d1ab239a4017858918b60fdc40e887b29c9030606080c50ee92afe21a854f199e3ac490c8abf092a2ac290ccccf1d62185475d853701121a4c9314615886a15442a786152431498e6678eb10e861d3c76983051c8a1b7425c86c7155d473e3a1874f239d488e76984350e861d3c36d84c724332abc2748aaaa39f1b6c91151bfa7821c3a8b7c5510a9e252a8b3c5510a9e154c20984150ade00641f7513b8072514c1fb4fe98206052265bc65d0d41167606393d6886b3aec2ce846d1cd210d462d8d91199e3ac425e8ed3191b153c0e88a0d8e4a14f22cec54f0b3926560e8853a886b28342a88aa71d7610d4734899527f2149c65b499588da3aea21ac4351d3a11a42a890bf18e910d62a78551193e32842a98c8d132a10d421c8fe9194618247668d59116600cc41187931f6e1d940559139841a3ebe7d783c09fd3189c2a88553191a153c64f84351d9a356401987a2941b15445068ebb08da39a47f483d721cf312c9dc8ca09fd33fa462d8d909fd3333c7f450afa5ae04ba506ca0d056642ba872d0e51d3a3b342318d58a1cb153c2a9845308aa42fc2b38013080639a285fcd5908ca3b32857c55309153fa625b8eb098b7132425f8ed3188734bc7584a1b8aa61222506c551141a0cdc50d83d718b5286e2a88cb9077b1da41de4a0d866e15442a983d7215e1d945068c4324322054409886711024d3450d82a71fd218ca506c76507ae0cdc2a886090c66223440b934b217e3edc50650bf866e18243b28633111a205c9a5888325620f5c2a882a701e22d145c38d13018e0a6c1338dc6a15f0f5c19b85510aa6325462c904314520a9c5d385530aa232540638337208628a43b386090c6603c44458d13107e109423a50438ece182410a8ffb9df20f4a7f4c5510aa6182c3048b989f6f1d949a68fafa6aa18ca7c8c76707a13be69b188129beb03742474df184321da4374889b1bc34f0438845038d7e154428194349bb7016c6c9c03b030e4ce2667c5510a9e333a697c65b2619333e08284ae92970fc495c488f9a8e0354697484b80ba10523fdc75d0dd24f0a3d1c5e70dcb1624a6c46538ca61bac16544a380ce4e2a205c76f0dc5093e3b686e482af1e944258d9280ab1ef4047822d249e489c14583e910861dd425284a302ae030c127840b251e200402a477d8efa0ba41758ef28efb3be41798f0e8ca3194432a838c814700f405187ef08da3e42051c7fb0fde252c66784c10c9203e401282f30b1e223c2c782f3045203e401e802507d2028c3d18f930b6216bc7978f7b00a61df404884671f05252e3fd8045007a252c78f80a3247e3e4a3d1c4c10c9203e443987a30efe535a6c9c13309e313c425140a38b1e0bcc32480a30d81252e3fd87ef1296333e236803d1e35252e2c384c10c9203e401282f3111f4d2497087bf0f8a210c43994ab09451fee3f7846d007e00f478147ef808a0fea3d0c6f708b51e1e3df823a8eef2a642818c788d8308a44344045807a00fc0128015002600442cb83f90b2a001c25d80448b3b14e41db853a8a83179c23183650f0e01c6048846301590116a78804509723c22022c5690ace15f42b28071008a12e43bb450b8a72150c203c1ab0a5d01162039091204601142f59042808b49fc3e288730f7e494c3f490890452) (ReplayFast.packedGroup 6 0x364e5f084eb17b91fb668987ed0b4616842178c908fdb2ae42d085a30aba166c2df938b1bc64c3c02d87cd061e388450d80fd05921fb43d28c9f1adb00d40994d25860e2ae2689c5a10b46344c692849a9a2716842d185bf0972131c6898cea9a4b16842d185bf1a5e33ac25d8c9e957316842d185bf1572327a689cccf1349340e71080d51ba92ae60ff81f10226063c2d085a318b605d43a785bf0e861b8c3648ac30aa22ae2675c5510aa637ac06a8e7c999b16fc64f4ca9a7164c3c6f14c9f801e223a648c5510aa633fc06a8cea98e319ac3a1874f0b7e1b6ca3d4c5b8aa2154c71c80d51bb1223e2a88553111d286e2a88553193d26960078d2490fb085c91c47b5845a15fca56400f89e2003c0258dc3243210a46d64651870a4b9a278c00f009613c48b384231d1113c600784f10aa6362c2348a1b0b870acc24544f189e217a40078031009616142a785530b86385422a84530026006400f856f0ace4b0c3da887d04764d246ac827304d20b7c328926e90fb17a42a987c70f861e4443d94b11bda17ea3dac46507fe00c42c282291ca6269472e83e50f6a1efc11d8d5904e609a462d47b58bd2493c3de81710caa19241c28e1f106239d2328c08f10f221f492787910516521414881b72542050c67581871bb1170e22e84f10bd200c402585850b8652143c9879110fe1f1c93845c3801e13c422e85e90062012c2c2855308ce170c2fd86270ca21f1c3c88df52961194601885850b9a08ea2e1c5e9011e00c42c2822910f221f443f924f0f221f240b8828b296208ec6ac819d01760824139826918b6039c1f18795083e170c3ff8ccf22ce39f432887bc8f0f0f5c15a44f1801e35b42788e1108d2153c29d450d8c4e123a278c1d11c21133e0818142893b0824989400f9b96003c24e878709e2118c2f3809107ce364c025857f199e36dc267823b269209cc13482df0f6a143250ed25306c91ed602587430aa21d3c2a980f11a061b6c0c38e4d18e238f46ec84b901aa32942668e388a1b3564114857f199e15442a785531a12347c675864901aa33fc0e885a10a7a1c1c93e44cf9b96003c24e84f1199e012c2a78dbd1b9e1b0c2678ce71a26371c6d644cf9b9e33343a185510a8a1d3c2a7855300d203c436d84b9195a28746528ca91922085c05e84cf0a1a1ed26e5c00f191a12726dbc54f0f8e1f0c3c88dca9a0700ec988814898b733ec71b8ddb1bbd13c66c987871b6e3234025854f03a2316c68184f098b7333c7498ea70c9208a41f4804b18b615fc6f38e3b04e608ec70694ad0f7d379e0e88305030e02226e5c87b016217fc0db86149b8f10b40254d938062009c0198dad19ce360623693f88f0f1e1c0188dca9ab3161493f47879b2634647508d590096372c13a85850f0e360404883e7045216143ba823b01ea1f1c3c88dc7007e10b47374dc78aa6052c0db80a90162037422e848a9b27364c7504d978b0a08ea6c9c03b1ab2364400d81d10295364601d92729ab302441f38ccf1d66012c16f8d5905f6372c7168229006208fc07e87bf0eea010c6c08d931a3136062a885530092011c74480d51bed35661858e4905be333c759804b1db2160432486c51b9608fc3e2887309721a1a689c1d11a05335e078848a993f168c2d08a9d9b3a03546d844f1953a395a24ec00f09e212723dac7b501cd13c62788d79083e012a278c04b08da109c9fc8ce2893b3604007804b1afa335c6cb85530aa203546b5938b19c6011c137802709e23614115809107ce327c2bf85e7093a1efc11d8d66893b1dd424e87bc99af35f46898d7919ae012a689c5530aa203546b5822b01220f9c0258c9f0a9e13c42368d850a721c946cb8d990afe179c231864927a5340e236853a801f003c6c54cd7a71610b46714c9f8aa2154c2d185a11ad603546be4c718d861b247264c5b8aa2154c2d185a11bce035473c49a58aa2154c2d185a11bbe0354729498b999e397242bc0f1263d126e2a885531bfa0354747440982060b6a007c409001d10de078848e801f003c0188dc2801f3b1c6678ead0c92012c42b85811d3202441f387430aa21d3c2a78ec10bce1b6c25c86c3194a32a44d2849b099a1eec21b800e90af15442a985a30b4212666f780d51d0110de21b8e808813362c9e08e991cc611bc2044437808615442a9841488131184019804b0b0634bc756809107ce15442a78553157e31d463b8c7113160fdc24c849b086e206c3ba87bd0086102442b4abf9a5e12dc7564a9d885a340a11fc585047d215e2cd92c31d0120c632e810306060b6a329c59129d9140ea4294031121031628185510ca63292025c04b153a39a42cb80c5276e3642062c04b153a39a42cb80c502e60fac68948198a9e1c9423685388f132d0c1a18b2e8097012c3c490bf1cd11e260258d590f123a742318ecc8f13117455f465389d632b2165c46d0805012e75d804b1cd20b2c062816d0aa211b48e78c7489e315442a784af261a006c2b892c285973b4c16584c71b2110d63bd883106c90b2e7698ccf09723ac2025ced3086a012c0198d5880973b4c2c683f7103e21cc0258649059613c434382f31b8d13c60628ed3009619242c683f71036210c16580f909e10b2e06285051b223b4c02586490b1a0fdc40f8873018a05b434382df26823aea025cc5b1da616341fb881f10e6)) (q (ReplayFast.packedGroup 6 0x67c3d9c7110f6606f2a7ac68117c90e2e375838aa72314d49c847a98f5205ea9c1c16b06694ca67168e3b084e070a571d38326522b8a9c1c11f02422f8a994c12516093e761748f9ca0334ca41e04e2d9c5a4064a7a91048387070c9c1439b873653de16e830ca9eb0bac17990c2a9e73c741748f4ea9e3087447a54ed82ca12ca22dc52d08b606bc98150199c5a408271dce3b203153ae216842721ad539e2758ca29fcf00e41fb4fe1a37a3f9c7ee845f1fc15396384886ea9b33e4c7c084631dd9535e2d4840ca98f117c44854bf836606b425954ad82d60ccaa55c5a10ba13fe601c823c9fe340247f8841f1ff1526e7c991ef084247ea002c87910fe493c3e4800504755246903900908c247baa3bd02905d240e298fc10b263d51ae105889a90ab2154407545b821212caa29c0310efa52c2057c031015e1df6a40823a83ab07547bd841d1edd0756215842523ad070e3be8f0905ce3d4a0e0c1c103aa070aa1ac035047550ce17984c91bb11eb63ad87aca863018c1305427a3963d8421691aaa8270ddc04350ed85d6404280cd0ed20320bac85e5403a5060cd29ebd0e11f7e118487953d38a621c9a9e1c1b307314e9e03392a0a72711947d653838efa3c829b1cf7d1f2a107c7b8531f87220b6a989c50128654b6e86492db1e2143ae88190eb083e4382988d00f261b0bac84a52fba5f63c4c20e8f14a5f7109421590d6a5c33c8421090eca5b7108486547d7a1ca1f5c45952c782060b62059c427085a475a057c0b3000202ba961c05d25fd482e90590d908c63ed2905c46508be3ee2806d1f32416118480652bf80ba105a03ec02b00f94ae601892e0a5670f9ca63529785e24b6a732c2151cc9305e1748c168f47117c3d1522fa8b648ba6f5c2171bd537662c88dd8a4ff00c411d4bb7806a2eda938c03326c5093e1e3824ea4df0c24a48524d8b1253926fcc3c31bf148e610b92c6a46f0f0c94b4d598056356290cc03929d5473e1059392a2cf14c49c148b387c622ca444c22d111137ce24d8df2a1cb023c2f4828aa17f144c22c4ed9a4b2052a769c6bd28253b362d585ad0ea53aee353831888eb0f0441e84749d670bb41788f209d63173c2e489329d4f019420a4ea183e607ac0e944a9803605942544e9d8bda0fba749c5b3082d3a1603082029cf313cc28089c89cd339a465784fb158939a62798501156139961e792b3114d39161b5825c9c7738ec17482e720f138ee82582f3231138b6716919d05e64142716c2e905ce423a715d1d905d245f270ac0bf04d20994721478ba8d62ca203ec2670f1601f2706d3d905b523d62a980cf040523ce47988f50af5270e10582150422270a705ce0b1c1a2f0c08f8a8c9c1b04a40908a689c1728f456e812515e538265d580bb1461125624a90809bfb0ae417b4df78c1202f440a88130f3a20fc44093a701cd37b630d857a9bd702ec91b934c9bcf02f430484749bc7197434c4ddf8136146c22c4dd980724afa6eac7410e921c9a6e5c76b0db5371e3048fb6992312ec26384c5192239d26dbc20d0379349610b93cc818302f4060878d0159344e2b4949a9a07192c1644ceb85e60bac6d14ca985fa0b6264fc36d031d32466978e5c976f0bb411e4ab9860e493250dd477176d126e211849a90d308a443492c91111158e18e82cb87ae0dea062c49b083e031469782cb09763972062ca1b0b0a08a4165849b07ca03142a8854f0aa62ae46ef8e7505e6130472e83f1257212bc9868e1f01ea007c2b886450aea0fbc72b842719f64c3c18782c90fd6158c2f58e089573107c24d4a9d861e098250dc2cb143636b42648dce9437286c165849b1a5e107c72e4a1b859612fc6d642cb89360b2c2b4930d0b2e286c6c08a9c932b11b41fe42cb87d6126c2a8854f132a2a74257801505952a7621384bb1a11286e76384c11d59209641287c6932b265469784c71d8d265625d8eac8937126c447c5510aa62a7224dc5bf0936327a3f6c31d06f5126e24d8c9102e609d408981f103fe06342a884f1a862295224dc0f12716378c02d849b0ae215bc2a8854f0aa616fc247848b0c4e11740428e8900260054012803b007a0fbc25a89a51ca639e467584bf0f45126e4ca8db1132a378c2df849b1952327a24dc7ed1572286c62d89950e861d3c2df84f11ca6340c4d2888f09361b7436282ff17c9223e3a1874f0b2e1b8ca1344f18fda2ae450d8c5b04e616148b78ceb07d226542df8039047a1f1c410888f09e212fc4598e889a071fb455c916f19d6286c62d803504e6161411e87c70f4a03e425d8e64999b130434347ed932a378c02d81ff0e9e0adc3f6833104c11fb64ca8de3261e4e5c6d88ccd0b0a0b9c1488de31c16223c01a808f24da1efc92787e90516157c3f640c58b7e166c2d185a1085e32444ca80c5193d286e4ca8db6818b168c2d0842f192203142cd8de3143632a617382ed1572349462d4c71863a0b6400d87cc957315442a98d028fdb0c3c18e8e2101ee0b22062c0c50b42168c3f6849b0d861d3c2df87430db6344c55c8c71134a286c557818716c609d46484c71818a16842d187ed09361b0c638874f0b7e1d0c36d8d131572166c0898aaf03fe07c40c68369195103163a785bf0e861fb436d8d13018936de6f18d2580b61f323f6c5a10b461fb46978cea8fdb344c2a88d250fda) (q (ReplayFast.packedGroup 6 0x584630580bb2635583e2b285692a3653b4259801b082d583620995492c1716dc3a95571a5da074a8dbd571236d069e09e81390796034410181a7277d056610a8158ac1308c41515607802e00740425605842a529ab01c0610829580610a922aa7b708543b38df72455410e30893db20860a6aaffc15f031557f625182a2a4bb00d411e812da4ba04b2afdc65b095957e6305886eabef017404255f596c617245b041db902220343fb87ff03b60c62a01c16b1da6497c06094028ba717542e992a4a743057c1c15043907e1f9a24dc49b009504de3b393a107a104c609b800302612f665f18bc313ee410c5ec55db8b5e176a6cdc22904ce011c6cd8236a2731d9489c55a786b20d0453f4c6d8eca1d6c63655778b9a18baab4c5912b4d554e3b09568a96b083cabb54ad8ebe554a9d8c611276112a635a84a885a71adc16953918dee4e429d3c6bd295903062dd93a6811b0234060415781f2055a9f5c30b296930361e193ea97f7576c6068bfb187930361a0835b18192fee1a48bfaabe700dc3d155f188fa3a4aaf7c35906b62abaaf6c26d04e64282af5d12904d24352af4d123238a09a486745ab8b5616542ed533184fe42163e8881095072a0c99884c5096e4212a73d4e71955579e02d95a2abcb026c29081b4a1f7579487d9024abcb12f4264901cabc747c413491309f8f3f1c7da82691fdd578690a910104d2450a896d12d21ba09a48f455d186b62b0a59dc19f033a2ceaae2d5d118370d041ad8c1aab6f5714adb827504ce44fa91bc0c7246d16d62da825ca9cf539c5568ab789be2adaa73c4f729cd577e601834715214d5e6028347152518c63b293570c61575e2728b66abab575caea92a2abbb172c77c42fd85fa0cd2596ca4f167e0d0c59655db96ae2cfc1a28b2cabb3576c86995d91e3d576eaed95d904ca3cbaaedcf6104ce449aaecc27104d64292aebd5bb25963c8aaeac26704ea4b2c7e555d3967e0ef45aa55b1ab62451488182671f2556c6ad88f1f04d23cbaad8c2752b61529ea539374aba3319c1a48c02ab9f2d24598834516dd5736773841f1dd9572e216842123f932c62e785cd1961529e5f89588812f025ca5355c98976483a840c4c709724202ae3c4c71df957167958f1b04d23e32ae1cfbd04ce3f2aae0c27104ce44a2adfc26b214d56f602992bcab773b7c1348eecab733ef41378facab6f43f413790a0ab6b43dc80f84c1220156ce87a8889216d2d4e44b8f8893632d4c2758a4e91f723ec4d884eb136d4276878826f213956c6852826f220556be82b9065097a4172ad6c8730fb556ae2c292169e5b428c7928f1d1e1609b47884f259e4a09cc1328f2c9e4b3c947af50a3ab5609dc1358271214556aead4909704de4342ad4c27504ce4492ad3c5890b06440aad2c5850b1616448f755a38b6a4a82792c2691e49470ead184c9097e470aad1d1ad09824692ad0c6490c963d2a87dc4bf21f5567e32586889e473cf41348f22ab3b436c80b84c121c5566e184818cab33173477c407d808e01f27d7c7651f5d54f6a9e959789da13fc5b35595ab2a13fc2808a56ab2b29542828b6ea5474a8c137827521254a8e8598267221d120624092a2ab2748c40c95591896e130c7c555738cce55caac7c0351df956362c89452a7c717a404793e3015956062c48194aa975604aa54ef98ece3be49bb554fab1a321aaa5d54f2a95563654f84fd18f1562e08484aeaa6f086410888f6a6274c4ca9b8aab09f22b0aac4c7670c614d569aa862eab0f10847fb5585aa6e4c4c548558397e24dd2ac0d54f0422082c520557f8dd2067c2875287a8464a1c9e45409a51e5024946557d83e607ec04e92309d773aec0edc1db07194d7e10b80a726bd55ee941942ea537014c12a46a58d4a4a6a389c5f70e2555a63b19568aaf302f405d8b9aaaef084410389d2aaeb1ba4611470d90ea1c32ab9c10f096555c67b18421235955be089830ca9ef0e7ca7b54d780a6535aab6c75b08e954de2829536a9fb1d243a694fcaad7107c71d55698eae31a2a87c0312a1d559e84390fd05ce4652ab2d1cb1fca11948d455638ece0f4aab0c5730aee1892aafc105028955760a78316aab7118483855598bee4b8aaabd02305d64312aaac65d05b1554e3b0876318c955461749052aa9f08641068213147955367698fecaa9316cc20954378aca55227f6cfed286d5436a8c950caa972a441038af4aa773174276953aaa93159c312540b989e31a45e4940b15e9551e008801301b55516008814aaa87042c1c882d4aa83018420b553f8572503aa9ecb6f09ce2da2a9dc4e118a5317662e84f9189554e6520812914e154de28084fb195954d61198979278625aaa99c30526812b9e08f812515cd54c62d585da85a70da4169552f8ae215d4312552d869e2f92a95c3bf101954a6198832f02ce4a82a93c19d25a554961188233065d548e1df86eb2a432294388541fa88e0674a0f551f902a1ec4996551d8b56175a6f6c61f1bd9546e26c84d502d2105aa8cc3f107da1352a8bd25f06f154560af837126010b4e16993a8aa27019419a46f18de2068c2875511a1d2108486f550f8b1608eaa86d23509b5542e32d869eaa1313e462755078356074aa82c6770e21540e10689d2aa0314c429654ff84860ae488b54ed89b653b426a54fd8a5e07cc26e54fb8dd2) (ReplayFast.packedGroup 6 0x24e69aa934c923b0364b1d945a920b1f4414047fd86de1acc37145618a2a12b21c3d1c32b5d0df62e5827e86c71d743b18c8a86c31d34af38332862759048c282e720e50b1e2c8858523510936018926d290202a2122c5730ada17620b7ced301824e9a02ac6b30661013e1e283c9077602fc668822b1b52091416f83b10766381469e8e6b299200c42f4934925961efc3e38295249e1fa4146804f1ce2015407d8e33060a35d407b8d03062609341218781120a249449c81bb079e1c2ca9540fb8bd24d243df924f051a1f0c43d87c50ffa1f1c3c887e925960a4c14a858b0062099407d4055809e39c46d48d3d048a0b7c73593490f7e162c70285e90062532405f822b078e0f2470d949d05fe2afc72c8d7507d219242608d9b00a903ee2f483870712192c18882c9001a002407d85a7058e05bc105820706c105be054821515c9013e7028e6b0bd234f4a648da9048a0b7c9a487bf249e0a343e1887b0f8a1ff43f480bf25960a4c14a858b00620ecc1158cd107760f241e2830106160c1c70d8d751c660e1c1c480f704ca0c4416485610c9e1dd402782c7037605bc92e42c783ce205443882c718124dd42fc42c78eba1d5c1b14245848a0df46d48e051a7a39ac0b8924f0f7e4d24a8782e705d20b846ba8e7124de38ca122c37d1b520f1c1e28d3d0062091417382e91aea39c416383b90e4a397a163c1d11cbd091616380bf1b5208ac7028d3d1cd653249a492cb0f7e09141268243123a1dd2122cda91a7a39ac9a487bf1c0a4b2ca6480bf04560f244a18775048a2c7a163c3cb079202fc6d4837d0456003416182c716e6381469e8e6b050a162c9a487bf0f7a091c58f437d9b520f1c1e483c51c3652e4a4e949f282a0b5c72c80311aea191444b84c105e605b41be947e957f03d41e383c9293a0b5417f8e5901f235d2400c47725851fe62c58bb32a1d1ede1e383c905f60b52344d25900763b640a481c724cd15161088215139912662f485fe874f4f84a424135845a023c3ba40498092370a062c22b2b7901362a885532cdd012602695210c82154c02484371a1d01360248d0f0a9e154c1d38e63009a3a6406284530ace525a062c3a71cc601342338e98809b01342c58ec0809b354c04880491a1e0e9c731938b1d020f94018822904761f1c3e1879110f604d475d878100a60314a41804d1d8d03160629475009504d60488553001e526422e80ad01ba123c6e88ec0809b45bc018823b0f8a21cc3e387a50f7e493c04883e50452334c2a28ebb05e61e04a2f81350d1251fc0298051009a081c0dc87b703ce20043fc943b182e511c9758e10874f354c018859104761f1c41083a709322afc7634499899212f4b468d8a874f22cc760404980923a648578e2680930e9c763858f1aa60124a9082671bde16c424c8e27ad1e398a24cc595247d012604883e7009200c4114855304765a3c3df87c71cc61dd43c88ebb1b16003c2ca849901ba5a4224cc0ad08ba0ffa1d3c3a7009315442a98047009212621d3cd53074e389c74c84631d81389e7608465215e398a1d3cd531c22023cb478e630b2e34bc75683e92d2603d475d80fd1b16389c01f88310cba0c0c0a583a70d415a4e01882290aa61e043bd87c70f1e356405680dd00965a46320848ead1f15442a9842d0842012cb378e80ad1b333c7564ebb81f203dc75d5521809609a424d516f8c96192475dce2722de3ab2252c0f90982192425247f3867e0ae437587570cf254843f987ff1d755a2e06080d92c915a2635884d4ad0f3b8477882e91db95a161858307031d5a0e1809274acdf16bc20941b1836259bab40c1612cf7086c0c6470facf61c3ab3fc11f17c159f615883b8acf722c440b922aacf316bc6eb56778ada15e434c56758b2e0feab39c377056959c62638d8eacdf06bc011566d898612e473085131cb52e6e1538b9aacd70dd40c856698c2e54c29f6d3ed07a5599e0fd84dcaccb07d429753ad83664eb2b31c6fb0dfe15eab30c54d0a8e323ab2fc2a7018133862638ce0acbb131c6c4565b8ede1ac436d5659807a57dab2bd2450d024d22b2ac5e926fd10f62a685490879594e2a4854b0c92127a97ec5490a9612f4324889125fa127a980c54d0a92179c21d4bb784e62eda21ec091087906860828022812b493c04a828d03421dd203fc07f260159462f38440a087031c821564f8d1a1a446f6564d87921acc3a9564b8ece5842b24c0672c955906b2082f305d241228acd15922ba109c79a55119f760ba47eb54ebac9253aca8849df93be01dc524564b8b76105a964cf1d1f023bb479e858f00622224964926cac933c74789841f1e29271603d80791389591e71684231c75591635c84daac87070c2128e3aac83405c17590baac7f052c0c6563d8ade159c2ee547f8b1e51faa7ac67729e958ee331865f0ea543de25e90f6ac7316c4130540985725022b1bc1872681195e32c86570ea558d618386d725b158ce2ca94a2a71b08549c65327818e4c9ab18c1bd2c5f4ab440783ceac5b1abc356857aa6e308549b8562b86ea177ab14c3712735589e038860106c9589610a807526e34dc4073562385760c62b10c4510905587e3b58726ac3b00ecafb50ed9f320bac7d850a9a1da42a2b0dc58b27c558663468dcaac2f134c0328418ac2b1ac426d5613895614ba281c4650a05))))) (q (q (q (ReplayFast.packedGroup 6 0x154cb5b848508f619047a4849518720e9429f818d010a00f445a4c39874a061c3b7853f18721d1cb034c398ede1b6c9a188b4892b3d2424296b701ae033c10081ed03ea154cb1f837706ea0cdc9fd8085002a0e9429f84af15f630e45ea8c79190631fc0948494ac7f3d2424296b70c2e0ddc19b80cf03f607b42a9963f0cd61b3c0c6824f02265a5457dcafb09e62bf2b4ad6b9187230ec6449695190530e61de8c38ac7f3d2432086170aa61dbcb0387470db5581e1b8820103f607b40fa87530d5a063435183989e931214b5b86170ede0ddc1ba82010aa63d243a986cf0a761c9c1dc4f4986e2185c320847f01b2035c12d87470b7a3d24b5855a184de427a7a4c3ed06ea033c10081fb03da154cad08f48987330dc26f8c38ab43005c01096072c7d3e2ead08f530caa3e2ab61c93700f2237ab60c2e928fd478e26184b923c55af61bb83b8ad6f11ecb5b96bd06ea0ddcb5fc70307715af623d96b703ea14b4b5dc4850a855ae6106820b0412283ab5bc6170ede033c06b820103f607b40fa85530dee14bc3a9963b0d624c0c9838015010a0632b5ac2330e060e62b59c20b0412234ab58c37706ea0ee2b57c52f0a521bdc2a14ffb8ece3fea6fbcdf72ac55ab61eb8f2cad57109c8d0556b862655ac71656a99fca107c7ef56a781e23cb2b52cf57083e3d7ab51c421085a46cab50c555276a229ab4fc42d22c940363598332a003403480091e108c63fcab4ec7ff288e0adc186569b8422558aa8cc79d0aa940ee808903b05d241124d7c35306be2f92386c70d10c126a625d91e2933f07cc0c74997a796508a47fc0cf090523c63ae937087db0fb447848f98ece18ca478c8f9133d0fb6273899707da546447f89a90a0a23c247fc4fb07da546427c88fe932f26bc27989969ad335a4b0054298dd21d7438843f18412507a1f6c3ed07e25a3a92bd429288d07e60fc87529ff316447fc44a7a4ae1a1a197c6b3065d07062a58549094d03860e0820901c15a66114803101224f42a1ec2290b16179ca1e926ca277164489d56978bce117c2fd56958eba53eab49c7250d414a6e3a3873d0dbd16a62d4929aad23121429c55c3864a0982adcd5b904ea570a443d10121820b9486746a9a8461eb4354483ba71e20ec443568f82c2135ab46c0a726c154663589518a41b04a434087b2a3a7029c43e49bba41a12fc84348f987e213cc27d84f909c223e44dd917f135d3dae8f48f6b084e474a912c0d92449590691192830216051ab14c6b3065e4cd4a9455bd86e24fda9ebc5f70c61482e90593d6aa0f086ca8355afab4a2dbc27c8b5eab4b13fcabdc4f316c555a627f84f318a554ae00a8013039206d2a90d17f25064ccaa77c7530a3e397aa68c6950dc153262389626a97b13fc5f054b98b6e1af46eb5019841a4062a4fcec908ca3552971c20d25c5520604d83ee9c0b16dc3588dd69657119c7024313ac820c4a19ec34f067a2caaa2fc3571641516e32d86a094872b8c521812914e550fe3b586e2a8771a542cc542b8ace52f2087cec1021e497aa02c4f719714fc60b2916ea7df196c25953dd8e9a1d0437150e1ab4a55a4870857f21bd4e0e34686910af51ff63b887fc834f086c0d3818e96d313d426f8b6886ff1ac435e837ea6ab13142619090a6a7067c3748510a57322cc0199404a4df15bc1f7525da0de131c8f851958a2614fa8c9c091015927864f1834513c12a365a48345166127264e48a8c82af12ec0ab5191a50649d23f7c7ef07f945fe0b0916f8d6213626a9c19f1aa542be10683c0a09b16c47634f499e92372a7a5c34917693d26b27869125893b1e0af94309d831af49c143138626438a75dc5132ae53ab6a6881709d33088caff4e8185725064a1f940e9ce3146c0da4e2788ee3a9a003ce27000e1194738842f1e8939c622e80f10916001c232846322fe11dc8be84231c4d39ae2138f448a3317bc28c84589cb311dcb244e2788ca001c8c0864108ba11940038e2722fa3964731c0f10921397eb1d84b29cb310947a24e27800e11948c0846322fe11dc7134455813211ec22a4e3384ce543a713c45d2929386e2b885690bad384628d81c70a75011632085de800f1174293845d000e0114a529050808b118c22e8045084e001c231845d1c223814293904a9c23149c8264e05a9de11dc20180110026518420b4def8c821242003c45d000e00541fe4dd1898e366e17992b8800f37bc6cd80069b87165c35040079b8601a422e8113294a0fecb3a83fd000e10bc8c84d9b9c0a37446e1845d08c6366ca52842f231538166e1845d085e52948ca4def9ba2117423184c7097637bc7028d9b2cea4632702c45d2cea46626f7c45d2cea464a6e8c45d0ad20fea6e1c45d08c601126d4c65b1b37144c259404587f64fe41fe85671e9a3d240098045217e3d2a6c5c6b32c510b3e16793329aeb55ec93a4d53841a4b349f8850e9a7b159c2ba86a09a1f11b42934cd38e0e0ee2128c7e90456192c07b87bd0eea094468142dd8aa24f720ebd3d905b9068614e92a081d300ec0d040e381c6075c0744cd1898e4402645c1ef03fa06325b9c75d033e4fba55fc0bd26a6379a288c3c127e21442558d377033a50aa4e4cabf14a22dcc15789c9075a28fc10483af1562305e3ac961096e70a9452f47138eb21c4a55fc2b11559250e2b285710d41) (ReplayFast.packedGroup 6 0x8cc88990970af200842b6801705ce0ba481593eb2251030e1188fc52216023c84b8031224e08cc88988bf1276089c46782b3055e231c4b2895b0f1a1e443c7860b1f22493c3e3880d02e24d2495882bf0536030c3bd4295810208cc2b68231002e0a5445d90972226442c7e291270062100c149c78d0f22493c3e38292918f08c484b8031221615b400b8403a96211742328403223d22ee14a833b06821f841188e832d4d1f8646683a911a51a960428ede852b0374123c01d002e0214123429382e20ae49a4424784625bfc79641518fc24a62040c1512dfe020449d8243052208cc00e82310ae60ecc1d883a9056a03c479695b125465b2c1828307011e486c149895b1d820dacb808246852724ec951829504623cb4183830504860a4cb80836b003a15cc11882331276090c951829505263b04123c419254617a449d824704663ac446b826700f6430c882902121d222ec48088fd0c9619d407b80c485272424acc896482a35bfc040893b048608c42bb8f2d2d5a4a8c19b829505260ecc1d8839f05660544b80837512b65b344674151866e24ec1e18233046223cc760836b118e25dc4758989130a5bcc18a854b02a252d43ab86a4918f24ec4e183cf102a1e7446388f711be5b0c2aa48c79276231c03c855491ef1d74b04850511b923ce473895b12d2233c3ae960891af08cc7a78f1d1f2a3c147bc858b0c9603dc1f280c48bb308cc118836b065d15de00e801705660212040c08107ae15dc4be82310466176476089772dae362c27489848aef1764118823301020f5c47d85771b163b049dc89ac8aef08c41198ec1066e15e42b685770ae654dc1e788150f3a235c47984e711ed235e49d88d700ea155246bc8db09d6235a47dc2310466176476082b3137223ec040833707ae54dc4b183ce937308c411985d91d82362c4d9c9ad09fe139c4d949ad937213b44d645d981020f5c19b893b0486256c2ec82b312ca3e444b1c813110224ec2e696188bb302041eb893b0486256c4a08337119e08541e78815101e1ec443a85d907460edc4ac89690dd61d744af89618d021c422ecc95b119e08544a0890912be4a344b096b512b2549c4b140819276090c04089410bb2233c851834d12b60eb4158839d075e24244b2895912d208243ac819d0dd648344af50a3810224ec12185d904625bfc85197031276090c48489410042005c0a5895f02525c16830826920295c0e49d88cf01760eb41db895b11e225a2b7fc6412dbf15b4b7f45d9810224ec12182af12b625041a682312d4e0abc4ad82b312ca1d9c1e88813110224ec30596de810308cc118832f0102091615982452d4d02061198231264a005c00e80811e5a15b419785d8ae0308cc118836926495bfe2b985daa54708c4791d2a31e463c32b7ec3d706f142ce13690b2adf70c1cb2d42cd8caa0b32b7cc0bf1b8a09b46d2564ba21609a48aa56239f8a09a47f241f983ee07e2a93c20d2a4d586630588f8ab530854b25415382a6588a9c6c0bd27193c96ad48f248cc70c2c9a045618cc61582a80c6f72a013a661b68e98976f16145db407f82ba01fa2a2c2190a89584e0d79612a5671ab4b0c4c6d8ed231b23dbc1030f6d03461f682911276034231ac2070c6900162c58004845b08b495955a984e256a2ae4c4c72b915bde105928c9fab0fd48c180071fa91cae10a87950f364ac440988a70e560f4ab66d6cd12cd5bd614882b4ade725ac0ce890cade3182ca5356ef841a4b32b76c815079d54d69068972862b1b9c37486eb2a69079e18a81e6ad9325a4b7696c912115bb64ac94292d6a25822d3c38d0b4e0e3aa9bd53712fa084c4754e838ada15cc74156eb80665212b73c23304625b9ab74c19d24195b9e1b7832e927f20fc9d845a7850a169a49dc93b054e24fab72c42f0c65238e4719325123d17662b985d8adc7172c31956ad84625ab2b70c1612c29431681182e321895b7e2df8632927f24fc154893a927f24ec49f848eadbb1d74b0056db833a4d7ab6cc2151ff55b5e4be88eb09d625dab6ad127239609a486956d38b9a08441ac8ffa9bef08543b38df6ada30854ab14eb19d6217344de56cf86b6172c7fd56cd80f21c5ab65c2312b7356e4add8edcac4b07ec151560986b2589249fc0d90c46582249dc93f09e624eab64c8b1102e473ab63c5790ada1a820bdc20f00ea05ea2ecc6410bb15b16119904705d240523d4c2070f524caab5ac1b32d695ade9bb8908acef15b42bc967706ea1a82b4ac61d05451c5e3b193708e2b1c5c3948714ad23081c0ba941eac7f08643048ffa8cd312fc8e044958e9a1d0436d42018d5e16f20acc3ed092a05642b885790aa608043b786170cae58ec9ec86ad0cd215a495280d701a64efcb0396632d21581e0f681f503a5056624a861701ae033c06985531e92121423d8158a7f7149c0c65343807a02120acc37106ee0dd410081ed03ea02d49a193fb010a00540ac81d29bc31d746f083d082b301a43b783372606581c3a9871d0a724a2cb1f81592d2a5ac62708c58ad2b138451488f1197905666578c2f1942287c6088be102b2313ab1fc3bd09e6139c62556078e8e101c1db8538a68707ec0f683ed031a4efc4c9c993135a13844cd499389e6139c4c94f4983f63d2224ac1fb092a3d2623f961498731da49b844958c2e035c06781fb03da)) (q (ReplayFast.packedGroup 6 0x5b62462c21d03a522fe120930b0b62126a45dc0d700451ee637596e88f53067c10685108f1f085c96746b589aa3b4c35a82d88eeb0e541dc470b9aea59249d346a78e9a1d0436e46a5807e4872341c5b10bb50fb62d9960a834f0fb40d3467787da4e0a074c3ed01d119d61f6966283630fb40d8466d87da4fa22e9c3ed0ba5184e1f6962c8bf30fb49d9457b87da593a2bbc3ed2b25129e1f6957c87130fb46f6431787da5122168c3ed05a10b0e1f693be852b0fb497b429387da4ff2142c3ed23d5091e1f68612848b0fb496241db87da4a920aac3ed2465030e1f6923081530fb491a402387da008a040c3ed0af501be8768fc0803b020400e83d701860c3c03783072dfa0dec05496770af200842b68231002e1c949f5903281530c1c05481552cee0e944a2812912d90556b3b83a5076e242a054c2310dae37cc36a86cf060e0cdc05f893b046602a40aa96770e0e0edc38d890712221d4c15c812b0c063f0c88d9095000e4424732961a82ab24341db967681530e1405f81b707721c6c3a986030152251c0948972815324ec10583cf102220343fb92b10536078418b82b9129a13cc4a9406f81860c3c00e83d7066e0204119823100de0dec16f83b30152429c88e8fcd229237ec88893490b1617a43df87c3249e21ec0b882c5071205544c28de11381055649d82270d4e055446089890f7a1d5c307952282ab24ec1e1876307a2378440695f90bf102a6061830f003a0f5c037838102da0dec1cf83b107660b7c19b80811276089c11880a9048a25cc4d389ab12da2314488876307a21a9c33a866d0dd6204440681db0fee4ac43ff80f706364f240f0815505060a1414d860f0f721e943c08d6d005e3eb2122c4c7015300741eb80c3061e01bc1bd830507620b7c19b8081046240dc8078f9b204e17a49a487bf249e05c40548245130a245ca8f8576848b0b7c9a487c310f6161c1d883b3003a0f5c49d86770bf224644c4860b2bb902a64b989a712221d8ca8f83d080df0074040856d0462005c122806f02261a94054894d247a4cbc99e40a987ae0cdc1d9839f06ea02a412388e1122213dc4894247848e23b447489010dd6131c6f0424782424ee44cd40a991d62434090897280df091435f80c3003a0f5c19b80810466089c1188247052a0c141ba90372072403c8148f9b204e4d242c3864b00620a4c04787bf0f8a493c43981710d060b0c38580a9118223ac4868775029e01bc3d440a98186007419b83d1102220543d587b1265a2384054814f02f50a5612380210462005c0a58947120e40dc8078f9b204e082c9a483cf0f7e205492787b1265a05c2123c021002e0b7c0a584a6848b030c00e8081076e0ec412386a50489091e18796fd04360f5c19b80bf127615e4010894712ae1d741e88811101a1fdc9589441264e253c4a4917f096606ac7a48876848b020425381d1046608c43c780810462450a061c01d07ae0cdc0408021002e030c122837106ea256c4a082470d4a129c4af814b07460edc4ac89690dd61a046f0424781860074122837506e225040408231048e0a54807895f2cee04a41db8908852b030c00e86d7048a0dd41b88941010208cc11888bb05ce446413a8295076e2424094895e9177091c061801d0dae0204118903504ea0a543929032852b030c00e866b07ae09141b88375066e0a54b8182b30b9a259214ac95b07720e14b6442478af200842b6801727d50916061801d010208cc11882452dfa3b0414a90a52236100c1239036859b192cb6042958462007404080c3048a008400b8295059a05247cd42cd810208c41198fc31f5a030c00e82452dfa3b04123c2e7048d0a56061801d01020914b7e823104663b041eb82951176100c16685790ada1a8411882330e4a445c1739032859b08cc1189095201e03dc45f82cd07721c9485042cd846208cc84a90930af200841c296b502e212d43ed909f0fd60b3245fc5790ada52ca45dc0810042005c3528149094d1e3e88b82e921411a9611982310bb2429c173911c8bb308cc11882f32619129e119823128ee403a201c021002e052214ac0c3003a020412296fd046208cc7608247929e13bc47242458d7e08cc11882df0bb20ec4182830711ce242412382450806425480784a7214d030e14a80c312cd15de7c883cf137a085415988dc894f03dc32585870242129c6814295803a0f5c040823101860dec16f83b3060a0c1c4b48247048a100c853867712bd091611982311f5a3f0c7cd82451f99091e1198231214a446c81b9149048b03dc360864b17ed030e11882331d8226ca00ec231003a0914123401d810208cc00e8231002e0cbc14a80c3117615dc13888bf0f1e1a9245fc01d0462005c0428f2e91770acc157896512b60d344a083b112c65ada2bbc08112760a4411888cf11760ad42bb80791e1522ee1188233010242542bc80210ada005c1d4894105c60b9480793eb214d1e3e0408579046600842b68231002e100c17782ed05c244749f590288807162c018894126920ecc1d883a9073e1f1c3e189691212256c4ac879110f6473c40687ff2792100c06e82b3296217dc4b2440392760a44467878f0569030e14a823104660cbc040893b0522425c8858fc5224e162c06180dd080625049a483b107521f0c48482b510f61e3e053877b8c4e49e2201c0810462) (q (ReplayFast.packedGroup 6 0x16bc20d49018076050a47ec399077123ee68f82e919e123de212841d19f523ce21185510aa6394c217884b19f523b60078d2a91d71b5c55c48e7830e021a471c54f0aa221bc4a588711b09237e2c782e92b3d236e20f8e3891b30a8c15a48d586b63052469c17302ea33d2468c5512b2e2d8a466c4ed1941232e6b082e91a6923261548b92918713bc63f48c183fe07c436b818e917b4adc54d84f718e921c675a82f31b7921be41d8d991ace0ba46b8483b99d638bc1738dce90732dc433c8b6e900b0dc43598d8b0dc616c49cb92a103224884930456b87fa0fec008856a8ff7188c2a983cb12391f96139827129b11f863a687410c3e186c0f186de8e773854b7c4737860e5a0a35ac4f3078713ec54f422daaae0bccaa841e38d2a1a3c040416581823b4a093c4fd09ee326a00ec6b502ca135a00bc01d002d045e30593d6802f005c48d83b112060ecc49b83a91246473c40a8867284624c204ad3a10669005e00b8095066e007415888e706720d3c08b4095803a005c04a82b111ce0edc1d188cb126e248410a889b101e21d4375875d12c224aa04ac01d002e189c04a84710562239c4658903042a0f3c40a880f101621d409389212d6a0e94497893716e650a49c487fb014e19fc1b2924324f5049e3d88215003a240c0ce92d31255005e49d8291003a23b41168017123e0ad40938933073a0eb449b860b1242240c3ac86eb0572067410481e283cf0bcc82341e3927602ec1e1838d1006201c40288090fee1f9445381e703c61cdc18c41e783ce1cea33dc6f727a517ce3ac85f70d550d5e3c69484802f005c00e893b052224d4b7382b4845b005c00e823304620cdc116832f126908b61ab893b05220ad4476801d075e0eb44998937045a1d6410487b912550d5e00e83570672248c1ce89208b3b1ac436f4357803a247a00bc01d002e0cdc19f8357022f08cc11888e2802f24ec1488787003a045c119859d002e19e433d85f31f66005c33d867921a608cc85c82eb2d8a08c484b81170b3a007404a8471248a43343f08879249e1f2c0b882b90b5211dc86547e18bd215b42ff845d08ca0ffc86445f385d245e47e985a5800e5954a874017822e24ec148823322f643541739065056a007416f8233004208c400b83ad02864c941ce891f057224822cec233229642ac1749156822f045c158801d05be15e42b6869f012a045c46589230b3a1da4498459d8ede0b7c49186170cd6154cb0088110fe2167449b871b076e0e94b268903124224ac48f8129067237f22cec7072d8d11d6200906c88731d94319431581761e3a08bc117024f24ec1488126822f0b7cb6340e584125a3204ac93b11e6045c072822708720252113c21701761d94305884110721e7c44196e501cd0256479809501ca089c08b8de7127602ec3c784271b8d089e4c883af12e1039604a88df01ca0ebc46940e5a772045a062cdd324a6492a04ac117012a4ee446983ad119223dc3f087ad11a1025608b88f30b3a085c49d80950c1618c204ac2170eca24ec04a9423279603140728970818b24ec05d80950f1e182ca11885f25620a6c02387ff042e1d949e58867036e17d42a383c308ea0f94113831510e203140ce85a6844f24ec10b876528464f2c072c39d0752246c3d68920812b24ec30587650b4a20ec9be893b0176182c10b93d710761f9c14d92d10be617d43b28547044e21043cf80e701ca09bc02388bd0129089e2118de6812b201c49d83c3044e009c1378ead290a1bac3c68871012a169a41dc2170bb3219c9e645a5921e0eb44b8459d927623cc08b8439a6de2054409879d110215542179618822f23cc46d8117131e4f6c4be4117822e0eb4116c01d1205045e46d893b11e6189c1488117024f0ebc15a411791e6045c09383a904120074490891b126e06743758759241a24aa093c8f31276189cb7a4117836e23cc0938439073a0e94116811713121d9cb0088150f625bdc4d54439874a237a093c12708720e7c4664439824e1c1c0db822d873a0e7c4758948824f23cc3ac96b5070a24ec30583c3073a5acc09388d511b2234c2a680c7033e1ba43fd922b107617d440a880d101620fc958886f25de4ec42ce85a50459049e3ac96b5070a049c4bc8315033e54d2116c64d0459049e49d80bb0eb2182c113960528aa58042f9809f014a205440687b10f3a20fc95893ab0aaa4b4414d8047244e1f743c083e51bce230a062c2170a8e24ec05d83c3118225c44b586112d6a0e941cf8979131223ac0cf94230eb60c5406291da822f5ad41d289b4818b55b4a26885f0f5240642f3886f0cfe19cc2ec8439024e045c2d280c491ef5ad446c819f073a0e941cf88d311be23343b483bd289a0bc480c48f391e623dc46d82b111f923de47982b111f6239c10b893b01764dbc40a879d107e039c00e88f7124d23f69dc88d291f7007449848f7884a4ec2479c8f3122a23dc1d6898091ef4ee44db48f3936e23cc4df83af27722602479d3b913020ea41ce89550f5a25ba476c01d119523ae49d86110a9a241c104895707860ee44a383852d6a1d748e78951102a203440786e90ff6202c41f92b110de21d4388858727124ec42ce85a50c8e08b2474c41d1fed239e00e892291cb182c7fd48e181860632462c5330356231246ec5930d41235e0328e84919f029c94e48c786a2) (ReplayFast.packedGroup 6 0x1d3e00792588e87003c3a94203801e080a2b1c7572a09154e105962f2ded154610d8ea1031d137e54884df151d13c6278855116be13ac5ae455189ee575a245c6130dbd0cc600788d7082d000e00580030159013607888e680931904b15400f891601244688049009a154c96183311a8e3a2400788b2866301241f9883b096e0cc2007c04d0aa64b0c00788230f924d246d844e98486410a266c35b18b1122e20e8048809713dc5f4404980960134024855308da335a025cdad1a82012c73a800f0092154c2c784cd0916123c22e84690c4e395c7379349250249ea266c0f10099126ea47823e85574d24018948e83ff0ef45e241f18ae215a42ed417589ce3292025c819009624346bc404b903234bc72e804d0aa2154c0898c9100964b0c72984cd03e21b5c4608e3702ea2a9a0f8c00f103232442a88d2f1cba154c026804b2586394c2668bdd03fe07c4b428fec80972064476804a809b013419b81ff0e8615440f8874f03263fb415586e2866334bc73e404d809a01242b1849b1a3e0cc45788cfa893707fc3a1855103e21d3c33584e9031a3fb436d82ab89360aaa274cce70b1e003c6678d090c9212e42748687112a1f24673800f19ba4d2468c44e9999e342425c830509d10cc61f9841d066113a6007855117c213a45ee486f87ae0e0241dcc91107639d46cc84b7199e3ad241dcc91098612e44c58d78893701242a9849a8ac701242a9842f084a012c198849b88da5252026c1ff0e8615440f8874f19ea126c089818b1fda1094371804d1c71126e67a8d7309360134a498e39084238da2a7c6490f6913069ca82a92641106e2b8869e855723dc19840d588da1fba007c0d50982003c6d88ce7009a223a007c2ab0982003c02688cb1afa0bcc747400f801e106a155c00f0555130600780d50092106cb1988f68837232c3a185510e9e1b6c7f6433191da012c0268cff0856394a007c04903fe07c406a818d03a2044c16f833108361304081814b0022003c2a885530856242a007cd411ca6240c00744c181aa232c4378da311f610ac70f441b80920744089886f05be00fc0a581031a6a3884026800e8663153c02481ff03e203540c681d10a7611b447b42ab80920b7c9a040d588360cc446582ab11c6366425c80d485570aac16f96370091106e15582df009258dc19888cb0aa6238c4d284cd258635f2198c41b1196154c4388331258613042668e8f05e636c2260c8cb083621c425d80d58aa2328415580d50a0213fc1de8aa7194a0ddc625433191961d0c3a786db06621d0c465874f0db620ec15582df0982158c6f944c18e86232c3a786db00960aac1348dcf07ae1b0c465841b10e2373c2608c53277232b2465c8cb0096236c476c42911e5236e46d88cb00921c9443782df0b2e1a8432e888f19e1236e465804b11b6520c47948db91962346214804a91970124b1a82aa90332064024488f885e012a20dc4931a5e333c47142ab81aa106c7268da705e635cc16f874f10de38640ff888f06660aaca0a488f81aa012420d8e4d1b4e0bcc6b981d110de3864081888f05be16c446582a90482316c3a1874f0dbe4c8420e85951c6d0aae1c280d51c0621bc70c841b1c9a369c1798d73111e153c2a8894b1c7a524c71b8e49055634ea465d5452541223e06a841b1c9a369c179849b801e34ea20dc0d510de386416f804903fe15443a785530cba223c025849b04820ccc16c801b0e4a32dc2b285970836236c71b488f81aa21bc70c85930cba0b7cb49804890df223c17380d51b4e223c173886f0096108c465842f19cd232e9c58db090df044c15b886f0091223e15b80d50092223c6b989a510df58d4437488f81aa223c4658da70092223c46582df11a24d02469c011281923460c38ce711a210ac6d648d1a8f20122465c04905be4d041748049191a035472682b7030e23ec0248c8d119652242158e7491970124215846d1ce9223e0078049191a0adc46588ec86631544468959716d22dba155c4bd25cd0356469890d11a634bc1558331120e223c17685510aa6246406a8d85099a35f2483c55304da09ac132804b1b7a339c26692c31b610aae469833106760d4c19b81ff0aa207c43a782ab04820ccc486818f14f90aae469866b06620d341a98337009207fc2a881f10a9e154c483818f0e4a2ad45598aa3151e2aec374875b0e2222bc45288672562349499389cb05562982483c90d11a5223e6de84cd111d0cc619888d39226234c0818049066e0b7c3a1874f03a21b7c0ff855103e2243a469c907121238ba198c3370e9e07fc46983310cba0b7c48b87250091234e488849b1a5e0cdc0ff855103e2154c486818f1232035499188d31b0a35f467184cd02f2294a469c9110936243448c9323066e07c40ff818f1a5e15441768dbd111e234c2668a52923335ac1768d9c92230b7c024891112261c9448c82ed05c226946b88593196d246619b89110092244c39282df1ace0b8c6d1865d122f1d0c3a7869d11ba1b8a489c9131b9e0bc46b3491385da0bbc6cc4911866e1d3c48687430dbe0cdc3a781ff04820ccc486890705be24446d189132829245601d814a92270e749144911866e0b7c02481ff0aa207c41778e2f02060744487cfed029600ec0c9490d991a0122485c41519fd240e2a88553120524261778da2920f0b941708dce9207)))) (q (q (ReplayFast.packedGroup 6 0x2ff41a48c52978b130c5e24e53896e131482e4e4d802a238a088c65d022129e69428a789c930d4c5e44e3d9c762a445e48353169138ee71d834f069a295271dca7106b22ca271bd5530eb631ba67accf51c6d38e671c8e3b06a2368c5ab4e3b967e0d5461e4e399646368c5df4b6396c62d0c1ae8a5099eb33d41ac835f18cd38de5a48b6f06ba2952717c667297e4a0a2fcd5250bf138ae21291a09c43042c10147898f12294270fc07127c249ea53cca8b068229e254cc6b5153138661ac834114f523364668cac95cb2be41a48ae498133d542328f60952f118c8dc4a5998122a5a4e5c9cb14b11fce5988b7116522dbc3f98b3c89530b5425482d691371d748df889a8eaf1d5c33c86ca9c2b02a426c4c8d848e3232155c4630555335e2808cd69c1b140427989c8929b2534774845f1ddd253623284611f0505d627984ff02e900862bc8233004259dc9818a832ad62532701c10911f51c363ad870d078137f6358943e9be7107c8e242dd85ba1d0a6f6c5d31031044632d81109bc338ec20e83129b9f0e4c16b4dbd92164a826d8c39305f223ca6d6c4052761369e32b93f29b470d341ad8be49b3b535493c4d99828204ec0114d8592424c7c9924d7d817e35f4135826519c935f605f8cf304ce369224dc031093535e6120825d117f02fc45f4d6d9d4e35b26b9c0c10b5e544c20c4d7187da2a6a6b6c0c12886104a6b5c3e72879359e35996750db505960b28ec092bf07dc4af4d6183e602740aa4d4789622a0a604cb4f068e30226a0cf5d238a09d4867485da7aa21721a1ca5516920d0c5984d3b84864c9a69ac0391f65347e01b8f98935f26bc68f834d06aa2a5268fcd1f17c91ae635c85bc9a5f447c8648269235134ae13682732131349613291469a3f0d7c1ad8a689a33588c7d944ab8956051a63ed10d04d2457256ac3c70405235e91488d6868b2b54565834515991dde3bb8c7c8b5309a42d44d09a9061b7267fd09d1e2d1a662b285710d3133ee06180230e9e063a67ad5d11521239e3b786db0ea2239a0ffc4e703fd33c618386da91cf1dbc36d965b0e8e239a675d64908263a9ca214ce79d8259247694a579fda5534b248ec094932924526835114ad338e12e825b0aca52a246bc8d717ca0d6c7a54cdda97a2f9266bc4ff1529333e21584251c5532de189842b03851ade35b93a8994b17f40c64c9189a21d0a646c5f10101316e22385f0982b1c742a147618ec21d5c6624bf78b1a1644ac09106978b26948454b739c760c4c21081c28e031d343a086de8dfb0f1c3a187010df92da63a881fd09b52c7e3a38b1e966b184c36d4395872a1474a954b2789de32e258fc5f10d6d2b8e38193c2835b06b4101810707312ae693a84a2956723b49814a4395c6290c5564aa3a322497a54dc00f08312a3e485825a93671c744d9445b88b612b253ed0d521720bac80a49c393865734216958694c307242374989a1a626248314a538ed6236a38ac8750e29272e1a18b34938f22fc13049c39fd63fbc2138ee4864708941c0832304050076944801c8dfb1bf404042dd85ba1ae404049c1a3060b9c83849bf9c5a10a418948e991d23fac2118fee91d310a447449bd937a435c21190de937b10a420e90e889bf137c4e48c4b09d6313a26fc4df09ee139462c49b98426271a4dbd08d20e210b478349b582124c0a4d9c7230e8526b6aad907c93573e847d4845f1f45269e8d384c92391269626284c723d9266e1f68416932326448378f05084241d24c8c991085a107c77f49919dfa109c83346b78d761adc040498b8e361d0a2f7c5ef0e8526261739178930b1b3c36a874293034324868841f219525f621784231dcd25e644786a292ef3b8c7ee84211fbd02cea4d80b31ede107c7bd4973a2b225ccb4f8f3692e7107c2108f3c92e316e4ae1496fad5e14ea4b6c7470e7a1b724b5c21b10ed25a60c48181040519b6336820292cf165ca2d4965a5f252c24b1c21d0352074a0edc76b03b61c9a2eec6091df1175e0619276846f518c11b45ada01a0ccc2d685d685fb1b5c2ee8383070216b417e495f8e9614b24adc2df05b11df6018877d12b300c48c949578ea21d1436f49558d62546a4a9c5e70ff124be4978be492a3026c04c88ca929f223c16c49499716311c91b8c0281f7023c07d49478a4a24da4a2c4ef1979250631c9530926f17bc1f745238a4607e249ad33107a524ce395938c92632c9c2738b2885570244155492f89fe13b45f4492b86ee1dc436f49278dbe1ab416c492389ce2f12395c34104861caa490c3c902be080a48fc13b0282034248ec44f0dfe5994241491ba8424e1c9774919ab36064a48bc4d10a2a145c4884913a7f24fea488c743001e57c2487c5911fcd243606882a29217018c02f82029213007c0a44907817a182498d48d7a4522c7c5f283451641003e00788d687db003c1f64903801e53ba47dc00f1cbd069e00781a683af003c0eb4689801e1a2247bc00f2b1523ce0078e0c91db003cb1d4657801e195a473c00f2c19238e007935a91b7003cb2648d1801e3b62465c00f24cd23060078ecc912b003c96f424f801e093a447c00f27b121c6007942c8213003c0844293801e0a4a02cc00f00b10a8600782a08deb003c37a483b801e48ba40cc00f258109160078244829b003c0a64701801e1c023a9c00f24b5) (ReplayFast.packedGroup 6 0x29c071535997e218ba99ec0f105694cee1ba935085bb1d1c3a6875105b94cbe2798bc28217042c16c48cd82ea2332986c36926a14c2e8ab922d24494be676e82771f794bde2308465240d4bbe51880a716151ade2b2856f0ae2102435b51d984e209dc87e49e7a3b625ca496d3632b96476421391f092530acc3138ad1125a279c4948b5f16ca4f3c59c46758cea14ba572c09905850d165728344a5d32b3405389e295cb2b941ad834115d513b664384ed18fd4b7e2348542a5a3006ca2e52cf801e080c19880d300454b1608188f2a5830e4419652b7ac4a40327b5c4651ed54a969528eed08523b92952c42b085e3fba92dd25b2d465a928acc6af22b14a8e23d82028e1f1d7438751eb8d5e47aa942c5e91765499e23b88b48dcb119437249a7934e417a604cc091dc5496e8d496ab1ea91b9601986e49ac307ec6b04aa1a34e3f8c23291c68eef1ddcaa784f709ea2a82266d25b0c82499c15492850562133294ec6411e954a368d48f5504ea4322942c76f27ba4bd446d8d78a5030aa406052678c82499c796864124ef1dbc37186b1245d499e92d82b10552133292dc64124b349648d4842f1ea94966214842b1ebd492e197833c9767162c5d9926c96c73d8c1798efa86bf2d8caf789c906be314a923c8ed0959235646a95aea17742ec17290e2a293452417782e51e1d45267a982e11e4143b68b890c905d246b2715d0ed1c563d5255acae30a7d2a167698ab4899b56bc46a816f02ea54ec266835b09c232b219eca67067a51a2266c4cd1975296600d91489397296454289caa46f22fc6de5179ac9245e291ac03f11a12cc65988b6f067e2ca2919cb2f16860ce45924f65885e3d92918c6232bfa4892917d22f16ce13845af522f89ce13cc5ae522983de07f40c95211861623728f5c7470d5a32328edc5e90ff146fe0f692e893c327844f551938b5e2a6a60dc7010b2654c246ac8d509e613e460d8c669f673b8c7f282751f6546467249057098e46b2488c77107b624443588a9aa30716549905179a74e104c75385b70665455e3119156a2b31ac420c515781b20a8a8a4c019036a242a8a3c26b084a10ac8955143890e03cc1985127aa524952832c5af25f53f067e08f1b1e5709947954fc184e209ac8504e49898613148324bb58dc24c4a55ad43109b5292e18586e08d1701ec7b04685956a138455545598d161564342433d867a292a533cfc1176a29a41a08a66976b0d641a38bb49c7738ec7248a90a237180c7db51178c1644e286ad5c121a9445691694312c29091636986cd048944460e2890aa21b128c885d25f245a135426b85b9286144267ae8267224543ee358840aa1db10ac20e8f56848b091432b88dc94df139c2808a6ea1af164c34143d5902e0f52861c501169105a60b7825b018209740b49644a1731654aed50b7a16e29542798a50a16f13ec2808b5ea077041c16d4ecd85b24a249f849a9aac60f4ca568cc288eb40ec76682e705e6453a200c401135211d2382c6d50cae1c12854c79d25252f161dc8ae30a7926965e289a4a14747a46ec90fca06f40dc20c509faaf24dc284ed0fb2b39426625c84c72039420e84192110976423a841c4b9098e420a818c4b9098e40c2382c7051309425e18f8391040542566f495ad21c941f687184b921b5411e3b28759195d410e70c926ca06f4b541f641cf839e072410141b1836214ba819c337201a1e2208bc213022d2c7e3a68b1e9c43159499d4107820e38823a7c74f029140a635986da9497292c19c8a4ca04f1d443a286dc9e93482c17689aa9d9b42a485b4e9d9d9a3d224d6d06121a20b9c8bb433d86a60cf24d5c9ab135a118c2329068956f2adca734a7397de29cc2758bea94d73a7453544538aea114a7f3c7190dee24dc2374fdf8a46380a7e6c35914d93f169bc928294d729ac1ac8bbe95ab555432e810b8216041c56a82d69f830d4c1a6833b14ed3ea65e18a6d06b22c9274ec353069a2a2a2f7c6a12a5e195a2f6c5ed0bdd2d3649b8e9d11b5292628984ae935f17a44b2435d935e29245a6835d2a592d36a2f8b4c938f294c1bc49b18e362cb2272c8db138d012e272804a8f5726c45aa417b8f5605ea7d1c8db06f13e861a6835313913e6e179947a9c8f34dc2328e469e973d2c8d48f7b883a46ca7a5c4230852468270cc0391c313b362e78ecd18d53d267668b4a9e5f1cc49e24f0b88ee518495f4a8586b20d045424ee9a6062a0a4e5c9cb14b13b7e9438b3685a31acc16846bb8d764e5a54cd2751d7650ba461c56f0ace176a45ec8bd11862a7a35ac6b51532140463c4ed983c61c0255bced9156e2b0276cc4e52809347e0198d1e9c3300c401a8fa0965b1d1c39e86da8f131e2470c8bfd068e2722580c585015d29e653c8b2c947f2c0c58084eb147d3b362e685c916993ad696a88be9d63497cab981649d1f03dc7324e89a29a0b9c8204e85a1e2462c173907a9d0722249238dd29cfb162c24c4dcf8ece4d62281c0330a0524763328dce8ec31d7c3b0461b8c362472654c65d19511bee37d961288d7144c235856708b2007c2b484b2917f090445f4e758b721d0a07dc2e501f539be1ac96309ad308246b44e6587ce5a6272fc6bd2805397610d957085a3549416849a5934a41b2729ce5320ae12ec8d24e57a05a0b9c88a4c8d8566005c64648d591aa)) (q (ReplayFast.packedGroup 6 0x3b446882030e5e0e542374cd384424fcc07688d1004a05fc10182af054e037466984871c2254547c34e11a4c20cdc1bd825b2a863844b0a86b108ee43da708c47124c2384423b84190b6e43da708d0e103aa4a94b13922f1ee625947088f6a99a703b411093f311a200940bf8203055e0acc8709261054e0374244845d286e545412d8965245e58548bf86b12be2105c7ef85710ed652fc1dc49659e4656e4ad885e912ca4f8c1c28cd2a86f0dec7c3cf8702e92f765f084e717b94fce110818d273a0abc0af837b0082514415983371b0a23840f886d70d4626d454189939bc247b2470c221031a514402089931c4e23840af82a725da2a3ca1b848708a214ec9f95437856608840c694511326389c0af82a725da2a3c244846927e756dc9174f6989723da287bd0e12a361c1c6e58725116a50dcae94f87a4be38bc0b24f159c364fca713c17f1c4d333e97d8ccf1e293c667c3827121ed25364a68f188e47162ca7245258e460f620fcc27304e23db204dc479013614940fc4f6b9ed602caa47ca1b069a0cec5fe4cf7882a33dc209544381225942a1bd5b92b624f8c7914cb1996257d25fbc22d233e441c1739090832b2fdc0ca53938566177a992d4372a6119a68d3866920bd350604d8456928f251c6a045258a4a116220dc56508354aee381944b25be14ba713c041094d137616e84dc9b0b057471384190ae6129a330c36d264a4e6c3308d84a28f510c4314f4582c2063a166c04f299a10ac1664f15a5f63d1420e8f14a22f52cc9dc892284d74aec138826b27252f4ea478e2b228e139c8a48bd2969752d49dc8acd1626445c5a54f2ba5f638ac8a38f2a94eb0bc453a552d84ca44baa94cdd913014bde97b846323b9523e57e8c851876523c5c9551faa3e3cd2a92cf13085e437a166ccef1a360b34672551b956a546aa8fc42f22b9546e45a9513ab6e574aa82c4a30546455caa45503a00a53e6909846523d144fe89f95e8a9e7500c0e19643085e464c71654ef86ea500aa72d4d52206161c88254d58b0a16042bf91069e8f3d4478f82e91f2d3c567a38f14a97b52f4a72842529a9539e5e583bd17dd2fae5f59004a9cb53cc7ca54d5a1d247f41749186a97b108c217949b1e8f3d1c1748f7c97d743f490982ab24052e6610c8beb09ce58fc5cc8ffaa96b2b4c58e8b49291e2db2a59cb7b17922fbca478ae089d3311c60184e91715526e21784231e2952567ca8f0505e63c725f5cbeb09ce2fba773cee7292a10947ca8f0516a63c72773c423085e3dd40518ee6a92b47f48fb9075112e43a289fd0fd04ca44faa47c60b1df1522687f908905ce465aa3dc62929c926e62a289b89ecf15147b3820f141d51e65b68b550bee2dc2a3bc63b129d500e59093b91651406e2f486e49ecf15144dc8a909e333dbc7b384631dc90076769801c9373085c4dc494fa806253a0a1c1c5028517aead08f18851f40447cc901b011e17ac147546995c60c849454ab5956a0ee2a31d1ad05d245c2a2fc5470a96153464a5337a72e1adca2c409d813a585280ec4b7203916f639f85bc9ceb517c5e445b584ba16d496a8e74a05f2efc1de8bd499a3334480f4f01a05e099c78051d983da07ec48f818e9b63569caef4947a3b23e341398f1a85a30dac16846b98e7a36c2255c765266d06be0d784aa8c3f187c35c472f8136251a2d3c72f0b4d0946175825085fb164c17e45a58b161692737c20b1cdd36c63a48db0a8c35714ae7455990e6156204ec1f303f602725ddc08f290a2eec1454237806208da1cbc62301b20e5a16ec73f05b9517e10b89f4a8b7085ca814ff59fea40142138eeaa89b472436191c493fb034415a434986b60d244fe5449820e0b52a21c7f7281d3ca601e80a31f123c641348f28a13342649b1417b8ece0f4cb04881103c205ea5ccc60b173151064678814a87b3b7476d82f31de150b602d9342a79f48b491293ce9c9b550c72682d4a8430e441dc47cda9f215c43e6540d8396071402c40e1814e0382834d069098e4782a02c32107261d0aa01c3c705a94ff602e95f0a7d70ee41e393ea87b30f643b94f739ee610bc21591dc93230bcc4c853fb94b24a829f8c41f1e8d3dce7b98f81083e3d9a9f5c2030eea1d0a6b6cec11ad93d167b882e91e894fa61bb85de8c631cc431853e1895a2a0a648c8ed19214f6e01680371de5098e18e8262a7b30c1404453d596be2d0c9d78ad0a223090412d80bf222249820aac909029205540818334a7a70c7c1908397872e07e41014f2784d23c9a9e7c0c104b616d402f8482a7930ef4590440f881e3b4a9e2c05302694f0e3b0875b0eca332245dc0d3117532ee157838283af041c0eb45bd8e8216f204ac09506f505d6466817509f2138465d53bfa45a56da35cc40f0d712c5e3058609162d4a8e027842b085234426efcddf254504de3058136a7170b7426c5315839a071c101490980262422648d3150a2a32449c553b3877a55a204ec09d01514ec62c7897524d90e5e101839720753ad675a92a0a743270ca75892d12e6023c2c7824ca71723b498350f7a20243dc86e5387a6160ad29c1cc8f173e11149855359a6b2558a907d17f24be0dea8f6cbc3077a2f828f1d1e323da12dc9074529835614a29bed0e31ee2099c89846a38d460b640ad818c821b0434af253639e42441413790a6a6b7) (q (ReplayFast.packedGroup 6 0x3dc2818c42b085e47c280ed2831d8112a6941942f09513fae48596389fcf1bac9714f8ba74e03046ba433b96920cec6014f87a91e48ca7bec2a927293dce3b186ca9ed753b49f04f2b8b2a1a0a773cce907ed3b8623385269dbf25b439349758062519c93f436d8b1e0bbc4ba823c82170db4111810a9c9700ec0c74e17abd257b489f4e11a606478a6fad02906f1379e01083789b4b1d34a5c84829b0b455c2474d6da7a6042a638c5690aca31c225dc4bb098a407225dd0db0976405a2a7c3e90a9d34de010849096d313545b48d370e85351e0ea894d084a10ac8e884631fd534de28a8e029a3f0acc0434b2386b20f4a535c4271bcd293e5358b3f149e0d3c591428d8bd20a3267bd24b06b933ce380951c99d3386468f4c8ba4ae473a5e9d5832c312e66b0c8bf126dd2d2e0278d371b4a56347004b278c6e05346d3463d8db218f42ef4aaf821236a2539c2ff1069170e2e1848894370d9403884711be9021600a801b0109264602b80da931710ac20e8f7892cb2b3476f8b4e92332464211842f1ef90b36a4d82cd1e39255e4a68275241521be153802110de0be40b2892d80423fb248cd1fd084a3e5235dc5cd19911a8e0608d6c88a311445388211179116ce212842f23e916065938ac08aa72af42a98aaa8adb131c55744818b661202228c213043229a21ccc99112590b3621290e885871ac46e5426b9fd6474423191d6844317dc53940c98b46095203ecee1000e3d42010c0f100420acc11081fd00fa0e6406493c1254501f601083c7079209ac064813f282a0f14159807d030e255c2ef88d719d2385c7258be505d2369203ec0212452008405f8241078a09ac064813f0ea20f1c1e49415012a1afc03e949301970b34027407d84d6032409f802107920f14a36946511ae390c7258581004202fc679816d01ba01f46d240c9804207f411080f1031901fe161818e804303c415980210bbe07c4b6f826b0442545406480cb032201fc95483ad076e0e8c1d8949303a21024a2e89b511ba478c6678a1b23d9032e110826b05660084b6f80c904de0edc01082b303e258ac2ef951504421a8c36b96df019209ac72e818d28a24bb4b199193136a2a0c71384691bc207545f18be70bee2f42064c26b0192032c161939c862f4ee45df402181e2008435d93b70ada0c5c1358021027a1aec9db856d0a4e119c11084a703250c5e135813d02720c5c22846bb923209ac0108139027a04fc110898b0d76488497292a9054e2a3c4b2498b8566033406791bf062e15b42bc95612cee1a7c4d88984923309ac010813d0442262c48c81932552361248cc26b123200824c5c26b004204fc07686bb24421b8415788d724b51aee1358451844209be0bf86ba818713e45f2402184d608845a5819128a2063472e966b0186121c29b846d08d23a9c0108e26818708840c6826b1cba2d2c0c88377066e59ac97694512a2a030ca518af10aca15a454d94310d46262c13781ff23da13845f440c385661224110818d04d6056c5a5966b1cba4bb49ce945103222e64a6287252cee250c29c80411536030c22896210e92142a5ccc221031a09ac5a5819106ee59ac976939d28a254540db80dd07460a9ca248a8f29e601041378d8527412d2e13583b1044206340c883d726d1262e1bb932929dd24660bf822101da1aee0e282028b8f351c186432d865a1aec9d445778b322cd21cac58b26fe543a135c0f1072a09ac0fe82210566064c64587b72926013c1cc85df0d7e0b3616684c30856346a1ccc19312321b5c20d929e872b03c4135874b03ee1d446458395254600fc1fe923d1656121c2368cf70a5a583a1cac26b19161d44a088395278251940ba4395a54609ae0788221072a4aa497285c7232609ac0c88141055e0acc03f91bf0442064c0af963929260a9cb7f8577073208840c992a9245e06440a084a708d23caa1ccd6ff0bbe524c2df84890fc2120c228853b1e562d2a135c395044206448df82af11a20a9c01280130326056c03f82b30b8e07c40af82d9255226d4b1c92e52326524c1358487264a177c0f883990b7e333c88b439991ba3f9c0a6426b855e0acc2df85df1696576435f898b25360e641dc870717a638ac135948f22923e2cac88f71276241f24c5c5df03e21b342c986d311ba54c44c549659e5a48ba2e3c221072a01fc0c9815f054e096c79692a9245d0e5615983950b8e16fca3a859503e24edc1fd923d0bb6177cb1593e9090e00542d795150dae0b6419b8221054e5144159964329662e6449145c781e20abc2e38965060a4bb24b2c5c701da0dd4110887702e9171e1ca82210b8e07d491a92ec8b8f0e54110816d054e03b491a8877040624840ad85c70d464a24aaa85710ad22a6c773923c8b8f0884101815d1242096c1ca9235243621dc06e8e1115e259d422e922f2b6225942c585c721f93846110892106f621dc708922f04df070c716827504de4c449b14e11844221dc19b8b2d07320ee495989b523da53bc841909904d209d48188f3099a7121c75348f587da1062470c42b08523c721cac0f1072a0c141ca82b32c5623821cac2b319a6177ca8a822103e21a8c9f99261054e1b6436886d727d216fc0bf8337072a033c47a8f6b054e38427b5c47d28ba3f7c8bf4e11adc20acc66781ff29650e5615985df02fe122499288190442) (ReplayFast.packedGroup 6 0x5bf41c082f90d7e032a475c35f078a0f2c32082b5004203743a2875116961b7c451435f878a0f2c32082b500420374a39804f017e09040fe88eb1afa2d2c1af88ef0856337a5a5c04f1c8e2d2a805c7190e3e22fa802c5b1224d400e46086e29fff5c148154fef9f1e10bc9094fdf88c649ea014c02f005200dc7724e858ac22a0a6cdd3c3078123be262804e917311a407892691e151e9631f86d91c351d7e2a18f8e8ccf52e419a429b8c160a6a1a3c347048609fa324c75f2dc515ae1e486bd0de90b4e2b882d304c10fc6973850307e252c2235cb331b95110e00d801524e5042e004810b165647e48fb815788d6528a098c58b28fa2132006c00908ba1fbc1fd900308d64012004c00908be118c7f78131001a162c2f381571a1e3e9a0abc45d02ae2bc4805415785e61b040ab87bf0f8e400c92987a527f23bb445c800b01ee3f64ab98509088611c4212856b1fed15b61809222826300242319004801b00242318fbc801300247ff92f708ba59d490486e123761b1c22e93f91f0205e4293907b032215b2004d203001a54cc7ff92f708ba480c83d90f10b164fe47c0802f001a05cc5789209098e0bcc4778a6d1b36002c00482f90c91042e22e87ee801b3ffc97b845d27f23ffc90192f71a1e3ffc97b92031f0241ec878858b004e00840b6939d15e2482426386c105e6225c6cd87c72402002c00680090f4a19240988667014e042c8cc4649a1e208a483d918b1d0a03dc9e844a58c761242250c4a10949055e3e288730f8e00d4179864902ae33324bcc1f71fbd1ede3db8978a23b1624b4b437381b248c2085c373021506b61e381ac8cc3088c33050338e9a44720d0c4692049017e02f81a099d30fcc6744f6781a658824dcc9b91ecd1ae63a586b893530864aa5802128b524461e2891088074d2c4d442458b2609120aac40302a9377e2348dde9fbf07a47ef435fa0660d7a35bc5730d6d47c633b961ea3af45e4769514f84220d3c9f692d2a1bf00fc91d5091991630ba847d4d124791d4e3a9821b04dd10e607392950871422ea9690dea0ff0ac45fd507985e647c2839cd9926393c2697a93dd0be124ae7849073085610a4495502588ee170a7d5c477257d3c268458f08812f025c300914e9e1352947d590791e12409483f903988ce4fe2812d025212240e4a8787c310f61f1c3c887bf24a600c4847858523ad40e683c8f0901e241e47849025211e09a4a1690389b2f161441b92530f9221e46cb85cd24f541e6848908f1f5640942bf80271ab21efc3e387c324a61e4443d842723ea41e270fc4631c3d367623285891b3932ee0108cbaa3fb0b7c1c1492b9e12423c495947520e524ae8fe909112563eaa8fec41d20f141162349224925703c4b2c808720e610a48478641008a4b0c400847120fe0d94702883712561f7c15a829121ca41128facb2b20fe475e2a0908b88da422a8e8c2e10919101ea7e840709061d1cb3351c188ce529226ec4a322ae580ca8240a981521372701d1c9238212f48d34c778ede1b7a258c5092ae503be70184b301de021200ec01d096130ae63b8c2b18163a0463a519f804259ca8cec943261d0c5e18b8bd4a09f188cb1244bb89760bb41709049096e413a8ccca1f2772282a8c6c1c3085e38b28c4c46324f60244a4349278f9e249a8c2c9432669426e1368273213534ae6958d2ea2f706a410d81d2a2c7021416d41438202050a8adc021070535b67b182e91e85223e4478d6ca29f00c4a58513f866e0ef288ec73f0642253a666c64919992c8e03d82110ece17349988b22a1ef09049d350dba5ea4f7427241ed83da07ec0c74559a4ca0bc42ac881ea18f016c841c03d24e541560789054a0fb10ac8ad50559e720acc82a916b085610948ad90b922c541562178f389fb71b5c2ef4f53899a177a1b6c03105de09cc1b6855f2701286e986930e8ef703c4afb448da1064474863848d04ce3d4c83e90c7210644742468269233a099c7a9864104ca45ec0788087222e4fa440093872585123686390db0f7e1f1c9298791233e43dc8c280390ef646342468f53085a46743208a1b1fb5123607890db0f8e208486390f7230a123422e890f098a41f4b0e90548ef712342349198891b431c8cf858b091a03747ed800728a6453a246d0c721ee461401c919f0b16436c3e1887b0f8e1e443df92531fb615048c6913f1ea612348c4841f233a1904731448da1b61efc9298fdb218e43dc8c280390f8e1e443e1887b233e162c2a0918d000e11dc8a7877b091944fe2168421233a462432094dea1ef3f6c89f90f727f23d4a89fc46d233143de86390db0f7e494c01887c70f221f0c43d919f0b1615048c68b2b2312109ca52919ca1b7431c7ed950f233d420e8cf90db1ea6420c7ed50dba1b643dc8ce82a9054e4c8c88bc5df2666021a841d0f7233a001c84150f7a18e43dc7a990db229e0a446ac87bf249e22248c6842d084e46145959188a1ef436c153942d0852461286dd0db233a03042119188a1b73f6c9cc8f532106001c8cf50838b62420c12e939521b6018c02a8044a107431c8cf802b2106453c3ee924f011e1e443df80ad00f2543a86dd0db07ae51c286dc2a7018210948c450838522420a84cc5af247d420e872914ea0fb4624211841d233a51d48c25031aa1e1fe43e0855b29853e568188f950852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d600188f4911f000c4474a1d8006425a4dac003155d26ce0018b2684df000c137499b800651224c2c003280925e60018dbc872f000c1cb45b5800616d24b5c00327f5257e0018e4c922f000c648490b80064c520ebc00303ad240e0018dde91f7000c96248f78006491a479c003259d23be001923691db000c81b470580061c12122c003048923ae0018ab291c7000c81d48d18006450a465c003232523060018a58820f000c08341cf8006073a451c003136917b600185ec89cb000c2724895800637b243bc0031ae120d60018cfa9033000c4d947e980062a6a191c00306451ebe001899a8ea3000c4c2474b80062a3a3a2c00312d51d0e00189168e77000c485433180060cc2007c003001d0fb600183ec8e13000c48146f5800623ea344c0030d111b1600188f68d0b000c4794675800623b232bc0030cad19b600188e28c3b000c46845ef800621da2d2c0031195164600188c08abb000c44a410980060422149c0030525016600180588ab7000c37a44d9800620620a6c0030299133e00187428407000c1014435853e579a1f1c68509f613bc65043cb800645fc358897912d50f26222922486070c0c41a420d841a508c9579360878f0b8417690512092107c82543c585c20bb482841af803e4fd434f81af07dd0eee177892a86db083c9de435f807620d21abc61d1db10516001803b0526060c0a242fd8412082c545802114110b26001821b0cd9094e0af81a6847b04d41ab4239800617ba11bc5c3094a120a115c03d0ef507f626184c5125507de0fa847b0ce907be00187050d3906363208f2a8233000c6d340fb943a1efa06fc4790b85032e14f9394817f00fc267404f83e64b02001c00301be046402780cb023206340fe80fb03de02fa0c6c0031b02013a07dc04f1a1e000a065caf1204d02fe0c59312809f02fc08c800303fa07bc720818d019603eca41804e819702fc6c38dbf0232037c00183c70e8a0f243a88d09204e1a4c68580cb0d1a0b5a0c6c0bf1b0e36fc06f811900061d143a8818d1a12409c68594b7019506366df800301f6165c6f19483046e342a07dc0bf1b0e037c75b81191c8236fc5db87c510e60bb42c28ec314ea1b141868ccd1d5102fe06f81190e76000c05f874b078e1d141dd83c9078a4f049db8527204e15f42b4845d0e4e53040c68dbf1c823adc6a78cd51d86388c75e86c506da03ec188870920622fe46038ab115d50636001811901be4f0481383c9078a0ec446b8e408233000c08c94db031a3684a418dc91a4e000c9e08ce52942358ca6580df1b8a165c05f822b0e9607dc2bf8af1084e36bc595923d1b6614b400a83e70122179c9f794070caa36e20c6c2390232536c00193c101be520cb3a818d1a22533c66f8cef19b211742c282e7047a1f1c3c88ced078e0f14a4281b71a161c9418383b884730464a6d800315e208de00193c11b0e032e11b8e231a9e03dc1738585000659d405f80471cca032c74a423781be3adc578800282330464129823901be3b3c11b8d1b0ef6108c74542379daa357416480df1d9e35643e1887b0f8e1e443df9253005608dc001854108da3b0a164c0df1d9e000c7518b2b084e3a2a11cc1190472000c1fe80df000611b475b423984a608dc06f80bf0b4609a41649351004251b467e82df0c4e1b0c11c42c9823210bc00189951a15094e08c8dbf132a000a11bc0df0b0a37920c6c0df017e09a41338d108233000c01f803d01be07f40f7818d28ca4c4a06fc0bf048207f43a883c528e652340108119046e094c1af82fd09b213c41e582c901bd0f2e9a2800286bf094ca39948d004207f43a88d7d09b213c2164c2671b7d094e08c948d0566000c2ca8252846f0464a4682b30006165411b8d4b04a748f48e0801512be07c42594237892651cc66c948d000616540fe875109b210946a1966f28ba121ca544119ac66000a06fc00301463412065c467000502c61f380910869013e0c588a28007000c0658d55000602c40658d11295e3714027803301be3634727804d1c521cec72182e11ff21efc3e387c3249e1e4443d949f1d92384ca2982372909037e02780cb00063714a4f94331d9e52dc71482e711de3762065c429009d02c60278003016210b46aa40b1809e000ca57842d017e011c01683e31b8a099c06580df24fe384ca4f8ec90f7e1f1c3e1808f2276493c09a879110f602c408c87ae819702fc133949f28a6384a03bc02128e1000e027835f0b2200e40658641177a0f2c6be823b0f8621ec3e387910f7e493c4758e4f022616fc9148d1508ca01dc0018ced2dd652c411bc2090f5d000e0278591007208ec3e384650f8621ec3c887bf0fd21f2c92780031c022d2c06f87ae80ef11942c8803904761f1c3c88dff0b4a5bac10494b0800702fc02383c9078a0b84188942504a6156c2ae860f0ff20b240058003046e01dc77c8a769a2b013c2158cd88f5f119493c90e502e25bac24c875926561ebc94c45a58b2200e411d87c708ca1e443df924f1bfe16940b8941f2dd50f2e1e583c526792ef61e483052dfa008467e48eb809e10ac68a435fa8e6013c2158ce481970d7ca39804f19d22ef41e483cb078a23ac6be902b1b3a189c15a80210195367605f8e4704ce367c6ce8dc89c8f33b46ce8d1491d7391c475502b81ba5232723c1fd03de06341e483c50197) (ReplayFast.packedGroup 6 0x149c6bf86c11b6912e61da8467165652949fc87ef1d5e2c6468344538a92151c2898ca6876b03ec72a80d50b1a10346d58e6108a6396c28983b52ae638721dac40d1b56163406a80fb1caa0ed42298e5b08ba398470384b90f7e493c0b883850bf61f14439851311be1c1c31b83b1232918de2a4854717d917ee16f82e914dd12e69a482e91d763872229ce6100621524b2984a1109a21140988d770f92213c16f82e905de543c70e8e350206074435c903308a61afc3618e670c7a177c31b84ce88a7152c2a3850702da01ec4808cf8876b00c42c383b51cb6594c42688471cc21f7c3c987c910f611a49a482e905de38d41eb8a671c0e12640b88c8b29090ed654d8e6081f70354206858d0b0e1ce42a681d903ca1cb42f3846306ca20dc92987930f9221e407d83b51b5503ee231854d06ca20cc3bf96530a8e03ec2368c78876b2564a87931b0bf503ee7558dc10a9a0d9441b87c90f26118c01886c126921e5c6c482df036e437a06ac58d081a153406a84c32cba398429384671b8212e474b40d58b1a103406a84c301f6343c0828b911caa144c2348d2108a629242ba865f217e504400989092abe0ed429c4b918a9a36ac25cc365106e1f242c3965681f7130c263854d1aee11b4b1981571aca4fe4b388d7f19c203ec6ac40d581aa130c25c40d588da149c26380d4897312e472d4b858a92152c2a38c7f197a14c465a41cd8a9a152ca6b41c7807607340e3805926712e065168b7d997e4c6c5b54b7988c6119472a44278a9a37049a487bf24a60d9474b8467165647049fc8e7f1d72109c6864b19884e39ea06acd8901aa360a2c6c58d1cda2df47438b191a2e108c765859516f12df62c68e6d163208ac68b4b798b1a39b4a4b846d1d7d2c662c68e6d085e3b2c2ca94a31d7d1636206858d098610a45408ecb1d3e107474388010856345a229c4772cda3484234845295b336d46e081571b752a6e2a485470a2611a46414a8188c210f4417927094df4a0c70e46458c8a3482206c40d1dad194e1b29243223910366e6840d0ca610ac739482588be4c02329cd5f0ca63b442ca882523823a92412c40d0a9a0d9441b86410d061f247198dfa8ca710342a68d590f7e494c21383651d1a2cac752440d9a3a03c468e8d5f0062162c399854d03be0764396840d08ba209476894751ce629bc2348ea506ca491441b92530f261f2440d87970ca648349384a6fa8ea39cc2378801083a3a32412c4291ce611b4762440d881a37bc768440d9a3a10342148e72881b357c018858b29323b445378ea516563a34206942d1bf510362d0854d0a9609a4029823b104a1032537d4991da2357c2a68365106e1f24a16950f04d237ea533c5471875297e3759574846f08dc49e8dee846f08dc19b823514be0ac452f8237076238e419b8ab3081638144de841d0852099489a4a5f927a0eb415a4237927a596404394972686086c2b3805700b2487c11b493d804224f415783b114cd24f615782a700420ec471d833702de24f24f7c34d14dd262e047809120a924f62798ce509bd246e28084e7154d242e01082b326ae0084159835906822a0247cc7ed053e13623add0c908ca434a2f2d2e121c5046608c869c880f06ac10d81610bde240c23f840689770b5468982d68797068c48d4319a6d659ea096c035025a49b20f7cd3d03dd0af6833842320dd0a0625d8e5282fb008400b80110032057448585d681a7008400b813d02fa0b2203fc21b0042005c0fd805701a601fa124c2490852262a124c249084a108c7b642499eca475211aca9b156507868c28ec682a7297c5d18ced13de1d6c19b8377170a08541e78ced13de2e8c3ad8b1900f20dd45bc837116fa0ddc5c28337127a20543ce938d172e23e40a98ba10ede05645cf84e7173a0f2c56c935b090a2e420a9c813110220443fb87d100f217343b3862f26e218cc140827f0b16078405b87350bca08d418c8153057a092247ccced13de2e8c3ad8377170a2c6440a879d271a2e5c40988810c06185c5d085cd11f11d6e3ad83ad075e0ea41ce8ad9174a2de45c087ad173d1d6e67694710eb523760f886ad18ed201636688dd0b261b4c32c9669099d1d6e4028ba519da0ad43ad8b9e900b2e8c4028dfd173a139c5cf480597461dac67689ef170a085458c893b07662de4402834d16fa0f3c40888150fee1e749c68b9719221b7c2bd814d0ba60ad2648cba30d622e74a9f8c9090b3058410d82c91c964aa23adcced13de085c3ad83c110d6205c5d1876f05622e1489f86e30d662c6442c8b7c97472e8c27f8b9e99df180c77c4ced80420a9c52fca5f0a022e7a672c34d1f99337e555967f160533662808caa99ab08641088aaa999b22046e74c2b9c5e080a5e8cc2b17a132461d28b80980f1d649cf4bf996be0ef45a141199e2a1db408c4bbd8c823f6a5dbc71b099d29f6ae490811255079e53e81e712560b9c24641e785d2079a5a5c19d07192c9e18e891c95d72abc68c4ab39a5e34ac8454ab1956609941399144955f2ac413282731f952a6e5578a9b15621194559d10304da4292558cfbd04da3eb2557d6d508ca346254dc26504e63f2c2329144951f1d6490640038006400a4b4c00312d103be00180ee9517000ca78474f80061d3a3a9c0030ea52546001895094ef000ca064a758006436a52cc0031fd5)) (q (ReplayFast.packedGroup 6 0x11ba0a3c21f08ba06dc0e685490a8e051c2348533194e131409380fb039a00cc1fb8d7e828f051c10f8487090a07341f987390a9207640f2872d0a8e11bc2228b80843f051c093854903b20794396854706123a842508c830356541c54581d3153e285c10f8a67245620543ce836c8613051c0db81cd0a8e0c240d584b9076a31e41e183ed08fe1d1435a43ed824e03ec0e680331af612fc73d851307ee39da1e1c41d03990ed60e680fb08c2119474f8477083a3a1a184c1cd0a92151c64183f5194d051e2e18127028e11a46c485470a9a323c16ec4c50399051e2a485470a9a325c0e683f307da170a093c1cd01f6049c0a3846108ca3a7a0a3c147024e044c0e683f301aa19ac39981df03b21cb42a382dd0cb64c1c1da83c30612121c1f6846f0cc6538cb70847d122e1dc42038711115e22c43d88817037a48ac57a440783be1cb42a38b0d146635a463443ed8a6611ba184c3b5024e07341f9846f0a8e15340a3853306122bfa1e1c3b5028e049c0e683f30a6211ba1dac0d505ba196c9838147024e15342a38c73131a0f0c1da935d27220fb432d83890d2e022401084a487db07d42a6854718e6035424184d10e42148a1dac54702260354335873303be07643968c8907da035416e865b260e04142a6854718e626340a381ab076a1ad21e1c40d03a2150a1dac745027a22ea16ec147024e044c06a854705ba0ed463c841707861c6429781f30a8e45bc27c8c868787044c0938147076a151c63c84170a9a31cc16e850b0a861bfc20383c2882f151c06a866b0e66077c0ec872d0f4214a464483ed8f662bf21dac127039a0fcc237814701f6073401985470a660c2458183f7039a049c25b8e908613051c298811301aa19ac39c87330a9a077c0ec81e50e5a151c0de87b1115e1c4464e8487090a28cc662931b16e10b7606a866b0e66077c0ec872d0a96151c63f8309170a14cc16e43098a8e152c06a866b0e66077c0ec872d0f4214a465e82dd8f662c220a3c5490a8e329c0a384fb1579051e2a48547194e151c2a4854b196a0354a37917f09f23302093c453094203542a685490a8e12f416e8c8f192e13241848aa5024e1ac41da94bb0112105c74981ab1286051c3b581050e110c2626485490a8e153416e8c9708a61284639844b131e07341f980d50042123c1f683091b32017426643ed85ba008424784c90a92151c2a68c97191e114c25084bd039a0fcc06a873303be07643968bdb07da327434e8943241a2554aa08aff0a421d121f6c76d0dee0fb43d795411f56004400d9261099a06ac3a944c98a8e0b742a684530942323c25e854d0a8e13ec55296e109f2326a093c54d024d0b7623b847b08f2114c25084bd039a0fcc06a8547099251bc28f85211ece113c222898d05ba1ddc358814d2a1a00ec12442dd8a8e263425e80d52822169416e85930491132623b8453094212f42a4854709aa5a2426b968f0e8e07cc2958ca7198213f455e44bd8a92152c2a3945f18fe111465a445388d2073425c845308ee0354698968929c512e62a5854718fe0fd465044a1839a03ec2328ebe860720c41d183028397072c1014427883e0732188cd7f1b2a109c6b241cd81aa07342cb831108ce0fea188c1cd01aa03ec1888af11d2e118c2138dc0862303545788ebe839b03ec1888e671cda190406a85930bb6190406a85930d0637742ef85af1ca2073441387c901aa1b5c71a8dab04ca543a188c0fb085e108c67c8e51062239b406a8dab27fa128423b8fab268e15c4183869f0d4210f638d8750862310bc67c84231ca2035421e8fab06221c6c39083ec887b03ec21e8e6c862338d406a854d0a8e11dc72c8fab22f237744a18c0f06020c4470e44a19caa2de4213445388d2170a21ece5516f236ac213c54d06ca494c43c88370f921e4c39c81d903ca1cb42c5950f12b24c6c93d440d8e4a03521fbc43d0c021e5a0e0c593213103ee06a80fb1a4607049e08d3e8383354407d8d2301aa198c01080fb1a4610746a2842b2c3a336a07ec65501fa07021dac30b01a903ee6a880d501f62bc469f40fb898a03ec69f803707ee34fc2a685471ab604c41da8d4881f72bc406ac0d501f63544236963327f2355c2178cda876b11dc64740fb81f603546a840fb81aa34fc07d83b51a450fde20e8d44876b03546ad8037081a13240988d490a92114c6a684a11a5104c6412882f298d03ee06a8d2901aa03ec2158cda81f7035420684c301f635346ad8587009a34e436382ef0262206c40f925310e6209434386451a9104c606a840d0072130c2148d571ab6531c6a4841d1002351207dc03901aa356c20684bd2ca604c41778d390856013466d40d5881a16342c380d501f600cc23292fd15020fdc7488eab08d20ed21fbc0d501f610342c6858708ca2a0421383f7153635fc2c38a81085610746808e7700761dea1fbc0330b0e11941fb88230f92206c9278dc126920b7c1748e2525060e140b88e0e884f10342c680d501f600cc2c3846507ee208c3e486c11b8210342c680d501f600cc2c3846507ee208c3e486c115022a6c6da43b58a8e31e207dc0fb076a109c23684671d2d109e25c83b501f617ec2938d89081a163407d83b5097217ec2498ad905e6109a2fdc157294a4fe474d842f1a0112e61da80fb01aa103425c8e912ca621343e48e9708da) (q (ReplayFast.packedGroup 6 0x1a82156c25d055a0dea34cd00b0d311b7611184d503da2b522fec62f252a4d6a260d00d067911360448e0b01890ffe4d496b915e90cae1de83e284c31a74a7a892a84630cdc2b388868233021448a4063a4c23642011c0631efa413408c8261004629b4195816b1b25008e118802303f607ac195816b1e5612f42b486828657018cb1c42618462008c03185fd061a0c9cb1c42318462018c9ca82a91e5508c6031963900c6032c2c9806304621b4c2604231865616c411881270bda3584011904d26a20102011c063272a0aa486b8063272a0aa40f880230bfa018c82688570b6209840b580ffa8ba38aa011c5b100c64e54154829f01fe17f41188595007e460c0408023253617c422683fe8793123c1e48490848b35b478841198b62018c13083271d8e4e5416f85fd053e04640f39341028d04662d88231048a04620e5c1c503951a7e01c93da8b234b542c846979d424c22343cfc12212433a331cabb09ce2b1232fc7630eba332232dc9c513bd19565eb8bbf17a62dd2323c2b321710fc617983bb07e1191650e88e28c6f0024909462d899e0e4c34245fb818256da2c6c2ff258d160e4e383828acf0bbc8e844d1a75a1344945434993c20d242b34439842e10e22b3c9eb14260d0450043a7874e49e206acd811fc603c4a16947500d2520c1f88d810ace4fe422e8467238e031401786c10f8e1e4406a87972371035606286c10f8621ec3df925305e6163c01781bb238a38fc8918e172372168c2f382ab1ad60d9493d83950c8e4a4c31580d50f29159e6c090ce8abf162c4ba450daaaa147a258c46d238d0fc68e4846d07e24fe47b143f1ac6610bc8e640c5a0c640541f88f9f20c215fc82f80c520ae11b49fc80311df635643df87c70f86494c3c8887b0a82416c0ab87ef20b90fc682f80c52c66415a062d0631f3e0314830842d1df60314830905f0962416c45c83f089633bec07880c520c211942f3841f20b24054258836508e259247ff850d0ff112c623280331b2d031632084b108ca0fccaed90150b26392406244b1883a41621f8c41f20b103166ec903d202a24ac2c781e707e20e1c4d380c51d76416a1f8d01520ae00e40f382b7121e208c40e879310f639f41f88f9e818b1a041c384b10189155e1508e208a9b090c4538735063500b6019802d00723b722a5c54b07762d8a2a5cf111d663bca2a4c7691c6d0d0e6d883428a8f1c6438f84ce8a574ed4949452983d2267a291d5eb2399147e889826922ed13f613690a689db12bc4a588f70036058cad1833489af016c6c844d58446057c64f44c990be21943ff879b289e0e3a25fc491208a123a074c021002e058495492f1031e017493480e8897b228c541447981ba262c056409d855e0acc3a487410e9a03c401084bd2dbe01142d583ef08f2121c23e86df013a351c45e409d9da602746f383050081037e23480de897b0acc153932489731b744b684a18d6635e224fc63b099d1226214842f1e4d1186230842b08523e4a230d1ef085e3dba22ac8e12a49114e3a386b111e9112ea4186e0884f25f47fb84251dd9105e0b48f2c881b015c241440789da139c27f8c808187030c66e4013802600644a8808287ef0ae4246402b8056563a1fac47b13210eee17683ba877f170c30d853a852b4ac43ff941b0535091e348868d052a294a119d26b1cf906be32e83010e4a1c8438d8233077e1a4420388db048e0e241d282db035e005491e846f09110efe18083f7081a0c0432e84170d3e0fd418087210e36164c1d2865d05b6006c04283be882f24b4206c30124be0e94941440786020fde1d2948a835f0c0439287210cba0b6cb2081ae87eb197418083a505b600549e343ef8b2616442ed43ed917e4a820d7c01f07de2d342b381ae87870acc00b8246877f23d412443b5852224ec14a431181f204b206ac0d528f50c2606a952285bb03541df42c981aa1e12150c721176d087e01e924083cb04f416441df854223ba0ecd3231949073639d8260828f472486782e922e904c618e8d78824f164c32b808081fb088ca2840fb88d2144c22a89b481ab03ec06a85490a8e07341fa8c830a9a325c2438a2d03b2079439c872d090a2df207dc5490a8e329c06ac0d501fa051c298846908ba03ec0e680330cd61ce439981d903ca1cb42a381272cc232bc2438485143e32ac98d913b0e2222b44408db502622a042c1862c824f03f40a3846908ba049c07d82dd0621051e07e814729d2035207ec1470a8e087c07e830903be128457e43098566151c2508a1683bf03ec07e81cd0a8e029c63c84c5024e362207ec21f0c4e073407d85490a963afc18480fd11661b9440d855f1086127c75540fd861215342a38147043e121457f8ebf08ba189c09381cd01aa19ac39981df03b21cb407e8c9d0f6612fc75540fda89615342a380d50e0e0ecc2ab8bdb2c8221e40948d6f108603f46c14309839a0fcc10f854d090a151c0a38aff08de049c06a851f2cc20c2464e876d07660e945ed9283136630b40948d6f0552363c15c8427181e1a8c6bd43098a9a151c0a38aff039a0354335873303be076439684c50f65087e0a381cd0a8e0c2410f8afd07ea2c0a10fc21f00420c242a384a1153e049c0e68d89023e04846ec8dc08613087c010854d0a8e121c55284fb2cc1087e248821f088a123a10fc1cd07e6) (ReplayFast.packedGroup 6 0x8400b84a708de20ac39d8ae501a520ae0fa81ca894f09bc09c813d0042005c41541c5827a20bc010821b038a19b40e884a70c8256da253c82f094e07ec320813d027220bc1db81c5027e086c01080172b5e48bcb70965b128623ca253c021043604f40e2866d002e072c13784a71dc21332417c0211b0a0ad2415c8bb0b85209e00585de904b4f042664823a83a4e6a40fc219042e284a32fc47708dd07962518161027204f4010801700ce592445d81e48abf1864486417b86b205ea1fac4630abd03ae07583f480ff01fc8df40038d5e000a17ec359164500e63b3865e805700e40154207840e0bf2402c5972a152006157941281df19d407747e18302389a3e6c187266d1ebe1f98ee6880706cc95d417b842205ea1e6c3cd08051e862b394628f272ac4b6a478981e2445a3bbc33719ed1d3e3b58ede813717b404d432d82be0cb2137c18504dd0ca64a783290c5916f617282f12025148e29185bd09fb09cc27e4743818a1d0c139826d201d1d0e810826520691d06495848d05c6079a384c9bb23d11a566eb84cc8b7b349488243c7878e26f22bec5f70ab33cbca534507aaf62dba27ac3a5154501ce9d280e303ba02e405b8073071e511414582bf27fd132e335830c896702e4058448b8482455a229c60b04225a6c7fd8815084624fa0b9c173018910fe21f843716ae2d5427a8b50887f52949fc84371e5a101c154816888770644a3a86e0886f52941cdd6750dc10c2e22986da851f17dc6034193898a03120c1cf691ee1052e91593750cbd051655c832e8267396412440e9802e02149348144810f0224930810306be22843e6819280170c2c32094750da6052c00589a50ed603c404387410db2124424781830ee204cc0f6875500d216fc46c8241264656f4237820508ee0e6cb70922f21ce139ca05834d17c1002e078808706161d0436c86410922123c0a581830a5207b4099801308e2117436987710ed61cf439f947525be14f424185090a5e1014b3c85af2bb603a424984cb040a0a3c15a829100160f2e8c883bb03fa0f2a147c4cb0e7a03c404386d90a5214bc249850928ea1b4c0ca81ed0ee21dac3a087550c8201a42df83b9070a236412093970522002c1cd83bb07963b9c40d924f2b660bc4147439b97f209fc3ea87d310ce204c1e083cf189d060e29481ed0aa21d1423496790905052e0a581338c8203c418584910db21b4c3b8873f0eaa07c40439269010a51d400b81330226060c149813f086e136c0cb84691c220e6c4d483c110c24ab49dc8db715e50e6e50f8b031ad2313a099c0f10c820c2c248848f0db21b4c3b8876b0e82021ca3a81ed026645fc5419679090611a42a8830d073e0adc87384e7160632bc8488c4e826703c4043830b0db20b7c320848f08e2124422e873f03e20214249930309965b8426d84050ef6576c23b8205004a12cc284800b8afa1b6436987710eaa03c4043816d28ea190403485bf0d7e0ad4148800b07364d5483884c723e5002e09983cb03fa002c77343cba15a3a0c86c4133a4da1efc3e3925310a204cc0fe8849087641a2099cdd9086221244158bb30a0e2194966400ba4a2206c411924f0f4e0f2c00581331f32439480843cba4a6493c145843f21610e6e1cd90d3204642d4883934f21e63a0c2ac83cb11510e6e6ec907123be47cc434915e861703c4043848b06ea19041cd86952a621a0c18581ed07522362185c48b06160e6e078808709160dd43209269010a005c94d870111b64c8c1cd818305260ea40fa88d8873703c4043848b06ea1c0494d88db264619040f8808503da0e6c151947089171904078848f09160fbc38d880489171904078848f010e052c245871f031207648ab96728917052c2de864101e2123c24888c3010e021400b81ed09164a6c38086df0aca236c4a78e05090610cc23484450aa247c40a389f717c22f8c5ef8adf17ce08243b29352829703c4042803b24e629dc0a545bd81e2190424881f1010e0214a3a85bd009a10dc2ce84691c2116f67748a83134a5b842ce84b303121d0a21bc04d007649cc21b8c1b081904062b785650b7a2cd2069c17f030a080a016c02d24323c4c0138fb48027110c00980f1002e08c401288bb029216940e2814a802703c400b823101a6004c080805b20e5034e06980f1002e1f8401287088203034c08080f1002e11ec3f082a30dc20ea4a384101861608c2069c04d0461020e04185a501a604040a540358042022410e874e805f00bc01a80311f4900be7dd802f203d08c66748231243651d43bb8ce90462112c90d4777a43603c43c48777091d1e266748231243651d40128789002e021445d822b0f2640e42414793a90612523c4c0f124351dde90d8ce904621ddca3a8025278e12523bbd21b19d208c49fc921b19d208c43b79475056600949a8818924e6015cb2c96e126761c7c042894f28260cdc236877724791e164fd84e713f11dfe10a83cf102a1e74949855516ed1dde2b48597114629f4b2391ec846338647da802f202d051e11881468ed31e2427983428ea7421c80f82751e051d368da841f23951d2637594168e8f0674a0b473988ce170a399c58b206108069ee82008e5b195c6e14721a68a1b8238fc37126a11c26939840d80ba1032224c021106a123c24884490905136e0b080e909b51bfe180865d035e)))) (q (q (ReplayFast.packedGroup 6 0xe741528153075630bc5028b39042e265a1d5c3a907562d7c3d68b2487570a940a9825707520eac1048c168757287c3d689f684af0eac1d782568757095c1ea8b050df628844d089a319661aa465542578df628841ea8b05041231441d58be305c60d341e7881510ce095c65543ab8e2a31441d5871518a232ac37d8a2107aa2c144d089a30d531aa41ce8c308e2b32ac1ea93af16090eae1d58cb287ab0f541d68c5087ab0edc6558cb30df6288410b93cd07aa21aa37dccab0042140455646d781a24c2235bc02119da0acc55685bf0c1633547d78aaa841f083c352ca0b06df008435b420f8c82313c06e848f041e272415a862301b20dbc35285df00162bcc5a1807918a21d940c8878f0226077480c46a58c82177c1ba837100162f0c2ef86d7056a455cb1c922d0d064984638964286df190415a85df04360344137836f06e20764151436f81a2086caff931714b20a8a107c20f16850d1e39487310c65083e0b680dd0d4a19042ef820f00ea16fc15a81530176039c3cc879d0fa2222c1a386fb04fe090438a92990eca3044277836f274e328238acc1309de0dbc9d38ca28df701d410780bb01ce1e744458fa10df60ea45f146fb9f4216fc94c8765208e0ecc5f046a58c820a9437d83590d491bee35b8cd9091e16fc06c8623041e01d43b389350de3090415146b793921a962808c4e8cc743bc80f95f321fd183e4c287b685f70bec47d460d89be226c2fcc6630a0225122e2c0d114e516f635280d121bd15d64608eb48ac7017447a4137969204dc58e4551934a33b2130c70704c114d638e848f097e11a423e915714a64f3a260c4c10d69143e2e688e48983130461b8021142a31e428782a90921143e5a8807902a602ec2aa84e718721cac63a833702de302a271c48b126913065a882af05620a9450a8c7b02a601e42e680bb0c1610e463c44bb81a23972093c1270da64d92253cfdb1349115e29f95b688930ef4569442d9bae4b943f443f787ee4fc47a743f7884210b48c34387817a182421c433b81a22452171cb6d09e62d8216bc0d10aa1095e1058cca8033004400c82570bf10b060c28224852f0344b3d411981a2008408c428f865a5162142c03b267229dc469427984f251d490b8423045647fa13cd1f304de10a490b426f8c82209a125d4390dc2141a10fc58b2b5507de0108a47149a182cac4888b10ce295410c92cc83cf4be413982711dd90036006900883cb0c7448e88f8839b079c3a082ef0b790716a2c83290659069610480a7051d060e0689506827f473c42a93888257229ca00829882231c6429e406d81a2086c627806d07622f24088885b101204ac1d18c250306317c0d595070a6614d46348681027d060e9479419056e4ccc601411182220edc634411187622f240368c4f01a2086c38386810222072409583a3184a060c62f8533027f04fc4a181c51e8a0ec4383894318760e8c6278bc90d0201b410d8c59034a30945e48c0329160ae4a9f8fd30fea001c38a41c583920ec45e4833b043606966c5805f124104fe29983a307622f240368c4f01a2086c0108017125604fc1dd82e3091a4a0c0d295ff27f242720d2d28305aa266c16b801f0ae215d42b486fb03ee115a0c1c8b70de231640adc49322fd04fe068892b074630941d88bc900da313c09f8c030572123494484bb070d04fe1d180d10436057caff805527f24a0c8e1412b98ce313c271806d0237034410d8f448223313c1d88bc90d021c1c03680d10436074ca8381970352317c52f8b490a1e309445b849318b245fc633869d06aa4722036c3b1189e034410d8bc9076e31a4340806d03a6541c0d281a918be297c61281111256046c1b88c670ac622bc452880b0ffe1bc4947849305ce56d208dc1c51791044619b824b06e204ac601406d876e2f2419b80d104360724036824b128658d41d18371184a300ca458b490572073409f81112cf656c40ad8007025614cc61d4111876e01b4125837118060e8c61281c917920cdc06881810236087c6e18533022204aa09fcfc31fb209a47d8411b80da0edc12583a306e2522c6018bc9184a0ae408d8337189e0084042812b0a663f5461d412b98be4fbc0c1411b989e034410d94512d6101b65e48c4f076e31a434080d1125604ac08d81c9066e008410d813f0a6607941b8892118ce02d4137848d05ce0a1412083a3184a1bac1608563115622943e892b1053a2d24507897b12fe2e2c453860f0c1a09e413d829700da171414192bc850b319c76084e284df0e8c09f853303ca0dc46338c4f2506483c27141e5989e2f241db8c690d02034460183a3184a0ae4246928909762a0a09fcc4f17920edc6348681066e317c09f8c0306f60e8c61282b91d02123462c957322fd04fe1db8c6918be1ba4627837118ce158c45287ff027e0adc94783a3184904fe1db8c69189e317c374837118ce158c457880b0436072449083a3184a22dc3788c59092604fc76041c59806550c1fb4183a2fe3a0462c415d89820d7209fd68b285d04f6ac88182827343d413a8f8481a30eb410d813f027a04e41d181c504de05740fa80d1050a1adc3a5415d82ba0714154813f0436072c0af911082bb07140f2826f027204f410d8021002e27f415a829f03960574224426f838a04e409e84a7247a1594142826e894f05fc0e281d10436) (ReplayFast.packedGroup 6 0x118c7bf421d8c12182c5cd40cfacea087436680210cfe0abc078845706f2529459684950b060cdc067832b1da6150cb2f95b68657008445e84d30bf1033e01085c3019e19fc157845706f203cc2c08337065516060b58580843b19fc01082af08ae0de42e180cf09e205ac376821d0b0321c41538e5e88af1b3433f94a5055e0cdc010845705860caa22bc67f055e0cdc010845706570cac26f44d38042137c1de82b32a961b4c2ac858088af1bbc366867f06d603c4a5283b108ae58542a193be88af0ec437786cd0cfe0daca528b2d092a03c42e181f308ae134c47f81570d05115eb44910b08ee492422b46ef87621bb633f8337055e03c436694a5004213c416182b30a863fbc343c6872ba51b4e01082b30bee0ef42c046cd8cfe14d615785348d0f0b8c2fb9479077a2d3a341d5b7054e338a33fc0f1294a008421b95951fda0a9c20b45c98b9217342834673a94a03922f9c4171fd917560ca816321c1174e0b186e28b8b255c2c9c009292115fe78c8e028a9b59241244535804221bc1c14303807e0c0a281c2ff099717147f444a781a25af2239c58b24d9117e10885588873023c9ff90e487df4d9c41e934c871f07f480b84c721c50e3623292b881cb11740728977204a3f82072c45d01ca46f21c5cdf323610db686290d2869f0bb4170905283cf079c7d943399f523e84528834f16850cce1d98118865f0214336926903690bf646b837b23210bd60fe831285d756fc86a42db8d8a29f20b1c0450c82058a167c60b017610e2092c4f307c50486a9c8121024a2b820b1c1630b260ebc1d489430bb5058e16d82b501e2058c36682cf0b2625042ed82a10b5e0baca5282f514f2272c0ea85f712160b8a17acbbd1c550bae16d82b50b2625042ed85af090e1b4c1f786e70d9a0a84078816324aa0b3c5de866b0b7e250c1d882b505d603cc0768e692a960bd463692dc85eb0f8c5b4868685d7552c1718b171f5e0d0c7fd8b4882c71b345de85930d060ccc0b1832f0da625043168bbd0b261a0c180832e85b71b4c2c985db07de0a9c2d7871b05b60f242c842db8e360e7c4a142cf84de0b3c32081f1177a48440c842cf8b260b3c366894105410b3e5de826f03224f047a9428b919e5bb2123cf73113e024a105c2150416276211ec609254e4e3a0e0c029202d05ee2818f32824705eca528123047a1b4c36681c1098108f60bd94a51ea5048e0bd8f61294a3d5422f8f5d02463d620e0cf55032612dc7ae8f5b28de14542ae83ee82f705ec0dfc46d1eb905ee0e08e2a8247470423480e5a04a38aa03bc0e501420ebc1d980770706175415a809d01ca0ecc1d78077070602841db9255074a175415a85b114a61bdc079896a80ef02841d7807681430ecc0728c71075e0e942ca85b1076e048c192805f054e0aa414f85df0f1220641b8849108de4f640508e59094e2dcc5ee41238766039463883af0b2a15a41db837906f658e4916801b0da25b8414f88191c222f749308de0823b4984b1c4115a45a097c46d40e58766190402280e5054e1dac248853507a903962b4876b272a4954b14801b074a0b6a050c16b0bbe54841128203021a45ba039c2b3002e174c0a6406b80d60edc072406b80d60ec4072406b8756313c50f82cf185e32bcb6e880f10ea20343ff88150f3a039410a825717c201ac10d80d100e630443a49419032e329c0e985330e261302039d33302be0dc415b86d7288a01a4a27406b95562f841d58c4f143e0b3c6178caf2dba20343ff88150f3a03940db82151332267412b807302f6048c08a80a105d651141c581dd28aa039c035823c81435b7440788750dd61d9c3884073adba204c440880d0ffe20543ce86eb0ece08542fb85f30e1e529c33f86730c0a181c03987bb01421f7c145838f03ba0db2072c2cf075603941dc8257002e287c1d58c4f059e30bc581937710221fc43fb88150f3a20343ff8813110203945f081bf014e130408e8c11048e0adc9998aab023e05ee0bd8b5e848f2c0c50f825707560b3c61780e5037e029c260876b002e313c9bb88110fe21fdc40a879d101a1ffc409888117c20474608809f107e06744cc899d071a4a3c37387310dda1bbc65388db0cf615ec1238c8f2af24e8c1a3857f08e504760ce8767042a0ce43a482b9283232bc653876b0a6219ec08e866b16be323c9c282f4837f313c9bb88150f62067450f8215037d04763b583390e8e54fc3738ca10e4e1ac42bd82a081cb2c0c1678c2f0756313c12b8a1f26ee20343ff83b3195e511c15b88150f62039426086eb101e21d410a811d0a7a4cac97982fd0226132a08ec3ab189e287c1678c2f1606095c9bb83b3195e20543d886eb101e21d43b38215023a153438a866b0e210b163278472823b2c0c9bb880d0ffe32bc40a87b101ca1304a2382df101e21d40ce82150d7e0dac1ba933b05fa2d7c6088aab194e39bc03a82c528520474a3f8f1a8e2b4ddcb4e880c8a9b044c99542fd901a4ac440a879d10221fdc19b836b06ea2d7c6088aab029e01d42a6929327050b3e12b83ab189e1d9c50f821516be56a42e6890700f2054c647915704820bf449a8aab069a0d045f082cf18210eae12b83ab075e0a941d68ad102a62c1c4ea875916061aa610b96108757095c1d583af054a28940a9820916ca411cb0843d596661b7a1d5c2570eb2)) (q (ReplayFast.packedGroup 6 0x12c5fb831308ca3e74037404b80520084538804b17c1066e04d8d4082f7022406281218242337a0aad0250491053e157802105662d2452a8b7108be0b8a063c1630b7e00d41598551134a055412b4029876600a2055d5830c5d00a60a7839f075202ac063876500520ec401a80f101ba0a9c0168b13169e2cdc4b28acd124a182c14194231fce08342f0913910be02b43ff82dd0f1a511c327859f0f69053e9dc80aa80530a9c05583b10042053c014835902f64ebc51c417b8052031c05585cd173100a61d88021055e552c06380ab26da053c1d88021055e552c06380ab006a03c456b8b8f14ba00a41cf8b7e8053508c4308875255a3f9c375819d2d224cac97985f50c6a00a494b414f8156031c3b283b100420abcaa583c110ca22041de80210956297427b8cec818f02ac15982af00424ee454984f704ad02ae15783b101e200840f580ab169231a40638487187617dc548807b0ebd031e0558c4703d631a43ac802115222d240bd82a71716031c19b83430b9a4a6444192b109de4c9c87b8c58818f311c5c5802115220b7c078814f0d16031c3ac8021152203c406e85cd00f64a6411e8ee3110a0aac482414f988e2e2c06386090eb225fc0108a9112f60ec457a954b006a0dac2ea8c03129213a40a78c0d04861f8c3f392b10bce37e42fb87f7107e220c0cd819f2aba0c6c162863281570a9c0558b7103d6008456283b12a960d642878bac815707ac1d880212a9600d407882b301562b4c10e946b102a20fc1538b1d026e2f4ca3c85bf090e2d6c6d68248843b00841a18337076202ac56981eb2a9600d407882b30ab251e4243917916b617742df8248815707ac1d880212a9615640f583b10042552c2fb821d06b202ac24382398a1e0a9c5c940ab83d60ec42fb821d015607aa10ec02114821ad48e7848710263334552417b83d60ec4010954b19ea087411c8a5515222b0cb6785cb26b218242fb817b154908e611c80212b0908e61d881eb004233d4aa582390b923fea11cc60b0a0a0a9c5d5421d80422b142828cc683d70acc0108ac109f6095a0bdc4870d6905267b08f5502f63b8a057c455015e4a92067cfe11179033687f8fbb08ca437204ec09d0d4d02ae10e96d2806b02ac067846d08ce11740788021056607ac15780350b7e524c5de864724364e4c26981f10da2552c0668ed329da379c28482df029233b437d815597a6083a0a4c14908e633420a4c7bf0f8e494c3c884791ffa374c7e840cd819e07ac1578021006a2ef4269954b0c7a4d1400a9493013a16fc19b846d056623ac53e8ced0df6182c7fd84de806b07ac1578021006a03341bc4035829207ac1838149019e00d41fc81eb090e0acc0aa869d0daa0a9c11c41558292033c0f582af066e121c01082b3035e0edc673954b024a2adc26f8ced0a1e13c20a4c0cf03d60abc0668de7090e03b407982a704c600840a4815509e1098e92f8ce702d630aa0aac0cf03d60abc07880cd1bce00d401f846d2b6e17ec18e932882930334067846d03d60abc19b8467056603745f594e70b9a1e2a066c0cf08da07ac01a853501e20044010836b054e096c0aa8262806b09340a480cf247a15940f580f1278e11b4233848700422cb401a836b019a44540aad5b709e613ec52a40cd819e121c233846d03d64f1c91e8149165a00d42b4845b060a29f201ac5690aca0abc0108de70d66115c22d8a7d2976055401a80cd2541115e92f8ce71f8a583a0a4c0cf247a15940f580f1278e0abc19b8487004233b414882632c924a8412e801b063a09347228149265247b2131c0cf03d60abc19b846d01e256dc5fc4211813a12520f5c2af0042033c0f584870422475c26f83e30a02126a108c1eb019e121c01084570422098c548421180420acc1088aa5158229547c88bf11b9d084610883cf101a4ac425884fb1822323c69d8b5e896313ec67644578a02115c0f5849b8432008415984f319da1bec2878a5088af0084706445389de32545d384531971098e27d8c4e83d700840f582af0ed107ae067846d08ce121c01082b323ae098c15784570b2a3cac2d681f303d607ec0b1929b0a5a126c01f82db041e13c41ac86b689374d1422bc0f1019e121c8eb846d0042251c2784263819e008424391792a9909360109312815703c406780ab02ef11b47f740ab81560cdc01082b3055e3cac0bb93a70ed105de0bb802109e105de055833701e20acc0bb8f2b2bb105de05580f102ee3e4c138910282ef03c4055827304ee3c7a055c24d085e093415980ab05c60abc010862f04c6223440b8f9102ee2932131c2b305c600849ac90c31499093605580cf08ae117407880dd1f2e3bbc78f858f28a63cfa055c4b1019e0abc22b846708ba03c406e85812b6202ac7c98eef1e3e3e0c048849b05be3d1c18e8de6815703c40678581090e56c4b2480ab0b82440a055c0cf096216042c1802701e256c422b846708ba037413a9217240e163c0488591036e02ac3c6924f22da093444492eb05be0ba4148838504c6466a2c8c0cf08ce160413a920708ae485c258858308ba008406e89590f221f1c36093d92119160e7df827520111606067846d01e23e3c15980cf1e5611b487f82672281134e2ca82b3019e176c31e846d276e258c46283b70b21115e22b84b18962033a22bc0cf01e211b45de8fee8657) (q (ReplayFast.packedGroup 6 0x104025c1fd24b9010602d89711506269421a804128b24c3c14e85711ed6145c4b49350803b2a0c16f801d05e901064d2930d0e3e3b4c5f28e850b96133c1f094e6806b09041c7826703fa00d4020826f2bc501061208267006a09a4263826f20dd00d6ae3937c80530994798400f81e603b41578029006a03c4010804102c6003c03281ab040601bc1bc831f02d6012c2438ceb0491012e0208163006a03c4025819b02aa1712025c06501e603b400781ab04060084157802900de0de40b587ab05660b8c0378337008219ac02582af00421a1c0a783bd011501be020866b00960abc0148021056601bc04e82e3015e38f452793b9011729345a785f7011502be04e803500de01040b1804b055e03c41598687284d0276037800f0082058c153803501e2008449e841703ce22f43ad956504ea3022037c065001e01040b1803501e214cc23780af02663cb2032c029055e008404e82a700ca05a49d3833d018e01bc057c45d001e06dc0208163006a03c406e85d5015d031e04e82a700ca01040b180f1082d019604e804102c600d407882492cbe010402582af005200d401089430832104c032848708ee0574067409d813a121c014800f00820a9c02582b30746250c69e862503dd027619b804102c60a9c025803501e201bc29c85fb0491022e10986310e1901be153804b055e008415982e30d0e574c0a783bd149a2c4c08b8b4e801f02740f982af009600a41dc838501e200d4016804102c603cc01080dd04924a9422a965f001e57c40458f231e4a56c41c183790daa26bca34806e811700d4078804102c611549528249013a07cc01685d5055e012c01483b901e603b4010927f0f8e1e44045870315c606b4aaa816b09e1022e079804b006a03740378479015a11dc045926f0661027601a85d5055e012c01483b90082058c15380f301da03c401082b301ba080c3ba83910366031c04e877704924a9422a806f28a61df4ae990552b2a11a4240875122a5031e020816302010276796838306f21b3c19a406f88ba170c29f926680830084157802901be0de402080f122b61acc084812102d6031c037809d054e0accad882e3026e07dc2758213168a5bc458d410980de040607880352cbe0922063c14300420abc01480df06f201bc8ad86b3013a010415380f301da042409081f3018e15cc0808cd300960abc1598686818f01bc079803501e2031a090c0f301da012c15780290241050e07882af0052037c8ad802106f21acc0378b2d008203cc076804b024207cc18f88fd03a256da090c2030396508419a410982ca05ac72f83910405037e010806f1769027619b86e106b901be15382af0052008415985df00de027419b833d0eee1acc802409d80de00a402082a7055e00d4078809d02ca379c06f80e5a1da10ac12240df80520abc0108451006a03c471585af01ca16fc15382b30caa121c46892ff0022050a04ec06f00520a9c157803501e2008415984df013a037c243966f08a6333c53840df8042012c2fc806f0566177c01482a7055e00d407888bd0ce60de43688d73199e08840ea409d80420abc1de84de80df0acc0f88029008203cc076803501e24b1c4718391040605ac18f88cb1c5603cc0148041056607c407688e307224b1c101816b055e008471e84df13de13c2020c06f054e03cc07682af005200d401082b3013a01048c880df067a05bc0f888a2808300d404e89a5008201ba06fc6e106ba4642020c0f1006a010407680f302120a9c02582af005200841bc80df0772397c0e788a3149215e46b040df80420abc014837901e603b402583a3143a2f1204ec2af00520084159825719da0ce4305809d19aa3fec01082af00520ce415982570b9a2fe2063c7e9049101be01a8a83018e16fc03740c78566095c676860b00420abc01483390096411c319888d102e3e4404ec2af06dd01be0258035150601bc0db80f10566027406388c519622cb40aa850a818f0acc12b804b006a03c406e853908ba4a942e68b0108a9027615982571d4232c48b785cd245d01be01082af006a2a0c0148339009603c4aa58bf90772100c29e80c7013a1d4a025c02900de32ec1538021009600d439280df116a11bc35a40df809601bc36782a1177a00d407882b30902092204ec121077a382a037c24d009600841db82af0052058ca1f86b3067a08740bd404b8042012c01482af06ba01bc38e8021009600a419b82af013a294c19e406f8ed6012c19b83d480970abc01480350042012c0f58487076e022410e8de722b61acc03783bd0336382c844906d08ca3e92037c0210052022424382af10320ef40cd80df1c1601ba0f5c5c3076e117402582af0052008404483bd1c1608445a181eb13910846157804b076e00a4010821d22b6379c3598089006a26941088818843b0ef4226419b80421ad2025c02900420edc0bd82af0052456c3b583b70042066c33d804b14822a442a98a7080970abc01483b722b60e94010819b024202243b5867b00960acc0f582e316922ca45af8ad316761d9c8a741eb925603c4383803501ba01ec76d8f071dfa00cc2c393e31ded066e02582af00420edcaa582b31876321411c8b5480df00d44d5404b876e0abc014802102f6456c3b5812101120abc014915b1bce1acc495845d006a03b407989ab0bda066c101831f02d6) (ReplayFast.packedGroup 6 0xc8e00b857a863f003c336431b801e551a189c0172a190bf600b838885eb003c73c42eb801e3822149c0170525036e00780da85b3003c2474225801e089216bc00f13d90b4600789f4858b003c4fd42bd801e277215ac00f13c90ace00789ce855f003c4f142ad801e281a155c00f1405020600b8080854f003c4e84283801e27ca140c00f13e109b60078a3084c7003c514424d801e28ba123c00f142108f60078a168473003c50c4237801e27a2119c00f13fd08860078a26843f003c50f421d801e2732109c00f146d084600789d283fb003c4ed41f7801e275a0f5c00f1469075e0078a0e83ab003c50941d1801e28220d6c00f146506ae0078a2a802f003c00b41a9a1920bcc8d640299e5a058c0d48f6300523c820d4d5c105d5066e54b8fe2831726241a7836c82630be4593813082fb4f0406a4165857a10742149074820b041401d833b243905762368106829f179c40d881d24a621ec220924d0a1218520a1c4c30dc904de3b7840b25ea0aa4250413381da1332092c34d06a2141a090c3f7230239ac8be411784461ac426d41098e6a091a083c00f092104065b88b6b027e2b4a07dc4650066162404896510f2e01c47ef924d0dd208240cf8a8e8157085405540d784662242042c6270cc6437201acd1f04360acc01a845d01ae02140d4805926863f84812929c810b03ec01a845d0b86185c00982b3010a035c68f80d10762035432186410d0a2a8411a878b25b2073207dc03508ba170c159942d01ae3f8423d92691542146468f86431076057c0e740d7806a117400983a31a3e0ec415980d705520a3c9cb857122c5035e68f83b10566035c0af80851045035e15888d6806b00d416b8d1e806b035c68f821b01a20ec401a82b127ee235a01ac2b3010a0ec43b78641074600d49118106806b0ec40098d1f0566190407696e101ae040449880350a6602142578d1f01a2190406b816d036e0aa41478ab315d61d0c55880fb098a376462190f88203004c29982b3010a347c32080ed2dc212bc3b78035074603441d8810924464ccc14082b11f0d035e08080d6821302140e681078d4e1a12080c2b324d2347c068821b002e14a40f6818f0bae016442c8ea1007a05d429b85330ede19041d188ed1e95035e68f821b01a2004c29481ed01ad03ee559841f213503c63b6867a81db381420540d78bde101a067c3e3024a246a012d1ab1d5a4542009c64127f200940098d1f0ede0acc25285c308161b8497a80030d66381406781ed090604041d1817d0436075c53a80fb22ae0acc1db8017098214e472982810c3608dc0f1878a819f1b8487d80d127ce03c2012c0251a3e0acc0428a4b06750096009840b0d5a43ec159808509824c0c20040139a3e1dbc2e18013116a11dca818aa108164bd4359883b2dc248bc13684232265004e159876f010a49a468f84a50b861afc00b840b21f61b8497a86b31c0a004c6d4883b01e207442eb8025019d004e2068d910d7e189c2c98fe10026482c7a4827301ae166c2d185a10d2a48949cb80ed226e11947e441018a76144c078d2f50ede000c37082b3002e14ec30d86772d75033e4de88e921c2189c11a823b0f7e1f043bc8101019d037e15980df0691033e07891d5225e47948ae906f07ca033a080c627085210748fd916508ca476a07ec9e3277227a2079c0d10d2d03c62e880ed8b42168c89540df97f60d1405388e881bb3ba426040d78b0a2172067c0f92789032e16c8ecd25a1012e01081850195008601a837700964ccc01080c78922031c24740cba78200fc390404b8096034401f8a72818f119c9c3409d923a1c9a025c2b700ca008404e95bd009610ec19b837506ee266c94483a322fe29f412b806b277226a496690e7228e2ff2025d5bd020e32a402540af87e2031204ec021091e035c06c81fb233e420c0c5406580ca017e02f80151329017e3b7805f006a0dc41ba947680bf017cb1980350042005c1ba809d00ca11b43b780c70a4e02ba063c3fd00220c2a057c021002e00d41ba805f013a0194b198b2d2cb636043b7846d07fa1fbc008801509ca23ac994878b2b723ca4057913d04ce43e2057c2750bd5027636786d50b2e151c32b8d3d1286020203bc58f043d01be01081f5273a00f43364067a7922ca2032c46d1a6d017e010846d094900d601a86e12782012e2cb83eb032100d62ca93b7032251d4225402395ee2f2c6138c052812318200fc00f0569007600e8035071e4cfc02082750096007c011805f24aa58e414f801b00ca1b4402240658b622a0c54280650f4a4c0a02fc0670b62017c54189a5064a3b4c1b4836b06ce3a140e7855d1c363dac00785170645019e54189a500de019c03b83251da6019414f80cb09da145c39d83df0117003ca38407780de019c54192552c720a7c00d806511d61b441bf80fd05f901be2d8863f0c72019419286d10559007e1c7804104ea012c320838f008209d402589a5003e1b6429240678db24c8403b83d8803f097c0338971245a4ad4060838f008209d40258a83134a133c2b085150dea005400f808b00de5a041b8853d00ee4c82045c2d10bbd01be17a82a70cb501060fe95c71ee1007601a826f00964cfc00e85bb256a48b450d82f50e3e173c5f2401d806a4cfc02d897104de10d400e80410c86019654189a50cea133c28a8f6a8083))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c38083b7032246fc930915905b2120c234810681ff018c3b5929b0e4e089c03286df0d5a1acc37086410b3a0edc1188e63032249849839159027a3e1c07f423180c61dac94d8727044e019436f86ad0d661b842ce867b095a0edc07e86410462095c03592cd2472217c6268bc317fa1ffc1d29419183d08c60318a83066604f2113c0630ed6167406742218442140427d806a844305b410cc3b30c82018c3b58df50dc105ee031876b0cf61302039c2d9020e119c912406382c6018c16c832300c61a443b5871b0ea2133c1988f09088e041a031c68d0d220f0c0bd80730ed626c403187510006119c646417b8d220fec031c68d0d220f0c039806313621d44266406380c605ec031868d0d220f0c1da919f26a1047e0c4802080c7058c21e86930e4a047c1db8dfd2906018c22194c5080105ee0b193dc829b07a40f981f5031e1a24972411f8e4a1c6c3b582270d26088446d8f87076e1a4c08f92610e361dac1138751099e1ac40a688f527823d2a08fc3b70d260884122871b0ed6089c46d8751099e1ac40d7811f029a03140bd82e722e905ee0c8817b002200f48ac8f4a82f706444d684230ef6432a08fc089089a05ec51f80c52696047c1188811154e1fdca9f83a50431089e110868d0d220ed41e1825702a60bf4301806b27720f8c11383151f6e29ac62042458d2608ce5f0822127722f0a118cae714f5088615883aa84332a1c08f8aec839f073c237421382be208a091c60f05f5045e1bb811681d72ef40914099813203aa0e3c0d1038d080e13c8f9681ff03fc12441ef8206249a041c03b0105076617c864483a7452412241ad91ba5372096c38f10ad00e619b821b01a201641d880390b7e2ef42ef83710042467c10181f103b2209c9ce82972d0232dc82784bd06fd00e602c801f035a086c06881b702da0edc01c83710042080c0968a2303a504b687084dd02ca0f244de82d907d604b418880d901ee1b148c741ad80b2041c1d88059043603440d68021076e467c10189bf03920acc1d181ee84070e8c1b883b1043603444cd82d508864e720e4c62305b106b61db803881b7034418c40398762021402c833701b601b401c83d11022204c44c88810392173c10182c5049a07dc0d6420380da01e410a89350482007c0e9d15705b1072601c83d110262204661826d0b9256a46e78079042a2eac2718c9a81b7021402c833718da13fc20180db0d76332463782132b523fec03c9371176205563018935021302d437840db88060ef474e8c6b03aa584403c8907171a31248ab824104fe17643ea40858762016419b8085076e036c28382e309fe141c036843b046e2ca446382150211036e2e482e2810b0164083805905b2086c010922f2dc2058423f847714c2080a02cc3b100b2017c06883d70631016604281c912d2017c1d183b10596016406c847880b3086c04281c900b20d0c4b482a901b5017e04281c90436017c4b4831f0552056418d405f810a017c0e985330b8605640e7864102aa0f7a0e9c64101a24e7404283b70a72121402f81c9039e1d1475382488357190c24f408581a2086c0e9819703060edc1d8864108e60f5c19b848109760dc415480690712021411593f9090a5b840d5821912462f2210cc77f07f106aeb70876f090a16d406896470cd608c410c82212696139c40a8ba92a3206aa110cb71035a307464e8933175908663ae83d1102a20343ce87ff0432139c84f82ad0e9208ca10cc2631be2086464992930441098e60c8263192a2d9c4998ba6846301b42738b87168a3084a7f8bfe810b11cc32080d10436074c240876f055212ec0c18371076e16d41d8838907ae0cdc0db863b091e08c4042870507ed02160428d3d134908c63c5912d205e10a4a8140858bc608c43b784910d6217b445a90e10c4e070404294892ba61b941d38c7c892303345e8448f8ede121423794810e5e15bc2f68751257e1ac44d28487ac8e2f72240c3b107ae0dec23982a908f3397c0ba447381a245ea22fc0d10321116e217894c81fb0ce407e43f1a0ca115207ec9a901fa0fc222bc3dd0c59114e1ee8329853e0ca2072c56701c9096612c801e840308040f14451a89a1b24363921486670ccc9a840178c42005a225c7710ba50c4e3588312888319644b6443b90722ca2159c533030502f617180bd05662b4c5678acd18da4dca05ec43b055e2d045a480bd0f1d10ee9bb93af102a2d6c8548236882f592c85543578c4e3e3c78d92851e7507de1aa85cb0c921cd43ab40cda9120704066800708ca0b9c83641c19fae3e941738fba81fb08540fb402b8d3e00ac0e04017802e0d5a007c00f01f9031e00780c68417003c105432f801e0cba160c00f05810eae00783aa80d7003c0354127802e049a205c00f0f0d100e007881e87ff003c4fe40e9801e03a21fcc00f0f090fde00b85768107003c04143f1801e0ffa1f5c00f097d0f2600783c884a7005c12943e3801e4662054c01701510f86007899087bf005c3f041db802e076a1ecc00f13710f560078e748363005c0d8438f802e1f321c4c00f12bd0dfe0078bd886df003c977436d802e4e2a1b3c00f270d0d7600792e88693003c1a44351802e22521a7c0171c290d0e0079268867b005c58f433b802e1bf20f1c01703c50ce600796b8834f005c0d34335801e1512198c0170c25) (ReplayFast.packedGroup 6 0xb1c8d580251fba01448d280f5018a45442f4808d244e0e1494182df26921f0c43d87c70f221efc92987cb293a0c3c0dd80312352468c7f0807106ca49ec05685a9157d02368d291a70fba493c3c187bf26920b9c8b895731d7614240be405181aa03ac86491ab004a06dc7ee80f5018a454404791a7037206ec01882291c620fa407c812d08ba11a48d1812f048202b49a482df03520b9c3929171037e0e141468bcd135e1f74238808d25261e04b2487952342014416441bf877215b436e8d2c815b023c3df87c7249e494c3c890e506ca02b4308852b114d04be1f485e921920b1c8d48229223e2acc2d1927f072a1fe43df862b0c52493c2a787bd244e1934184412da6a243240db80c5234e05b444b94e9235903d606a80eb007646a43bd84232341009606a8fdd01aa03ac8d390c9006246ac07a91510bd204bc22e8469004a52145dd91a3070a1e4414883f50f8e2acc9a482df025904be0df8fe1038e2bea07ac0c5219200c48d582c7235203d441b887f047e117423491a30bce0fd48c482430f2e17fc13486e90f221f1c9a486c105ce4bcc4529151004a0a545dd40f5818a432401887a70fbe1f249a482df03520b9c8b8915102e20e1494192231ca603d4696816d025d08fe864803122a2170c23881bf2356468c7f083650c0252120dfc8b91e9505f612191a281ab03aca3a817d0dc2035468781bf08a2141a0dfd47501aa343c8638e16829344848668269237503ae7b080a39e22028c0758f5515e23d72051cee30062028c2c580eb1eaa3d8c0a480c50a961b043df87c70f86494c3c8887b037e3d7c7928f3325960a447ae80c108da3d5c2d0854f048906fe0758f552c663d720a4c0eb1eaa00fc7b18ee30146162c114949302923d7c792823f0f7e140c7a18f330c9617a4965829101820d2c7ab40a39dc609347ae80eb1eaa543c3e1887b0f8e1e443df9253037e00c42c5825f014609161228f5a84bf03ac5788f54837f03ac0df8f54849b03ac7aa89951eb909160ab85411eb1090e231944282930b7c26581d281d73d841f981491ec63d5407584291ebd05267aa84c304863ccc7aa8ee3011e22cc9738149071a206c0ce924f21ca02ec24e424398123d54a198f10845f0b7c20481d283bf49d40b586bd03be0e4c332870b072e3e2a0efd27502d61af426781df04be0e446ba42258a86251a0eec5870cde49f20dec1dd03790886775832b1fdd0866170812083ff018c37041db88b6164a0e8c42d0b5e16dc371419f887e133202fc10703a2076c0638c3f1876085c02f8afb284621943cd8b3f00f2067c073405f83b61ad402f8437006a13320edcc3b09fe30f20cfc0bb05522e0a0ccc0bb033a0664095415b82b6022e0458bcf05a22f241ea819f15ba508c432879b03fe12145e081db252507fe0cf8add1792022c5e78bbf284621943cd81fe81172f24168808b09fe2f920ffc2d103b64d6a0cfc19f1791076e03c8b20833f00e4068821b1e8a248a0adcbc90a0229a207fd32f1791038620d939701c20ac407f88d7274e05d207fd5af046a2acc0c984c081c3022408c8824818f0ecc045c0c7076e008c04480ff066e0884031876b0cf603840ad817b01162a0a0bdcaab24722722045c641076e08943b582d90ff6022a0adc0630ed60b0c24a88f715062aac1de89c881c31dac031867b01c2372c2368b3281c3008c07f86410da2165406780e10b562062070c0630ed61c9c0ed86f30b5e53b2063c1070432008e0638023076e2bd41db84f315e5008e3b580c7076e03f403180230cf6056c5e48b49189e30ec03c8129014e03840ee931882b7018c1db80fd013a01e40ad96ef09e6139c12b90e70c820b0a0adc0630ed619ec4308865255a1e6c9ad80e702f60c5c0ee92d2813b13cc5a14023818e018c1218023168e139c5a282c322fe16fc320849305c644e43988d528047090c06380ff06e2018c03c80231802027438e815b0586139c62b415b8b7e190426c911b18c102765e3833700c61dac59987271baa1b6c37386f906a216fc6118c610e8e0b3c1c38803171231143e88244804701e4121876b018e0edc07e80ff06e20cdc031802316661c9c6ea809d0db61b9c37c83510b7e09340cf8bcb1aa6056c0ff419f845e067c98c80a504c62fd44ae8c05057e24e418a96ef0f1e132405c843884c708bc05282b90576309c49c8dc70eca1e3c25987a8849b09bc7a6402381fe0edc07e80c704860dc438e8263074a093432084d90c063edc01142638b7e0936032824c8047008c12b424d80c6125438e83b70ed60fdc50685f084871dac06383b701fa03fc1b8833700c6317c5a48c03033e01e412185bf1b962cb424a8b3300ca4c640538c3b08d217c41fb4243979203f41d28c252832200c40387d10f3a09fc94982410486311c8ab8b8a848b122c13f40c7876e03f407f8337079e20443fb837100c6031c32082c3277208c41228ae116122ba4a9f83a515dd09161e788150f3a1ec4145922f277201e49c680e703ba4b4c5ed848517a908c69dc83cf102a1e745af8b03271a0a2c64784850981031e19b80c7077a01aa063c3b700c61dac08382d90cf6031c160804b233e03643fd83a50c3a034ca9591e2818f0b640838371233e031c98584691349089e8ab801e827b018c3a740ff81fe089c03480630ed61b7c37086412536)) (q (ReplayFast.packedGroup 6 0x4c22f812715e21b82093c2a9021a033c7f094a5002617ccaca41258336471a086c10d00261332086c125294a049c13b810c824f529400980cf01ea002488187e5049504960678013129a529408587e529b20436364839b0a0d042e0c98f1e819f190406785c300260ac4266843f021603ac0868f2d08ee0e6ca9e85071da613fc546410d8552033c09b816902e9033e092810d06ea049c35880ce824f0494320810d0ede33c2086c127021a170c30b81250ede236c320812c824f043409386410b86049415882a908ee0cdc009837919c6016403295b701c23fd2093c6410b8611dc009824905620494154812706f2338c03285c30c820ac419b84770552051c217842523f1051e00995b700cd04b6b3a8b2c824f04941b886b4824b170c09284770c8204340098127080e5a3c0ab80ad829202b48fc4127824a170c086852702da11dc3208013024e0b340968f791e0a02b4578815716a62462096c4231dfe052457881571232225c7ba4127821a1904085c42f084a042c09641258b8611dc158954d070104362e18477002619041244099813225a2077c5b9272d0386027835d014e112206ecfa3070502a600d80dc8137596c067404f855e0ef411b401380d20d0c01a804f007a026c0548013004a3f840288f0b2d5211943a64013856202a404d8013006a013c01e8011068603840868b490552190c32080ee821b0aa432186412b4a03be11a80c107da03bc90582730b2503be28c950304e626f2070d3b90136004c092803501fa02a403480df17ca2c2c136836f073e30d40ce931881bf03f41ad8763001e2b4ca20922a815302a404d8013080d02a601a809b0026013c01d935100d20584054818f044603341de805e815302a404d80131da641fa054c09b006a013c01d80690152023426040a98152026c0098035009e00f401d84c1134a150c15883b31c7102a604d80130b86185c05480df0b76187c20340dfa6a200d4027803b013607b42948dd70bde088c00980690982023471c873717f502a62d7963d024d026e9a88343006a013c01d803d0b8602a406f809b07ae038204dc1890ede05644b48f0b01365b8435686cf097a130206fc5c30c2e4d441eb8035009e004406f80ef0ede0564320933b06163814267896900c61dd2077c3d70152038619b806901c2033602f823d019a02ec46440e187ae02a489f805e81bf4d441eb80a900be170c30b833700d2120c05a8159077a03366438717047902a601a804f007a02a445a85c326a20f5c19b80110c82164c211842904d611fc4b480cd0a3a145c0d5910d22b210a49d995af0b9e0dbc7e340cda6a200d4027803d0152170c23f8969116a185c0088343088614fc0da824f074236948ac82ca815319042e1861726a200d4027801108f6190c4b4809b12e202a429080ee81534d442e18035009e00f41a18f0b137a06040c4968f01520efc48140a991d253e4214922f084609a4895406780be0ad458a80bb0e2e23c428380c716b1013e32082b1019a004c3bd927300ae0ff402d93510886157c02785a500ce0ecc1cf80a901be3d2a054c2df1da60cb418085c70a86385c4944067a4e6015c9a8804f0b4a016c06680130ef60ff40338e39137a059411a82ed0f15019e066877b07fa3d2a027d27300b6033400985c3038e0d0c05483a503660e441cf804f156a116446b942b1c2e051c03340a9a4e6170c0e386430136016c221855f019a004c1fe8343036a146c054967d01c22cca054d2730b86071c2218343036a146c227810d032e016c2af80cd00261dec1fe935100d20b7c1d980a929c215b41968221004a2a84334952884432feca308345069215249af40a9819a004c3bd83fd068616640548174819b170c3bd927300ae071c1fe935112d2061c066933b060e0ecc1cf8543021a2694b4788cc819b49cc2e181c70c2e1dec02b864326a225a404d8189030e0ff402d8043111e033436782cb11d226f40b2830f1da624bc870862705ce08848c0914d2336131480d40cd8b86185c93980570c864d440c4888f038e25a404d818707ae0cdc1fe8343088608e42a18229134a0334260423996660e9473842298a8626948f64221844209a42d182551a6650d2110c4291cad071e30b840c806b4d4402c8034837f407492f41bb99ce33aa045cda3011506e6217822083273b742318f1680db2a440368af482fb13fc11c4149885e108c7bb412f80b21b5a096c425165647ea07acaf10c6d02b62128f8c80ab015493186e0811f4d44075407185220a94554828880a7014401283f301d6014c0288071004a064c8678e17227501c60129649071500de24280eb08ba0144012803700b65924939803b018a0fcc870862700665aa44c080710e9a1e8c8c485e702522eca01bc0eb004a01441f98037018a014e01d877b1e9500ce0198d34806f01440128113006e014c046c1930049014e313805321a61e8c8664071a376107c8d740538c4e44ec3c987a30291014613780ea804b03ac13780d501d646ac86482c7235208a40128fdd006203d406281bb22a2023c2f48051011a4394148812d22e203dc17393490f7e1f1c3e192530f2221ec09791a31fc201c41b2927b015a39940298abe825f46948d388b90a2646841f285a10f021ef4029864b223e46b4a2c8a992bf504b606a8051234a469c75d80d52192) (q (ReplayFast.packedGroup 6 0x2cc03089c280cf000c01a83b7036e003431d864100121dbc003845d0c4e3cb425c81e72c92195c6e190e1005a02cc030c3a712e5013e0018035076e0034320876f00b21b5c0f08f2c8027001c22e8627005a02cc92d94eb024225cc170928480070034320863b000e189c0018013009e13343a890e1005a0184adb95b92b6211a422a848900fa3e047b687a3096e3e2428a811080c3190400180130012153202bd17f2a2d013e00980030c82002447382488027000c006864100121dbc9a8844300261b8447386db066e4cec0c39033003a264a009c0070c8218ec009846908864d443b7804f21f64bd402b88eb0a5e07a40f996850299015e031853c809f018c009933b0e3e110caaa8bc480270d0c001800d0c8218ec004876f000e11bc0308013009e4bd449b933b2d7d013e46d87511076385a009d3510006190403080132dc2110c006876f0c4e1b8459690290db60fdc19b933b030e20ec81985e3003a57848968bdd2a22050c11640138c82002407692bf11ce4cec4a140038006001c320846d001a0aa42fd80ac8007190431d908300064d440c48343045600f418980570e3e1dbc99d8443129e061c0c0800708da002439c8013165a1c9c1dc937905b6121a009c0630d9e4faa001c6410c76002439c876f0dc24bd432b859700063232006c04f001a004c033863b0ede1cb2027c0070c820034236804f066e04f2030c06308d50036320800d00de01849a896e1245d01be030806f0c82001c22e862729d6279c4e140618ede18ec004964900c24d44266837901ba0264760810f0d71026620a8ceb00361ae2030c0092c9201bc320876f0c76362c04c884b026624c420a8ea7082604bc19b801b00c21abc027894f013606149f5409b8d7e001c22e8627254a115439987f90bd23a2204cc06f0c8218ec3b786b122fe596c26790fb2512016404c806328de1c0c2534099acb6018ca0190fb0d7e001c22e862707721dd41548ae30a7a11bcab381c101321ccc22a406f8c820024009809b01520cdc027806f257e250c473406f80de026c221876f002618ec054871f129e4d440c386412dc243ac0b2893105ce2704214919a80df004c04d803501520cdc02784430ede18ec38f894f26a206040c48187068600f4115806f06264fac49886cf17ed02a604d8443006a4d4400986410c761dbc07696e10152431c6c58931129e24540c540a98c82026c0768ff121c243ac93f87c10ef2004c154844326a218ec3b786bf0c4e02a48fd85d1038a168c89b40a9813619040768ff121c243ac93f87c10ef21afc31394ab083a47ba04dc641000e05dc23040678c82596c917404f818e013a009c641001b49dc1ba96fb09e100262428007800e0ecc0044007801a0434004806707ae001c02f805915f6081c19b837506c60f4c40a879d002601e42aa80cd055213fc5ca401382fa08f2003c09b021a002418282f9060e004c006806702da190406795b92b62118c0038cff1e02049c07b8dd08137033c086800900ce0da49e785c2801b0434004806706ea141c27f8b5500ce043402c801300120dd41eb8641066e033c0ed80e12cea0034217813680cf0024086931326761ad432080cf00ce1714b3a809a80cf1904004810d26264cec35a80cf09e2596cb3a81da801304341eb810d00120de41c1876f0c8240a403180a900ce186439640a9801219049a880cf03b61ad2033c0a9021a00241c1876f06f2033c0338ed31d6218ec26840678012036c9a8806681b70434004837907061dbc3208d668153043400483830ede19041bc902926a2033c72f88bd00ce2bc40dc80f480cf002432080cf09e2171445e4009801259d4033864121c2033c3138013005a4a9422a846100fa02a47b68f810ca611c42e140a98c82004c1249281091101f6215842f00f2387c8ee4067821a0f5c3208337019e189c03e8013254a115423087f912a60aa42f4907d00cd01f60098114801319040678013015204b400485c50b2604948004009821a0f5c009812d01b60b2c0548641019e0024321863b0216536409b813900fa049c231820280fb033c085864129b209a408686c31f362f9417482a900fa04c40918ef4827356ec778831d0d865a1c5f241378c82033ca6c810d066e141c07086c31de1002600980a90c82033c09b8139085e002494095b0827304dc086812d059602a40098641019e3b4c2178009242e440cad8831d23360ba44974137821a0f5c009812d01b602a4320833701c210bc006412d8152004c08683d70c82033c3b78371165a04540328637097610bc320810d066e0aa46bc95b701c23baa08ac641019e076a054c5c30c76004c08683d7019e0164096939d090602a408a82cb080e1af40d58c150c82043419b95d3055217ea08ac10d0c860f5c320833700ca2cb408a95128153033c31d8013025a4e7424186430c82166409b965b0db60c2c35680a8826f043402c863b0c860f5c1658407241e103c35e867501020cec2ad83b8825b043402c863b0c86004c1eb8641030a05fc0968599026e0b2c2038249241e103c35e847f27d619d42b58080826f19042cc80cf23d61b6a096c10d02fe0614489412782724822092c6c30a0d0436009819f019e0434092812d0a8604b400980cf021a3f8409294a503fe049c0c892e512de0ecc2de412d819e04340928fe1294a) (ReplayFast.packedGroup 6 0x28c01882c516520ebc5f98759054a58445bd40a3858a08241d68ae080bb00c459485cd058a028c02e80ff001a1d9c10a937102aa3fea02ec3d700b9028e09582c480bb0b1409c8be1018601a401283f30146031402e8284814701a4089808c80bb0b140a380ff004604dc162803101fe5b4440788751bee2f6c5f98f4b25ea1b84335847728522fb402e80a308c1017601d805d020a06c20a3c11717d213840354139825603aa09bc2c5006216fc0688ae104124d6400580a3858a028c095c079165103de8ab800880870864a75402783aa261c4c180350a12319c2018765026e31bc09c8af92846217c43087ff255a21d46298027052204ac61487ad250e3f9c37581a5041a2d2c99585e91d0643942fa8711014a03dc1f787db0fb219c421c8c490fd621b402191571a06166c54e412b804e314c09b8c6f006a319c09c8af928462194440886110ea218c3f880510eca0e7c57180ff0d3a53d415b89610252098417b810306520d1c27e8506804f04dc63781d5006a319c09c8af9284621944408861255a217c95887650806261c4c18b8d0c1602ec18a8deb05321aac013809f0bd2051c1c2839f02564eac07f4147806a2e34305813718de0754633813915f2508c42f92b1062a260c4c38deb004e027c43288810eca1aac05d82990bd206642fa829b008e4f7c3ff8c290b4e0b7209cc00718ce14cc0c18cd6826f319c20181d5006a04dc298813915f24eec9c88c4908664d9c420879f252601a425d958482730ecc01a8c670eca03fc09c819718a6050e0949018827304dc01a8c6703aa54048b3843307de312209bcc6700be0edc57c83a5006a1d940ea96db185104ce81082f1220904460d7948b24460c9c696811109aa0ee2098d0e507520452097d0932166105a096d3050e1209cc3344127a24a0bb481a4125a0f241ba091d44726560adcab74121a36e0ba48b9411f853e0a7498786af27d50456148800c8223086c068818e821f0a8c006400180020722086c001044d042e000811e817b000405e410780020962039c00100e503d6000815c80970004025402180020082078c001041503b6000825680d7000403540e180020b8a06ec00107fd036e000814a819f000452140cd80020faa059c001079102b6000919e8153000485c409b8002366a04cc00119e502560008e9c812300041b3408b80020f3203ec00103e101be000876080cf00046364061800252b202cc00105b101460008772809f000464c40378002091a01ac00118d500c60008bee805f0004632402d80022eba00fc00103d5006e0008cc280270004587400d8002007a004c0010815001e000810680074cec37040018c820034158800100062352000c00900d200bc000800708d200da004c2a9005e003400080090006013c796802d245a097412d85710d32006ca7b858d002500be017800d00060ac446a402f800200341548035005e00b4027402f80021332016d4d31e590036154802d02de00060048305000e00c416f8001001a119c017807d24090036018846d000d00062198003001a0f5c1c080610312001c02c8009073e00c401e832f0a12420c021805d28ea0c1417c830705be11b4000802f00a253540339007000e00c4236800905be465c74790fe80cf108c83b4001800e1174313872324f621e492982432ca20004033406180120ecc1cf82a9060a0be41838007001a00c416f845d0c4e486c321846d08ce190402894d500c201bc04583e724f6179c04888791766494c12185090b6a407c860910104a24282045d21b00fb43bc003845d0c4e4a148b4406f800e117431380671f724a147e74067800e117431385e717663eea030c00905be0c1490d8007006211b42338051000e00c42368009060a486c00182df08ba0d5c87f82752b5d014e2e795ae80a3484c87e800708ba189c9428bb30bce45aa018c00d00060ac41c0805901fa000c018833700120c14ad7805107c608c462784ff18a5014619b801c80630c1c004400d800e1214004836900060be452b40098c820aa401883d7001a0304003800305960c9418e8337090a190c31d800900a2431c6ed93970aae55aa028c0c1297a195c150869b0b2e0922018c2a9001a05a4016400d801a00c400186411e5a56ba018c031009f000cad7403580d2001c22e848500a500c69a88069001a00d40288030806b0ac400680030116368c1aa88d718ce4e9c2738c5c806301a4003802507e610a47a591c5117200da006c6410062003412482a9006900c61548031006b000c1658007090a1a8c190863b0c8606ac316810f013100c60038467055200c400182cb000e121431d8643130a12a40ba403187ae000c165800d066e001c04a8485067a165ca5e8008801b000c165800726a20d0c01a84430302121415483e1001a199c00182cb1da600b60018174801b0f5c0c4800703b228744b4865d077203c40da400980062f940ad876309fe2ca41628079213d000e15880030762000c01a81b7001a19043b7863b00120aa41d1804f00ce03741bc802d2b7256c47918031037e02641664031800e117431380310b160e9a016c76f009e18ec32082a900ce03743738379066e000c01a83b7036e0024003845d0c4e59240168739059a2cb42138ed3006219ac030858b074e46242d98f3880c30f64306402d800e117431390e1005a)))) (q (q (ReplayFast.packedGroup 6 0x30c16b4033801a0f5c00683a900f209bc0068073003201e40b180150446064495592e500261dc401881ef10ee00ca03cc07900260034111806d0ee2045c97a8d7900fd020e20b812f04e60994887407f80422acc20e842903a244d48d9826521d101ee1d4800c80f300341d4807382be01cc74c832d06c2110c03c80ef08ad01e61ce821280e74a4419683ad06bd01be27b815280db2c740068153057a038410b8765075a2b241e08861255a0ea400c9527073a2c42030ca95148a2b1c6458a88802b058cb19949300da0184022859500de48f400a81ad29ed01be380818d00dd0186022806d0e02524c07194750322063400c854b00c201be80693a703f6059ca2e80592382120a030d28914fa01840bd805c80db02a4033c073001101860bc817280bf29fc9d78a3a80a701647968445279d013e07f800c808711fcaa0403383a604dc21080330ace048201bc04324b500ce2f292db05ca42f200dd1e111524582009d313002613fc009803300360034ad7803709f2087a01bc02301fa0d6c04988150f3a01840298079271a1c5c49a80b50482455c151804f19de2bfa019c05f006e004c02984ff075e0ea41ce803325221fca02fc05f006e004c029803387ae01a40128033008a001c22e90d123960ebc1d4801922aa1a748e6867d0cf2035a02fc0370026014c02283d7000e3d7c22e8079054a4554796805921a23f940608471012e496c23391ba806f004c02f8037066e088c954953c806f088c00d80130686110c01b811306660a4c26b806f032e07d402f83a90032198419f8b3120322b2a02fc355015500de0098053008a0ebc1d480190d3a04ca00dc3ad0035007e03c807b00b9004e00f801300374c4c01c811b02e9004e00985c900bd004e00f8023002600dc033801907660e7c06d93b9102a203c409801b1616331c61a8cad0f6221d4440834725e6131c99640678046141c1a6808b102220543e8879d00ce00040164067877a09b2016c07901ce042413f401f854a004e00683ad0a0e019c00d802d003e004c03c82090176039c3cd8865075e026a033c5070b9201b43b284f300ce07f43548ada80cf019c89c405f80be006a036c2eb175609b4585860b04124c6c3ac83af198d019e3058152806f0a940118403042a09b201ac2031e0e0bcc78f402f877602ba013c1f92519008e04e802f006a019c01b821700be020c0118af31c1a139c483803901a2086c6258c410a5201fc2f74023805e00dc01380350046085c0418c55279a217c429957f092601b4625917f1c1901b6273802e804700bc011805f89e603b2011c02f00da017c0118083189a0acc706408389e600ba011c06d005e00dc01a8067004e027404184f3269a2194440879b10c620a410b93cb00be313457984e700f2008c2e689072aee312c04f8c412dc21114202843107e622cc237881b029e493c872820f22d5020e706802e80db00bc01a806d09e63152036c02f006e085c06f4037805e13cc3524035805e0edc01a821107660e9400c82ab033a00dc3b281430d4900d60638026805f075c04e802f006a0ce401380790b9a01ac03684fb09c22a4462c96e1080a0e7c0418c25098e130c995882d0861020e0368035004e075c0638c6900d6027401783390eb201e42e68405073e30940ce86eb0f661c444558829098a10c2036c02700d6027401a833903ae00bc0638c690eb2241c6239611171603642e68079027e017c0db80190f721a040948c2529f6455c62f937b088a2b8c0d980cd08da0dcc95a841100da058c04a8083211a410483d8bcd1f4d025695284611e7a2f347c0406d879603a47c288a91e8100d6013806d09f601aa013d585012a02740b68147016e0064013806106aa0294017897b12fe01b419c80792c22241c5c58c4722ae09041be87d50fa61f443ce889d110a4d6c01a862e814b13fc013403586aa18cc0fb87350c0a181c0ee86ca804f02540a380b70032319c04e8217006a1d9448380792c222e3462480a50072086c0138c63076e0e8c0288c6f185230cc0d1851122ae10cc9e781df06e502960138c63006a1d9410b898315f242bc3c7887d227224e443080b9014a1cc495687a9275602c205bc147012a02741d880fd0292319c01a802713062be43b29611120e318c03c8b8d189242bc3c7887d227224e48e9862301b2218c05c80b7014a1cc44148d530f5210cc05888930906125c929840510362244218414989fe54220a3c1d509fe075a09fc5f70bf904e61d88018813b02745a44133877604ca029c6bf00a504de87687a1217504ae02c865f000d041670283c71e9503fe8ab805881c70c340e6801881bf4f5c398955881871eb4055c3a90031028e22e800680bb0bd410e4019803208ca018d2f502c64a6a00cc4f30031008e03c80e28033028c16280ff00322f5402e8023018e2f941db80de804703fc1628215006200645ea857d17e5006602e80a31c7a00c459485cd014603fc162821500621d9c9158813110218cc05182c5006203fc055805d014603fc5948da3058a00c41a08bb91b160904061860917b60064570807900462fcc8e78811102a1f443ce827d01c64d2496587bf24a60d9409f8bed088a3ce4137916a80330b14018805d014603fc6d183411772362c12080c316f61acc19b801904a5030e3b3860b2d42229c13b81508147) (ReplayFast.packedGroup 6 0xc0f3827523964b2c8aa400f80020ea401183b107660e7c18082ff05f2005415b80030dc2064485b835906b60182000c00105fe003c1eb800d0056550cb7e809501a500ae007802787ae003418e80fe801f000417f81030006003c1ee839d054a0eb44188409282a1a1403985710ad2026485b88d325423c92007c00105fe003c3e7858d035a00aa007c00d0522008c001800105fe486400c8103056e0104120829d053e0ca419387550e7a072c04382052456204440a880f10261f443f8879d10ea2204023802714a616fc007834d126a00b4715803d085659248d18fdd299246aa007c02301c24f541a3800f247225845b840278006008c90c80190226438437080550cd60e1417b834d04761efc3e387c327aa493c929879110f6118412492a5006a03ec72c8287004d011e02884f502e9010600691570082058c0228701256d01068bc8003049100f672c8e2a805700640018f9505de4962013c42b1e71000601383d700560c0400087ed01ee0162000c02707ae00340158301007a24740008750807b009c1eb800d052200ac5de8003063a0dc485b95b92b623c8c87287dd104200f445984c5003e1224782403d8006007c2448f6c806b118495281712a3d009e015816300060644180865d263e06bc335802707b642dc02982a5005238844bc40278056058c00181910602006401190b7069a009c21580ea805702041eb802b05f2006419b8041001a00f4148801d0856000c01a943d1166206c92790e51dee0bcc7a040418006027c95a8461254a1194215800300825254244913a8057020401583d705f20064046827504ce003409281e5008d00ae040802b007b0f5c17c8337008a42dc0118371007201b4a2b803c808f44c4179902c8057020417c8019024a000c015819504761efc3e5808d013e4ad404e82f31fe644c402380c9061e4a248f383e901f204d48b0409d85f2006404f92b5024a000c015819504761efc04689b712560274816409f80060e6204ec7cb05f2011c2d180c9061e4a24835854f207d02360018efd05e63dc2040c0030102152c1dd80c5085606a2040c003003206440ca80810752410c00687bf0522493c046801f000601040518dd8811b000c0c8801f01173b947b790e51e690206001807f832242da03cc07904e23f748d5813122a101e60018ee51ede04c479a40278006009a03ac80500c6259a01ed0b7056e4a248bf8a83165e503c5ae4003800600f403c8075003201a403f93c1030e0354281856680ff000c03c807f000601d400c806901aa520c1dd400380ea01e408c8013011601e40018801011a1b540318085100201e405680750e3e000c0c0818900d2047c07b8080811b022c1378075003201e400189bf10021c7c944920f245d022e00980a3000601d403c826f013e1b8400c808d05da027402d8a750eaa029403a801905da0b84045842920910296011806902220e8c07e922b102a1ec43ce800f2772039c0de8ad2813f1b8400c86dd020a112a04ec07903da09bc9ee810e811b000c0348025011a44ea045c3c5135901d61d4826f00ea01e40098083830e02740064075813601d2040c0fd017901d603a800680f3000c85b407584de000c02c80750752043203ac3a900b642dc169843500b201d42218023076200341cf83b3002650ec03c856d266648b498593b9016610cc080407992da53dc62d8107010101d6009804f807a423a001c26f009e000c034802500f201d416f8083011a37642149564810701d4027808b001a4d4404e801280eb022c006807509ae03fa03ac019009e000c06282e700d20234012808b001a0a4403a818b22961f5c7e94075809e110c0018069004a023400c80c505e60b9c045808300b60904006802326a222840d3842900e9020e57587930a46147c04186512445000e9a8804f01160034011834d0032004c04e8273088601e48ec800327ba1a3c151805b14ea1cfc18093a9245a5b840598007019a12d422e812d2145027601d891f09ae1dec00196950401013e027809ba6a2025e1ba8012809f013c04593510026003438f954312d2025606c8058809f013c9a88189030e56f4009404f8032013c9a8818700f209bc4df404f81160dec031919d009e022e1eb844301560b7c9a8808b0b7e09a41398119018a0bcc1738097012a14348944095a6a202ac16f80970886025496b930e812f0a940394095a6a20a94147408b88860d0c05582df26a2088c04a803b0526135c3bd81f50cc2550c137809704ca022a04bc0691ef6009204ac0ab05be025406282f305ce025c8bb81630919025e221826f239a0e749114095888602ac16f935104ca0b8417683bb02c60f7481a9051086a114c0e2408b85c2159c0b1911880f301e4055807900d2431c00a83f307ae0094139826505de0b8409385230606446203cc01507e64d440348023218e00341488079004a01fe085801280f30cdc1a68aaf15624b2c041407584fe4214036c3cf1f2203c2029c3ad00a60ea4152806d07b61dc49a8811700fd01b6a2c807326a1014e1ce83af0ee20a941ed8f2d0aea08943fe8052806700cc036406f8dd6048c33592f2806700cc00683af00ea2eb40378a6480eb01d40068a63075a28e4061839d14b501d6006807900ea022c1a9809380f60062045c3d7011d01e60068281075e0a0c1d6839d054e)) (q (ReplayFast.packedGroup 5 0x3400380090006000416f8455059a004407a800e80232424a5d93b7007e16f48ac8565069e1062007c001059a11541db82df2c0e3a8400786d50b2e4f1c4a18d3d00ea00441b68418801f00041668495231a4ad408740078012001a006c00900060b7c044800900060b7c00090b7005e3c7477985cd019d0026000801306e202b401e82cc800f47f4001400580ba1ad40538a3d27722902001c0190136006417c8305060e01ec1488005000600ba002c0011dba3c8478f8f1d1e1e3bcc84a8f0c8007025c00c4001800e002416f800508ba000c1d883a9073e0ecc0068291001e009c00a81632432065493687bf249e01e46ec800105be0034148802702c6038c03e80150026008c0018029005e03ac1ac83412b224c1c93a805e80530004071800d00064ccc07f922d2dc24c1c066857e804f000c0f3802d005603aa007c02301c21d9c07e922b27722054406880f167a2b4c5b887b10ffe21d403740098012006400280010006004c00780e50cd6058c0148037028a48b2007c0090032001485b802702c6003a013c013003200040018037004e088c1ee811703a1009e0018019000200dc00684dd023601540954009800a005400c80030026002485b802f00a603ac00ec34d0045002600a80190002000c0328021009604f407981e907b6073447e8441006900160028015177a0654001921900120a4419b845d004e0b7c182804924da42dc00f87bf0f8e007492788210f5e022a013c045177a005400483d70002000c00c8cb7004e16bc26e804300ae585c0e5805127b1009e0008003199d0016002802705be002414880030026092423092a506ea0dac91692cb1e4642da013c005060e0c14001921b05be01dc93687c510e60024148801306ea0dac85b801f004e010491695d48083000c21389192596119c96484231e6d0016004804109ba0f5c22e80010026001402896fd037605ac23f84770256073c02ac013008e00045e2405180024ccc01e400580a25bf492f85bd00090146025917f000b01d4002404780c60b0a020c00300ce092201ed22d01fd00be00f90b6800b006414883d70002000c0e18e2d00ee11d45fb82751ab2001424c85e9216e02143df8707249e01c2013c0010006080c7c98f071bd23d42007c00100060392000c0010cba003c01e4001804e003c00c800107ae00bc1d682a5073a02fc0399414804f003c013865d007b000401acdc300c64f92013c035001e009c011833700024a241bd83790096019453e83bd00d500d60078019000200bc01f8502805b000c13982711e7a4b2c7c9400f80020bfc17c82df002a000c1d4800d0522003c06a807f0057) (q (ReplayFast.packedGroup 4 0xd3402d90c701c229d402187670e7e014491693a90e8a01749ea93b902522b4a008c02708520092007c00f002602ac008826f00310046007802b002602ac00880dd005204540b1804b000600b49998701006a48b40174029802602ac007804b049200b409581a100b24ccc048401581d610ac014400f801e000c1378190801f019400180130092064437093dd007e013c37f802f266648b40214003802a000c1eb90b7022a008c2df8337066a0f3c40887d1001e090401940158006058c03e804507ae005401b83710072110c026932312b604349618de08073000c0b1804506e20f5c01c8037022a01f402b80630065015e00a8371006e32dc02b8034803b007485b403381fe00ca032c2910125018e16f811c80c34adc01940198106006202ec2df0149013e0278018800300041f840178066005c00c405785be032a02ac0a10065014626e8032809300cc8ec8018808f000422a4043800226f2020c1e3003100fea688018807b0b7ca9040378092006201ac00125f500be1518032805b0bfc00c402b82760062014c0012191009e00090d08023050400c400f800209ea006c00104f900260008edc800f000479040038006001c00080130e3e4d4408589bd245a2004056818705be043426e92bf22fe011c2b2857125121a844df400787ae) (ReplayFast.packedGroup 3 0x4c0038003000a000485b935100a60e740b1807d003e08bc2a54007800242dc0018005003a007c0474005802602ac09c81150046000485b93510006007c047834106b2005c01880092a96017c46d8061000a1d54120810700b248ac62d881100821f4437085bf001900060058013001e000c01892e5237e117c0c8804b008e000400a80350146058c91f805908fa11dc4888471021e4f3c011811527720154251803d069a2dc41c293d50d02006c21580068017004c00180310016004401d804b04de1dec021400b822e088c3b885630042002c021401184de0454011800303da14a40098069001e4f743708011005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34739 : (runProg 6 (evenMask 217) (s34739,get4 s34739 0) p34739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7015 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4836,Z7805,(R u79 Z754 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5603,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2779 u22 22),(R Z6302 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z188 u84 84),Z3823,(R Z7159 u46 46),(R Z188 u84 84)⟩,⟨(R Z996 u24 24),Z4988,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2015,Z5805,Z2015,Z2015⟩,⟨Z2984,(R Z6588 u46 46),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),Z4118,(R (R Z7289 u46 46) u82 82),(R u65 Z437 65)⟩,⟨(R u94 Z1321 94),(R Z5172 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5999,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3165 127),Z6740,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z599,Z4542,Z7594,Z599⟩,⟨(R Z1445 u84 84),(R Z5447 u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2543 49),Z6140,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6860,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7050 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),(R Z4886 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u36 Z1822 36),Z5657,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2850 127),Z6416,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z251,Z3866,(R (R Z7184 u46 46) u82 82),Z251⟩,⟨Z1174,Z5027,Z1174,Z1174⟩,⟨Z2105,(R (R Z5839 u106 106) u112 112),Z2105,Z2105⟩,⟨(R Z3016 u106 106),(R Z6624 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z472,(R Z4206 u84 84),Z7335,Z472⟩,⟨Z1371,(R Z5224 u84 84),Z1371,Z1371⟩,⟨Z2339,(R Z6030 u70 70),Z2339,Z2339⟩,⟨(R u94 Z3216 94),(R Z6763 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4661 u106 106),Z7643,(R u15 Z630 15)⟩,⟨(R u94 Z1533 94),(R Z5491 u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2597 49),(R Z6182 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z6891 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3688,(R Z7079 u85 85),(R (R Z87 u70 70) u82 82)⟩,⟨Z917,(R Z4917 u112 112),Z917,Z917⟩,⟨Z1896,(R Z5725 u106 106),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6478 u46 46),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3931,(R (R Z7223 u46 46) u82 82),(R u15 Z315 15)⟩,⟨Z1242,(R Z5051 u112 112),Z1242,Z1242⟩,⟨Z2146,(R Z5864 u112 112),Z2146,Z2146⟩,⟨Z3082,(R (R Z6696 u46 46) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z499,Z4370,(R (R Z7393 u46 46) u118 118),Z499⟩,⟨Z1399,(R Z5260 u84 84),Z1399,Z1399⟩,⟨(R Z2399 u106 106),(R Z6064 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3250 127),(R Z6792 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4730,(R Z7674 u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5534,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2656,(R (R Z6219 u46 46) u82 82),Z2656,Z2656⟩,⟨Z3489,(R (R Z6916 u70 70) u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7115,(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4960,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5744,Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R Z6555 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4050,(R (R Z7255 u82 82) u118 118),(R Z374 u24 24)⟩,⟨Z1290,(R Z5111 u112 112),Z1290,Z1290⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5959,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3121 u108 108),(R Z6718 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4450,(R Z7452 u85 85),(R u79 Z545 79)⟩,⟨Z1415,(R (R Z5295 u84 84) u106 106),Z1415,Z1415⟩,⟨(R u49 Z2521 49),(R Z6100 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3270 63),(R Z6827 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4771 u84 84),Z7747,(R u15 Z735 15)⟩,⟨(R u88 Z1650 88),(R (R Z5568 u106 106) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6258,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3536,(R Z6974 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7034 u70 70) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4850,Z7816,(R u15 Z760 15)⟩,⟨Z1783,Z5607,Z1783,Z1783⟩,⟨(R u63 Z2814 63),(R Z6312 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3830,(R (R Z7168 u46 46) u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1045 u22 22),Z5000,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5813 u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z2990,(R Z6596 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z7294 u85 85),(R u65 Z447 65)⟩,⟨Z1330,(R Z5179 u112 112),Z1330,Z1330⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3182,Z6747,Z3182,Z3182⟩⟩,⟨⟨Z608,Z4550,Z7604,Z608⟩,⟨Z1465,Z5459,Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R Z6155 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3342,Z6871,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7055,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4890 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5661,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2860,Z6438,Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3875,(R (R Z7189 u82 82) u85 85),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5037 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2125,(R Z5845 u106 106),Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R Z6658 u46 46),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z478,(R (R Z4225 u84 84) u106 106),Z7342,Z478⟩,⟨Z1382,(R (R Z5231 u84 84) u112 112),Z1382,Z1382⟩,⟨Z2343,(R (R Z6035 u70 70) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z6773,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4668 u106 106),Z7649,(R u79 Z647 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5498,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2610 49),(R Z6194 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R (R Z6899 u70 70) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7097,(R u1 Z92 1)⟩,⟨Z925,(R Z4923 u84 84),Z925,Z925⟩,⟨Z1901,Z5730,Z1901,Z1901⟩,⟨(R u49 Z2920 49),(R Z6488 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R Z7228 u82 82),(R u79 Z328 79)⟩,⟨Z1259,(R Z5058 u84 84),Z1259,Z1259⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨(R u44 Z3091 44),(R Z6702 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z509 u106 106),Z4390,(R Z7397 u118 118),(R Z509 u106 106)⟩,⟨Z1403,(R (R Z5264 u84 84) u112 112),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6810,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4744 u106 106),(R Z7684 u46 46),(R u94 Z707 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5538 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R (R Z6226 u82 82) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3496,(R Z6923 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7129,Z141⟩,⟨Z974,Z4968,Z974,Z974⟩,⟨(R u104 Z1952 104),(R Z5749 u112 112),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2961,Z6560,Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4074,(R Z7262 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1297,(R Z5123 u112 112),Z1297,Z1297⟩,⟨(R u44 Z2248 44),Z5966,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3127 63),(R Z6723 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4466,(R (R Z7464 u46 46) u85 85),(R u79 Z556 79)⟩,⟨Z1423,(R Z5301 u84 84),Z1423,Z1423⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z6842,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4780 u84 84) u112 112),(R Z7763 u46 46),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5573 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6270,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z6981 u70 70),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7038 u82 82) u85 85),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4856,Z7841,(R u15 Z764 15)⟩,⟨Z1809,(R (R Z5634 u106 106) u112 112),Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R (R Z6336 u46 46) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R Z7172 u118 118),(R u1 Z201 1)⟩,⟨Z1129,(R Z5008 u112 112),Z1129,Z1129⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z5821 u106 106),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3002,Z6607,Z3002,Z3002⟩⟩,⟨⟨Z455,(R Z4162 u106 106),(R Z7306 u85 85),Z455⟩,⟨Z1343,(R Z5210 u84 84),Z1343,Z1343⟩,⟨(R Z2319 u46 46),Z6018,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6752 u82 82),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R Z615 u108 108),Z4646,Z7620,(R Z615 u108 108)⟩,⟨(R u94 Z1479 94),(R Z5474 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2551 49),Z6160,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z6880 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7062,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4899 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5690 u106 106),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6453,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3879,(R (R Z7194 u82 82) u85 85),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5041 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5850 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),Z6664,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z482,(R (R Z4238 u84 84) u112 112),Z7361,Z482⟩,⟨Z1390,(R (R Z5243 u84 84) u112 112),Z1390,Z1390⟩,⟨Z2382,(R (R Z6042 u70 70) u85 85),Z2382,Z2382⟩,⟨(R u63 Z3238 63),Z6778,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4682,(R Z7656 u46 46),(R u79 Z659 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5508,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6200 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z6904 u70 70) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,Z7104,(R u1 Z103 1)⟩,⟨Z937,(R (R Z4930 u84 84) u106 106),Z937,Z937⟩,⟨Z1912,(R Z5735 u106 106),Z1912,Z1912⟩,⟨(R u49 Z2929 49),Z6535,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R Z7235 u82 82),(R u79 Z340 79)⟩,⟨Z1264,(R (R Z5066 u84 84) u106 106),Z1264,Z1264⟩,⟨Z2229,Z5915,Z2229,Z2229⟩,⟨Z3106,Z6707,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),Z4402,(R Z7424 u85 85),(R u15 Z519 15)⟩,⟨Z1407,(R (R Z5278 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6087 u46 46) u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6816 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4753,Z7733,(R u94 Z716 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5552 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2669,(R Z6234 u85 85),Z2669,Z2669⟩,⟨Z3510,(R (R (R Z6942 u46 46) u70 70) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3771,(R Z7135 u118 118),(R u36 Z150 36)⟩,⟨Z984,(R Z4975 u112 112),Z984,Z984⟩,⟨Z1977,(R Z5789 u106 106),Z1977,Z1977⟩,⟨Z2971,Z6566,Z2971,Z2971⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4096 u106 106),(R Z7269 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1304,Z5139,Z1304,Z1304⟩,⟨(R u44 Z2252 44),Z5980,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),(R Z6730 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,Z4522,Z7568,Z579⟩,⟨Z1430,(R (R Z5309 u84 84) u112 112),Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z6847,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4809 u112 112),Z7767,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5582 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6282,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3566,(R (R Z6999 u70 70) u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7044 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4874,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),(R Z5639 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z6404,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7178 u82 82),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z5022 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,(R Z5832 u112 112),Z2095,Z2095⟩,⟨(R Z3012 u106 106),(R Z6616 u46 46),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z466,Z4186,Z7329,Z466⟩,⟨Z1364,(R (R Z5215 u84 84) u106 106),Z1364,Z1364⟩,⟨Z2329,(R Z6024 u118 118),Z2329,Z2329⟩,⟨Z3209,(R Z6758 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4657 u106 106) u112 112),(R Z7629 u46 46),(R u15 Z619 15)⟩,⟨(R Z1499 u85 85),Z5482,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6168,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3394,(R (R Z6884 u70 70) u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7067,(R u1 Z45 1)⟩,⟨(R Z886 u22 22),Z4906,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨(R u88 Z2892 88),Z6460,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R Z7215 u82 82),(R u15 Z305 15)⟩,⟨Z1236,Z5045,Z1236,Z1236⟩,⟨(R u44 Z2139 44),(R Z5857 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z6691 u46 46),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,(R Z4251 u84 84),Z7369,Z486⟩,⟨Z1395,(R (R Z5251 u84 84) u106 106),Z1395,Z1395⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6055 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R Z6785 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,(R Z4714 u112 112),(R Z7663 u46 46),Z676⟩,⟨(R u94 Z1549 94),(R Z5517 u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R (R Z6909 u70 70) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7109,(R u65 Z116 65)⟩,⟨Z961,(R Z4936 u84 84),Z961,Z961⟩,⟨Z1922,(R Z5739 u112 112),Z1922,Z1922⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R Z7249 u82 82),(R u79 Z346 79)⟩,⟨Z1285,(R Z5095 u106 106),Z1285,Z1285⟩,⟨(R Z2238 u108 108),(R Z5954 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R Z6712 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R Z7444 u85 85),(R u15 Z531 15)⟩,⟨Z1411,(R Z5284 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2511 49),(R Z6092 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z6821,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4765,Z7740,(R u15 Z730 15)⟩,⟨(R u94 Z1645 94),(R Z5559 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2695 u84 84),Z6248,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,(R Z6968 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3810,Z7144,(R u36 Z160 36)⟩,⟨(R Z991 u24 24),Z4982,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 Z2006 104),(R (R Z5798 u106 106) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4108 u112 112),(R Z7280 u82 82),(R u1 Z415 1)⟩,⟨(R u94 Z1315 94),Z5146,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5991,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3154 127),Z6735,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4534,(R Z7576 u118 118),(R u44 Z585 44)⟩,⟨(R Z1441 u84 84),(R Z5424 u106 106),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z750 79),Z4820,(R Z7791 u46 46),(R u79 Z750 79)⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R Z2775 u22 22),Z6290,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3578,(R (R Z7007 u70 70) u118 118),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7024 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4838,(R Z7812 u46 46),(R u79 Z757 79)⟩,⟨(R Z1763 u106 106),(R Z5604 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,(R Z6304 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R Z189 u100 100),Z3826,Z7160,(R Z189 u100 100)⟩,⟨Z1037,Z4989,Z1037,Z1037⟩,⟨Z2029,(R Z5807 u112 112),Z2029,Z2029⟩,⟨Z2987,Z6590,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R Z4122 u84 84),(R (R Z7290 u82 82) u118 118),(R u65 Z440 65)⟩,⟨Z1324,(R (R Z5174 u106 106) u112 112),Z1324,Z1324⟩,⟨(R u44 Z2261 44),Z6000,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3166 127),(R Z6744 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z602,Z4545,(R Z7595 u118 118),Z602⟩,⟨(R Z1446 u84 84),Z5455,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6861 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7051 u82 82) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z790 79),(R Z4887 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5658,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z2852 127),(R Z6434 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,Z3868,(R Z7185 u82 82),Z256⟩,⟨(R Z1181 u85 85),Z5030,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2107,(R Z5840 u106 106),Z2107,Z2107⟩,⟨(R Z3017 u106 106),Z6626,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z473,(R Z4210 u84 84),(R Z7339 u46 46),Z473⟩,⟨Z1375,(R Z5226 u84 84),Z1375,Z1375⟩,⟨Z2340,(R Z6031 u70 70),Z2340,Z2340⟩,⟨(R u94 Z3219 94),(R Z6764 u85 85),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4663 u106 106),Z7644,(R u15 Z634 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5492 u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2598 49),(R Z6184 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z6893 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R (R Z7080 u85 85) u118 118),Z88⟩,⟨Z922,Z4918,Z922,Z922⟩,⟨Z1897,Z5726,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6482,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3943,(R Z7224 u82 82),(R u15 Z317 15)⟩,⟨Z1247,(R Z5052 u112 112),Z1247,Z1247⟩,⟨(R u44 Z2150 44),(R Z5869 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3085 44),(R Z6698 u46 46),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z506,Z4371,(R Z7394 u46 46),Z506⟩,⟨Z1400,(R (R Z5261 u84 84) u106 106),Z1400,Z1400⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6066 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z6806,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4733,Z7677,(R (R Z697 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2657 36),(R (R Z6220 u46 46) u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3491,(R Z6919 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7116 u118 118),(R u65 Z128 65)⟩,⟨Z969,(R Z4962 u112 112),Z969,Z969⟩,⟨Z1934,Z5745,Z1934,Z1934⟩,⟨(R u113 Z2955 113),(R Z6556 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4054 u84 84),(R Z7256 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,Z5112,Z1291,Z1291⟩,⟨(R u44 Z2245 44),Z5960,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3122 u108 108),(R Z6719 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4454 u112 112),(R Z7453 u85 85),(R u79 Z550 79)⟩,⟨Z1416,(R (R Z5296 u84 84) u106 106),Z1416,Z1416⟩,⟨(R u49 Z2524 49),(R Z6102 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z6828,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4773 u84 84),(R Z7755 u46 46),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6260,Z2700,Z2700⟩,⟨Z3539,(R (R Z6978 u46 46) u70 70),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7035 u70 70),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4852 u106 106),(R Z7817 u118 118),(R u15 Z761 15)⟩,⟨Z1785,(R Z5618 u106 106),Z1785,Z1785⟩,⟨(R u63 Z2815 63),(R Z6316 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3831,(R Z7169 u46 46),Z194⟩,⟨(R Z1046 u22 22),Z5003,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z5816,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z2991,Z6598,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R Z7295 u85 85),(R u65 Z449 65)⟩,⟨(R u94 Z1333 94),(R Z5188 u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2312,(R Z6014 u46 46),Z2312,Z2312⟩,⟨Z3188,(R Z6748 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z612,(R Z4593 u106 106),Z7609,Z612⟩,⟨(R Z1469 u30 30),(R Z5460 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6156 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6873,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z7056,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4893,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5673 u106 106),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2870,Z6440,Z2870,Z2870⟩⟩,⟨⟨Z269,Z3876,(R (R Z7190 u82 82) u85 85),Z269⟩,⟨(R u88 Z1216 88),(R (R Z5038 u106 106) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2128,(R (R Z5847 u106 106) u112 112),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z6659 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z479,(R (R Z4226 u84 84) u106 106),Z7353,Z479⟩,⟨Z1387,(R Z5236 u84 84),Z1387,Z1387⟩,⟨Z2344,(R (R Z6036 u70 70) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z6775 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4670 u106 106),(R Z7650 u118 118),(R u79 Z648 79)⟩,⟨(R u94 Z1539 94),(R Z5504 u112 112),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2621 113),(R Z6195 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z6900 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,Z7098,(R u1 Z100 1)⟩,⟨Z926,(R Z4924 u84 84),Z926,Z926⟩,⟨Z1906,(R Z5732 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6490,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3982 u84 84),(R Z7229 u82 82),(R u79 Z331 79)⟩,⟨Z1260,(R Z5060 u84 84),Z1260,Z1260⟩,⟨Z2189,(R Z5879 u70 70),Z2189,Z2189⟩,⟨Z3093,(R Z6703 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z510 u106 106),(R Z4393 u106 106),(R Z7411 u85 85),(R Z510 u106 106)⟩,⟨Z1404,(R Z5265 u84 84),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6078 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4745,(R Z7685 u118 118),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5539,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z6228 u82 82) u118 118),Z2665,Z2665⟩,⟨Z3498,(R Z6929 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z7131,Z146⟩,⟨Z978,Z4970,Z978,Z978⟩,⟨Z1955,Z5750,Z1955,Z1955⟩,⟨Z2965,(R Z6562 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z386 104),Z4078,(R (R Z7263 u82 82) u118 118),(R u104 Z386 104)⟩,⟨Z1298,Z5125,Z1298,Z1298⟩,⟨(R u44 Z2249 44),Z5968,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3128 63),(R (R Z6727 u46 46) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4470,(R Z7465 u85 85),(R u79 Z557 79)⟩,⟨Z1424,(R (R Z5303 u84 84) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2528 113),Z6108,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6844 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4782 u84 84),(R (R Z7764 u46 46) u118 118),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5574,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6272,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R Z6992 u70 70),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7040 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4857,(R (R Z7849 u46 46) u118 118),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),(R Z5635 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6338 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R (R Z7173 u82 82) u85 85),(R u1 Z206 1)⟩,⟨Z1141,Z5009,Z1141,Z1141⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z3004,Z6608,Z3004,Z3004⟩⟩,⟨⟨Z459,(R Z4174 u112 112),Z7320,Z459⟩,⟨Z1356,(R Z5211 u84 84),Z1356,Z1356⟩,⟨Z2326,Z6020,Z2326,Z2326⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6754 u82 82),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4650 u106 106),Z7622,(R Z616 u108 108)⟩,⟨(R u94 Z1480 94),(R Z5477 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2569 113),(R Z6161 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z6881 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z7064 u46 46),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4900 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),Z6454,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3880,(R (R Z7199 u82 82) u85 85),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5042,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6668 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z483,(R Z4242 u84 84),(R Z7366 u46 46),Z483⟩,⟨Z1392,(R Z5245 u84 84),Z1392,Z1392⟩,⟨Z2383,(R Z6050 u70 70),Z2383,Z2383⟩,⟨(R u63 Z3239 63),(R Z6781 u85 85),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4686,Z7657,(R u79 Z660 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5509,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R Z6905 u70 70) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7105 u118 118),(R u1 Z104 1)⟩,⟨Z938,(R Z4931 u84 84),Z938,Z938⟩,⟨Z1918,(R Z5736 u106 106),Z1918,Z1918⟩,⟨(R u49 Z2930 49),Z6536,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R (R Z7236 u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1265,(R (R Z5069 u84 84) u112 112),Z1265,Z1265⟩,⟨Z2230,(R Z5938 u46 46),Z2230,Z2230⟩,⟨Z3108,Z6708,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),(R Z4406 u112 112),(R (R Z7430 u46 46) u85 85),(R u15 Z524 15)⟩,⟨Z1408,(R Z5279 u84 84),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6088 u46 46) u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6817,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4757,(R Z7737 u46 46),(R Z719 u70 70)⟩,⟨(R Z1629 u30 30),Z5553,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2678,Z6242,Z2678,Z2678⟩,⟨Z3512,(R Z6959 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3773,Z7136,(R u36 Z154 36)⟩,⟨Z985,Z4976,Z985,Z985⟩,⟨(R Z2001 u40 40),(R Z5792 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,Z6567,Z2972,Z2972⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4098,(R (R Z7270 u82 82) u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R Z5141 u106 106),Z1308,Z1308⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5982,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6731 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4526 u106 106),Z7569,(R u44 Z580 44)⟩,⟨Z1432,Z5418,Z1432,Z1432⟩,⟨(R u113 Z2533 113),Z6124,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u112 112),Z6848,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R Z7768 u118 118),(R u79 Z747 79)⟩,⟨Z1712,(R Z5583 u112 112),Z1712,Z1712⟩,⟨Z2755,Z6284,Z2755,Z2755⟩,⟨Z3572,(R Z7000 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7045 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z4877,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z5648 u112 112),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6410,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z7179 u82 82),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5023,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R Z5833 u112 112),Z2096,Z2096⟩,⟨Z3013,Z6619,Z3013,Z3013⟩⟩,⟨⟨Z469,(R Z4198 u84 84),(R Z7330 u118 118),Z469⟩,⟨Z1366,(R Z5216 u84 84),Z1366,Z1366⟩,⟨Z2330,Z6026,Z2330,Z2330⟩,⟨(R u94 Z3210 94),(R (R Z6760 u46 46) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4658 u106 106) u112 112),(R Z7630 u118 118),(R u15 Z620 15)⟩,⟨(R u94 Z1527 94),(R Z5484 u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2594,(R Z6170 u82 82),Z2594,Z2594⟩,⟨Z3395,(R Z6885 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R Z7069 u85 85),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),Z4908,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1892,(R Z5721 u112 112),Z1892,Z1892⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6464,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3899,(R Z7217 u82 82),(R u15 Z308 15)⟩,⟨Z1238,Z5046,Z1238,Z1238⟩,⟨(R u44 Z2140 44),(R Z5858 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R Z6692 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z488,(R Z4342 u106 106),Z7376,Z488⟩,⟨Z1396,(R Z5253 u84 84),Z1396,Z1396⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6056 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z6789 u46 46) u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,(R Z4716 u112 112),Z7664,Z682⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z6211 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7110,(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4954,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6547,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,(R Z4034 u112 112),(R Z7251 u82 82),Z349⟩,⟨Z1286,Z5100,Z1286,Z1286⟩,⟨(R Z2240 u108 108),(R Z5955 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6713 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4426,(R Z7445 u85 85),(R u79 Z539 79)⟩,⟨Z1412,(R (R Z5288 u84 84) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2514 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z6823,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4766,(R Z7744 u46 46),(R u15 Z731 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5562 u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6254,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3522,(R Z6970 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3813,Z7149,(R u36 Z161 36)⟩,⟨(R Z992 u24 24),(R Z4984 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 Z2007 104),(R Z5799 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2980,Z6579,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z420 1),Z4110,(R Z7282 u82 82),(R u1 Z420 1)⟩,⟨Z1317,(R Z5158 u106 106),Z1317,Z1317⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5992,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3162 127),Z6736,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R Z4537 u112 112),Z7577,Z586⟩,⟨(R Z1442 u84 84),(R Z5427 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2540 113),Z6135,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z6854 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R Z4822 u112 112),(R Z7794 u118 118),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5599,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2776 u22 22),Z6291,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3579,(R Z7008 u70 70),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R (R Z7031 u46 46) u70 70),(R u1 Z6 1)⟩,⟨Z758,(R Z4842 u106 106),(R (R Z7813 u46 46) u118 118),Z758⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u63 Z2808 63),(R Z6310 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3828,Z7162,(R (R Z190 u84 84) u100 100)⟩,⟨Z1038,Z4990,Z1038,Z1038⟩,⟨(R u104 Z2059 104),(R Z5811 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2988,Z6592,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),(R Z4123 u84 84),(R Z7291 u82 82),(R u65 Z441 65)⟩,⟨(R u94 Z1326 94),(R Z5175 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6006,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3175,Z6745,Z3175,Z3175⟩⟩,⟨⟨Z603,Z4546,Z7596,Z603⟩,⟨Z1447,(R Z5457 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6148,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7052 u82 82),Z35⟩,⟨(R Z810 u112 112),(R Z4888 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5659 u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2855,(R Z6435 u46 46),Z2855,Z2855⟩⟩,⟨⟨Z258,Z3873,(R (R Z7186 u82 82) u118 118),Z258⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5032 u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2108,(R Z5841 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z6627,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,(R Z4211 u84 84),Z7340,Z475⟩,⟨Z1376,(R (R Z5228 u84 84) u106 106),Z1376,Z1376⟩,⟨Z2341,(R Z6032 u70 70),Z2341,Z2341⟩,⟨(R u94 Z3222 94),Z6767,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4665 u106 106),Z7646,(R u79 Z645 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5493 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2608 49),(R Z6186 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3418,(R (R Z6897 u46 46) u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,(R Z7081 u85 85),(R u1 Z90 1)⟩,⟨Z923,Z4919,Z923,Z923⟩,⟨Z1899,Z5727,Z1899,Z1899⟩,⟨Z2912,Z6484,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),(R Z3947 u106 106),(R (R Z7225 u82 82) u118 118),(R u15 Z318 15)⟩,⟨Z1248,(R Z5053 u112 112),Z1248,Z1248⟩,⟨(R u44 Z2151 44),(R Z5870 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3086,(R Z6699 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z507 u106 106),Z4374,(R Z7395 u118 118),(R Z507 u106 106)⟩,⟨Z1401,(R Z5262 u84 84),Z1401,Z1401⟩,⟨Z2401,(R Z6067 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3252 127),Z6808,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4737,(R Z7682 u46 46),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5536,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2662,(R Z6222 u82 82),Z2662,Z2662⟩,⟨Z3493,(R Z6920 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7117,(R u65 Z129 65)⟩,⟨Z972,Z4965,Z972,Z972⟩,⟨Z1943,(R Z5747 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2956 113),Z6558,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4066,(R Z7257 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,Z5116,Z1292,Z1292⟩,⟨(R u44 Z2246 44),(R Z5962 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3123 u108 108),(R Z6721 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R Z7458 u85 85),(R u79 Z551 79)⟩,⟨Z1420,(R (R Z5297 u84 84) u106 106),Z1420,Z1420⟩,⟨(R u113 Z2525 113),(R Z6103 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4775 u84 84),Z7756,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5570 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),Z6262,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R Z6979 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R (R Z7036 u70 70) u118 118),(R u1 Z16 1)⟩,⟨(R u15 Z762 15),Z4853,(R Z7837 u46 46),(R u15 Z762 15)⟩,⟨Z1791,Z5623,Z1791,Z1791⟩,⟨(R u63 Z2821 63),(R Z6320 u85 85),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R Z7170 u118 118),(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),(R Z5005 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5817 u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2992,Z6599,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7297 u85 85),(R u65 Z450 65)⟩,⟨(R Z1338 u82 82),(R Z5189 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2313,(R Z6015 u46 46),Z2313,Z2313⟩,⟨(R Z3198 u46 46),(R (R Z6749 u82 82) u85 85),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4606 u112 112),Z7611,(R Z613 u108 108)⟩,⟨(R Z1470 u30 30),Z5462,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2549 49),Z6158,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z6878 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,Z7058,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),(R Z5683 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2880 u40 40),(R Z6444 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3877,(R (R Z7192 u82 82) u85 85),(R Z270 u22 22)⟩,⟨(R u88 Z1217 88),(R Z5039 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2130 u106 106),(R (R Z5848 u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6660 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z480,(R (R Z4227 u84 84) u106 106),(R Z7358 u46 46),Z480⟩,⟨Z1388,(R Z5238 u84 84),Z1388,Z1388⟩,⟨Z2345,(R Z6038 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6776,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4678 u112 112),Z7651,(R u79 Z656 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5505 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2622 113),(R Z6196 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R Z6901 u70 70) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,Z7099,(R u1 Z101 1)⟩,⟨Z934,(R Z4926 u84 84),Z934,Z934⟩,⟨Z1907,(R Z5733 u106 106),Z1907,Z1907⟩,⟨(R u49 Z2926 49),Z6492,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3994,(R Z7230 u82 82),(R u79 Z334 79)⟩,⟨Z1261,(R Z5062 u84 84),Z1261,Z1261⟩,⟨(R u44 Z2191 44),(R Z5886 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3099,(R Z6704 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z511 u106 106),(R Z4394 u106 106),(R Z7420 u85 85),(R Z511 u106 106)⟩,⟨Z1405,(R Z5266 u84 84),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6079 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6814 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R Z4747 u112 112),Z7686,Z710⟩,⟨Z1606,Z5540,Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R Z6231 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3500,(R Z6931 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z147,Z3765,(R Z7133 u46 46),Z147⟩,⟨Z979,(R Z4972 u106 106),Z979,Z979⟩,⟨(R u104 Z1961 104),Z5751,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2966,(R Z6563 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4094 u106 106),(R Z7264 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,(R Z5131 u106 106),Z1302,Z1302⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5970 u85 85),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3137 63),(R Z6728 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z565,(R Z4486 u106 106),(R (R Z7486 u85 85) u118 118),Z565⟩,⟨Z1426,(R (R Z5307 u84 84) u112 112),Z1426,Z1426⟩,⟨(R u113 Z2529 113),(R Z6112 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6845,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4801,(R Z7765 u46 46),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5577 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6278 u46 46),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R (R Z6997 u46 46) u70 70),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7041 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4869 u106 106),(R Z7850 u46 46),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5636 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6340 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3849,(R Z7175 u82 82),(R u1 Z211 1)⟩,⟨Z1142,Z5010,Z1142,Z1142⟩,⟨Z2084,(R Z5824 u112 112),Z2084,Z2084⟩,⟨Z3006,(R Z6614 u46 46),Z3006,Z3006⟩⟩,⟨⟨Z462,Z4178,Z7322,Z462⟩,⟨Z1361,(R Z5213 u84 84),Z1361,Z1361⟩,⟨Z2327,(R Z6022 u118 118),Z2327,Z2327⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6755 u82 82),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4651 u106 106),(R Z7627 u46 46),(R Z617 u108 108)⟩,⟨(R u94 Z1483 94),Z5479,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2570 113),(R Z6163 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z6882,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7065,(R u1 Z43 1)⟩,⟨Z878,Z4901,Z878,Z878⟩,⟨Z1873,(R Z5703 u112 112),Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),Z6455,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3881,(R (R (R Z7200 u82 82) u85 85) u118 118),Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5043 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R Z5853 u112 112),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6672,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,(R Z4246 u84 84),Z7367,Z484⟩,⟨Z1393,(R Z5246 u84 84),Z1393,Z1393⟩,⟨Z2384,(R Z6052 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z6783 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4706,(R Z7658 u118 118),Z669⟩,⟨(R u94 Z1545 94),Z5510,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2633 113),(R Z6203 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R Z6907 u70 70) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z113,Z3735,Z7106,Z113⟩,⟨Z941,(R (R Z4933 u84 84) u112 112),Z941,Z941⟩,⟨Z1919,(R Z5737 u106 106),Z1919,Z1919⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4018,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨Z1282,(R Z5071 u84 84),Z1282,Z1282⟩,⟨(R Z2236 u108 108),(R Z5939 u46 46),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,(R Z6710 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z529 15),Z4410,(R Z7431 u85 85),(R u15 Z529 15)⟩,⟨Z1409,(R (R Z5281 u84 84) u112 112),Z1409,Z1409⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6090 u70 70),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3264,Z6819,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R Z4761 u106 106),Z7738,(R u15 Z726 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5555 u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2684,Z6244,Z2684,Z2684⟩,⟨Z3514,(R Z6961 u70 70),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z158,Z3774,Z7142,Z158⟩,⟨Z986,Z4977,Z986,Z986⟩,⟨(R Z2002 u40 40),(R Z5796 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,Z6568,Z2976,Z2976⟩⟩,⟨⟨Z406,Z4100,(R Z7271 u82 82),Z406⟩,⟨(R Z1310 u30 30),(R Z5144 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u44 Z2254 44),Z5984,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),Z6732,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4527 u106 106),(R Z7574 u46 46),(R u44 Z581 44)⟩,⟨Z1436,Z5422,Z1436,Z1436⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6850,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),Z4815,Z7773,(R u79 Z748 79)⟩,⟨(R u36 Z1723 36),Z5587,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2764,(R Z6286 u118 118),Z2764,Z2764⟩,⟨Z3574,(R (R Z7005 u46 46) u70 70),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7047 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4883 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5649 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u127 Z2847 127),Z6411,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3862,(R Z7180 u82 82),(R (R Z244 u70 70) u85 85)⟩,⟨(R u88 Z1161 88),Z5024,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5834 u112 112),Z2102,Z2102⟩,⟨(R Z3014 u106 106),Z6620,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z470,(R Z4199 u84 84),Z7331,Z470⟩,⟨Z1369,(R (R Z5218 u84 84) u112 112),Z1369,Z1369⟩,⟨Z2331,Z6027,Z2331,Z2331⟩,⟨(R u94 Z3213 94),(R Z6761 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4659 u106 106) u112 112),Z7631,(R u15 Z621 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5488 u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2595 49),(R Z6172 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z6888 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z7070 u85 85),(R u65 Z65 65)⟩,⟨Z888,Z4910,Z888,Z888⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨(R u104 Z2902 104),Z6472,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3907 u84 84),(R Z7218 u82 82),(R u15 Z309 15)⟩,⟨Z1239,(R Z5047 u112 112),Z1239,Z1239⟩,⟨Z2144,(R Z5859 u112 112),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R (R Z6694 u46 46) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R Z4343 u106 106),Z7385,Z496⟩,⟨Z1397,(R (R Z5254 u84 84) u112 112),Z1397,Z1397⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6062 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z6790 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4722,(R Z7665 u118 118),(R (R Z694 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5525 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6212 u82 82),Z2645,Z2645⟩,⟨Z3467,(R (R Z6914 u70 70) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7112,(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4955,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4042,(R (R Z7253 u46 46) u82 82),Z353⟩,⟨Z1287,Z5104,Z1287,Z1287⟩,⟨Z2241,(R Z5956 u70 70),Z2241,Z2241⟩,⟨Z3119,(R (R Z6714 u70 70) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z543 79),Z4427,(R Z7450 u85 85),(R u79 Z543 79)⟩,⟨Z1413,(R (R Z5292 u84 84) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2515 49),(R Z6098 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z6825 u46 46),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4769 u84 84),Z7745,(R u15 Z732 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5566 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6255,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3524,(R Z6972 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3816,(R Z7150 u118 118),Z162⟩,⟨(R Z993 u24 24),Z4985,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5800 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2981,Z6580,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),Z4114,(R (R Z7287 u46 46) u82 82),(R u1 Z426 1)⟩,⟨Z1318,(R Z5161 u112 112),Z1318,Z1318⟩,⟨(R u44 Z2258 44),Z5994,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3163 127),Z6738,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z593,(R Z4538 u112 112),Z7588,Z593⟩,⟨Z1443,(R Z5436 u106 106),Z1443,Z1443⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨Z3323,Z6855,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z752 79),Z4827,Z7795,(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5601 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2777 u22 22),Z6292,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3585,(R (R Z7012 u46 46) u70 70),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R (R Z7032 u46 46) u70 70) u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z4845 u112 112),(R Z7815 u118 118),(R u15 Z759 15)⟩,⟨(R u36 Z1774 36),Z5606,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2811 63),(R Z6311 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3829,(R Z7167 u46 46),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4995 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2060 104),(R Z5812 u112 112),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2989,(R Z6595 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R (R Z7292 u82 82) u118 118),(R u65 Z446 65)⟩,⟨(R u94 Z1327 94),(R Z5177 u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u44 Z2265 44),Z6007,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3177,(R Z6746 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z605,Z4547,Z7602,Z605⟩,⟨Z1464,Z5458,Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6154 u46 46),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z6870 u46 46),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7053 u85 85),(R u1 Z36 1)⟩,⟨Z811,Z4889,Z811,Z811⟩,⟨(R u36 Z1828 36),Z5660,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2859,(R Z6436 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z262,Z3874,(R Z7187 u82 82),Z262⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5036 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2109,(R (R Z5843 u106 106) u112 112),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z476,(R Z4222 u84 84),(R Z7341 u118 118),Z476⟩,⟨Z1381,(R Z5229 u84 84),Z1381,Z1381⟩,⟨Z2342,(R (R Z6034 u70 70) u82 82),Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z6769,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4666 u106 106),(R Z7648 u46 46),(R u79 Z646 79)⟩,⟨(R u94 Z1536 94),(R Z5495 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2609 49),(R Z6188 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z6898 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,Z7095,(R u1 Z91 1)⟩,⟨Z924,(R Z4922 u84 84),Z924,Z924⟩,⟨Z1900,(R Z5728 u112 112),Z1900,Z1900⟩,⟨(R u49 Z2914 49),(R Z6486 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3974,(R Z7226 u82 82),(R u15 Z320 15)⟩,⟨Z1254,Z5056,Z1254,Z1254⟩,⟨(R u44 Z2152 44),(R Z5871 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3087 44),(R Z6700 u46 46),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z508 u106 106),Z4378,Z7396,(R Z508 u106 106)⟩,⟨Z1402,(R Z5263 u84 84),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6068 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6809,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4740,(R (R Z7683 u46 46) u118 118),Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5537,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2663 36),(R Z6224 u82 82),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3495,(R Z6922 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7128,(R u65 Z130 65)⟩,⟨Z973,Z4966,Z973,Z973⟩,⟨(R u104 Z1951 104),(R Z5748 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2958 113),Z6559,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4070,(R (R Z7261 u46 46) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1296,(R Z5120 u106 106),Z1296,Z1296⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5964 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3124,(R Z6722 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4462,(R Z7460 u85 85),(R u79 Z555 79)⟩,⟨Z1421,(R (R Z5299 u84 84) u112 112),Z1421,Z1421⟩,⟨(R u113 Z2526 113),(R Z6104 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6840,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4777 u84 84) u106 106),Z7758,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5571 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R (R Z6980 u70 70) u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7037 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4855 u112 112),(R Z7839 u46 46),(R u15 Z763 15)⟩,⟨Z1808,(R Z5628 u112 112),Z1808,Z1808⟩,⟨(R u63 Z2824 63),(R (R Z6335 u46 46) u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,Z7171,(R u1 Z200 1)⟩,⟨Z1049,Z5006,Z1049,Z1049⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z5819 u106 106) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2995,Z6600,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z4158,(R Z7304 u85 85),(R u65 Z452 65)⟩,⟨Z1341,Z5190,Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z6016 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3199 u30 30),(R Z6751 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4634 u112 112),(R Z7619 u46 46),(R Z614 u108 108)⟩,⟨(R Z1471 u30 30),Z5463,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2550 49),Z6159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R (R Z6879 u46 46) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7060,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4898 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5689 u106 106) u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6448,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3878,(R (R Z7193 u82 82) u85 85),(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5040 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5849 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),Z6663,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z481,(R Z4234 u84 84),Z7359,Z481⟩,⟨Z1389,(R (R Z5240 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2347,(R Z6040 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z6777 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4680 u112 112),Z7652,(R u79 Z657 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5506,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2623 113),(R Z6198 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,Z7101,(R u1 Z102 1)⟩,⟨Z936,(R Z4928 u84 84),Z936,Z936⟩,⟨Z1911,(R (R Z5734 u106 106) u112 112),Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z6534,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R (R Z7234 u46 46) u82 82),(R u79 Z335 79)⟩,⟨Z1262,(R Z5065 u84 84),Z1262,Z1262⟩,⟨(R u44 Z2193 44),Z5891,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3101,Z6706,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),Z4398,(R Z7422 u85 85),(R u15 Z518 15)⟩,⟨Z1406,(R Z5267 u84 84),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6086 u46 46) u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z6815,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4751 u84 84),(R Z7687 u118 118),(R u94 Z713 94)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5541,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u36 Z2667 36),(R Z6232 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3506,(R (R Z6938 u70 70) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z149,Z3769,Z7134,Z149⟩,⟨Z980,Z4973,Z980,Z980⟩,⟨(R (R Z1975 u70 70) u118 118),Z5752,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2969,(R Z6564 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u88 Z396 88),(R Z4095 u106 106),(R (R Z7268 u46 46) u82 82),(R u88 Z396 88)⟩,⟨Z1303,(R Z5134 u112 112),Z1303,Z1303⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5978,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3139 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z577,Z4502,(R (R Z7488 u85 85) u118 118),Z577⟩,⟨Z1427,(R (R Z5308 u84 84) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2530 113),Z6119,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z6846 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4806 u106 106),(R Z7766 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5581 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6280 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z6998 u70 70),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7043 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4872 u112 112),(R Z7852 u118 118),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R Z5637 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z6402,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R Z7176 u82 82),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),Z5011,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2090,(R Z5828 u112 112),Z2090,Z2090⟩,⟨Z3009,(R Z6615 u46 46),Z3009,Z3009⟩⟩,⟨⟨Z465,Z4182,(R Z7328 u46 46),Z465⟩,⟨Z1362,(R Z5214 u84 84),Z1362,Z1362⟩,⟨Z2328,(R Z6023 u118 118),Z2328,Z2328⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6756 u82 82),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z618,(R Z4652 u106 106),(R (R Z7628 u46 46) u118 118),Z618⟩,⟨Z1492,(R Z5481 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R Z6164 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R Z6883 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7066 u118 118),(R u1 Z44 1)⟩,⟨(R Z885 u22 22),Z4903,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1885,(R Z5718 u106 106),Z1885,Z1885⟩,⟨(R u104 Z2891 104),Z6456,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R (R Z7201 u82 82) u85 85),(R u15 Z302 15)⟩,⟨Z1235,Z5044,Z1235,Z1235⟩,⟨(R u44 Z2138 44),Z5855,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),(R Z6690 u46 46),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,(R Z4250 u84 84),(R Z7368 u118 118),Z485⟩,⟨Z1394,(R Z5247 u84 84),Z1394,Z1394⟩,⟨Z2394,(R Z6054 u70 70),Z2394,Z2394⟩,⟨(R u63 Z3242 63),(R Z6784 u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,(R Z4710 u112 112),Z7659,Z671⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5514 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2634 113),(R Z6204 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z6908 u70 70) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,Z7108,(R u65 Z115 65)⟩,⟨Z960,(R Z4935 u84 84),Z960,Z960⟩,⟨Z1920,Z5738,Z1920,Z1920⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4026,(R Z7248 u82 82),(R u79 Z344 79)⟩,⟨Z1283,Z5091,Z1283,Z1283⟩,⟨(R Z2237 u108 108),Z5942,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,(R Z6711 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z530 15),Z4418,(R Z7433 u85 85),(R u15 Z530 15)⟩,⟨Z1410,(R Z5283 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2510 49),(R Z6091 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z6820,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4764 u112 112),(R Z7739 u118 118),(R u15 Z728 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5556,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2694 u100 100),Z6246,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3517,(R (R Z6967 u46 46) u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3794,(R Z7143 u118 118),(R u36 Z159 36)⟩,⟨Z990,Z4980,Z990,Z990⟩,⟨(R u104 Z2004 104),(R Z5797 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4106 u112 112),(R (R Z7279 u46 46) u82 82),(R u1 Z414 1)⟩,⟨(R Z1311 u30 30),Z5145,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u44 Z2255 44),Z5990,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),(R Z6733 u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4530,Z7575,(R u44 Z583 44)⟩,⟨Z1439,Z5423,Z1439,Z1439⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R Z6852 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u106 106),Z7784,(R u79 Z749 79)⟩,⟨Z1737,(R Z5591 u106 106),Z1737,Z1737⟩,⟨Z2767,(R Z6288 u118 118),Z2767,Z2767⟩,⟨Z3575,(R Z7006 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7049 u46 46) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R (R Z4885 u106 106) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1821 36),(R Z5656 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2849 127),Z6412,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z3864,(R Z7182 u82 82),Z249⟩,⟨(R u88 Z1162 88),(R Z5025 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2104,(R Z5838 u106 106),Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6623 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z471,(R Z4202 u84 84),Z7333,Z471⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨Z2338,Z6028,Z2338,Z2338⟩,⟨Z3215,(R (R Z6762 u82 82) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4660 u106 106) u112 112),(R Z7632 u118 118),(R u15 Z622 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5490 u106 106) u112 112),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2596 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z6889 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7072 u85 85),(R u65 Z70 65)⟩,⟨(R Z889 u22 22),(R Z4914 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1894,Z5724,Z1894,Z1894⟩,⟨(R u88 Z2903 88),(R Z6477 u46 46),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3923,(R Z7219 u82 82),(R u15 Z314 15)⟩,⟨Z1241,Z5050,Z1241,Z1241⟩,⟨Z2145,(R Z5863 u112 112),Z2145,Z2145⟩,⟨Z3071,(R (R Z6695 u46 46) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z497,(R Z4354 u112 112),(R Z7392 u46 46),Z497⟩,⟨Z1398,(R Z5259 u84 84),Z1398,Z1398⟩,⟨(R Z2398 u112 112),(R Z6063 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4726,Z7666,(R (R Z695 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5533,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R (R Z6218 u46 46) u82 82),Z2647,Z2647⟩,⟨Z3488,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7114 u46 46),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),(R Z4959 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,(R Z5743 u112 112),Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R Z6554 u46 46),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,Z4046,(R Z7254 u82 82),Z364⟩,⟨Z1288,(R Z5108 u106 106),Z1288,Z1288⟩,⟨(R u44 Z2243 44),Z5958,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3120 u108 108),(R Z6715 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4442 u106 106),(R (R Z7451 u85 85) u118 118),(R u79 Z544 79)⟩,⟨Z1414,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2518 49),(R Z6099 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z6826,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4770 u84 84),(R Z7746 u118 118),(R u15 Z734 15)⟩,⟨(R u88 Z1649 88),(R Z5567 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6256,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3525,(R Z6973 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3817,Z7151,Z172⟩,⟨(R Z995 u24 24),(R Z4987 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2010 104),(R Z5803 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2983,(R Z6587 u46 46),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R (R (R Z7288 u46 46) u82 82) u118 118),(R u65 Z434 65)⟩,⟨(R u94 Z1320 94),(R Z5168 u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5996,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3164 127),Z6739,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z594,(R Z4539 u112 112),Z7589,Z594⟩,⟨(R Z1444 u84 84),Z5443,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6859 u46 46),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z4834 u112 112),(R Z7796 u118 118),(R u79 Z753 79)⟩,⟨(R Z1761 u100 100),Z5602,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2778 u22 22),(R Z6298 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3589,(R Z7013 u70 70),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34739 ok34739)
