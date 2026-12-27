import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s32868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 120952453726256) (lf 57349)) (node (lf 123156108083344) (lf 8264925050528321617936) (lf 123156108083344) (lf 123156108083344)) (node (lf 62128917192721) (lf 8265105211006091182126) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 108858027147334) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84122371432583) (lf 783715955561054232) (lf 1098999263142838352) (lf 84122371432583)) (node (lf 11476967565) (lf 1080956279747117080) (lf 11476967565) (lf 11476967565)) (node (lf 15101239449) (lf 1080983764853276736) (lf 15101239449) (lf 15101239449)) (node (lf 113643749955258445950943288) (lf 1062924286098276360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907356971112272592904) (lf 927837191689322542) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098979476094877844) (lf 131952670539804) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 17248821469) (lf 630578720997998600) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 9002956940865608237068) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428900450345598984) (lf 1008923975214694486) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14430101703) (lf 1116992774421282870) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098150) (lf 860285396368900132) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326259) (lf 8560118002699601379364) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335435) (lf 3539321) (lf 9002920932959310135346) (lf 1335435)) (node (lf 1384613) (lf 1008885487811117072) (lf 1384613) (lf 1384613)) (node (lf 133604958691475) (lf 1080963973643763766) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255348851) (lf 1062960569982378058) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885787659) (lf 107212585271320) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810447) (lf 8264961083723387158552) (lf 61026049810447) (lf 61026049810447)) (node (lf 138003542139035) (lf 9150548944137946316878) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 9003074032256896827400) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 963870386754863158) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 1080963973643681820) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1098983321566609416) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 81369229557780) (lf 3457297) (lf 3457297))) (node (node (lf 3959644171) (lf 1117024659922944112) (lf 3959644171) (lf 3959644171)) (node (lf 58829979639883) (lf 954876381975183438) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1098983323445657636) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 8707908128071660404772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 13086515228) (lf 1062950674377605176) (lf 9463472261)) (node (lf 100617059360903) (lf 927820696397660176) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241820693) (lf 9150593966940080570422) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 1062964973599031378) (lf 2007157) (lf 2007157))) (node (node (lf 1946263563) (lf 131952334995484) (lf 1946263563) (lf 1946263563)) (node (lf 1369155863667154960) (lf 7822347312344609701912) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 68725718605853) (lf 8855446078252865290324) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056831) (lf 6789149493632830849036) (lf 1056831) (lf 1056831))) (node (node (lf 46731190542357) (lf 131954482479162) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 1080977167783411740) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693605) (lf 945860934504169484) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 909808493958610964) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 8264825971336519286800) (lf 221207) (lf 221207)) (node (lf 663565) (lf 136350717149304) (lf 663565) (lf 663565)) (node (lf 7584194667) (lf 12818448432) (lf 7584194667) (lf 7584194667)) (node (lf 3293521) (lf 1062940778772955174) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 9003074066341757288518) (lf 10134560903)) (node (lf 128105521160329) (lf 92369177509912) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134471) (lf 954876376337989696) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 6789032397843495747592) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956871) (lf 116561320149076) (lf 9731956871) (lf 9731956871)) (node (lf 1466533) (lf 9150566928849641881624) (lf 1466533) (lf 1466533)) (node (lf 15034196180) (lf 1008926171620704346) (lf 15034196180) (lf 15034196180)) (node (lf 1958111) (lf 8560117989505461846028) (lf 1958111) (lf 1958111))) (node (node (lf 10268893331) (lf 10939760704) (lf 10268893331) (lf 10268893331)) (node (lf 70922862534705) (lf 136347764326428) (lf 70922862534705) (lf 70922862534705)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 747687703466000420) (lf 3227943) (lf 3227943))) (node (node (lf 1564815) (lf 819747500822282256) (lf 1564815) (lf 1564815)) (node (lf 131405532717199) (lf 927837185984954414) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 990889780932476978) (lf 16175194343) (lf 16175194343)) (node (lf 3375457) (lf 1098976173398310960) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 990907372917112880) (lf 155659)) (node (lf 352291) (lf 819734300911386640) (lf 352291) (lf 352291)) (node (lf 63227757764691) (lf 9150593962542034059310) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991998988336) (lf 1044943972181205062) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84122371432581) (lf 107212584730648) (lf 8707854110164899299410) (lf 84122371432581)) (node (lf 15906201741) (lf 783709901938868248) (lf 15906201741) (lf 15906201741)) (node (lf 1843353) (lf 1117015860944044096) (lf 1843353) (lf 1843353)) (node (lf 13872528070710125199416) (lf 909801896888844296) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 88520417976457) (lf 1008901984982138926) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424767508531) (lf 95661404307484) (lf 65424767508531) (lf 65424767508531)) (node (lf 876645) (lf 860285394489851912) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 117658683932758) (lf 10268893321) (lf 10268893321)) (node (lf 14430036103) (lf 116559507521594) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915945) (lf 909832139095752740) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 7748542328248197529636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 9002956961756329164850) (lf 7158066364012550996100)) (node (lf 1876133) (lf 954842291477413904) (lf 1876133) (lf 1876133)) (node (lf 133605361344659) (lf 9150512902146787754038) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896947) (lf 120952655151184) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033517067) (lf 107214061027356) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 83567179153432) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 1008919574550937678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 7453151215494289850380) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 117653516009500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 738667311078342668) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 1062930883168043028) (lf 3195157) (lf 3195157))) (node (node (lf 119857170497674) (lf 136350381604984) (lf 119857170497674) (lf 119857170497674)) (node (lf 981897982089117834) (lf 1117005968560816206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266859) (lf 860285396771553322) (lf 8255266859) (lf 8255266859)) (node (lf 3195205) (lf 891803990382477350) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 89619861569552) (lf 9002956965054864048184) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 8855391997673941401616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443416787) (lf 113254932676666) (lf 16443416787) (lf 16443416787)) (node (lf 13724918087124272316500) (lf 1044956066809110620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940485) (lf 10939760668) (lf 9731940485) (lf 9731940485)) (node (lf 11289668611578869858322) (lf 9150512885654113337368) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389402717) (lf 1080980467123880020) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 828739301008605196) (lf 974959) (lf 974959))) (node (node (lf 14295408787) (lf 113260637044800) (lf 14295408787) (lf 14295408787)) (node (lf 1116994424628641944) (lf 1117009263874179100) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15906709733) (lf 1044940126306500620) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 990873288056635412) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 92368640638992) (lf 778263) (lf 778263)) (node (lf 893021) (lf 7896026214343152943150) (lf 893021) (lf 893021)) (node (lf 16175177963) (lf 120959097602096) (lf 16175177963) (lf 16175177963)) (node (lf 3293523) (lf 93463857463338) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 1062960569982255178) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 927825091356753944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430036119) (lf 113258019799104) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 9002641686692668473352) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 123156577935456) (lf 13892706443) (lf 13892706443)) (node (lf 16443138213) (lf 9150666008041444212760) (lf 16443138213) (lf 16443138213)) (node (lf 778327) (lf 1117024657305698416) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 891789697402585100) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 954858789789138990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257831) (lf 105013293219860) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 891802890870849572) (lf 3195179) (lf 3195179))) (node (node (lf 2214830097) (lf 954855489643642896) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 1080959575597252654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 1098983324385181746) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 990893079265738800) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1062970465587003440) (lf 1204357)) (node (lf 1400995) (lf 7896026197850478526480) (lf 1400995) (lf 1400995)) (node (lf 12470404365078758055954) (lf 1116988373421981742) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303419347177) (lf 111063492853834) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268778629) (lf 954870333587488792) (lf 8707908158857985982556) (lf 10268778629)) (node (lf 1941645) (lf 8264925054926368129048) (lf 1941645) (lf 1941645)) (node (lf 1794139) (lf 136347764326464) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 1044909887320621064) (lf 17249018101) (lf 17249018101))) (node (node (lf 87970662170764) (lf 1116988376039227438) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 963865983540641820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 105012487913480) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 1117012567442522202) (lf 12416393365) (lf 12416393365)) (node (lf 1630345) (lf 136350717116474) (lf 1630345) (lf 1630345)) (node (lf 16712016101) (lf 945860936114782244) (lf 16712016101) (lf 16712016101)) (node (lf 3440955) (lf 945846087204864036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 891813886658396216) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1080943082922835984) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929206032956583854226) (lf 954863184882860086) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 129755190755408) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 13086752796) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 927825091357048856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 8043744303011894837332) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8707529812508821061644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 13086752826) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 119852807749660) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 828743700665794580) (lf 3375385) (lf 3375385))) (node (node (lf 85837127537679366701088780) (lf 6420151563962208682000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 663627) (lf 116559507849300) (lf 663627) (lf 663627)) (node (lf 15906726091) (lf 1044940128319766570) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 828753596270444582) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 783715955024183312) (lf 8707908139066776682552) (lf 1543577607)) (node (lf 92919941079177) (lf 8855401004873196158992) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 131948912050234) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 1098999268176199772) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 107214598897718) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 8855392002071987912728) (lf 16308953267) (lf 16308953267)) (node (lf 6241820701) (lf 9150566962934502342742) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 1044912086343614476) (lf 2105591) (lf 2105591))) (node (node (lf 954846693886673028) (lf 117660831105088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 1117010363385823260) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1062972117002059788) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 8117513229723985657876) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 927820693310242832) (lf 1319063) (lf 1319063)) (node (lf 12249124504285802479628) (lf 819750798014988334) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211051) (lf 129749620613168) (lf 7584211051) (lf 7584211051)) (node (lf 3424599) (lf 828755795293700138) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 1080971122617221136) (lf 9003002010946742485066) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1116976278524887064) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761493) (lf 1080980466318344256) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 8117233999950018412552) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 136350717468792) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007225) (lf 100066832859164) (lf 2007225) (lf 2007225)) (node (lf 1827031) (lf 105015306608690) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 8707773006888699510796) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 963886879429279828) (lf 14429905047) (lf 14429905047)) (node (lf 178127595274244) (lf 1116988376374771758) (lf 178127595274244) (lf 178127595274244)) (node (lf 15503777959) (lf 990896931314827284) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 1062939679261065252) (lf 3178801) (lf 3178801))) (node (node (lf 4362346521) (lf 1116985076229275664) (lf 4362346521) (lf 4362346521)) (node (lf 7583965263) (lf 8265069182209072152622) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 945860937456959544) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 108857020432432) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1099008059235991600) (lf 1204359)) (node (lf 160535408844834) (lf 819734305340571664) (lf 160535408844834) (lf 160535408844834)) (node (lf 133605092925651) (lf 927841584031465526) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541484) (lf 990902975072010314) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342651529) (lf 1080971123154092056) (lf 11342651529) (lf 11342651529)) (node (lf 26941189349391) (lf 819738698957897752) (lf 26941189349391) (lf 26941189349391)) (node (lf 138003542139091) (lf 8855392031758801862734) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712016057) (lf 9002956938666584981512) (lf 16712016057) (lf 16712016057))) (node (node (lf 1543675923) (lf 100066497396790) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 95665833492508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 9002758786880050085908) (lf 3260681) (lf 3260681))) (node (node (lf 6789122479188201341064) (lf 1117015863829921888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 123156577386560) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1044940127917113380) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 1098968476817162276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3408255) (lf 8707773031077955321912) (lf 106501)) (node (lf 96218610196615) (lf 7896134284241535614992) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852433491) (lf 963870384137617462) (lf 7852433491) (lf 7852433491)) (node (lf 16846315731) (lf 990907379560972370) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 117660831105052) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446929) (lf 1008889885857677336) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605909) (lf 963886876812034132) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 7453223273088327909388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1220629) (lf 119859854393402) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 8322023452) (lf 12416639145) (lf 12416639145)) (node (lf 860261) (lf 909832137485139980) (lf 860261) (lf 860261)) (node (lf 3375389) (lf 8707691946493453205524) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875768844) (lf 7600743184681767469072) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614413) (lf 1117015864165466208) (lf 614413) (lf 614413)) (node (lf 16846250187) (lf 105015708942384) (lf 16846250187) (lf 16846250187)) (node (lf 3391821) (lf 909818389563260966) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 89619861815312) (lf 990900775847329862) (lf 2617434119)) (node (lf 128104447402121) (lf 1008885489690476560) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269653364884) (lf 1008922871206674490) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1099008064269221996) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 13087604800) (lf 3154239495) (lf 3154239495)) (node (lf 1515699) (lf 8855401009271242670104) (lf 1515699) (lf 1515699)) (node (lf 123160135155924) (lf 1008923972597448790) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056431) (lf 9002812825677532119052) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 131952334995520) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 1080987063388209180) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 738671709124853780) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 1080943082922541072) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 1008901980485533742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960495) (lf 909832140035276850) (lf 7449960495) (lf 7449960495)) (node (lf 3391835) (lf 1098971775352045610) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 107212048400400) (lf 1062964968028782672) (lf 1188959098322862084)) (node (lf 11745452171) (lf 92369177804824) (lf 11745452171) (lf 11745452171)) (node (lf 2040023) (lf 1008923970718318656) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 738665111048454152) (lf 2039929) (lf 2039929))) (node (node (lf 26939175837705) (lf 819750800632234030) (lf 26939175837705) (lf 26939175837705)) (node (lf 1351829) (lf 116559507521564) (lf 1351829) (lf 1351829)) (node (lf 12986944728738600452128) (lf 120959097626716) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969217) (lf 1044912086343876620) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 1080980469741125716) (lf 31337759285257) (lf 31337759285257)) (node (lf 1468229559387799623) (lf 954863187835650102) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66528037642341) (lf 1062930883168428052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 9002812838871671652388) (lf 3309873) (lf 3309873))) (node (node (lf 6510092321) (lf 783705504295010320) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434513) (lf 8265096203806836424750) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 1062954527768805432) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309929) (lf 990902974870536240) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 127550328799280) (lf 155653)) (node (lf 1335331) (lf 8855220860888101011472) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078771728) (lf 8855401021365870575662) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926083956785) (lf 945864786217418822) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 92918464454791) (lf 878297595049787416) (lf 1062977062656868432) (lf 92918464454791)) (node (lf 15906201765) (lf 1116985076766146584) (lf 15906201765) (lf 15906201765)) (node (lf 2040021) (lf 1117012562409111616) (lf 2040021) (lf 2040021)) (node (lf 13872528070710259515448) (lf 9002812823478508863496) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907429036952849072140) (lf 927848737299611694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 136350717116444) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 860268901815189512) (lf 15101304993) (lf 15101304993)) (node (lf 141303889133792) (lf 8707854071681992327180) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10330428900450345582600) (lf 1008923977362178134) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15503843527) (lf 100066833432630) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098148) (lf 860288694903832612) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359031) (lf 8707691955289546227748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3187075) (lf 945853783786258482) (lf 1597579)) (node (lf 11342749829) (lf 1080943082922786832) (lf 11342749829) (lf 11342749829)) (node (lf 133605361377491) (lf 1116992771199598646) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 1098989372571549770) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 11275624476) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 8855256894083166552088) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407855819) (lf 963883578277150798) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 6051198665889813790732) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1116992771199516700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 860268902083624972) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 945837291111579668) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 1117024662070427760) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 963883581229940814) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 105014501179430) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 9003056033251550101540) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 13087244323) (lf 1098979471933440056) (lf 10000343173)) (node (lf 127005875364007) (lf 7896161305839299887120) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045589) (lf 9150666024534118629430) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 1062964968028889170) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946296333) (lf 131954482479132) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (node (lf 1007735) (lf 7453232280287582666764) (lf 1007735) (lf 1007735))) (node (node (lf 10182981044251920580612) (lf 136352529055802) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416524441) (lf 1117005965339246620) (lf 12416524441) (lf 12416524441)) (node (lf 958565) (lf 945832893937762316) (lf 958565) (lf 958565)) (node (lf 3522845) (lf 8707773011286746021908) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 8855121781696298680336) (lf 221199) (lf 221199)) (node (lf 7315628113) (lf 819750793585803310) (lf 7315628113) (lf 7315628113)) (node (lf 8389501035) (lf 6375997488) (lf 8389501035) (lf 8389501035)) (node (lf 3162451) (lf 9002956955159259398182) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 945866977925791818) (lf 11208302727)) (node (lf 828755251310133384) (lf 783709901133414424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16577650899) (lf 1008919572671742016) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 630578719991365640) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 117659019796566) (lf 11745239183) (lf 11745239183)) (node (lf 1466517) (lf 8855446045267516456984) (lf 1466517) (lf 1466517)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8707691942095406694412) (lf 1958079) (lf 1958079))) (node (node (lf 10268893319) (lf 13087244352) (lf 10268893319) (lf 10268893319)) (node (lf 11806208975238511067168) (lf 819750800967778350) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040927463) (lf 891817739512496148) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 765702099828031524) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 92368640884752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 954858784151830574) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 1044940128856637490) (lf 16175194319) (lf 16175194319)) (node (lf 3408225) (lf 891813885987192880) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 9518673074317735018500) (lf 3506545) (lf 1044950569250865200) (lf 9518673074317735018500)) (node (lf 417827) (lf 819734301314039824) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 1008901982364893230) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991730552880) (lf 1062958376529264710) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 92918464454789) (lf 89620398735384) (lf 9003002015344788996178) (lf 92918464454789)) (node (lf 1351821) (lf 783709902341521432) (lf 1351821) (lf 1351821)) (node (lf 16711950489) (lf 123153624596544) (lf 16711950489) (lf 16711950489)) (node (lf 16712130805) (lf 8707773004689676255240) (lf 16712130805) (lf 16712130805))) (node (node (lf 720655664502898824) (lf 1008913530592428078) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 95661806960668) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 860288693024784392) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 738671705970737172) (lf 3219847) (lf 3219847))) (node (node (lf 12416393367) (lf 117660831416406) (lf 12416393367) (lf 12416393367)) (node (lf 127008023109831) (lf 119858042454074) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257833) (lf 909817291058266148) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 8117477209723059650596) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3416479) (lf 9003001997752602951730) (lf 1089541)) (node (lf 1368103) (lf 963849490866372624) (lf 1368103) (lf 1368103)) (node (lf 8929206034056162730178) (lf 8265096208204882935862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 122610311200848) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 107214597963804) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 927825091356999704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 138004951548122) (lf 666609716033650700) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 14161191059) (lf 100066497888310) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 113254932676636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 860278797688422412) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1098959680723877908) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 136352529088632) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053955576127045770) (lf 1008922876038611028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 860288695306485802) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 91264834207782) (lf 3260741) (lf 3260741)))) (node (node (node (lf 738671712145571973) (lf 107212047613968) (lf 8560280143281303289912) (lf 738671712145571973)) (node (lf 8486322021408760414342) (lf 9150539902853831098384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295916693) (lf 116553870213178) (lf 14295916693) (lf 14295916693)) (node (lf 13724936101522781798484) (lf 1062970471157170268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79174300680324) (lf 13087244316) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920813158002606098) (lf 927825094444171288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321693) (lf 1117009264142909524) (lf 6510321693) (lf 6510321693)) (node (lf 974943) (lf 909804095509233676) (lf 974943) (lf 974943))) (node (node (lf 10268876933) (lf 113262784528448) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 116556554731548) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 1044912086343999500) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 1044916484390387732) (lf 3473695) (lf 3473695))) (node (node (lf 516111) (lf 783705503086903312) (lf 516111) (lf 516111)) (node (lf 761869) (lf 8264961095818015064110) (lf 761869) (lf 761869)) (node (lf 16175177957) (lf 120952655151152) (lf 16175177957) (lf 16175177957)) (node (lf 3342675) (lf 990885382684278826) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 1098989367538090058) (lf 11208417415)) (node (lf 1044936279962468488) (lf 963853888912588824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116164807) (lf 963886874261880896) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 6051198663690790535176) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 123158389915744) (lf 11745222791) (lf 11745222791)) (node (lf 16443138197) (lf 1080947481775046680) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 105012756471820) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 9002902897670079692812) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 963865989043896366) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 81370236452884) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 90165322580004) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 963862688898400272) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 1116988373153087534) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 891817741928415288) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 1044936275599491120) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1098999263142838320) (lf 1335429)) (node (lf 1466531) (lf 8264961079325340647440) (lf 1466531) (lf 1466531)) (node (lf 12470512453668838203410) (lf 100059853570102) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011731837160) (lf 111057050402890) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11342520453) (lf 981891931351760920) (lf 9003074078436385194076) (lf 11342520453)) (node (lf 129753781928076) (lf 8855220865286147522584) (lf 129753781928076) (lf 129753781928076)) (node (lf 104576584825608357357961242) (lf 7896161339924160348238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 1062924286098538504) (lf 16712114409) (lf 16712114409))) (node (node (lf 87970662170760) (lf 1116999921649516590) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957927) (lf 1008901980485435420) (lf 101717107957927) (lf 101717107957927)) (node (lf 13060808272824844976162) (lf 74773166686216) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3178761) (lf 9002749779680795328532) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 119859854671962) (lf 101715631349897) (lf 101715631349897)) (node (lf 15637995657) (lf 113260972589120) (lf 15637995657) (lf 15637995657)) (node (lf 136904835899561) (lf 945846088077295652) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 990882084149657636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 3539325) (lf 8117459206319666413624) (lf 73733)) (node (lf 10847144907794593103878) (lf 1116971880478670864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 8043744286519220420662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 129749620613200) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 113260637044764) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 954846689523925016) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510321755) (lf 8265105231896812109908) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227619436) (lf 9002677717688710758412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 113260637044794) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 123151745286172) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 860288693293219852) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 7748461254658811691028) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875818004) (lf 6715299469142098378768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436432397) (lf 117659019477078) (lf 5436432397) (lf 5436432397)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 8707691956389057855526) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 909835981749305414) (lf 2617319431)) (node (lf 128104447402149) (lf 963849493416689680) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832803989) (lf 136347495432250) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 1062977068226936936) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301739535) (lf 11275624506) (lf 5301739535) (lf 5301739535)) (node (lf 16308920467) (lf 9150539907251877609496) (lf 16308920467) (lf 16308920467)) (node (lf 68725718556701) (lf 981902374833176662) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 1062926485121531916) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 119859854393408) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 117656066375708) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1098983321835044876) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 9002956945263654748180) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 954842291477118992) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 95661807058990) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 134153237332016) (lf 7584211047) (lf 7584211047)) (node (lf 3473751) (lf 909820588586516522) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 8707908148962381332554) (lf 1122313)) (node (lf 58827831894059) (lf 83571205439512) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430150809) (lf 1117009263874179136) (lf 14430150809) (lf 14430150809)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 136352529449080) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 11274764316) (lf 12416491669) (lf 12416491669)) (node (lf 1827023) (lf 105015709261880) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 9002920912068589207564) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 981901280086278228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 95668786921518) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 990873288258060308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 1098968476816900132) (lf 3211569) (lf 3211569))) (node (node (lf 6509830169) (lf 92368641425424) (lf 6509830169) (lf 6509830169)) (node (lf 5436465169) (lf 9150512897748741242926) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 990896933730746424) (lf 1974385) (lf 1974385)) (node (lf 3342691) (lf 1062958370958917680) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 828760193340211250) (lf 1335431)) (node (lf 1315106069256880132) (lf 79169132642320) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 118211795902611) (lf 954863182198341686) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541480) (lf 1004423676739420234) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6198790635083801870468) (lf 1116982327987077144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060971) (lf 819738699360550936) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439131) (lf 954876379022393422) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 8707854069482969071624) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812111379) (lf 107214598045750) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 100059853537308) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 1044909887320743944) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 8707628896098669903892) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 6107553867) (lf 131952670539840) (lf 6107553867) (lf 6107553867)) (node (lf 16175145129) (lf 1044925280483532836) (lf 16175145129) (lf 16175145129)) (node (lf 3408193) (lf 8707809048879858073636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 945857082321141816) (lf 2483200005)) (node (lf 127005338443943) (lf 8265069165716397735952) (lf 127005338443943) (lf 127005338443943)) (node (lf 5704933397) (lf 8265123229802647207990) (lf 5704933397) (lf 5704933397)) (node (lf 16846315699) (lf 990907373118521426) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 119859854393372) (lf 13624500363) (lf 13624500363)) (node (lf 1369129474381430800) (lf 1080947480969347096) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 51133398294557) (lf 8265123246295321624660) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 738667310071709708) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 123156241842234) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639129) (lf 954876376337989660) (lf 12416639129) (lf 12416639129)) (node (lf 7047258149) (lf 909804096918732812) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 9002839851673342902292) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 7822104113566684741648) (lf 270363) (lf 270363)) (node (lf 7315480589) (lf 123156577615968) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 111063492804656) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 8707773021182350671910) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 107212047859728) (lf 1062958370958999622) (lf 4764917767)) (node (lf 101716168319113) (lf 9150666003643397701648) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 1080980466318344250) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1099008059235991647) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 113260973285454) (lf 5301723143) (lf 5301723143)) (node (lf 12416606373) (lf 9150548914451132366872) (lf 12416606373) (lf 12416606373)) (node (lf 123160135155924) (lf 9150666042126304673878) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056383) (lf 7453313345080875483148) (lf 2056383) (lf 2056383))) (node (node (lf 5838675991) (lf 131954482479168) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1117015860944044060) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 860280997248581652) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 1116971880478375952) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 1080959575597203502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 97862910869554) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 9003074050948594499626) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188963496369373188) (lf 107212584484888) (lf 1098993765584617552) (lf 1188963496369373188)) (node (lf 15772016811) (lf 927833892416241688) (lf 15772016811) (lf 15772016811)) (node (lf 1761433) (lf 1080981565829988416) (lf 1761433) (lf 1761433)) (node (lf 66528440295481) (lf 828737101985349640) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361882121) (lf 95668450836526) (lf 44531361882121) (lf 44531361882121)) (node (lf 2007205) (lf 117659019165724) (lf 2007205) (lf 2007205)) (node (lf 12987084341976450695200) (lf 127556167467103) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657838145) (lf 1062926485121794060) (lf 8657838145) (lf 8657838145))) (node (node (lf 84626873552489231146975240) (lf 1080980471888609364) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1468220762757849094) (lf 963870387090407478) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13282196226605860044900) (lf 1098983322371915796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 7305739405685070168100) (lf 3162419) (lf 3162419))) (node (node (lf 10805780625) (lf 7600842263873569800208) (lf 10805780625) (lf 10805780625)) (node (lf 7584096337) (lf 8855392014166615818286) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 1062950674377728056) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342697) (lf 1062960569982206000) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 129749620490288) (lf 90119)) (node (lf 303139) (lf 9150368766067990708240) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 963865986091106350) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 990900776048754758) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731907719) (lf 819744752580083736) (lf 1099005860212703312) (lf 9731907719)) (node (lf 1400973) (lf 92369178296344) (lf 1400973) (lf 1400973)) (node (lf 1745049) (lf 119855089664064) (lf 1745049) (lf 1745049)) (node (lf 13872496543863466164280) (lf 828737103596027912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 82209907429036952849072136) (lf 954858784151683107) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 11275304988) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 860277697908342792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 9003001976861882023948) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 1080981571400237142) (lf 10268893333) (lf 10268893333)) (node (lf 13893165191) (lf 11274813498) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 891817740586237988) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 9002839860469435924516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3219847) (lf 990889780731052082) (lf 1335443)) (node (lf 15369314469) (lf 1116971880478621712) (lf 15369314469) (lf 15369314469)) (node (lf 120410953375891) (lf 100063880151094) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 115461539381328) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 13087604764) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 9150404799263056248856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410684874907) (lf 8855446074954330406990) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 666609713886167052) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 100063880069148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 666609717040283660) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 990873288056373268) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 131952335093872) (lf 14698111123) (lf 14698111123)) (node (lf 120410416439435) (lf 1008919577503727694) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1062954526560845862) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 9003074047650059616292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 734170311808974864) (lf 8560235107285029503032) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 8043735258429244735504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7852433429) (lf 1080963974449463350) (lf 7852433429) (lf 7852433429)) (node (lf 66528306159701) (lf 1098993770618060882) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946263557) (lf 136350381572124) (lf 1946263557) (lf 1946263557)) (node (lf 32439284424723) (lf 8265069170114444247064) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 1008922873085821012) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 747674509326467084) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046450943836164) (lf 10939760698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622825) (lf 1008922871206674460) (lf 16711622825) (lf 16711622825)) (node (lf 7852564517) (lf 990868890211549196) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 9150269686876188377104) (lf 778267) (lf 778267)) (node (lf 6241787917) (lf 819750793988456494) (lf 6241787917) (lf 6241787917)) (node (lf 8389533805) (lf 115461539381296) (lf 8389533805) (lf 8389533805)) (node (lf 3195219) (lf 8707854085975643488294) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 954852740864573456) (lf 990902974870585418) (lf 13355786375)) (node (lf 1044936279962468516) (lf 819738698689249304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430134423) (lf 1080977167783411776) (lf 14430134423) (lf 14430134423)) (node (lf 16712130803) (lf 8117197971152999383048) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 117660831776854) (lf 13892722831) (lf 13892722831)) (node (lf 2007219) (lf 9150593950447406153752) (lf 2007219) (lf 2007219)) (node (lf 794719) (lf 1080987064193646688) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 9002839847275296391180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 954876383787122766) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705568800) (lf 95668786380846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 909832138022010900) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 801730896981262372) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 92368640933904) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 963865983540789294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 1062954527366152242) (lf 16175194287) (lf 16175194287)) (node (lf 3440993) (lf 101160438923312) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1062964968028782640) (lf 1106053)) (node (lf 1351843) (lf 7600878292670588829712) (lf 1351843) (lf 1351843)) (node (lf 63227757748243) (lf 9150666020136072118318) (lf 63227757748243) (lf 63227757748243)) (node (lf 111225898279994892218925104) (lf 1062958370959122502) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731907717) (lf 107212584779800) (lf 9003056058540317540434) (lf 9731907717)) (node (lf 1941669) (lf 7600842268271616311320) (lf 1941669) (lf 1941669)) (node (lf 2039961) (lf 1117024657037197376) (lf 2039961) (lf 2039961)) (node (lf 16712130793) (lf 945830694042075144) (lf 16712130793) (lf 16712130793))) (node (node (lf 720655664502898824) (lf 1080959579020197934) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258023) (lf 927837185984806940) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 891817738707189768) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 738671708118220820) (lf 3285391) (lf 3285391))) (node (node (lf 10805780629) (lf 1008926174237950042) (lf 10805780629) (lf 10805780629)) (node (lf 8486466157489704943750) (lf 123156577386554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 105014366961700) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 8560199067492894195748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3441021) (lf 9003056040948131495986) (lf 872488965)) (node (lf 56628540137479) (lf 981863889644290064) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043744303020015894674) (lf 8855392018564662329398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 127556167467088) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 13086703644) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 1008889885857628184) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 1080977168588996686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 7748299120674179547148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 107214598537270) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 116553870213148) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7748434233061047418900) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 684626310076760080) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173196812426) (lf 1080980470076670036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 945860936517435434) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 9002812839971183280166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 92369916657680) (lf 8707854095871248138296) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954842294161932304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206611) (lf 119852807749690) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 1062970465587028060) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 95668787241006) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 7896161310237346398232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 8265123247394833252438) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 76971183046668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295441557) (lf 116553870213155) (lf 14295441557) (lf 14295441557)) (node (lf 11585104751532957909018) (lf 1008923970718318620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241445) (lf 1062954524816015372) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1062930883168305172) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614215221262) (lf 79168729743376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 892941) (lf 8855256906177794457646) (lf 892941) (lf 892941)) (node (lf 131957302051044) (lf 127556167467056) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359063) (lf 801734197529428010) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 1008913528579162128) (lf 9002956974950468698186) (lf 13355901063)) (node (lf 1044936279962452104) (lf 1008889885857382424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9076798001593970114710) (lf 981901273039798336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 666607517010395144) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 131952670957680) (lf 13892706439) (lf 13892706439)) (node (lf 1515685) (lf 1116976278794076184) (lf 1515685) (lf 1515685)) (node (lf 1843423) (lf 105013293342740) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 909804095912099852) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 113260637421646) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 1008901985317683246) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 945860935041040404) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 990882084149395492) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 1008898685172187152) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 95665833639982) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 105015709139000) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 1062950674377408560) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1062977062656868400) (lf 1597573)) (node (lf 1351717) (lf 8855256889685120040976) (lf 1351717) (lf 1351717)) (node (lf 12470512453668972421138) (lf 954863182198292534) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1153054011731837160) (lf 122609103142986) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268844169) (lf 1008895936929988632) (lf 9003074085033454960744) (lf 10268844169)) (node (lf 1433647) (lf 9150368770466037219352) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 8043735292514105196622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 1098953083654373384) (lf 16712114361) (lf 16712114361))) (node (node (lf 87970662154376) (lf 95668451377198) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107957911) (lf 1080959575597105180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 945860934235734024) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 7748380189865518874644) (lf 3211529) (lf 3211529))) (node (node (lf 10805780617) (lf 1080987066810892384) (lf 10805780617) (lf 10805780617)) (node (lf 1908873) (lf 116559507521600) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 990896932388569124) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 1044925280483409956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 909828285167910968) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 79173159223312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 129757338239056) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 113262784528412) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 963853888912883736) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057755) (lf 8855401042256591503444) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 738667307924226060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 113262784528442) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 131948912050204) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 891817738975625228) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 8117396136133673811988) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 684626312090026000) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 761931) (lf 1008926174573494362) (lf 761931) (lf 761931)) (node (lf 16040943819) (lf 1098983323848310826) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 891803991053746214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 8707773038774536716358) (lf 4764803079)) (node (lf 101716168335497) (lf 8855446040869469945872) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443416725) (lf 8322023482) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 1062977062656868447) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154239499) (lf 13087604794) (lf 3154239499) (lf 3154239499)) (node (lf 133602945163411) (lf 8043744270026546003992) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369885) (lf 8855446079352376918102) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 1098955282677366796) (lf 2105535) (lf 2105535))) (node (node (lf 1677910035) (lf 123156241842240) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 1008926169741606940) (lf 516155) (lf 516155)) (node (lf 1099008067021611172) (lf 1098955282677751820) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227941) (lf 8707854076080038838292) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 963849490866077712) (lf 1564833) (lf 1564833)) (node (lf 44535523139655) (lf 954858784151781422) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 860288695843356722) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 990885382684540970) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271623) (lf 1116999919636250640) (lf 9003074068540780544074) (lf 13745036271623)) (node (lf 10994736881380318601250) (lf 783718704340123672) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843415) (lf 116556554731584) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 738665108900970504) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854093) (lf 11275624572) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443187365) (lf 11274813468) (lf 16443187365) (lf 16443187365)) (node (lf 1843297) (lf 111063492976714) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 945832893065330700) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 1008922875703066708) (lf 1253401) (lf 1253401)) (node (lf 56630687948871) (lf 100066832891958) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 7453286336677250744356) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 6715398548333900709904) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192783) (lf 927837189072076846) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 990893079467360312) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178857) (lf 1098987168514752560) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 7748524321546269409330) (lf 1597575)) (node (lf 1315106069256880132) (lf 927820693310488592) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361361107) (lf 981884780365217846) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663525096) (lf 1044946171204460618) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1138699) (lf 1116999920173121560) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 7600878297068635340824) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003542139083) (lf 8265105228598277226574) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 954863182198259740) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 828743699055116308) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 123156242071648) (lf 3959660571) (lf 3959660571)) (node (lf 7181295691) (lf 136350717116480) (lf 7181295691) (lf 7181295691)) (node (lf 16712016041) (lf 1062954526426628132) (lf 16712016041) (lf 16712016041)) (node (lf 3440961) (lf 9002956954059747770404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3506559) (lf 990893079265935416) (lf 172037)) (node (lf 100616656707719) (lf 8855364976076177129488) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158293) (lf 8855419040162426601526) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1044950575089516626) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 123156241842204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154990) (lf 1116976278525181976) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8389369947) (lf 8855419056655101018196) (lf 8389369947) (lf 8389369947)) (node (lf 1056879) (lf 8117306059743079727116) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074131) (lf 123158389325882) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622839) (lf 963883575726948380) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 76972189941772) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 891794095449096212) (lf 3440925) (lf 3440925))) (node (node (lf 270359) (lf 7895891089861657165840) (lf 270359) (lf 270359)) (node (lf 761937) (lf 1117024660258488432) (lf 761937) (lf 761937)) (node (lf 9224444023324234301610) (lf 111057050353712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 990883183661285414) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 89619861864464) (lf 1098987168514834502) (lf 4765048839)) (node (lf 128105521160357) (lf 1080943083728535568) (lf 128105521160357) (lf 128105521160357)) (node (lf 12618104422856248672278) (lf 1008923970718318650) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 113262785265742) (lf 5301985295) (lf 5301985295)) (node (lf 12416606357) (lf 963853891463200792) (lf 12416606357) (lf 12416606357)) (node (lf 15034196186) (lf 1117010363654537302) (lf 15034196186) (lf 15034196186)) (node (lf 2023663) (lf 828739302619283468) (lf 2023663) (lf 2023663))) (node (node (lf 5838659603) (lf 136350381572160) (lf 5838659603) (lf 5838659603)) (node (lf 1564847) (lf 123153624596508) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 105013292957716) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 9003074038853966594068) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 79173158928400) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 1116988373153038382) (lf 131405532717255) (lf 131405532717255)) (node (lf 110620845065368920025317422) (lf 945860937054306354) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3490139) (lf 828760191729549360) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188963496839159814) (lf 92369916723224) (lf 1044956066809086032) (lf 1188963496839159814)) (node (lf 1053937981793255562) (lf 954855490180513816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843413) (lf 1117010363385823296) (lf 1843413) (lf 1843413)) (node (lf 66528306077753) (lf 74772159791112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398541) (lf 95668450885678) (lf 44533509398541) (lf 44533509398541)) (node (lf 2007189) (lf 119858042454044) (lf 2007189) (lf 2007189)) (node (lf 106390194929471084095471648) (lf 129755190755423) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 1098955282677628940) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330320810210796666888) (lf 1117009268907638868) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1468229558850871302) (lf 1008906383364194358) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621357445551800420) (lf 860280998322323492) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195187) (lf 828752496758816804) (lf 3195187) (lf 3195187))) (node (node (lf 15100813465) (lf 7822203192758487072784) (lf 15100813465) (lf 15100813465)) (node (lf 6510223377) (lf 9150539919346505515054) (lf 6510223377) (lf 6510223377)) (node (lf 70926084186161) (lf 1098983324787834936) (lf 70926084186161) (lf 70926084186161)) (node (lf 3244397) (lf 1098989367538040880) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 134148203872304) (lf 155655)) (node (lf 319523) (lf 783705508321542160) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 8855446057362144362542) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225344864161882050265136) (lf 1044943978019749958) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11342520455) (lf 878301993096364056) (lf 1099008059235991632) (lf 11342520455)) (node (lf 1941675) (lf 6715398552731947221016) (lf 1941675) (lf 1941675)) (node (lf 2040033) (lf 1080987063388209216) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259417144) (lf 8707691939896383438856) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 79724190736521) (lf 954858789453594670) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 819750793317302300) (lf 31339772796951) (lf 31339772796951)) (node (lf 843877) (lf 738665112055087112) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 1117010368419266646) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503909063) (lf 113260972589114) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 891802892548751396) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 909817290051633188) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1098976173398556722) (lf 1597587)) (node (lf 1351813) (lf 927820693310537744) (lf 1351813) (lf 1351813)) (node (lf 133605092909203) (lf 8265069186607118663734) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896979) (lf 115455096930384) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033385995) (lf 95668450738204) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 819738703387082776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029675210) (lf 9150593980134220103758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 1080971125167358006) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 4295442460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 860277698176778252) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 1044916484390125588) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 131954482577520) (lf 14698111115) (lf 14698111115)) (node (lf 1053962173398212802) (lf 1080977171541786702) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960491) (lf 105014769352746) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 828753594659766310) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 8707809059874974351416) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832804051) (lf 1116992771468492854) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 1044956072647655516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940491) (lf 136352529055772) (lf 9731940491) (lf 9731940491)) (node (lf 63225878470707) (lf 8855364980474223640600) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 9150666041026793046100) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 8707610877302113878028) (lf 1007711) (lf 1007711))) (node (node (lf 10268876947) (lf 13087244346) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 1080980466318344220) (lf 16711622809) (lf 16711622809)) (node (lf 827429) (lf 1004423672578670604) (lf 827429) (lf 827429)) (node (lf 3408159) (lf 945837291111841812) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 684626316519211024) (lf 188431) (lf 188431)) (node (lf 7315529741) (lf 7822239238048180518958) (lf 7315529741) (lf 7315529741)) (node (lf 13429788193594314408036) (lf 115455096930352) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 9003074048749571244070) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 1044946171204337738) (lf 11208351879)) (node (lf 1044928033423917192) (lf 83567178907672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16577650887) (lf 1117005965339246656) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 119859855032410) (lf 11745222795) (lf 11745222795)) (node (lf 12013838485) (lf 1008889887736987672) (lf 12013838485) (lf 12013838485)) (node (lf 778331) (lf 1117015861212676192) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 7453376395475658784780) (lf 2105473) (lf 2105473))) (node (node (lf 14429659287) (lf 1008919579315667022) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705503264) (lf 95668786429998) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 828752495148138532) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 927833891879370768) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 1008901980485582894) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 1062947375842844722) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 945857082320945200) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1098993765584617520) (lf 1138821)) (node (lf 1368227) (lf 7822239221555506102288) (lf 1368227) (lf 1368227)) (node (lf 12470512453668972429395) (lf 1080959576402952238) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507192107241) (lf 1098987173548294214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 92919001325701) (lf 927848735823216664) (lf 9003074072938827055186) (lf 92919001325701)) (node (lf 15906152589) (lf 7822203197156533583896) (lf 15906152589) (lf 15906152589)) (node (lf 1117015867253227672) (lf 131949717749824) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303956283625) (lf 990866690986868744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 79724123619464) (lf 1080971124630487086) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 954858784151683100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7748371182666264117268) (lf 3293443) (lf 3293443))) (node (node (lf 10268876937) (lf 1008926176385433690) (lf 10268876937) (lf 10268876937)) (node (lf 1908935) (lf 131952670539834) (lf 1908935) (lf 1908935)) (node (lf 132506789388457) (lf 90166329475108) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 8707773020082839044132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 9003074055346641010738) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1008885487811166224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8929188018558074372242) (lf 9150539923744552026166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 127550328922192) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 10939269148) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1116976278525132824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 1117005965608026190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 8117234002149041668108) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 10939269178) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 117653516058652) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 105012756086796) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 9002812830075578630164) (lf 3326229) (lf 3326229))) (node (node (lf 10477894764999764770828) (lf 756688309945827344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634058124478159274122) (lf 1117009267095699540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 990896932791222314) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 7305739406784581795878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 107213659176976) (lf 9003002001051137835064) (lf 1006706695)) (node (lf 101716168335525) (lf 8265105194513416765456) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330785941) (lf 123151745286202) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662549) (lf 1062972122370768988) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973579) (lf 107214062026798) (lf 1140973579) (lf 1140973579)) (node (lf 12282388627) (lf 8043735262827291246616) (lf 12282388627) (lf 12282388627)) (node (lf 8389369941) (lf 8855419057754612645974) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 990868890009862156) (lf 2105595) (lf 2105595))) (node (node (lf 14295408773) (lf 116561319460928) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 1080981565829988380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443613413) (lf 1062926485121916940) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 1098959680724140052) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 79169132396560) (lf 1319067) (lf 1319067)) (node (lf 7315628045) (lf 9150404811357684154414) (lf 7315628045) (lf 7315628045)) (node (lf 1957999) (lf 129755190755376) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 7453313361573549899818) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 8707854105766852788298) (lf 13356032135)) (node (lf 1400875) (lf 1080947480969052184) (lf 1400875) (lf 1400875)) (node (lf 15101255893) (lf 1008922871206674496) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 7748299118475156291592) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 131954482937968) (lf 13892968591) (lf 13892968591)) (node (lf 1515669) (lf 95668786282524) (lf 1515669) (lf 1515669)) (node (lf 1827035) (lf 105014367084580) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 113262784905294) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1080959579355742254) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 1044925280483147812) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 1080956279210246160) (lf 2214797329) (lf 2214797329)) (node (lf 6510223439) (lf 7822347324439237607470) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 101161445752888) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 1098979471933243440) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1099005860212703280) (lf 1138823)) (node (lf 160531180961796) (lf 9150404794865009737744) (lf 160531180961796) (lf 160531180961796)) (node (lf 120410953392339) (lf 1116992771199549494) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507124990184) (lf 945866978798223434) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11342585993) (lf 1008913529116033048) (lf 11342585993) (lf 11342585993)) (node (lf 26941189349415) (lf 783709906368053272) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 8265096221399022469198) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 8707809033486695284744) (lf 17249018089) (lf 17249018089))) (node (node (lf 1204243) (lf 107214061666350) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 1116988373152940060) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 990896930509520904) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 8707610881700160389140) (lf 3227913) (lf 3227913))) (node (node (lf 12416393353) (lf 1080987068958376032) (lf 12416393353) (lf 12416393353)) (node (lf 15570878600) (lf 117659019165760) (lf 15570878600) (lf 15570878600)) (node (lf 16712081641) (lf 990882084351082532) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 1062939679261327396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8117477220718175928376) (lf 2483134469)) (node (lf 100617059377319) (lf 7822347307946563190800) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241820755) (lf 8855401025763917086774) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 134148203995216) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 116561319460892) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 981868287690801176) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555816989) (lf 9150548947436481200212) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 6789140486433576091660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7748434236364146507923) (lf 116561319460922) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262908952) (lf 136347495432220) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7852597349) (lf 891789698409218060) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8560117993903508357140) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 684626312492679184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 893003) (lf 1080987067146436704) (lf 893003) (lf 893003)) (node (lf 16040943787) (lf 105015306240048) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 8707755006783841157158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 878301992559493136) (lf 945864778902536262) (lf 2617368583)) (node (lf 128105521160359) (lf 9150593946049359642640) (lf 128105521160359) (lf 128105521160359)) (node (lf 134705007206549) (lf 1117005965339246650) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 1099005865245966440) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301723147) (lf 11275624512) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 8265105198911463276568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890978005) (lf 9150593984532266614870) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 801717704855011340) (lf 2056439) (lf 2056439))) (node (node (lf 1677910023) (lf 123158389325888) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 119855089664028) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 860277698713649172) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9003001981259928535060) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1008885487810871312) (lf 1269911) (lf 1269911)) (node (lf 61028331806791) (lf 963865983540740142) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 891817741525762098) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1062942977796210730) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 89619862355984) (lf 1044950569250865232) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 819747501359153176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711950551) (lf 981902372551442496) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 6789140484234552836104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175854089) (lf 13087604860) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443187349) (lf 113260972589084) (lf 16443187349) (lf 16443187349)) (node (lf 12987084341976450695248) (lf 115461539487826) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969249) (lf 990868890010124300) (lf 8657969249) (lf 8657969249))) (node (node (lf 13745439023113) (lf 1008922877850550356) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834057990151) (lf 100066832941110) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 1062954525352886292) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 801730898994544676) (lf 3260721) (lf 3260721))) (node (node (lf 6509830161) (lf 783705503892357136) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 7896161322331974303790) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 1044940129259290680) (lf 62129856913457) (lf 62129856913457)) (node (lf 3211625) (lf 111056043720752) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 9002902918560800620594) (lf 1204363)) (node (lf 1315106069256880132) (lf 981863889644240912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410819158163) (lf 1008906378532094006) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 1062960575552520266) (lf 1990771) (lf 1990771))) (node (node (lf 1812045835) (lf 89620399226904) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 7822239225953552613400) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 8855401038958056620110) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 8707908112678497615880) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 954863187500105782) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 963870381587218460) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 123158389555296) (lf 6107144219) (lf 6107144219)) (node (lf 5302214667) (lf 11275305024) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063144) (lf 1062939679261450276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 8707854084876131860516) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3539327) (lf 1044936275599687736) (lf 303109)) (node (lf 127005875314855) (lf 9150512881256066826256) (lf 127005875314855) (lf 127005875314855)) (node (lf 7852499029) (lf 8855446061760190873654) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 123158389325852) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497424) (lf 83571205734424) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6241869853) (lf 9150566961834990714964) (lf 6241869853) (lf 6241869853)) (node (lf 1056863) (lf 8707601870102859120652) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496389) (lf 131952334995514) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107875993) (lf 1008919572671741980) (lf 101717107875993) (lf 101717107875993)) (node (lf 893029) (lf 122604942393356) (lf 893029) (lf 893029)) (node (lf 3473693) (lf 8707754996888236507156) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 8043465042451602014224) (lf 778273) (lf 778273)) (node (lf 893009) (lf 131952670638192) (lf 893009) (lf 893009)) (node (lf 1941613) (lf 5369225264) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 1044926379995037734) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 107212047908880) (lf 8707854103567829532742) (lf 9597689991)) (node (lf 128104447385737) (lf 1116971880747565072) (lf 128104447385737) (lf 128104447385737)) (node (lf 12618104422856248573974) (lf 1117024657037197370) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896951) (lf 6051162634893771505672) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956875) (lf 116559508168788) (lf 9731956875) (lf 9731956875)) (node (lf 16443187379) (lf 8265123213309972791320) (lf 16443187379) (lf 16443187379)) (node (lf 14832845012) (lf 9150593986731289870426) (lf 14832845012) (lf 14832845012)) (node (lf 2023615) (lf 8117396131735627300876) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 35737953509409) (lf 1117024657037197340) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449927719) (lf 860285395295158292) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 747687701318516772) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 783718703803252752) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 95665833590830) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 990896933328093234) (lf 16175194347) (lf 16175194347)) (node (lf 3318163) (lf 97861903990832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496839159812) (lf 107213659242520) (lf 1062970465587003472) (lf 1188963496839159812)) (node (lf 1400997) (lf 1008898685709058072) (lf 1400997) (lf 1400997)) (node (lf 16711950549) (lf 117656066375744) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515496) (lf 990866690986606600) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44533509398537) (lf 107214061174830) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443023509) (lf 123156577386524) (lf 16443023509) (lf 16443023509)) (node (lf 12987084341976450596896) (lf 860264503768612872) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 8117513225325939146764) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330428900450345598996) (lf 116561319788628) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1468229559387742214) (lf 1080963977402253366) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621361843598311524) (lf 105014366699556) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309875) (lf 8117396144929766834212) (lf 3309875) (lf 3309875))) (node (node (lf 15100813457) (lf 7895990169053459496976) (lf 15100813457) (lf 15100813457)) (node (lf 7583965201) (lf 954858786836348974) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 108864469598278) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211631) (lf 115454224498736) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p32868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144e41185128e0b208c38247c390461f0a366c83f0d991ffe41c86cc8fe720f436647f190761b323f7c8350d9917763ff85dc8a271fbc289474f8fe6144a3a6c7f10a2507363a681cc8e971d2c0e647498e9e07323a2c74903991c3e3a281cc80171c3c00547098e12002a382c70500150d361aa834c869f0d541a7449389ce124a22ec4e908b9117e274845e87b713ac1ed517589ca13ea27bc4e509ed13e627284f8a29707e48ba514784a2451a89dc20f2275450e108914aa2430dbc8a1511183ee4482877c6fb21dd441e1b69110a1fb0db487e50fb86da441a865c4ef21f513c61ae90ca855b0d7415643ed89e60fb2253c4ef094d0ebe1b683ae87530db41d443a786da0e9a1f3c4f307cd0f9627983e487d713cc1f5432586b60c92194c35b06510cae1ad832a88570dbc215424b841e092a123c20f048d0936107824c88670dbc219442d86de10b2122c20f048911b6278846c86470d6c191432786b60c9a16bc21305ad09f6108827c871b0dac1c643ab86da0eaa1d6c36d075910c61b78430895f13bc25744ab89de12aa254c4ef095112b627784ac8a0b13b4282517b86d645ea89cc36f2271437e1ad90de8633083c18c518f8bca186a8c6c11300ce09228c5c17f23131f9439ac81d0e690abe122824b0ada0aba8c3c2ab01d6038c04d47478e8e07328c2c4c52299460e01e83708fab1fac3ea4785903a1e128c0c1fb022545fe324881386e21eb44094f19823a451278acf151e3145f63968812a2f701bc2b8838ca2f303ac0738028a2ef148c00e8248a2eb139437d84faa2e71bec263814122b244348b7442f86de10ba78ac439088a3c528b8c4c7229945be0f5916d833a06ca8b5c1a701be078a8b4c6f3098e45648b3c1ed0fda06cc3a1c7a50e8545360fc914ca2cb068c35284070925458e0fd819889ff139427f51618bc2177c298515f86b60594191515d89ca1bcc27d867f22b71f9440dc81d1035456627281ed098e13ea53bd15914f20cc453b5159866a0ccc5bb48d990fe0cd446c51578ad2167a779c3b7079a3bca8aac1150f4d454e7ab843b2115451601e81430e5e0dc2217c63d085d3f0e8a28a829e333c6421d8fc2a01f3cac21d900e885f04d4217515189a2130c5ad514f818627128a6c4e50df613ec8788366a2970db42dd8530a293073c0eb8198a28f0114031809a8edb1694050851304ee1fcc3cb876ca28b2e741978b80a28704ac2185141802a007404d513f8086054489ec019013544ee031824aa27313bc278842aa26f15bc2b686e48597082c1655135856e2faa899c36f025610ba898c36f085d3bae2ad80550afe01ec3fc871b8fbe1c6a1eaceeb1de60f5477e47b1841e15a4123476f8f621dba897c0d105490ac61ae82b0a25b14e42bf512b855a17b62f685e90a61449e893912b076e3c0a895c3b5224d44a629c8370a24f3bc41e48eee9cc3398473d80fb1d91398607e80ff1cc11eb63ef87aca24b43540a1472d8fbe1cb2397c7af0f2e1cba355c51f0a421aaa858c5712161448e3778364a243139437b840109f9447e3b38750a23b07fc885477b815209da08ac8230ef5043e08a81d3021d446e072810ca23314fc2a19086861f0d5c18751178e2a1ea2877c35321dd44561b5806901de0e327e6c20904163f32889c02902c60b54193511181620ea2887c8370edd44363f1873b90561cea885c0e3022544262da85f08493083c124510781620eaa858c20f2161441680283b71fed440e88183b9076e3bea881d069079a3bb2880c5b907560e9c01086a70a613a2674983b71d1143fe0cf849487d313cc07783e8a1fb02c41d650fb8d4e107425550f99d260f3473150f787920f2c77d50f59dee0f3483f50f381c6043a878c7a10fd31fac3f450ef83f20da2876c047024e00a2875c445023a0512874c56100ba0dfa873c21b21cb01e4871c7530e2b209438a50e18bca186210ec2050ea208723fec8150ff91c3638688110c95437e33a8171064d4376308860f0dc9436e21e811f0289087e2a2821ea1b307b40e684fb0e8a20dc3f050d7828a43563ab872b90021caa869c15b0cb643460c08687219f1cdc3f5881ea19b178c30c50cb8bca0ac2864c35702b2197418886870f0620dc40b50c78d1a1a5c372461d86da431a18cc56904ae0c64035824a8c2f185c369861ca18f16ec05d83aa824f049c09281e2a18b1dec411880e87d317bc1f450c386ba0aba860c16506760662401c4f307d11d9617c8f208e231c443b247b1906e200a383c7070f6142fe3d888230fe91d9e41187668f8f1c343e350bd80021fde2ad837c8f6715fc385c70b0fed1df638587b28ebf1d7c412877c85570d7415547698ebe20943b4475d90461d7285dc55d0afd42e63f3872190121c8285bc16b02de00a20b1c16d02d200a20b0c16302c200a285ac0d105660412859c6190a92186a858c06f049542be0e581c30d460d3c35b90ad8f1a20dc413436786a60d9a855c083011600a2828c6010bfe4142854c3c91d1d429e1dc83cd20714296107801d0a46093210dc2050435428e84f895b10be0adc47f509fa13e243c1598870a1430ad415c89f6a13f0ad415c8852a13b019c03581e2a1370ad415c8a049cbb426c72e802d00623a8a72ed09b1cd600dc72e509b805e00d401d8e5ea13314bc2968087012600a284bc1f906c9) (ReplayFast.packedGroup 6 0x2d2a95bc6f3243b07cc90e4b5b994e338c6738cdf0f2e2d6a95ad2b514ae0fbc51f52b587fa0fcc653525781da178c92b52b394660fdc63352b187e2329a953d2a719c54abe9578ce314b60fdc65552afa55e10041fc8ca6a55f295c1fa8a3ea55b17bc07783eaa4ff057c93f52ab8f1e1e6a8dbc1f9236d4aa63c6834ea54f0fbc655524fa49e295c1fd8a5aa49f0ff41ff8ce2a16b13542e286eb03da0fec91690b5239945960f486eb0186493a3a5c0c303d20ff491690b9020506be0758241056105ee3a5810281ef13940ad916509fd03d60ce835503d203dc0d780f501f21d1439a817a81ef1cf439c87350e1e03dc0bd52a580a608d2940c5ef25014a8e0ee832aa54311f45d7529f83da0fec916529d8d421ada94dc2b70c1147a68f481b8a5331a8c0ce834d252f49cc0d95295899213545ad529381864792948c16906454a3e3de87e6a51b056c0e6528b898a07cc944d17523261ad2366c7890d994a1e06980d117e5473637691cca50b45e4158528386de0db4254528181de0ac293fc663061d49f60d281e2a33f467c082527b8d9e1b4c256927983b2200a93bc6d10da649a293ad1e3036949ce3a08792a3cb067435191e5036942d63f386c5216949c68f186b4a4df09e4861526d86aa1e34387834d02a60b0c1934493833e124a935c1d90959499e11b82ad05561b749335269846e0ac4933c1dd0651466e077919aa4cb01cc115857504d50a2614490e0a3cf056c8f35263872a186a930c5bf244d497e8c99174a34f0764089418383ce05040c191a7036149160f68141248a456292ec73b036946c60fc91b0a4b7037c08852598fa21f92919d23307b1495e1c283eaa4ab0d9c929c1b524a31d043d05215a42a0dc2927c5c5225149363809208a4971f343f084fea49304e40bf524784de48aa3a5c7210e9549168c48182a4871bbc8f752419d9e0ed4765523f873648f62ed83d88c6f18dc372523b843644b491cc70b0ea548de1e583b91ff144a606885d7225148d63778366a467467c081523183d247e4916522f8e421f9c27c522d899a1bb427e522b833a1a8c1a7522983f21bec27f52278dde48961b392238d6e4886408879aa43f16fc8ef521d89fe46240c0521b80e608ac1335219838647ba90bc19d036a1cec3f184f8a42b1d6c3d7471fa21e1c7a909c1dd03311256352839b0929484604580c9021d483e1b291a3030148360b18328a41703741ed52098b36186a903c09723b948160a0817ea407185c900c291021d47fe2e58530a3fb03240638028a3f712bc256841709c147e60ce84cd03da1f8c39d80c3036947de20082b9236147d60b28326a3e70acc06891eea3e3011c06551ef86ce46ec08151ed81c2044a8f5c09722391e5e2e286eb09aa067c350839b0d6e1e5c24a51e98e7a1cd40bf51e78e761d1a8f2c6b723c71d0c41951e1812e043a8efc59b0c2d47760728112a3b709f414951d984de0a4a8ebc1650651475604a9180a3a70e0c29851d180c609228e7c393022547368ca84fca39715a412451c982b606028e3c19f09821a8424a51c58722044a3cbc797106146968d286088d7b05040d9460d869e09bc86146078c1a1af430351c3a36e47063d091bf8fd213fa8dec6f906cd46ee39187a0a373038c86151b78df60d9a8dad10d036946ce071919ca3631bec1b390f109f946be403860aa35b06740da51ab836a443427e480d8f4620328d4c1ff0a09469e39d8732a34b202c27f51a38e6e1e828d0c18503c5202e3f4880aa33f1eec38f519d8bca430a8cdc5ef218546662ed82a48e7f040439f81b48e4b0414392860a8e7f1c8439f51978f8e1eaa8cac6b7232720443f15191a17204128bfc7a10fd2452a3a6c7ad0e9945ae3f787e0a2cb1c3c3f0405f80be01840f1512f8a92167a895c1cd0fe544a608186090e4b1c9440651238bc60faa889c017013544062a1917ea1ff15248ab50f78bc6184a40ac6a1102943d637690eb899a45d286cc7930dda13343f49174a193039c15550b5900e182284bc5e505591e561a787950fd93f0e35a853d0d6d08762a1821c8edb08243b648f386b6444a46cc4e521b10abe10782ae907f0d74895483d8062439a27dc6f309f520ee19990c8907343dc87a483789de45aa41ac4e722c920ae019912890532364479482586b244ba411ca771f8520761a991228ef716ac3bd481589ce43fa10fc03b043d20261b691008fd700f487547df8a76086a164c20b0591085e102821686d30d4c1b44275841209d213bc20904ed1f760fa90b489fb139427e431186ae0c4211ac207046908c610382308467081c119422f840e08ba152c35905490a9e1ac82a68433081410c42cd84160b323d2c353212d0d961a9836486c70d4c1b1449589ce12521ecc4eb07b11d263d287488f471e943d147958f4a1e523c4c7a50f111c963d28724839b1fac0e647418fd61d023dfc7eb0f7d1e5e3f587dc8e471fac39147378fd61cda3adc7970eb51c763cb871c8f031e5c3c0400b8fbe002a3e0c7df0f811f263ef87c8900f202440347bd90121ef23e8c81d0fa1204641588288fb320ac3ec47b990561ee23c7c82b0f1d1fbe41b87ee8e1f20dc38747d7906e1f5a3e6c8370f991eee41b87ba8f1b20dc3c64783906e1e0a400c80110211e2e400878a8eeb20543ba45dd904a17723b9c8250ee5)) (q (ReplayFast.packedGroup 6 0x35f42d585130c4a115c6d0534d8ab64cfe2be85f30b9948ce2ad8055086a20ac3d3870706fa1ea438587af0e3a00cc03c857d07f2363278cd33b1b0a36641ad835d0cf2123478c8409068a341412282470b8200cc00680170032147c2908d81246610d432983711b421eac31288010c9148ce1ae827d1afa082c02a855b24661e9c383837d06fe0f4c22d83ab226236246c885ab267d48ce41592330d2a3682919c44502a2355a78cc679267636146cc86e30daa0d6c36f835d1b061a6c2a78f191a0a018c126851f0c36173278cc0331dd605e417e8d569c83125c2154e31888a3c62705c03f1c62086a6ffc05500f5369601d817925e5102612a9312843b102499d8e0b1bfe4d9c10e8d9d007e369468e931304aa37e410d867d1c631d4c385931a9b4b00fc2ad8625041601549b193590e0e144c1b8837d087e10e41e9839d1c96390470f84971b4908769b3821d077e3632705c4091c1636646f1803f265648cc71e4e0ba67638c46c28dd71c16081401f932b1c06188c21c821b0ea21d643ab87ad100220ac325936d0b86144a718d373265638c46ce8e41007e48ce21c93249c634cac2ad835b06ba08746c88623087238c4126851f0a420b5c00f812904fa355c6be803d041216943a683709c630d6c1ae804d002e006403182d71a0a149c415827d0f4e35f410493508b830d6c1ae8245048e00649a6421d807e08142ad821b043a1d643a987ad0e160dc498d857d0c8a17042894409a6760d6c718937126e6102400c806305ae18cc7078d211b4239640199232881310249b9521580aa05e403d440986b60d74126852105ae04a4995933b26aa10246c28e03242a358a9aacd9d1c8235dc90ac03f0fbe345e21d921488130d6c1ae824d0a420b5c094801f0aae147c99584091b22355c21d803d06e21ea438593550af91026102803f0fbe1d443ac87530fee1c1c3d6870b076e0dc42be935d0b820eac68b851307a610241bc5373a676375c6c08de5007e1f7c2ad87530e1615f42fd8db6a6e3395c1728de29c6338c49b3536f815e09f29b5c51f0aae43ec1e9837ca6cf394c1df8e2c9c634dac9b3936d007e4dbc6e787df0ea61c2c2be86011c614dbe01f936d076e4d749b0936f0b4a369c2fd934fa69e086a9b7c3b726ba4dbc30f862b1a2d4d7601f936d26b94d96385857c9a2f00fc1ad835d26e2345410d87590f5a0dc41e483cd086a345c9b28cfea6e300fc9b6835b06ba018c126851f04361d4c385857d0bf637141e483cd1b924cd4697536f807e4db410593570e9d4db699d835b06ba155c2ad824d00c634329b3d36b26760d6c1ae8d051b0a36846ce80630ab635fc12685fb0a4215f43fa9367076e36229b3c20b26c235f42d293670a2537fe705933b077e37fa9b5c07326d34cec1cb53678c5636441ad835d07920f346ca8d27089a4d9624b80b108620eb400c851f04991fde01983bf079a0edc3fb535980624d62919c3bf079a0edc3ef87f78ab601543a887590ea61c1c38d870b0fee01ec03c857d03de034c2fd85f524654d8e01887510fbd4d861ae935f8b7602ec13e535d84361d4c6dd870b26b717ec2be53598f5e4d5e3ad87dea6ab17e46c6535380621f7a9a8c55b0e0e144c3fb85ab0b4a0f4c1d58e1ea69f48e42be534d8a420b5a9a5c7c70f694d26871807aa68f13ac06e81cca68b1df4384534393660cc44db50d5823a43529a0c7c90eb14cfe3158512a67b002c3ac4a3d94aa0fbc51e533b86b60d7499cc57100de09326d2c35b06ba0e9c1d4851f002e09326d1c017019534ae6d183c1077e34ac1488da4a66f156c1bc5335892e43f2999c44506e106460c88348a6630d6c1ae8bc506662a2a997c693265b18c432b532b86b64ca609a863d05ad4c9e2d885cca64b485410d47fd817e47622e3c7fd0b8d4c8e646833318414c8617d869a901f189408e917d05961dfc08a872d101e050c19a8648a2fb0cc4197814322fa192286ac14321aa1f7a98fc55b00aa0dfa98ec03b0286435410d531b8ab644b298cc46122654c5e10d864910021d5a98ac6250c914c4e1ad835d2623018c122529b8bae4a6a987c3550d461fba986c7830f3147be37c81f5057247ba985c211041e0ab2984c42708d94c1e37e85990c2918de31d8636a60b1a8c35b530385a604dc3188300a4df00a48bc926ea60300ec10b52ff818607a40da52fd8e0246a297dd0c3056209ec11d8530a47b037491e51d38746474a97cc6d10dba185297bc65b02b6117a97ac0310a8a4bce03d92f1a1c6086a977c575072d4a263769288a5db037c0708028811302240408028a5d746ec1b452e9833a1a8c1a652e78ce60caa259c4b307360fbc83252e58cc6057c18852e3899a06d2970c15b0cb6117296fc7850f214b7626a91e4a5b72bb48f28aaea5b3151c1b852d7a3261ae296ac4c907f6171435191cc8f1313fc96787890fd94b4e0b18029059e0c9a876c0af042243b2968c65d06661a028dac1ed033e12dc8da9174a5870ccc9614795833a07b491686a30f294b3e19981590cba0c42954c19d0d464aa28aec1ed098e191c8ae52cd82e211b2965c6a123994b260f98180a58f07cc8e452c58cb61a0a961c159256d4b0689383b9079a41ba097c133025e078a95fc41f09b94af60ad92b696af132426584b316ad4aee26484cb14e54ae626484cb0986) (ReplayFast.packedGroup 6 0x4cbc6c845c1823a047c6c0932b1b210dfe128835b06ba15a4126804d0f620964129933b06fe150c2e08d851a0a355c0198179088a37fc88b83708b83150c01f821b0eb21c6c36d85c102f235743fdc07901fe35a236dc543007e086c3ac871b00f6170668184450b81191621a81508b83150c322437f8a860d6c1ae8569049a006400b804d001a1ec412c825306fe170406580f3081a19169a68d04881b00cc20645c18a8610246bf8d051a4e00cc07c840d86e2445c03c44098a864d321bfc43506fe05440ba84091a4e0f046c64409a5ea33fc1e08d1086ff07840ea8113019509461ad835d0f62095c6dc82591a16094c6c1803f0ad20934026854704361d6438d807901fe37b20aecd2b02ba088412842f3889244c2128c64508ae1024128933b06b60d7412282470b82013400b851f06fe342c68482f305ea340c690803d08190dfe1ae835b048e147c1228017009a191422b8409267600cc1bf840d05da0bec6fe440d85f2082c31282ed06ba09f46f58dab1ac21114146837126a21e9a1bfc03326760d741ad82470a3e091400b827d0aae148400c804d0b82191420486db03b6375c6ea8da905e60bd41048d5f1bd211141b887a70e0e0df41bf83d308b60eac6ec85ab0152144c382840d1bba44c421984470959191622b840904a24cec36a835b0dbe0d741968221048a091c2e0804d002e147c2ab87fb1bae34240198a771dd605d40bc88230c8a357a53bc32d03be07541ad867d14ee34346f447fb86ba09f419681df03aa0d6c1058d1900662dd47168f1900f61c4c38e87fb225a19f453b833103322e1417f82c71aa6383c6da828f26a13c66019820b065a1b541ad86df06ba05d40bc8333065e208c8968b67170a1a6c3fa82c505fe1c141388d5a96eb0cb436a835b0dbe2dd4990882296eb0d6c5ba81df03aa06640a6848d091204e45788b7917022df40ce91689c5b00cc1058e2d00f61c4c38e87fb225a0cc45c28af5058a03043824e2d8066082c19686d506b61b7c0ba817906660cbc411912d170a1a6c3fa82c505fe1c140508d5a9c0f00cc3d787a90e3a1c2c03d83332259347638e807a9a330a2c67f828d079a3472686c2ff0331191617f869a88af115c1468e5288af0f341458d48881314e42a182fb1cad0946128931282bb057410ec5390a8e36620aecd2b2676087422b815d1c0e00fc32284091a32015410d87590e3601e469584091a32373407f8e2c8c8b37dc01f933b1c0e1b5436f821b0eb21c6c3228d1900aa01ec6d281751aea343417e869a9a1b37dc1ad826d104519161ad835d00c6093428a851f0b9a0e7637186d50c3505766958457043a1b5436f815d0cf2191434d854f06b60d7401f821b1c161d4c3858d0d00e60e742ab826d048d343699d835b06ba4db4686857b00c617cc78c46459a5619e41ad835d068a091c2ab839d807e48ea0aecd2b08ae08140ae803f04361d443ac87530e0e1c6c3d6870b267e20ac21a844508724da49b8912d0afa191428985d126e601546ff837d06fe01e41f8839d01a64b841ec87d38f7a1f4a9b9cd2b26760bbc6b15371a6760d6c1ae85570ab6091c1268d6306864dae006801902a14da699d835b06ba4da42ab855b049a358c006804d00324bd40ba8150a6d344b42be867d1bd601541be83f11bd94cfe10e8457007e086c3a9870b06b60d749b6936900c6093428a851f267d0576695845702ba4d8e21a934d807e4c92998c75b04350576695845702ba48ce3fd875b0431380e28a85210cad0e7e2f981c78a9e195c29385cc82bb34ac22b821d267600fc10d87590f5a0dc40ae8e0f038e0bf46b141c78a9e10ec9968e0282bb34ac22b803f043a086c3ac87ad06e21d44383820506b60d742ad8e0b0afa17cc919843b26620cb40ae804d26c50576378837d06fe17541f8865b258a207c3ea87bf08ba071c0ae83d9073e002a998c5f31a5608741ad835d197e4d32919cd2b043a115c705855b007e086c3ac871b0ea21c1c2df923326624d9e6ae86011ad14cc62f9835b06ba4cc40319363849a32fe28a8cbea6ab0d6c09482d6a6634d5469052338de201546ff807906fa0dfc0ba81ef07f217549199363066a4cc29b1c15b258a4d76867817ea4670adc94d876f104942f615c82b717c53c661268cbf8a3e173222bc21d1e32366422b8cbf267636142ad90bd1b42153c32b8527267d42f610e8f191b32115c65f933b1b0a42f46c18409072d42f633e931a9b2b0bf46d04cbfa67636146cc87f50ff21c1c3d692331aae32fc6ca82fd1b4210fc1b88039217a0ed469383d31b124d662d890fa997f36643fc87ad2466355c3fa8cbf1b424d562a79354997f1c1c99d8d850ab61b6c0ed835b06ba4d6441583711a0a000401c90bd00c610241bf8d27049a360c22d852126d619f48998d89095e0e6c65f53598e0e10e46c8932b1b02082c3128513267636141ad835d26b2093429091332242116c24b8379073a36229acc5a1009a005c1be83d3073a0eac6c4535586b60d7417b86570a424d36123824d00c609b2919c03d06e210ec2228d911b4218c4852c54f0cad115e99d8d850ab60d6c1ae843524663414031824d0a2a147c9a687f50ff21c1c3d68371000200e4693936b1b120ed46ca8457007a355a22bc35b06ba018c1268521214a083c021814900520b5c6c0820b015e))) (q (q (ReplayFast.packedGroup 6 0x1541be475b8ab615fa36dc6752599170611982bf0eea1d822d0c49722410016169829f00090d4637a830d86ca3444341429f8a8e4d8a139c5450c4a086c1658271822a1d4202cc0590ea2086c285850705961d7c11840598eba04542e0400585a608bc0028d23045e34c402c8d2d0db60a1c054c3b71a99016608e8ceb0a8e00fc0ae820706ba02a402c8d3305e2354c312830d0aba435410d87510eb21d5c08a85130e5a200416681450c9609cc0f384d51b222f8a02cc15d040e0d441ad835d060a30545e38c1b04360d2c14b829f04e21d640058b1d186201640f5923504eb1c3c3cc40a9823a151c01f84451aa602a41788d3281530574182821b0ea21d7408a82cb0a1e08d4029805d19fe0e4469a400582ba08ac37186d506ba0a146c680051abe36a421d84451bba37a4178829114ee37946db8de30c2a3682002cd8d1ab609d40028441087e10dc6ba8d7b0e3235b2002cd8d1ab609d4002843b088a02a47288e470e3238e2054c445087604746ad8547007e057410386e303c2086c3a881150b42395c72283011a32348402987050152388c24b9335220e149c215846107d5168621d815d04560d6c1ae82f10b420a5c3ad8df704ca0c145b1475b888a10ec08e815d0a9629dc6eb8df10cae0c1430f82ca8b43373453b8dc4800b35d46b880051af605742d08561071e358a002c547007e05741788291043635846bb8d5d0ea20c142d282970ece1d74002827684eb05742ae875b1a5635c413a8d610b420bc46bd45a18a8e00fc0ae82070c4a10e410d8d6d0ea2144c2d085ab266a359213ac15d0aba151c01f830504361d443ae8115046a001c165862504e934ae0ae855d0a8e00fc21f8d7b05e23584182821b0ea21d7469582308eb70474220844504eb151c01f821b0ea204543ae87670eb609d23a7c1eb24a909d60ae855d0aea081c37186d5052218546ce8da705e239646e985a5052e1d3c13a82c70461369e37186d50aea18540ae822b06ba37e46dc8da184ca0a5c2fd8b6e9b3b0574115835b065a0c1413282c904622ddc5788b7f06960a5c0f586f924a9356e142815d04561b8c36a835b1ab610ec2228dad1b6a0bc453b82911b5636c46d98da70c2a099418285fb16fd364616582cd060a0d2c324c1b524a22072186c547007e0574103821f0c4a04743a887590eae0454396880105960b343f581430c961924182830d0696079c26a86e9036a1a1c40d873c9b1b151c9a64d7f824635fa6c4c547043135fe31584129afb4d1c3f94d57856e08ca695c2971ab9349e37a868306d234463d188209a131bd41b44d058a2e149c32b477781a20acc388c1f524850b4e1698d268c431c443d745c184620d3628782ca85a7363414883bf1b3908be31082e1045e0b946d0422f8c420b84693822f050a35f2117c62105c2349c169862126560b846c886231a12349c21c822f26aa355c1ad82d70022045c00f85c10c96192401e815d05b2360c0658d7f01e60a5c3bb872b028a0d340a147778eee34aa409c7ab06e11de626f847d09b9170601e8439102508be11782d385223672117c22f0b820b4a117c22f05a70b8c6ab422f8272149c6888d7d05a614b49958d910426057411581df03aa0d7416c8d831afe0a5c3bc822f008234140cc826302f229d23bccd111afa1694311809d04ee36243b5422f82ba34446be8297007a10e43118029009a032c6c480f30ec61de4117917d0575362621d87c9082612441db90fd1b1135a63ae82329a8305e48a24d098a86188417282e11b4118862a3932b1a120b8c01f86211ad23504691843b26490d360f3834c9ad34cac6b48dd51c7a10ec9a64dd59baa19e46ec932b1bae4d326ecc03f06b6111410d87571002192430f8d8505ad375e21d86931c893756995934d086a10ec2228e450a96365631986569b0b004400f80ca9ad335a416c8d609b03014c9794d69a6560b946b6803f1af610e4311821b0ea21d5c3aa87670eba20043ba86490c9635740ae82850522356c6bb82970b4a171415e827706620016002822e8c4300fc171932b02ba03cc3108d6d1a460b946bd84390c46086c3ab87551aba20043ba864b050a0a446ad8d77052e34ae2e282be8c4300fc995821b0eb21eb4999934d08760b94722434d8c824cac161835b06660cd46098c1b033a116425881b50e721e341a692e90c42192a68cc26106b6065c34c83489a2f014c2064d1586620cd45434d1186ba4dba686c4391be134261718d089a1719f43244d09807e34243ef87530e1605742ae93670af9342601f87df2656345c3a9870b02ba15742be8e250c023712681c55b16eb18042be47fb8fea15f236dcd2d26c234e2322c55b0af90dfe15b82b915150946318913082bb34ac1ad835d02ba1ec4129825906fe0944322803f00663412322c35b06ba1ec41298d950a8e086c3ac87ad0e360d6c1ae8569049a0134322807b06b60d743d8825905fa3482322c17506b60d742b4824d00320034322837084a30dfc128835b06ba1ec412c82570ad2093400c804d04a61b6c2a3803f16ea340c6ae821b0eb21c6c3fd4b75807e151c10d87590f5a0dc421d8b7506b64cac16b86331c892dd62a3843b086a369468a8a7786021c662a5932e8db70d6c1ae87b104b2094c99d8d851a0a355c6d0803302f2152c6ff87190e5617040a184350876) (ReplayFast.packedGroup 6 0x2fac3238be2a847056c907525fa4be4c1291dc11301c248eaa10c0732439507e7cc803f1dd60b028c6d1d12319507626481f31ab5506e23e89fca7bb1ba432393dca377030c8dd528b83e6348432386c3251550661f78a26a82f05040db541593ae0fbc4e8535da6ba1a0aa09c3f317e550461fe83f317e1503e37984fea45f48bc080540d82e20caaa05c4ad281312bc22384e09ab7497c6ad53db812a4f6aa03c4cb01863bdaa02c15f08b9486e90d92c2a80701cc1335401a2ce13f25bdc15902b62dea9ffd10d22e94ff63798bbc8e671ba439987371022207c35986c30d050b5e16b8300a7f73be433e8efca7f3056437892c32592180439b881f26fd4fde37684c522e94fd619a832f18854e5619a9394a7e707cc9bd53f186624dfa9f7c33904c94fb60ac830e8e1301e438a8708a7d70e5c9f4c47522f51e9637d87a4a7cf07cc3c453e58dee13fa8d5c4cb235520163788804a7c745ec1cb53e187f64e3a9efc65d06661a1a9bdc6f726f613fa9eec4cf0d714f6e07291809acb00c46b253d98262078a853d0a71dc60edc76d53d780624d4c02a90e4a19f06048678682a7ab1fd43ae8cfea7a705c41944d699ad21d422e3c5c70ea942e685c810099ff158467f4eeb8ee63baa94ec1eb10391e963d284fc83771f643cd41b9833e49d494e41b7836e06ec0dc53d1838206ca9e7d17b222a0aaa9e6ccc718e20cc461653cb812a208a972c78325c94f2637a920ea78f414482085fb207d4f165d383ef176d4f0e035824a96ff2a045cd832f16fd483e0f8920ea78307cc9654ebf877e0f0475f53bf899a4e2a9decc8707de31927c5cf8b1f1e0ed47cf53bb80de0922986c6f503e24c329dccc6507ee321a9dbc1f1272d4ed655d938b15c54ece0ad8159186d4ec60f98c818cba348225ccc71190212e464753afa10a17ec8434f598e2601e27a5cf4b0c0217fc7ac4f4b9e9a17ec7a553ad8da61b74328869aa7570e441f353a98cba0564895406180c6018419553a78de607cc27f46218c424da29d2c15924394e8e98788168ed31da411953a187760f629cfc05508194c36967930d06c94e6e07f840ca6f34de49cd8fa0a73b205c41087830f460c440de8364a73717fc7ca53798bf64de29ccc6e923f243aa9cbc3651af735ec3ce539583e24e229c9c7a306c94e468c584fea71f07e49c4538d83ba042a9c5d14b0f4b43c43d253898df647043d253878d4a45aa8f4c1e723d14e166d384fea70702641365381846e34629bfc65d0d0d3e2e1db83c91f1520163028687103620129bec0e305554dee3f388070c094de63008f96a6ef41d41dc8f089c4b00cc0298dd71c4a01e29bac03d088a189488046cd8d461b329b9c625023a0b329b8c11d2271355e02987a70f5e1ea43ae871d0e16355a9b7c2b70af9358e29c8d4085e7358c179526fa61649ba97dc5ed25f503de0f980f6a2530adc89448f38a5a23ca685c5371a1538b601f8e2c9a431ba4690535b8a6a4d6a3fbc53f0fed4b2e25a92ca9c1714e470552e383da4b8a945c6ed251545961ff9164a3e707d48f9532b8ac64caa92ac1ed24a94db601d821aa6d314e48c1534786b24d1a91fc0dd247d12560d18494a3ef07dc8fb44fb89ca13ea9b3c6f310754c860b693209a33059468c53098cda4c2298cc44b263148d60f59234a45b07b491647a58df61e929b1c0e522454d860e781d902214d562ad855d1f6946ee1f980d303ea20748dd8100a6a302842d28276a69f125c1d6533f8ac61594372430f8cba0c3a99dc2630a9a09aa96bc0af0156430a94fc6f70b8a4b5c94f53338dba1b6431f9160a65716b42a4853080d301a40f15321847a0ca2978c55d04654b3627980e503c549f60f8817ea4ab12dc8ba524b83d607d40f889aca48707e40f88ae4a48313942748cd68977101c25d8f50a477186c13385e1049948de2f38530a44b034c1fc85d507b5486605c849f07594856277927ca35f07fc088460d83360764306517f83d646b28bec331065e2b928b4c6f3258944e631282caa23f1bcc0f9924b25c1435e01d90d7043543a655982b91375435696287cd102d1dee64c8cc107ee292210fc205043e447c3bd4f1987f60fc45d24eeb8ea6086a72cc02f24290ebe00f83ae9c8f00ec60a4e3d8f4e0dc260ac53b182938e601e83710f4e045408e82cb259e4512716c507264938963ae87129c470ec47154b758a762dd2707c70721d1358e2248d629bf3014c41e4dd9806e1f7a6ebc55d00a608ca6eac62b060a0b2a6dac1f90df645fc1b44db3a32e35fa3f8c81b0fe136862768da09b5b01742b0837c9b5307cc37991751b4f456c3434da189de13726cec0530e091c3638687aa9b2331d466482b517fd036e1fd8ac681af035c06d87049af7206c343480b8572202a6bbc32706520b446b6c23f0a61182e30584fc90171be42ea81f507f235b41b4460b9016182a6b8c80d0c0935b68d7879e9acb4bc403f4d638c6244e26abc57d1aae01e26b0c4ef09e6357e2d883a69ab71bb435c4d4d89aa0ffc06181e90dd60ae490c92549a6b1bbc35092249a5b48dc9204d2b89921a0c8ad91749a47083c10682649a431394262864709f6456c3414d19867e0ca2179c12f05e533fe02e82328f931f243bf4c158c024d3a53bc5b107551d86102821e824348e410d409f8242027c382475f8ab6)) (q (ReplayFast.packedGroup 6 0x4cfc2f8852b28ba0e3ca33891f23fa16dc88480bf234e15d407981e503fe124c490841b88361d8464193bd254e1bd41b2879d10364fc45908c3f236a30f23b0d3b50ec24ef495383c3271630fc6728cc1293a2d623b0d3b519c61e249d88297076e3f4a20dd3b5086a106c9d98761277a4a9c37a8365186e35ea3b0d3b52232338c3c487611a2e37e49e44921895a107c2704493880a51b423884250926248464186f1277a0ad41b2879d10364fc43428bc70c8e2f42a36c405091e107c24989210de2320c9de82b506ca1e7440d8bc9a7e21a1c32d8bc89907542474949218b9e531ca7194d527e651b49de44938bfe17f4a7a938f09262cdc8da8c82923f038403848c584c6043ca33838f0b2a1b4c37186e10db24cfc2ba91df24761b742f380e5240e0f9c03881e503fe0db487e88c505aa0caa462c32d017e1b6436e82f105b2231429891fd085218fa462c8c5276a25644ca89a1295a2302462c8c50de2543448f8471124154364978955115e2584a85c19d27fd2316a63895d29fa2312a84d1191f2e37e47e0550780aa20f2a82d32329c64fd6551833115754c8e9fa93229b4b15046d253b78dea4eda872c03121ca085aa81c06b2975540621a84e0986f196c32e8c36a9ff531ca6a93bf19d153f615a93bf182153e60fc94f88f13338c9da94fb03e61e22a7dcc87261a30fa3c4d38f0de61e2461053b58d864aec9da54f983da07cc53354f7a6424b4a8dfc6f10cba4dfc402881f237e53d6a7a82b50b8a302aa7ac5c51915517e274945ea9e716dc13e54d1a9a22ccaa78cc8703e62aea9c6c1d1271953be070816d00e1538ea718ae8a9a71454a6954ed8442099c1368339297553ae6238c1718461bbca74c5c525b9539e54d82b5150d364626884d51b21539655d8ad115d62a8ca418a6ea9ab535459b54e3957a0ad454a54e19e820edc7a646c395c6538455c44938de6503c3f287e110361f5c9bf8687183a309458d86c30992124aa70c2b51521507e99088f28ec30b043b987532232507c68b8761043600cc73649218dea0d943ce881b26fe1a1c32d89209a2f3d8468b8e78923f1bd41b2879d10364dfc342891f0c8e24aa16ac2130a620b548fe546783a2519aa6fcab903ce2ccaa6ecb0b24162caaa6dc211041a0a4a61ac65b18694ef69de83fb07e2318a91dc6dd021e0324063923b27b6517436986e30dc21b64a6c933f0be214ac0fd811301c2536c19f92d2a9b7043c0fd811301c252ec1a1828b04c553661a194d7844209b2a6acb17056a2d7aa68d4d116b1534e28b85f099cf1bbc67354d1856a2c4aa67c65d186948eea6791df03f61b8c36c86e10da61b7486e826d067e48eaa67c10f051e477aa66d04129970edc81a54838cba520aa2ec52328b9531637186d90dc21b4ca6254bb8dc61b6437086d32975338e671938f191953262da83aaa98f338c64482b5181153161368267067e52eaa61c6e30dc2530605680ab03c552fe1fe83ef13cd52f61cb847b071952ee89b824ca91b0584a468028990327e45f68bc519022f8aa5cc5b521f552de4ab83ef129552d600f8150a967056ca5054b188a2111c99951a7839e469aa57c333293952b619a946ca4cb074493254ab866a51d2a3ed47d0e6152a68569304a70f13949c39254a94f12dc0cf88d8a7ff13349ff92e2990307dc64053b1980e303c5fd93b1179952961fd943ea9471f543d054a1828213448f4549f88fa2922a4ec6e903ce0504a39c64728e548160f39204a9370ccc19a8c20a933056c9e454978aea4dfaa4ac30f27f1456e199915aa9272234199891a9b4f503c32d8da6a9230b44a34548f8db21b7416883250c7e094c2258300a91b051c0cc548b841e083413154898676462aa43c4230c7d52160fb83f709fd520e0f5881d1a22513aa40c6e928ff191ca2c547d833e1c3aa3dc6e90c8e133ca2c5479872a043a9e8c1e727a20d92a3bc1d10a0909d60ac819d04e951d60a081f109a620749e8c79d0f421cd43a093d0a8e7056432e935ca8e30ce4a1b546f899645d2a36c4cb271551ae264938aa8d30c9c192816d0491519e0ee8112a4cb0774088515b83e6503c8ad9264a8cb0b0ca21546387ee47e427f52658de64992a13c4d3284d51861fb9230a8bf196c987545d8a5217c28c4d18922e91dfe0a0935c861f07cc272865d02b20d5c37884cd22ea1f943f087350f0a4c3c3f7817f061e4b3c34f813b005e0b3402980790e361dfaa2dc20f04260c929e8d3d102fd516698794578d46209c35a54558ac6167aa29c09704d948de2f59236a8a30b9434d544f8dd2191c341544d8dc61b84a25c12702a1512626886f10c8e171435c922106c9511619c9444a88f206c34486412589511611b943ca8871b6436e84190c9e18fa972d2e5102d4e4e9c98820a883011c0a8543fa7ca1f8c40886f70b8a13249bd867d0d7150f61688324a8771b4c36e83450c9a1a6aa1cc21306de18f42985265a7ce4b0c932937ea86f0b4419346898cc6057c36c86dd0fa21e14344518b85a247d28acc1f30282462c8ac5435898e4e2a93fc211041e4df2344c45d24fe1014161863e8d0b1a2435d8684a867196c3435425a84a2fb2a16c6ed285950c635193838c8e1ad2112c343044a4e0aa17c1ed139d50b626484f6a85702540875429895e075c23654278d6a478e8f181b2a84b) (q (ReplayFast.packedGroup 6 0x2c548698bda902f0ae415981f528222f32402c5fd017e06f436e8ab50b36426c1bf8805102e07bca2494950dd2527c6408be918a20344351819d09aa06d439c878d24da4ba427482c321be31eaa4fcb35291f0adc5854c81856e320496e8bd2a89307bc15c82b3066a303c58a8bdb283713548bf93b5a4a22c8240bc37f213602fc9d88817146228d450ac9cf1436079ca74481786fe4fcc84d833503e2205c15a89d92956527a40bca0313965124a0d4805837a166c1bf909b156a15d450a93b5291e52543748575100a0adc6108817166920164028be8a92b323c15b8beca76b0ae41598335179a19749db4a158b360dfca6a8a15276711f4a524a158b360dfc2ba81f129aa4ed415a93b31429504632e83310f114fbe0a98159286e285a9c2c19d1449364626a92fe99030adc9f74ab58bfa15d405f81bd0b9e166c84d837f190e07cc3798ab51902364419a83fd19c6323c6288b3521a7133490b4ce3a70a0adc6718bed2a162f4a6c8c6dd0b36428ca2d837f190e07cc2ca857521a631ec0b89437246e11c42709411277a364481e5411856650449ca4c81956a06f42cd837f2136320419a948f8666531c9914c818b3615d42e78c80956b06f42cd837f190e07cc84d85fd0aea173ca4a948f066a28c455a85c51469523e36e945b037a166c85185950ac6523c29892370b6a4caca71cc87299a50a4a2e93bca91f1b74a1b8171091e193ca4754958b36321c1bf94d50aea173ca4a54d1941627d64fa8a14950f0acc5435343a9a24d0ca6ac3350666282aa68ca33138a0cbc50b54c7856e2f122fec59b0bf952ce4af82b3122552965058a35145252744e753a392ba0acc488537b9466497c9c58a56956b0fec9bd45fd837a0d0c19c909b06fe0cb42ba85cf190211d423e85fd18f6196c9db8ab5056e2f145858bed293a2f8a2fec37f065a15d42e785fd271213a432d93b714624e8c50d53b18dea1bc451852a990de0ad442e4c8186fe321ca4a90d318f611c464082b905664ec2640d2a9190152561bf85fd28ba28c44e78a0b292a28d2a36c2b3179927d615a89f4a8bb4fcc15a93bf13b150a61fd8a02a7e7281c15a8a5c90771d040db48178aea4dfc41d8817052e1e34647922b18a120160f785cf05721bc45e2865d02b24dfc40f8737030203fc40293ef8b8a2fb29dac1750bfb27e450189f50bfa4ece32e8788a7470ad43788a3527464ed29cbcc7b27134e244ff4c87990e4e5a9c2c40126f531ee9d982b7056631ea869c6f303e6434c32d80ff2709321e64382b927dd4ece5f282b918054e5e9cb8a54a71328ac15a8a5095232ae41598a90a26b30241598c88952b2af41598a94990f321c1598c06a1374e2484d8c8d0566303284dd09b22694e269c48a5a86ff4ecc1bf89b7056a26c29f7c2b717cd4ed6343937f0cb628429d9cabb13860acc549539794020ad45175389a13628ca9b3c0130042032a954c2b7156936466c894d109864e245964da3801a368a92fca5714be13344ed41bd812e06f291dc6d90dba50a28f4c0dd054d163e2c785cb0c2d2996533833114c92a6655483311531221ea498331110d47663748c8a9253257c1978928a37f08849f74fd3899a497a74fc54f0b993a4637186e1025a4f6268bc1ff01ca044268ad2a90f31311637c8364816f02dca794c3da3b20a9a5e4d26d0f3126864d0895d056a2442590c6f506c92c1e1b58d14837b48040de492182560542462c28b04d915ae2b5838c8ec3248425746cd8b8a47320dec1bd23be48ec2e7822129da099c136804d01c208f4115832d118a044c0ff93b50ec253ec30184e5160e0d5c98692cf0cba323c3668c50960f30846228b21277e30fa462c0f326f20bbc7a5803b26021d6438d80790d871b0c30085fb1d251b0e74885ff1d3d06f68ef838f1a2a06f412b822b041e043c06380bf242215d491d85cf0dba53dca5d80e1022607940ff86c32a0a4ed43b094fb26ce3084a568b208d8723145838bc9187a1b0ca528abe960f531ca7194d50dee53ac1978d16918b3f4c3788b07118a46fc41d85ff0d862afc95d8aa923ca299a583c2b50f121974a738bcb295a2c1a7e9d4c729aa1bdca7e8d179922542c6294d1586da5174641c0e507cd30f61998c1f187a0fec9f94bc9856a3452462cc1f187a0fec82041bd821e0a2c0de4761a9fe32320dec263067206f2301c6f30dea321a249cae909262d7a20dc3f1167d06f608786d30dc61b8436c933f23be23142f8852b28ba0e3ca33891f23fa16dc8848263065a02fc8d38575247603cc17882ef05b204dc2028761083611f42828475096206f430194e5186e4edc55acc8f166a3084a4e8c708f131bd49cb4603a9c65354249ccc7276652820dec493037a17f43c486f10c06320c68b865d26fe207c40c87d5102211746bd81e71569180e2fe8ce303ce171455f45fd856a07c40f58a62892717f4641860309261e2468b937f103e20643a08811179235ee59693dd1671345e1f88c188bfb17f42498789187a4dfc40f874119c62f260da8bc9033a2aa2671c5c5167130f62e28c24979319749bf8159103e47a43ea814108ba31aa3c4d4e329aa31cca598c7c89270ad41b2879d0f42206c3a08bc929aa45fc5ee441b8db2248424993b5083607c4a784493892653e436194f503e24ef46414761821e1b4c37186e10db2) (ReplayFast.packedGroup 6 0xd643b880dd033a1a8c3f088d9022a4a243c6878302aa44e49745135866a4e549df9414a17b4d7c1494a15946a46249ca4655837a44d432a90b919c628541fe922c942b285415991f917b928568fc8c528cab06f489a82990bc61b745028a3f01ba289452f86a313b6067451986fb24be53e4272937b061f45d4196934324da1f8214cc1bd06fe285418781bd2136040419c90bd27121954a4f829918a143ae26986bc853306f484d81ef0dd22fa495582989b2313546c84d158dd243aa32ac33903de428c36e833505662c545ed94ab17f620743cc878d25d2195416181391a2942f619c81ef037a426c2e782b90de20adca4a949f17a64ec485e84d302824a629d8c1bd21361bc40f7833905720adc5e985cf2762135494cc19d253206cc161873921be517c9cb53b197a606f4851810102721954955c793249313543a08d91833a4bfa68ad0df064e4e5c0a984e901e928560de837f061e28b40de873f21364ec419c8a15146227645018a23066a20749558298942b06f419c873f21364ec46c892491a2a0cd44fc82990f1a209c50a8c80a49327d44e74d15837a0ce46c882210e7e426c9d881010dba067468a89f924920a643c98741142a06ca14cc19d0d460d542e786dd25d248ac161829921be0c9c9cb815309d244ae32d912aa4931b740de81012136088419c8d1527621cfc6c890a30272050451486550f1a209c92482930b7e28549825249837a426c9d8826f2765195636e833928b60884974922b058609bc1928301052608fc32a864f0b5a14c268acd910d461cfc9d8881d1a2a1e743cc879b04de1cd43c6881105264ba42df82c30d660c9c320815324920c026c8d0a1143532062e29304861f0c3c0de909b06fe12e464093892892527c6288be9033a1e0c39c8d90a8930acc58a80c3289132060f782b90de2527ca4a80c319011e0e3c1878d259e4fe614b922aa767171468a89cf14362854959d4a92455345615a881d214234544e5430f837a173c1878c8706fe1cfc84d84b9066653149d9430f945a0dfc39f909b09720ccc95993f9298a0c3c4e754c58cba0ccc3c4857502b20ccc9e4930d00e608aca2e44b989725342a59c67b28b1529654b82b3157d51de8ec8a2f147629645098a2103e213ac32e930f0f322c82a36c86d12160acc4ab545d8442099aa1fd2e1258a10143209332a3b31bd48ec542981a603445f85425983e0acc5e55135a26a295aa0dc04101954eae1478266994b13546454ab598d247946244a1589aa273a080c10103cb0a448ef4101820206f455a81e48be30fcc65241e5837a426c50a81e50be20dfc0f780bf1b4653b4a248041292a527c06586e9016202ac64083f32756319250ac1bd145a0dfc84d85f1017e28529f9c6010bfe425250ac73f2762285419a93f313b2506c51153f38bfe0ad485092dd139517c60de85f102022ad2990d0bd264231c239fc1f103ce273a2f8c1bd213617c40f2873ea71352541598c0e8e7f1cfc1bf532185662fea39fc1ef017e368ca76807328925254a4f86e9190231445f4819d09aa034439f52e5a64228a22f8c1bd03ca040484d8c87145a0dfc85193b1017e1b7411092e51a4609b41329413008208fca7b80b10156285419a85f12999285650a8a308be316b49d585f0a643292415a89fca5cb0dfc19c94d102b20cb46d194ed00e64f249d951b58b5a17328c4c3ef148131ee2c78530820304040f282910c2d10862108427091d28b69f98a34820306f48da8c7b03ca06f49728a2d1a460dfc0f990a309ea02fc37186e10dba0884136941300e60104a7b80ad01560ff4100940f03c61f8c3f381530e761c8495b8101066a070ca4f84cb25fd28b697281bd06fe31ec27a81e504021b74a1293211a46428c37986d90b9e53b46c28073008200a405880ad2986054c0b893970cb646244e789f92712286c1ac911f270e10142578a2ca3131bcc19a9189256d5096110941384da099403194baa7cf204435852e586724b940de81e518f60dfc11084b907fa486a25cc4b9057251b2972c33925c94e261fd8a30a5cb06f40f28c7b065a0dfc37994d10442056490d8da3231253b4518807327f146260f98da3285253b415a807313b24b242659188a56728c4a2e8a02a4371bcc90d93e69d233a440144c7b98f607948ae51b583ca02646d1828b2989457604c94d8a21352cc43a50b9966e0acc58b4c7b837a31ec54a89c498f731ec0de909b19c61bb42f1928703e613d40f280bf1b464a54a7680731b4e4acc15994129b4f42e427e4ce398220acc6484c7b83e606f484d85e309ea02fc52f8a25256a132490b89da956b12246434a1f8de6369a4fac2b5139520161ca82628bfb1b74a2d86d3064e52c4a3b4563826a10c225cd4c7184107964028489044217f4402809904c6083c0de859b2136428c24285950ac615d405f86d90b9e1b7464386f313ea462c0b291f5265648dc88484e105c645240cc84ad03ca287c55a8ce3277a527c62884b9242d2ad61fe8ab4943f442464386f30b9e538c50f8a31146a5064a1f4a1fa7e6287c4e582b513b1287e8da93ff033a287a4facda30499205e84d86f313ea07dc63d8817293e196ca4a84cd22ea1f9440d867f284a191c15b8c7093eb1bcc9c4865b13ea28d4514915d139d27d64fa833125ca4fc2869c13906012ad615c82b3181e))))) (q (q (q (ReplayFast.packedGroup 6 0x6f414c80f50bc6173c4e7873f13b627744e883350dde13ac36085bf164227343cc879b261e204432d93dd13aa11c44e941b99dba03e474240f5839609d40f380f70532040411080f50dd20a9c0dc85fd004624c4a7982930cab16fc3a241b98bc6083ca6d89490b7e183c69191bf065a06e22fec101053203dc13a81cb0b1e03d415386e90442178c2f085df0da61b7429886550d7a1ccc19686c10b7e183c143941304da0b4419381d703a207740b485050bfa12c484c8093017a51341cc83010c821ae441887bf07e648f2399c2990202163c11081e70dba1b042df860f03720ce4168832704da054c0e881dd00e617f40c0873301261904a26830083731ba40f381b90e8b030c96e41b98dd2079c609949d018613541f98c4b1dee06e426b8c4c8d83477c14c46bd85321ba40f385e323be16fc06184d51569195637481e70b9e1b745e98be106aa067435184eb01a64ea45e2833905a2437c1938be502a644aa153c1e70bc60cd415994ab103a1e743cc879b10221af4153801b29b6195448046bd8442008c35e94f305251af62f18903003a195630794ed00e646ea153c78d0dd2163c11082a7245609bc5108292854f17842ef853110361f445ea846f17ae50fca2382d1178503d62c781e70bc617842ef86d30dba19544b08c6912c62fb429884eb01a60d6462a819d054e1c3c39c80f5065a0ccc3b882d1286e074428285fd09621af463a40f58bc631a406984eb033a079c5f683590e8a1f444b185e10bbe258429880f5028231d4327846f18fe4b8434484050ee20b44999465583ce178c2f085df0dba0d4c19a82b3122a245c5fa853109d6034c59087a117be06740e682a782a60564a388770839709d40f382990bc617842ef81bd0b9e1b742c787f30dd2072c42e89f9144e217c1ac80dd09d614c450d819d0d464ea450583390f0d072e0de829904ea163c3f986e903ce03dc2f085df02021b7419a94ab103a1e743cc87d110361e0c27581cb0caa0a9c29886c106720b4486f943f0bfa290a360c1e7066a20743cc878d29561ba40de85cf10a61b04504485383ce53123c1c1e7066a20743cc878d0f3a206c3e886e90bc627ec4308863143a1e0c9748a0d05860ce486f943f14711fce14c858f04ea079c2f085df037a21dc51a88790a620cd437a8b210f3a1f4440d87f306720b4486f943f14a51fce51a94c514311e1ea1b815302e20734515865b0fe51b0698792e9141e196c16194431421195610794db10a221643078783237e2152153c1e710a6216c0ce86a30f060a9c42b41cb89d61ba40f385cf039603744fc885310a227dc19a94ab103a458435189fd0f321fbc3c6865b25d251944ff427581ee06f432a8a1504ea0cb414c81bd0bc6236494393a309d644240f386dd0442163c8b086c118a60674351878705a249b439c90eb0bfa31ca3c3c19d17d60d640de85e311b213ac0f381011846504c0ac860f0e8e0a4c3c792468d830cb42f1928703ce1b74159832f17ba2f3c0ce86a305a249b439c90eb0bfa2ff213ac299037a178c46c8a1507e609d432a46bb88fa137a13ac2990bc64a1c9d181bd11b213ac88481e70202163c8b08a9104ea1aec36086ef17d6314c611819d02b207343c3879327f20c42548c33901863b7213ac1e70b9e09d41ac82b318a6308c0ce86a302b2073407a87930fe60504974866318e60b0ca218c7c84eb079c5f58bdd179e0d4c13a8364942b06f414c85e311b213ac32a81e70dba28cc50286ef01ba28541969343144a0674351926d104e477c510c5bf142f13549824a15837a0a642f188d9140a037432a8a330dde0d4c43984eb2212079c1b287a10b1e45840f386dd270a07340ac93ef0672285a46cca3f17e60acc633465599c6297a187c05d046903de18780f715220c3c07b88d90532178ca14865523b2173c36e81ef142a313c5998c6306aa067435184eb2752509419c926d0e72329497f4a1583de50a41a9833505662c4c5ec8bf1033a1a8c275881d0f421e640e6815917960a9e19c926c81ef0a6432a830f0bc61bcca7c80f7294a0a9c1598ab114ce518455442a794c62a24a318a8c81ef53e432a86f309ca040414c830f0442178c2f085df0b9e285407b8a2101a22f441968333179231ec8df83fd04da08ac0398da7281e2c9c3f0930f221e1eec32d82a729ba2cbc137837321be0a4c36d85cb287131ee2cd829897932c6c5e48d1497a30a64a7c8a210442178c2f085df0b9e1b745e8833928b6166c1fe826d00e64adc0a994371b4e22c463d4da781a21bcc2668c3d8186369a5e8c3590de613945e88b2716362cac351865d22d652125e8c6f31a2a1f943f0881b17921e0c9bf8c490aea0fdc90d4bc9a3f2304a510cb0b27322f4a07bc4e50442178c2f085df0b9e1b746348c5516722fb406983f7290a0d540ce80f70fc231fc88787bb0e1e0f6c0a9815906e61dc4236833921be4f4ca1c822b0b9630f250ac335056628849df8a15161928865fa8a1587ee4e5246ccc8b0566302a3b8cc2505662f42187c6550532178c0de85cf0dba0c3c51789c1140229644eb8a211476492c19a9477033a1a8c27580dd103a0ce45e4430f8caa0a642f181bd0dba1bcca7c8771136e26b44d889b5138e26e406e86a3033a1334272830f277d1dc637985f3142a44d44e789f90582289c50d8d15099a) (ReplayFast.packedGroup 6 0xfaa8f1c7010bc614140e983eaa13b427412651d9833a48ac93992fea387151498b51c1833a4a5c91540e78c3a039c1d546358c7218d437250bfa17e1912775ca770c3a039e07390c2857b3bac15e51998ad2092a895c62f0c5a1b92333c0dd23310a268d98701051244aa332c6670cca14c28ddc285236546ae2ce834529ad469611b9267050609928d1c1f523451c960fa80d30df217541fc8724a3474bac082518b857227fa8c4c7010c3545f60ad865b0dea0da43ce87350fa2206c93e92e1087a1a0a8b5d1a313fd454637b9150a2cb0e04956515183ee100427f51359bda0f04699442981ca473c9b1407f885212ba03ec07f000201f2895c0e3235d2dbe88d8b6f13de0acc5cd5127a6424b9288dd11b05720ad44ef511b96ce0adc4f25109a61600a48bc8063056142e65ce89f105722ef284cc1f517e142360fa83668edf175c304876f054941260b28198a06b14b429793030051406e80084411e41403e6529013088a3c92805c3f923dd4026805843b1e4d3eee804843b1e493ed636c86cf0c29216e0fc885a9f531b6436786189f47166437e861a9f43151c21d811f26393e7699e82169f1f3e3c37c82b913e64c144f14f8f973e2e1437593048c171bdc0f6860a9eb72bbc58082b515e93d4637b86ed191d3cce2228d8c9e570adc8b24bc98a8e2f2239fc1ef0e7d180e37886029e4719bca1b4f198cde5112789c33327d93c3e2ed920a9de319bca444eed8cea4f4a75cc57127753a660b593089a571ba46954c17982e3fb2737d103077e39ba748ce91077e0f3476e4e91a0820f047714e8b87960ef476e4e89872a185a739c5b5074d39be1e083b11de1369e6c68f6a9af706048d183629aef018c5984d6d876a3bb2252c0b9094a06a268ccebb07623ae2551d08d08763d6a548ca9115463c4a548c439088a3c3a46cca9111b2403a671cf192789332e76783c120013296220843f1e5531f616c832a98f70cc45bc4c4d83fe446a5c5c19f033a2e2a2b6c0e30215091e2b68246988f003c53b4a8995122e62620ca8114f20ad453a480d901a27fa60cc14127a1305e1e68ec897eb1534a2a4bf388c204da5f8c80d23792f965cc8b7d06622ee2494c1f903da2bd2406c80d12512f7637186e1025e44c25eccb69172a0ad45d64bd78a863e8a5e8cf3b08723cca5e7c54520312f2e74483b1077e3a2a5e4c53f0a723e825e2c3b1077e3e3a5e1c3b11f752cc62b68248964f3e5c1db8f86964740642228f289633112c4904b0d888a10ec8244ab5956a39bc21c8e72956b111421d8e98954710ec7ce4aa19fca0efc7f64a9b808e113c4904a95a73e3da2548c445201d2a265db82b516d92a1e19583488bcf179c87e8c8294db0cc454e4a658a8220f2529c2131d2128ae01e84452201288602a80531f51158e31e8562942301540298fb48ec31d845084a1d83da485a50cc6f5142b06743a74a0d86663062360ca0d0d812846a7c94de941b0cd4532489586620cd4551488783f207c444a458fa2fa163c19a8aa0844b221c1124a0b88723d424ffc6f906d127ee32d94ce93673b4433e8ed4910f221c19a949293633fdc1da900092531be430448d988723c8a442c1f102f9216e8e090ee90ab04a40a848538dee469240bc335066222123f9c1f90df6470a3c3c9210c7d1e0e19c945b1aed1dc619c945b02e24f4ca1b8d6c8ec353e40f881eb14d91cce351819d23c61ada360cb23065e29c235ec1f103d629c235cc09704c517f6095863e8b6f4a548a88cca8b1f45f4620434b955e0cbc60b433f834a1d82153c3fb254d0896494889c837b2bb41978c4681eb534c8da40b781ea122405b4101883a138205bc101016e183c8ae80f4816f06f407a81010b5a02dc36e8d19047e0cfca2d90a3231614c4995822484fb0ee481a40b7837a321c0de80f504420d0c05b857501321214131822b08f6205a05bc2210686504a059c6e30dc216dc13e80b70166078a0e5d38905725252080c0f502021b8c370822106860a4c2db827d016e02cc0e581fd03c60594a81818904c503de1fe81f701ed0a661dd930484eb191c2629288839704041108293016e4d7c0e584dd0345072e36c940a8347449c1e592c081ef030c8d540f581ee03d414c85e30dba529454a81cb09d6034c1a581e923be16fc0d186a3033a0a9c19c926d04e90a9ea5286a306961ba42e782a68697299c1598a62854f09d4987865d150e2a6a13ad4a50dd2209c26a86b683972a341598ab083472aa41598a8881ef03d40de89c5138e0a642f189b9136226b44db924b23be16fc26a89b509d61ba42e786dd033a4c14418882710664d1c3c6930f0f46054c974865d06ca0b0c4d9832d064d03d607a80f70532178c2f085df0da6173c36e82210b1e072c85c86c10c1e09d44578b3911622cac29884eb03460cb4a09943705a207440b88b270a0a2cbca58865b28f62cb20d1c5e316560fcc2758b0b01a20d642c788af0bc2177c458853116721ba430785bf03de08842e786dd050e2c9c35181a306720b44a1b8fd121be406c0a98b2f069644aa0d1cb390d46178c59584eb16160d6445785e10bbe22c429886e90b9e504c58d82f105b219749d49333261e068c4138b31083a35ea13ac5bf03de178c2e7833505661bd458c8b0d09d62c8458487990f364c3c408865b27ba2c442388b0e8397)) (q (ReplayFast.packedGroup 6 0xf8c61d847509ce139423c8cde98770f8c23a838108f610d403286410d96139c0df81c90d7e139456f8d1f0db6158c86f8339176926364c6898f0c82152c1cb847b00e62b7c8678333065a30ec5da867501264b4a4cac54f0a96184a1f1c47507c519a66aa80cb0782353a235c3691a221a021f1c3e31ba2128c23586690cea078427180652256039421a90a508f6195c03286410d9606fc0e486bf09ca152c3098397249e01cc4ca83ff142636f44e04995987e36f4571446b8dae11ac1ef44a383c2077427186e5070211b425183e487c71b746e881dd07c611b4032863106de0f8407284750bc6139468789949ba311d421a806508f20e0489181c7086a138467a4dcb93da0ffc5db4425874a0db485b8029084a364a6dec333219d341e27183bd1a0e33f61df8cfc9aab390c21d83c11af2011c6a74d3789a649c48754d078dca127468345eb8a96195a1c5c5eb07160faa676c6310c66187c27384e902ba33dc6788ced0246105417787cb19e61e046ea4d1f98760ccc9ae814116a9346e1b6854f1a3d343e032854f077e34da680c1a500510f7e0ec83df095d260691183648f6b49441b240659aaa139c27484e50f6a26040328ccd08f2337c3238ce088470f941f386dd06f70774236406586f634046aa8d0f00ca346c1f283e70db2076425740659a1e0dec6e583e506f6343c6e58c8306de1ed403284e50bc636f42118995a46e26541ff886a9b7b13a42728dbd19a9372e4c08d011aaa0e3c21f8e1d1c9136f627484e519060ffc5274d6787ca0f9c36c926a9a77129c25486d924f1343e4c087b51aaa13ac27484e5193a32a43238479194d26063da837b00ca260427584e709ca11c464b8975197625dc1c08d9b2476108c91b49818f6a0dec68080651aaa13ac27384e909ca260c6668c9d130232cc68786d9246e107468d84af03b20f9a687c4e909ca1ed4659848319ae121456b84eb193a0dec680880303a6343a3dac48708ea355427384e90f6a33446e58cee8f6b0dec3da83b1077a38623dac48908fa11d41bd8d551a7635543da837b09d2359c1f28c830bc6290c1ff8cb49acf34046aa838f1c3a346a69dc3bd08720f041d884451c3234ec6b38a9b1c2d366e1f2880308c20e2c0ec8d45095d361e91d83e49a8b1a9c35485309a871714726437b877a0dec1df83c11c9a0a446a24d0f89d2139463c86cb037e1afc27484e5066a1a1c6de882100e61e8c1b480ff23ba293a650c0e507d51ed627584e909ca32742018487192632843238ca286f7361c24b837b077e0f046a1437b9aaa34046c384971a3638141ca8d0f06f61ed43e384391b3d343e6e88d0e86f713ac274837906f6141c0008d9a9c0b346c27584e91c1238fc2a184391b36367c000934b06f5346e1c8838f1a3638fc6e8c0330a86366a6c3cd871aaa139c27484e5199a33bc2438cd11b97191c6694dc781720eb26dec6cb037e072435f90d09b271b741ee846c9b170ccc86f8c3a9b0f11d423884e09a87390c1488d429adf003ca5a4d598aca19b42984d01877e34026a5cda3071934962308447092e4d3c293842a99df139c27484e519de32c268fc5b10a6134061e08d011aaa14dc69284391b36367c01987c51a3e1df494b83911c1934966928d3787623882692c3bd0732390c72692b7092e149c89092e51af134066aa83c1077a0a441d88d370b6214dc6a28d251a8610e46cd8d9f006634043e24d25892e4d3c007801f016a02e467584e3088e4b04216844508ca34940f1818d12413406680877d252d34de14883c11a75340669b83911a0134a623a838c8f6f18046e840659aaa352c03287b69a0f0efc72647b78f6e33d61df83bd1c991ede28c85330aa20ef46cb803f1b3638ec3db93191ae611147168c151b951ede01f8e05252e4d5c3db4cef88fa3332201c4eb09d2139423e8c9c80cb0f042018d4b1aaa147428d85170a66138c67a8d290872366c6cf802b006600f43e2877d252e0efc1d880650aa235e47068cfd1a3e38848cb8d6e80cb147428d851709c633bc6838d591b0e362c0328d6f816243ec0148125255534a62018cf50a2e34a42a88d93266a0ec46c54d298962145c1df83b1256d33d669485510f830efc6a744039a9635541e083b10a6600fc6cd85190a2e13ac2728d89269a1d443ac8435088a1c1c3e0929725d635bc270850319ea03cc20186011b7933d602384e30196361405880ab015a054467a91a09b7b36f499a8dc69adf359c99a8d6ea5d7350c69293191a6d4b9622284472581387624b83b11c39352e6a58d54a583139c27484e5196211d465d5121889e44822d0c44f0b41465e27584e9009a01941bd8e0c9b3710e48cb4d4b9b3610fc21c83bf07820ec46a54d9b8a660f041de83bf0762366c6a5919786e2465c6cf4d4b8a2e4adc2a48d4b1c92387499a8e3ea56f39346a78e21266a390a6cfc4e709d2188c2074d9b807e366c2a4854d1b3d366e01f8d9b0aa20efc72a52ab808243f41ef80b1093e078c08480caa53302c4014529789d613a499b5295a32e139c274811f08214a1e09580289cb701541bd4d5587820efc6aa82911cb5497e31582caa1cf00c406580f321cd381e2ae80530f4e381c3ae92a4a4b34f9492c845ea48f13348fb521b8dee13f23d2c1f90f49485e1ad866b0dc947fe2e491fea41717947d151ef8da6) (q (ReplayFast.packedGroup 6 0x4a2216fd15121e2462a0e4c0d102f507163ec87ce837f51f40bf410da2c2186a032c1c908fa072408680650c821b1c27581c5037e1afc27484750912328c59e8c931a6e2b0a0e4c10d09d613942748c9d08f213a427284eb021a327459f82df00ca1b2c0df81c90d7e329c2118c9707161904319847b158a0c343bf4423821a13ac27284e908e2327220bc1a71a010f7e0209298871713a427284eb193a11c423c8656861b0cb419990df184d0b7e68780650a9e145c08690fb07821f020b7d2750d690436032810d0d220c340b784170da61b3c36886410d8e06fc35f84e505be112422883df095633d41b683a303ae07642a7842308e60e2c298820f042626644aa899d117a0cac40b84d50849108e272830d086a01942748b4d0ca6336216fc065021a1a4420b82df0cae153c2a5861685bf0c3427082de86f70dec24742df82de043416f8064861b05bc08680650e02140416fd27b07463a7c67a416f82de0b7c21184750f0105be086842305be139c27284e9199a0cb436986d1070211c423d816f15be158c6c542df884619e420b810d0da6019436584e7037e072435f84e909ca0b7c666838108e20fac07480ed131a195a16fc42309d2043438084e708ea333c63b84630cf2105c032864108fa0c3432b82df0a9e37ea231c0650c821b2c0df86bf0bf217fc2354423821a108c27384e909ca333437f8cd0884711d4086806509ce13943488cde882f043436986d100ca19043198631082e108c37f837b061b1b4436584e7037e1afc2748c7719a20c3427484e718ee0cb4334833123ea30ca212c6b524422c82211c4e5082e139c08686d10da6019431884e906f6333220bc425021a1b3c36980650c62105c25581cf084607641f581bf0d7e13a42728cf50b7e0e048e28cb319b22d3462e8a4f09a24a4a212c10d0d9e1b4c032863107be105c28c8701264e33d2211c64f00c9105e032845109c2140408643df87ca0f7c40143e381861d3a1bdc38102df0dec1f5410d80ca1ac42128631021a0e04211410d80ca105c31683e309ce13942318065082e11441d28065084a18c4297852d0d6218b41f184e50946178c1ee83e11b26330474c81d102de42dc1ff8a47011a47f408644a38c66138c272912b06b605746788cd31855109620b86b10c5a0f8c03284e50f6e25c42288975084a48dc6cd83a30a6219c4251838a884b139431683e300ca105c22889750f6e1ac42a7854b21ee330468783ff148e03941c0839707d60214046842492e30dbc1b6836b1b0d1ede20b862d07c6019427384e508c7114465d441789ce18b427284170d620f8c2388cba882f1ac420b8d3b08c2359a20bc6b1082e07641f084a30dae118c25544178d62105c36c838107d5105e67a84e300ca1ac43db838b0c5a0f8c2728d1b082e25d23dbc6310956075c0ed8d932255105e35884e3082e12ac0eb81db1b261b9423383ea8d6318b427484e519b218b427284e9169a019435883e30c5a194e17282fd05f60bc427484e51966194c66b8c7909aa35cc6fa8d971bc20cd4980803b023a4492358c0650c5a13942748b4d19b212c432086c7038a06fc35f86b510621d041e081b48c5b01943db845108ea1edc25883e300ca190436586c70d7e13a465c862d196a1714358882d0912121c40d8acd196e1a0c19a8c6a8c5b01942f1899509d20f8c23a84e71962138c535862f0c6218b489581db095e121c4b88d0694d7178c4ca84870cad25c6032865709c6071c2f1912b19da0f0409c8ceb051e00123dbc47507c633bc8d483e30f6e13a423e8a428f6f14140e7928307c607540e9806509c613a41ff847d12e232d42f191e3132a44ac8e988028f031224334c4e709d231dc19a8ad487c72b5c33c83e3086a019427184e90cd2195c317862d0f021edc372835b18fe30e41988ad88f6f13a43c083e318762d4c33480650bc646d42448add02820bf456d478180ca10d456b86790cd2195c31686310c5e187c6ca8c3b07c6190436586c709ce1afc27487b7099e2c7c2f191b5169e17143588e431bce20b409184891036105453586830f960ccc3c0925e963f1b2c27186bf09d21b941ad8b29165e2c7c66ad431066220b440d944e8f6f019421a8ad70cf219a432b862d0c6218bc30f8d9509ce138c27487b70dca057467b8cf1024610543e587810596334e1828ad985e233ca3dbcc3b0bc619a48da8065086a2b5c33c86570c620f8c32086c7038a06fc35f84891a6e01943208ad88cd301942a7854b21ee0f8c274866916a62d3c2e287b71ca919a661d84891876334c66a80650a9e152c87b83e3086a138c2748cdd15ba343c67e83bf02820e9424b86691aaa2b6c28180e528953376032854f0c821b1c0e281bf0d7e343c24b8d3715b31b1c0e281bf0d7e13a456c85c519ba509a669c06518760f8c32086c709ce07140df86bf09d2334c2448d3715a9335666a806498772b5c33c83e300ca13a4272950118762d3266ac54f19e930ee27484e519b210d427184d319f230ec2f1912b132a195a61dc4e909ca336466a81c71a852b6e1df8d7895af2b6c27283e309d230ec56b848d2481337621d8e4298770f8c56d806509d213945a684e909ca190436381c5037e1afc69b8cd895b70f8c56d806496a349c497f4adb8912121c2748b5115b6190436381c5037e1afc69b8cdc87c7) (ReplayFast.packedGroup 6 0x32c35d86d906da0dbc2578395234d36f61b5836d1a1d366e30688ff06d60db4795885f1b36320c4a54d9b8c1a23fc2eb86eb09aa13ac4988999104e366c987460d9a76252c458896309d618344ad85d50dd624c435184d50b8a26641f8882719da4c3c4ab8d9b9236257a306c60d11620a244ab91b304de258c6cd87951261366e30682891a7652da25bc4b5096e232a6cbc097072d0c6e18d824a9b2702fc8d6498386d60dbc0ac815b124a1b6c4c14d8b873625926c3c4c7109535e61b6896f132612cc4cf4d73a0fe35a61db9064896f12dc4cf4d4f87ee10044b44d4391561b6c45c44b7896e264a4c7c3fd07e6259a4a8c6a319d922ee2ea8852896b12d426084cd131d12d645f84b5117522367828e9d01f2404a306c60d0bca351a306c93112c6223442f8d3b1296008c00a836d0d4622c406581e9018613546ad8eef0e720e6c3c6860d2506254a446cd4f12ae217c4b18d4309620d5469d894b01a613ac1b5836d06de1a8c458819d1ab61ce43c687d70e1e12540a989530c1a12bc36b846d12a2056c4464d4f90be34ec4a583f303ee353c258893112c61bb427e87e30e7622c46adc0c32359246e1b5836f0cba196c48d86db12a1355621c90629a9f34ec4a5885f07e6008c00a88b10196501a6a3c529004600541b680cb1cdd350e0f7888d891222324afc48712bd34ee2f7836b06da03bc1f64d1f909e0acc4674d118b2e0e5a687c5e307c9068e1b681a29a0f07e49654d01a1624a0267ec5ff0f2933e615c8b9899ef3cdc21d90449547191c5514cf596da0acc5cc4cf39e9e10ec83d4cf19ca60f346a44cef879a0ee470f4ced899a07b48e64ceb8992130c5d84cdf96ce3c3c5c94cdd91da233415a88d699af16b42d786e499a7056419992c899a34efc4e44ccf91ae213415988cc93cf0ffc1f889e6999b0c9419482d524c932ee9c589ec99732d1c6388cb799824efc6644cb38dda13349594cb189aa4762651d2812992328a653c9d905662c52651c61d055932764d78a7905722a02649c2b9172931de5ba92391bb11e063c08f070f020efc77c4c3b8dfa043261cd2bf09c130ce19f84dc984f0fcc6314aa58a4e2a925d2c3f317492f5e022822101352f4607280df07550b3631282cc969f40fc1e08ee0965f3adc1e08f7c9653179405b4b1f93ca0cc44f04aed8da21b7430d4ae59d7242c48cd90df22f52b8e2f1856a95c3038c1584adf8dfa165c8c747d38cb6056c1fc85d501a60f643e9845c95b70ffc94d4ad982ca4f0a56bc62508e52af633a940c955f125c2b14aa584f620fa370c44d0dc129c62dc849d0759226e12587b100ce430a370c6310863125c21846bd83d2030c894460b87f6182a32fc9f305722e7a1e3c115040e189408e85130e0a08b489c408b8a4e10c2041caed01162b9455e83c7138a29c4266808301de2b241fb922d0fc61cec8a78ad68107133404190c304de476455743c794e22bb455e808b15ca133404180e3218609bc3768adf155e48ac3c9878d0e82209c8bf83c72609022e0458aed15b6022c2df80830c0b1c0430c408b8116271455e81f515da1bbc538914f15b24b6a045c28915d2020c07190c304de2abc5768a7115b248ac856899881072af42f28ae90bde2b242e786f90106271415c83f903ea034c561908d15ba1e843df93a081072bb45418a710d7a179457485c50df2135404180bf25b5020e2f28ae90bde2b2432f8ae50f2e2b8426a83f10b8a07fc07186e106ba227444d856d0106022c20b81e302a61814557482f8a321732302c5ef1592179457486f906a613ac2e7819d260a20c4413882f106608840e6878d261e201c3d190af25d21814622826f061215d41968293234a2a9256ec2b907f22fc232fc65f09ea2b7455e465f95da1794574865f138a0ae455e465f9506179457485ef15920fd45388adf26fa48b43f188110e761f8437b84eb0b9e0a5411b8aa5155e1e3426686a3033a48ac98793051f864b8c32f86610ed92b7e1378795155d2b7657285ef1592179457483f50b9e490c5f885e515d217145764adb8b8a2ba256ccaed09aa29c256bd17f155d2b569918ae8958b010c943474986ae05643a440db81b62b8c1f88ac481b70fbc06d4acd8dde067c260874e9587034c8054a6b83ea0ae4069919f2449267633782d1065526663758c80932b091c3d8861a88571264215498d88763ce24bacb0d17a11ede3db8f09077e3bf24b8ced50782401a40bc5630db51f662948e6e8f9f048c92f4271824609c492f47c187820ee47c347b787820f34843478187820f34841477f8dba35dc19447698b620eb22c9c1f122f916262c485930a611b2e1e083b91c2109f613e8edd07623b6a13ec3c104f9128e1df84a28ca7194ca6d46c78a722f5a35fc3c1079a3e5a358c5490b9a19c628f85170b3d19a6292851d0b3d194e295851d0b9914a6294851b0b9918b61ae87010bca1b922bfc35b02d24f64284c66b064d138e1678322894720e41e083bd1e0511ce2ae83050afe1fd43ae8115046a001c16543b389e60ecc2778e23220e386a1d9cd4708e6386c1d98e2a88e735841e68e4e88d70fec90d44638dda356a21ec11f087a188c2094425884a3cbc21c8f2c884b111421d9028871702841c585090a0e108e3b482768717086c1c587510a1a1d9c13b438b9ad2086a186c4cd03da)))) (q (q (ReplayFast.packedGroup 6 0x191c5a84687833a1bcc0f680f71fa621e20d1c02d09c2068a341c98f10da0fbc4314643866a07c48c546278dea0cd460c45d986d60db42e785d507ca22d21ebc3d71de9101e203940489cb0dac6cb43778baa176c48742cd86ee266c46381ed09ca00b44be84c306d626ac27093f7059a1f843f193630fae1cec4b5881513224a0c4a181cf03b246b405f811089cb0ddc4cd802d12fa130c296851b004600541b788750cae231c06584e101863bfc21c8f04896f0db41b784e1094d102e21c8f4e86ef102c4a189ab118e067414c81eb06ee36f44b58289122603741ac84eb005a25f42448475113a261c8f390ea88170ddc6de896b10ea0fcc011801506da0dbc20590630772032c77a440b805a25f429680270a36005421c843b0912195c0a88f4e86ef0ddc4d543d788723bf21bbc9a3005a25f4296851b06d60db41b785c50cae14a46a38c8312d60fc4843843920f10b36016852d0a36195c4d1802d12fa0dbc4d58529099e17148448439212508ce0f99390844b14e49b4855b0e9906c6594861483430dac1b68962833f1bcc92a419b866a4f220bfc2b9124d03661b5836f0cb61a82016c485005a036423e88be81b300b406c847d133d04ee1b687d881b300b423e82990dde07ac26a836d112e266c19a83650f421e643cd87410f1a204449e896924564c1405f826f0b7e429c06ac2ed052500b606c802d01aa133437681ed22ea1f8c408873b0fc21e3421a8299277e52b44a186a3235a4ba48b78dd91f86031440740d9805a035426686ed03da45d43f1873b01b2211c6ad888881b3036427e888e81b3133437681ed22ea1f8c408873b0fc21eec3c683ef111246b49159305133209bc1dd8899247a46cc44140d590f6231c0f9802d0dda13d4272836b06da0dbc06a87310e6a1f343f293a722ea12c46a184b52506129c6b388ad03ae1b5c45a930f08da0f5c97b88b881ab00b425b836b06de035436d80d903e61bb41b5836f1a8622e40ad92c902fe01cc09c8459096245d43f2881b25de1a1a06cc3350531035611281f30dda0dbc06c8459096245d43f2881b01aa334c45540d9827205fc0ac88aa81ab07cc37684e506de1e1406a80d91156056432e8f1327be4b3c0bf86830416047429b855d00a604e401790db08b21c9c258875d022a144c8ba92f102761f842ec930e81b3189c321868281ab1e143e881f325c203540bf8159124503560f986ed09ca10d41b78139005e116425891750fc21fb406a811b028a0364393413b8cba3c4c166868281b322b442088ab0342367496740d5805e10d44568d4311564c3c3438f130e924b3c1518559023a013c11981450e5a1d8a016c8cb005a06744a3402d914207cc4d586f3005a12c48ba87e50fa21cd43f080d5027604fc23888a10f7a26ac0f9884309ca262c97b80d9122e34ec306896f06a60cd41bb870f2592034c06b8f5881b30d6438780d101ba375206ac1f30de612c48b39174805b22843de89ab0de607cc42184b709ca0dac1b784590272232c45487e50fc61cd43e8873b0336224c0d8819f02fe05f419a8333005a183449689170db60d644c594a725c2035406880d908161c223dec36b06de056c0ac87bc833f066c1b5836d06de264c94184a7128e075c0ec86d70d3a1b641aa916f08da0fb4306898b12de381448b419b8336067c94189929127132c46544b7896e26ac450864111260a62454c6f303e651ba449c6f303e60dac1b7833527261a0c8b486a18cba1ef225bc64108a212dc30681f911521a8443d8d43066a34aa350c36d06de4efc2668dd9066a1a7435084a7112522a61b6836f118e13346ec869d0d42129c4c844b788a2190427a836d06de22a425384b7053253e48a587e30fda20443d18df5103a253c19a8892924711c449148a98c8213d434e88a9250612dc6ec48d186d60dbc47286db11a1350e1b5836f0cb619746a148a98db21a7436b86ed09ca0dac1b6836f0336075c0ec846d07da37ec266887b118e22a445c88b503e60d64702c15b0cb635f26fdc69d0c8237626bec5db1af937d64a789909bcf0cd45904de1a7ce1f8a6ecc30d251207cc43d4dd590f213f44b74add8baa2b726e8c6fb0dde267a6cdc81b25a125a645f917f1279258e07283ec92bf0ae414c495b818621e24abc0cd07cd1af61ff86bc92a7175c4b44815873620524a7c6a10dde1ad24a5c66b0649105627484e7082924c61fe81f7245d1f6e3ed88ee871700dc1c5491b9a76428a47fc6ed27fd22c6129824a90bf150c20647db8b8a23da187c561061d1aee0fb86fb07fa13fc3f387210d751ef649686db13151aee1fe836b0b360e5c03980990fba245c45085e51f464e544d544fd86d60db4641429992c622c414c895f053213f42948dbd12961aec3de885f25fa135c4a789310c1a23fc2ed84eb09aa246ca4047bd853213f449885bf09aa07a406191e50dd2257a14cc4fd0a520dac1b68d0f053113f61b58d9b0fb60a643de936312b50a664ab81ed0dda135430688ff129652dc27e87e10fc61eec39d8811247a24c414c91ac8fb7366c4ab81ed0dda135442f83fd09fa1f8c39d8d5b12611ef630688ff06d60db47958c8310bd1aee4a984d50c1a23fc1cd88150fb61ef491f83f307e2217c4ad86bb25f9366e011801506da366c4ad87011cde032c97e86170c32008c00a836d1cde) (ReplayFast.packedGroup 6 0xdbc9b18adf0b2e120c8bb861b005a1b640a981d7095e21fc46e88cf11c2239c0f880dd0046229206cc0d90029101e6de81f5020a1bec35d84bb1b6a13144b2401d802a00740bfc0972355007627e801d11320dac1b786db130a056c14c81f1002a0414438817f00e606042438735132e1e7437d921d21de246c6a7401d89fa101c00e8097080d007600a8599003a121c2418dbd1f461b6425b8bd709b235e425a8105002a19e41b590331efe382c8254407802a1664a6b41a18cc6101a082c10509ca06fc00a410589ca005424680150b3a0dac082839682ff46ac00a410582fe068444b8847002a01cc2418891020a22646de888f0986034c49880c310f504160fb836b06da1bdc8a8895f08021f9c25d8721111e255c08244e589ca13f6246801489cb21fc0bfc015090e05fa250c6fd0b321a6a0bfc17f002a1674250829882ff05fc1b58396894337440bf8495002a120c3ed88d511d623dc67581a2892b00541b58d1082ff05fc00a8299065e121c27e809711ba234446a88eb02b61bec24a88ef0b2e120c30b88e111ee16fc26281a2892b1bec0f8807307ea13fc3f28735110a07c400a848311c223dc26286a3088a4a221cdc19d1a6d0b3636e91b8833f11e400a417f82fe0a6400a8487090646ac46a88e111d645cc452417f802a05d41969141072a067c0bf866b07aa0a6400a8487090607c484f946d0dfa36f47d186170d361b642df8641096e13646bc84c908c505fe0cf839502ea450400a832d059a215c250860d241605fa166c32f0531067e14c849502ea45041ca8015065a0dac1b684a10cd646fc115819f07ce0f940ee86d328a214220cfc015090e120c0cf886d10ce45c4425419f82ea45040398015090e120c0cf890b12ce176c34182cc833f07c437d84bb12ca0e6c481819f1a9e0b3225dc0d307ee4644a4244a1a2820074291824d17ae099224ac17522820e540398015090e19e400e8d3b0c1a482c19783d5124a249c48e885717ae0fdc3928a6b07db382c7b543d5846e46fa1cdd1850d750b363ee871f104909d6110826283b717143b741bf8b3a13920d0c487002903662cc84e4805b19ac19440278dda45d2011c4e7028206fa00ac023059a00b429680270a3600541b680d90342195c0ed89470c8e0ec413a8489087605447a241db83b606846de8023127a0fbc49a41a1834203641b6836f20c60e6c21d906b05fa3d021cdc36d06de35520d0c0d900460b34016852d004e146c00a836f0342195c4a3864720f610ec1ea8f4e83430b34011839b127a1bcc06c802d096e251c34e864703410e6e0ed8dbd004624d4011839b1271076e01181db128109d61b6836f20da0ec483d41db83b6036401182cd005a14b428d86570a5209d44a343d5891205421bbd011076e3fe213ac6470b8a40620edc1db0a5214b428d802d0cae0b3437880d900460db449e89470992191c2e290752126068426c869d096d076e294829905720ad4296851b005a195c06c82cd06da076c32385c520ea0ec484341db922e21e48f588f681b3008c0168936804700b401180d9116d068e98291932295068626483b1076e3784a16413b9de64dda06cc2cd0046036409d84cf0dd2350c4558cd5053104ee06c84cf059a191c296851b005a195c013801506de06848a98151091204ea0d0c1a306d60dbc36d80d9099e0b3437486a300460d540ed88b909d206843f785cf0a021764461861b0b3622920edc02d09c1068e16680231a85068632386e928ad04ee01182cd01b222fc01688b702760a620cfc37712a6240a09dc6a303f209d206cc8cb00470364351802d03b6137c1ea852d0a36195c1668023002a067c4b981a1034604ec065872725fa1d044bd8831133104ee1b6813b1dde36f46c541a3817e030c09d92fd10cd068606c82cd0dd20674016897703da3f4c9ff85bf017e068a0cfc6e906da0dbc323907121161ad41dc843b107620c206cc02d03b6137c1ea8355059a03644c986a507da267c379819f270e1f842e787d7092a25bc0d0868687db00b44bf8993004e00541b7848902a222840a084bb08ea262a0edc1db0d460a64350802d12fe0f541668627091222821eac4d509a225fa0edc6a1059a00b41b5836d06de12840ed86d70dba12bc25381d909620f541f6870926c112861b6836f0d9e140425341db86da0dbc0ed9283095e1b641ea84b103420b3401684a10e1302fc38487310dd21c9c3a088310d6a2664323897a8e630d5416680d912de269c27586f10baa1ffc39d8727a2fe0a62384c2910c31128609d9263021d0f56296851b005a195c1668023002a0dac1b680cb027636f4250886710f2218c32383d507720f0483544a1827636f406184b1033a14b428d802d0cae0b341b68e6f0b7e4bfc3a08831094225fc374930489430db473785bf06d60dbc9ee896f07e60f5421c8ef483b71a840e785050046005438480cb03b61a84277819d06da12c425086e51cde04ec2df862d05320b3437a81eb0e4e1d3c913895a8e4f2ca468f470983b21a843848291235d1c260ed86a109de1c2425086e509620b342448727027602fc583860d23d607ac8bf882927691c9e74491a68e13073c28286a1805a0dac1b784e1096e4a0c36b869d03ae0764236868723aa123a343c023002a032c0d185bf033a0b34016868712ee267c43684d10dd2)) (q (ReplayFast.packedGroup 6 0x225e2c885870a61224e07680288003000400381428a4b00fc9a48d888827047c20940718a4a15a42b380710051176e2ed91e88d0f1bd434383310cba4e722c1c6dd0da61a6a227c44f226516061028f9c8343160c2838580811302240d04891813246aa00ac0151875223e00a9284911700545524889802a2b122c4c0150b110f7e00a83de910f00546a24885802a356220bc015082d043600a810c910700548844665802a1992440c015241921fe00a91fe90f700545294783802a1e0a3b8c0150ee121e600a94f690eb0054a4642d5802a0b52439c015246d21c600a94b090db00549994869802a49ba433c01525d9219600a92fa90c70054969485b802a43b22f6c0150bd9215e00a91fc90a300548b0483f802a20fa0b1c01502c5058600a8160909f005485b484b802a42aa014c015005114c600a8530908f4d8405e484585520a4a421cd8d1ebd0d8e9b8915526d10c2600583590426083c4958945119221dc39f8961157a0674068836313120c243d0483b925620ec44f48418426083c19e894a9077084c107833b22bd20d60f88d7a90531b6430d471f83da1c7a412c1ed11fd2056377908c8fdb1bbc98246b78a5e1ada350c52f0d4110ae31c842a8d8f151c363462d8a764db2276c1f52315138e276862c834b05a4271407f834a01fa3f3c6fb1ea101960328d6a8fbb01946e147db80ca344a3ecc0651c5d1f5e0328e288f9b01946ed47bd80ca37ba3b7c0651b1d1db60328d3c8ed70194719476380ca384a3a7c0651c4d1d360328e368e8701947004731802a0a5400591788e4f0d5c9d44725a93653ea390c1ed28011c7e3768fd28e131bb4a0e45e78bce328236dc1e721d51aee19a93b68d6f19bca0f46a589924a7a179c63105e51a8633788f28d23079c68a468b865e4c32343c6f527e11a0e8cd93ce8c1b002c30682b3056e2562306d2a900150b1e6918339058e24622ecc50503a20caa296c8bd07fa2122294d1b7211a21aa291c6ef211a48d4424451d8132098a28dc59b04cd13f6443895503e6222a272c38f19410c26274928c858f0834107832d06860d14445895d25864e9c03987e504ce206ca4b42c5a60a2162116c0d32345080e4328845295621ca0e2c1f515b902260e288348017002c00dd27f041e084484b93670ca5002e47e88a703d6002c1a98213041e080c116808912121c0448a86ef11f6067400d85bf05224c148d78d1724ca209c41980cd12021e343d184eb25d20d94387832d060e0c8c47c401b802a1a8c47e86ef0016229c0f5835300361474295820f0a4a536c8668619017e240436e85cf22fe13ac39c873b0f1a1fbc3cd92e906ca0cb41848ccd11f1022648a822d0406229c47e88fb0d460b1405f917f0e860222162c00b114e536c2df8ced07de043c480839126c508b610188fd114e07ac42893670186245437788fb23ca16fca6d4203914e135448a41b58d46489a005c915114e13f4272890d11f6148c005888106862332005c00b11f20ce4466400b91fa07ac40e87990f1a48ac97486a3033a1e6c40887a10e821e743c286f904060b1416381590a3604fc26a81b50d6e3f0c05093510eda1dac330800b045a0c4228dc8fd03d620743d087410a35148e47e81eb103a1e843a08213041a0c0409c851b89aa45ba27ec8a7122a139447e8213041a083c19683010a36220419a832f09fa244228dc8fb033a04e419688fd03d6084c107814d22be241c47c84d3066206cc48887430112122c48444e589ca229a27ec94b11f1139647e81eb121a245432086f911f6067435184d502de02fc32944c59e264b7c974408983da13343f68026810300540fd84c5010202248fe925a898b0054087918101c247f225dc1e721b24ba225bc5ef299112d62b482592275125634586910dc9101e05891f086df151c29c8f6e86db26c41de83b11ff10b7e0f681eb03d228ba14cc1eb03d221720dfc1ed09960ff461e419f97562be45ca93bf176104165d68c9313d103661ff83f1137100762a485cc802b04140df8299003a07e416f86f9002a120c246819f0be60db442380d910d2427c0ad8d3b109e218c8d583f528410db60df801d05321be400a8483091a067c082817f10fe2384472815b22b222920dfc015090e06fc436817f11d50dae04b94d6837f0a6400a848d090e225c0f88983003a04148c5879d0e6a060403991ab11d5057e0f8916b24f9036600e81051b6a0b7c24a40238a860dc200ec01506da16742418487037e0d1400e8977020a005433c836b06de3fac7f18fe71c1610ec21c8f671e3a0bfc7f7401d802a0db40df848d0906067c00e80d90531007600e8105124e26144bd889902be008c14c40d981b200542ce810506d636d41cb8073080e12566c38866837f00541b681bf24160a641b681bf01b200542438483020a51b47d18dbd0db212dc26c946b1af106fe00a848d090e265c44c81bf053221c400e892706da041400a909f0df634ec6a793a500e646aa0dfc015037e0db61b68105002a067c27e848711ca21fc475815b09064b240f988e10e6a1f949fb88f686db01cc00a836b1a2223ba00ec015067a007206ec6fb10b500761b5836f0db600744c284fd1132056c14c8105002a120c243897b132e008e37d91591185007600e84fd0046450424a4023802a1bf400e829906a613f4082836b06da) (q (ReplayFast.packedGroup 6 0x6660ea81df033123d64b182628203040426e48e9810a47b2451c8d311ea23a438f88a292d72e343518bba92d3038406f896110ed259e31b830092cb150c2a3853f1f49258e2b4877692c3052c43a495f82f23e824aec1791e99256e154826292b30b64177813692af2224002812e92ab19d441d49538b7a22124a7c1490051252636b894892970ec477749498b7a23ea479c17103c520a600b88f283c307540f0810a8d9f1b3c41449478672251699c8396928723ec2c0494186ba0ab48618067125924fe033824a927b31f4194493b8bca0a54005835d0dfa19942c044f389e6279249cccb1171924de19d91f4926b363475d4933991631a42598c84925f2c145cf8a85178252b45dd492d8c42092a426c441109924ae426844522a51e1e17e87868adf15bc6484927a846293a492c9d31452291c9df8a4c924728a45258331141d23ae60f88eb191124765ab938a923711c448cc683072d245e51b83f5148d2456843867d2105244e4439486922310ec2228f00921f04bc898490d9d6610e4756490b87723d0a484ceb1076e3aa2483c5030401240e24184e0920331c4568832f185923fe2208445209d23f621f8f3491f719cc337853088cf119c8bd48f787f623da47cc5b90b0123de1fe8a3c91e7007c0b948ab911222aa477c1d903ba1cc45f9911491d70ccc55c486f83a60774437819891cf07540f0811291cb199434d48e1830a06340f148dda7f63b7246acfcf07623f42468c67d0a6e2b5a234c469072d233e30e8e6e8adf30941998abe863715bc18d48cd8456057431b831f106214c2465c3352779232636b86cf0d35231e230917a918705cc0f148c1a55a338a45fc99d0691064e12a91d0830f064c0c387b4917b06240ca81e2917304a401448b791620ca245ac417095522ce0ea81e1022122c636886dd0c3122be36c863f0bd922b6096817291574ca418048a9a6464fd456a48a798ce0cbc61448a585662daa450c8870959227e2a49326913b441444cc3bf07623fea43cc169026d21de0e9921290df051c0a5873090d707ec07181e290c3134c0d5485d80d6019c0f1485b8a6e42ea42cc54323051fae2ae8d568e5f11143f5872f004521364268437087e3d4a426ca0b1ead21260779122861b1a8c186483b867221e2419c3ab075216e425542c58a820862034c2c500d11256162849490630b1466b47ed858a431a2bfc2c50afd1ed616294c08c6b0b1431a47a3858a44aa3bbc2c521391c4616292168dcb0b1499f4637858a18da32ac2c510b504be162812e80bf0b1402f4621858a44da306c2c521b9049e16281268b030b1437241e3858a078a0d5c6e9270505be0ce86a302dd05160f587b522dd046e08d81ab028914b603182592395046608c92b08a53158428945238ea61c2c32244fd8a32167a1d9c0311b010b161628da1076513ce1fb8b9289df150c6a044738c4a0c149b890c51a150f1e2a18e30878b188418743c38062014c03d4393860a1f3a185c569116100de01b91c283231a640c84309890612141a442038406325a183c3f9192d0b1e31584728467056c11942c5858a0ed416342c59ac20b12163c3bd1c290b1627784f3220e0b141e183cf1a7d0b166a883c51c690a9e07291cf07d50a660f8868b2822056411585752806066a101c3f707f2330208cc4f5054d0316328864d0a6101b67d185992876214202dc11910ee0464101800b01a201b402d8359042625844a288c903ea067406289a50bc61f747d189a90dea42343ce87a10f0a073414c82c7066205641628fdc858f083c183830b259e3e9c162c343113d0a664b0883b066a0c22101c00b0566258208cc06d0406002c08c82b300b6183449785e31f46257437488af03d2008400980cb0caa536a08cc0210026212406584d510ba536c32986ef10b216fc98288330f46046494e420380da080c14c886f0dd62174424852310b21e6c40885c5142d0a6614c870110ba016c2f1884910b2186426a81eb0d46498214cc85d0dde21ac29484c90f36204490f82c4840701b402d82030bc6002c068820d041e166c30d82671a46185c373870100e6026419685bf09fa0a648d182c712a90a661fe852d0e8a24ea101c29907fe23044ac8203127d0a6614c800b1182256406187768533002c2eb8f2b0b8a4264457406d909a228c47a806d11ae080c4694119865a0462060c3fd0181085e37585c515b5031637c800b07fe030c8f9405b818a016c10b83f31165085e062805b042e0fcc4b64217818a016c1f980c50016252415985230f421d046c889328407205492487a08233166c69140c59092217443b886100b60fbc435848908fa121c10140c1899246c202dc393109a0e4c43b88611092217414c821710b221240ce86ef00160834107936729b613542df87ed23ca1ccc9598831018a030414b87bf268e3d84787805b023216021c9c00b07260acc497800b056622bc4b0820f26ce135406191d9052e3b121c9c711042f008429583ab26ce2264109820d041e08447668fab1f923f7c7b58ff7014200dc10b85ab0ea21d741e38fe51a460c141c9830f1fe10f1e13082ef05e2400c79090070a760f1a44cc213041a083c108826305de3b347d58fc91fbe3dac73e8e5d1e42014c050811d0b011c46036800b01a223d445188d701861c42036c00b052a333a034c06d00d1) (ReplayFast.packedGroup 6 0x41c4748bb4964b01fc30b4a7d802e0922296c2d900fe084c0b09265021e22c430b83290a5a018c8d98279011a218a469cbaf172a0cd453e407f852201fa27bc60f0c2215a44c541318426042408380630262078a03fc07f164a4d8a03fd42b0b96058410985c911f6234c27b807f155a18cc00a44f78b96084c2e488fb06b6183c308863724ca21fc2b4832880ff043c14391b3051a234c2e581610426172447d85bf03ca0d6c042808d24ca1b3c3bf85810dce218c06f8847073230944978c7b154a324c27b807f0fc21a8c3dd8b87247a2d9263dcc7b1731324e56d8c7b07de068c5c34c7b97720cd453f4c2580e626063b0892f154a285c270843508e2282c4c08c1f9b1a3df24c0cadb07de25ac4c04b258722043a469c161062a0c4c2e582130b9223ec49e41e583ca4782227c4af089e2282440d45b110104c6098885682c305842cd88d2954f41041e4903c91a7058446991de93374e3c27c87e50fc21cd43dd92c9151648f455848d382c20084469828f28a524a6907819b19cd23ae19a8331154d163e2c788ea91a747840b048a3975e31ec5ca416182c246ec592416191461ec40b08b25183e2f944948987154a269c06480c7017e228c01387e30e7646b4010882303f60e541c788d3133523561db903682c3324c592828511461ec460f80c9018e15d40108c2519aa2354040801902c20e544b048d58a56002c87d88d499ab1d844978cd5154a17049c58b9d16ee19746d44c25984a228a66acb7d173250445dc4cb1a09a0efc81e4c9385222c92642c13103c530961c7936291ab235444e82971f620efc7d94b25964a043a611c27b23652b7656e8a7c983f165c4514c1d9e9211148404b6b879a34ba592c39511452b5e5ab8ad6955b1bf434d48a38c2e0a4430b810f00e616fc451802128560e449e593630ec224bc5528a1709c211c45058aad12d626045cc4aad87de0602451c6170b7e1bf401088a30c35293e583894a9147228c5f940218042293c5568cb10b36477c04b93aa955b0084592869909120d22010caad23be2c9434c834900420cb42428b9915fe2b9c5b58b7d1776520c5dc4b25955a185a573c4d109aa331255bcaff253a07ac26a9252955b0a44527d1e1149e043c0cb84870691293ea1591e1149d2a765738ab9155a1a8c4c0c6ef1301293e1a4848300422656196894b97322bfc53f8bab28ea2eea499c6a3183d20de443863e8de7260c2c040218042079441b4181a71e13e43f287e30e6a204446d818102b2308c6128c130de64c1246dcabf15521bb4982487ba5724e2a41bc10f012e0086010883727b621ec2ba84f5065a121423d92b927162e744948b9715b6287a41bc837240521ee2468020906f065c010c02106911beea0484dc8d1313242658b048b8329e49df8a60896713242658b3880ff1bb48ca942c8043165c30b920108f2165c30b85bf09ea228c37e85970c36178c042856b011a01cc30b8adf132a0084196848300fd05ce1e0894a80ff13d427085e110fe178c36785f301e653e4012807f018e0fbc2598173200112ce26484c318e905ce1f784f9251e170203fc3ef09ea532403f893309661bb455b93a5183900966348c6115622cac376924480430cb42cb8c930c2e1a5490085970dfa186c24184790bc6185c2e586cf0be603cc0398085072202340b981cf02121a2400a8021004a5324527891c8d1313d427086890df60fbc64292290fc21eec2e092bb0992132c9d28b248b8341f482c8ef71f7a4d5402e83b9247a1702344c8370df607e434448378992130c64d41738dfa4e3c1f7861b0bc6236c30d85cb02e6178c37186cf0df607e4086883716ae1a268ba87e517461cd434492c7153920de41b807e82e71b8c0ee81731052009443d4cd39d1e05e47a44ccf8b2e185a666c22b02ba018c8d3885c996307fc144870108ea23a4658825504ae481c9f14cb1845605748c691cb0d9e1882649c6fd067a0d1456f8994990b0fbc06e4c838c6204da63ec5e5048d30f605c83a882234994088832b01be084c167802890f3111c2298878987707cc50f4c299d720e5a60fc19d1af9254e36b89529833052c0a3802897e7177c2f080c50b052f5e53b827c979f057431040bd83ae02f40b14aa589922a925e1c2fd00092ed61ad81630052078c098832a80ff00a453b807e9767105c6e34b7987064d8a5b5cbab27162e525a8c6fd15da00542a7869a960f29fc5cc832f16f92b765ca832f16f12b6e5c983ef1731230e093815080bf017c4614ad7976a12fc57f4ad597822a145cf8bb11766164e19a8592958b005c1c64aa589aa2bfa535c0e50719294e01e8ea2949f12b4257844722611f063e08d18942f3a2c81e83c11dbd282e53d8b93175252645d149b182b6066a4d5c5e51aed21ee43d8029025e21b24d4cec907823f924d3cb0315e20cc457a49a58a7637e216dc32905b60caa4d1c51f0719267e0b181610691266e411887502c2247a4cbcea108723a5a4c9c349129224f24c8cbc31f81263e1d58e6e93170d6c29888fb0c6e51a24c4c6251f31261e5c18b9f06622f024c2c2e105da0c9a4c1c5650ced25860fd896122c525fe654923d181525f61e083b11d9525ee01e8f0a92e70c9c4b986d10dba42ca4bbc541179d25ce47d832692df23ec8fa496d83ba0c6415841df872a21da0ead2a309e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a12423ceb90ae21a0a41fc637064920d67c48f750a7236cc1b842bd8a760af23e4c33528451cbe06f884689f31ba427c411b807a1cba01ac03502351ee6985888e8ee3145c44546c78cea1dc2319c01b10c9188600d883e8c1707b487a460586ba21aa2edc03f25b116f60498087012e016c014456b84562f3a2b3c1e71a6d13e61999472895b132c30543e3a8b6218a16dc449265906fe78e8f671e663fba0cdc3e91d71005674482910029055e2e5802100b621fc4288572804b13841898130802b008401286fd0b2e186c24182d50bc6532400a8487132a13843448130804b008400a839515da00941a482d500b601148a3899f05b500960ab80211d12172416a81bf075600ac00a8349072a1b3c576832d0b9601cc02d82f105b2018404d8011004a0f8c380847d231204340aa89ab10da2674216815303ae12b425884f90ace0acc53a819b16e1159e57a8a790186528227cc9f11392279431389ae87c700940108e890b920b540df83ab0f820a7c2474025802a0b6417782f1037e0d24181832d00e611d4238802482af008474485c905aa06fc1d5839515da1b3c2718287233a07640ab41bf802a0d241818021072a0e441968e890b7e01cc2f19257224621248c4861b01360334373804305e20b644978aa5034610d423881c109f20f8c67a81bf0f4a2bd21f1c0fd07fa2a9a0d1c92f154a13844a5817307fa068a0e0cda7077a1d8427c83fd153a159c41a81c102b60f8c5a645679666322c9498c4e89f31d8427c8a9d124e28ba27cd38b09f114b695c8ae7099e2d7227cca1b146a1c7c4e7440389c2100c80780e7a5722b9c5a2402b92fa3fdc1dc8ecc802b3a241468021072a2bb474485cb00b600ac556864d002900ae01584f9005609f441180e700420e545768e890b96016c3809189021a1784a4844f984fa31ec3e08689026210a614f84e08057008416a8e8914ee495c04d802b0722448c0ee839515da17cc214832910462cbc2a3821b0ea61c2c5a7857d0c8a15747d7442980420b547448a7724ae026c021802b072a0e4489181dd0ed2039c2e4807300b64c448e889730aae10a459782e5142e125c4ba8d8c8853178c30d86e72312448c06685bf004210a4247843518f600842f982e50d1213e41fe86c71b1a0dc47ca93650f5113e60d18c7a885331ec2388761257245d43f18811125e068c98281bf15e5068e49789e303462792201c9711e4a3ccc7b640e79d12179407382870559039e1ca8e890b920e4442486cf0b9624ec201919d03ba17242f280e70042016c13e882304863c8c43f4403850e3a2216ac00f22250a2614483bf29950a2681c83b12081079645b8cb082c3530c3da86d50c3105565ca89e905662da2088cf31088a410a013c6331905008601381ff08ea23a40aa91890bc615ac1cb81550c2e0a4401381552312025c2ef8489090e46bc5e881110042208c13e4111804e05548c4828903fe178404b918d011a2bb4474811082ab009c0ff88e908fa1224243828925fa166c2c2858d08520e548c68113021e469ca3380df0ef248043028fa902c2177ca6484af004250e454d932d02a9058601386051162177c16a832a82ab0a2c180407f80c22ed2013c16100fe19ac01381e502aa2b7c201946718520caa201c15508060a440b0807f0cd61bf401381e50c3649944d5832a8807185c0aac59700ff05540fd816102ca01fc01381e505220a1430b88b123660cac66691ca82ab01fc148815487a30f2480043999afe1f243e7415583ca01fc14291b30c2e0584458802702aa519c19591cb24ae0c9c19680bf03272adc497415580fe0a44744407f821e01fc0aa85cb0b9205840138193041e065c8af4193832e25ba0aac07f02c251e401392f9032e47d203fd47900fe0a3430b407fa8f2009c0f2816100fe185c9b0926515da1b3c193832b03262de40aa43158052219c423415586b6064c31086e700e605540abc6fb095a2b5c0984155865a16fc181839914ee4d7c04e82ef05e21d84012843508e2100c18a8fcd02aa1a240ab836515fe1e8426a87bf12fd055e3b0852d157105563b08567271e13e44cd87e30f7220441e888db0d8e00e40aa81570e0a38f218ac3bd0ec20c542b3ca9d0a5a0d94494879b02b6204466c930518b914b663c8be71912313c6318b331916196c0ad835912650c561f7938b189231a438f8b2a804b1384012817306274ae45738afe82e740947a490811f26047401d8272804b252c1f7887b004904c6040906507723bda040c3bd02e501fea3c91b3050e185a013c02700fe333a013c161004e084c167808080e301c476983bf1d9901c61e083cd2009009e01381e526c605842f1807f0c2e22c403881311d72308c0378567192614b2153cb8515ea12ec5cf413186520744153407186260c5449e402783ca084c161807f0a5a02fc06480c702c2058c6128fa911620ca411582cf10ae0904592813110ce01c4168858d10a214c44978761154a2adc63d80270fc2443c3dd8adb07de2bdc2ed923d04de0e642de4af794ea2bbc25d8b6495b729ec5c384bb15ed2ade5528aa727162b6c50ecb85143a2bd2553caff17322e340ce8ab6916f0ef45534131818e084c064816306b604c445b4c258a5a084c0b08313164a30941678857071e53ba649c58d05a930960b08313062e031c10980c90212) (ReplayFast.packedGroup 6 0xb3636e89488307205c247407f94ba33941fb8cac808b005405f8073121200840428109020e011403f82cd0ce6031c411887d1eb631044cd8857111205240938df117b237b46fb8437030618040ce8b8e8ce7041c084835d0caa236a166c07f008a0054484810702120214010835b024e215c00d8cdd10f901fe1778045802a24240838109010a008405f87c9008a01fc166899b1eb6208c42b829103ca4f1c145800511ae0c042288926859b005414288da80ff011400a89090f920214010804100fe031c1f1899b0ce6215c8e881a480ff01144848085002a010406383e3050a0b32022c34912120054083835b021200843e4899b0082031c4cf81e30722021442b92150bce30f446b812f11c60a1417682f10aaa011445786ab00fe1b744c946ab863647446bb86ab0b0122be381847d0a0221345ec4045808a46e418d88ae91c70a4400a48d7825a32123e4c909010a1f2443ec015018e041c020828505222a8441183e30dba19cc86191d1034a215c478887d066a235a3e4c34906b6242400a80c7020e04240428021008201cc16c82910f92267c42b9215113a441c1c885e68f93083c55e88f111da21f447187c911ad24ae4438580921736347b34909802a01046d1809a909b213449546df8dbe1b5434d48f992120f3448548db855e4df245bc8b707920f2c76948b7a0220f3476746bf8d7e3aea44bcf3320b9222e2da88f88e8b1d14807477f97562eb420089e88e8b125c46c472f892e10b2388c03d00723a92362cdcb07fa0fec4f745cd8772414a231cf6b200e3ccc79044038e2224b2059c3e707ca4ab40e981dd01650a7e5c282b516c902ee6758a4e80c32a944974045917e24ea012c6c5244d00562318403010a0e4414f8025008a083403080151d22499405d882305f6121c1ca84830b0613846508ce31071118e14f8e6e8807100c1c8829f004a005445b808d16dd100e14f8070862b0d6c4a1429f851a00960128391030339bc0c08292811b4ab44674025853e100c00a899b072201849b080250b622f448d78cbf105e023468d88970b0623242418479194213846af8a770956007c898408d802a32fc897808c8303294c30e408d802a0a7c01285b117a246bc3b085bf011a24a463d83fb0dee13fc34487e3102206047ca842920f9060663d8761125e118c982867d1721023614f84030722005401285b117a246bc3b092650b7e0184039892f12fa26045528ca1255a2a243bf83fb03010096046848709060092046c06104fa0054201899b053e021404693cb197e0a1c18a872f034a0f8c166824888070a7c00a8061005616c45e8808d26c246bc2e68395090616c474f84e1080623246b7892109561da22e6c29f002a018401585b117a246bc4d4892918f60fec76683cb154e5404800429f853e018416a8391002a2dbc9568a7704fa16fc2e68483090e25f4270865f154a04c22e6cc9d0e7e42e449486f1066a197c4f28b850e8a2bd214fc02b0b6201844d4805b002a32fc41785cd1a3615244b888db0cfa222c241913f053d222e445892891b73b441e0900291172f0458184c393e235345ce43639b1a3dc2030c391156e01841b1833d065a120c243801500e632fc143913b004a17048cd8c47230d0d8e176806105de1a54241829f890e100a0e0cd0125590186176806082e7130c60e406187222adc17780150382266c0309265011a0d24196807302e6345c23a847d235e038c43382cf197e474419586591eb62f644938a0b09a2236c27585d5173a2e7c5c286f128fd05ce00a806124ca0e541c8834906060cb417882d902e6328495686dd1aee24f20b9c173086a338c6c68f991b1a3ddc7ca83631e1905ce2708ce302e64ae44a5406183820e4400a8b6f255a018446780d483473b141dc8fb880c307041c8801516de4ab416a8a770f8216fc1a4806121723274431839506060cb417882d9105e068c23a847d020a44c444584251b121d4408a87cf1e8e3ccc83d41a38f820a7c85c860303452ade06a8e6f14a6233a030c04305ba01820e0c2ed038201c401585b117a246bc17882ef080610d4553cd8d1d6a0f047b541c186920cb400a807305aa218c1c88071005616fc53b92ad05e20b641778cbf105e474455e81c108fa44c446c8b69175e2be44f48bad0d7b1bc435e41c180e216fc247892f12fa10d437581c0930b29c42c047c98df21f22435c27b10d524ce33583e2864710e47ff40bb84520c8c05d85bb11f60f8a191c22912660b844c283230ce64742494ca8112522e6a551cca119c52a767f68fe50bf23faa529d2ad26bd276601c8a5280c301845b748838dba1b6431f887280c3218c16a809b11061b7403044fd8a4213f24d5cb9f056a2dca3c3c8550f0d0b1e29c82c6933b3c7421d8fe69337006c66e4995a7164ef22e0c19f15121f9c2e08f5a916f011445b8b6e860f1004183497f968227641fb8b5892fb2c045df8bb70e3e2e3a49dc5ed056124ce9be91b9055e3c8c2f64927977e249c5cd4929866a2ef20d7c1af10d1249e5d68a8129562ef246dc2b51eb62dcc5b88a7529562da245bd147230d223e55e848e9117222c32f86011545222e44580fd121a0504580488b94ba2764a558a3090f70cd453d42afa626018c98880e3055d21ae121853090cb2bd438f8b84905f149c4174863802244f22e0d2450b82)) (q (ReplayFast.packedGroup 6 0x2bfc4f68bb716da1af45dc4a1987ea2742331cc371886198c66d4a1587fe33a24d3d077087242122e6c3c10b9924960d183c107623b0a183c48f124a32e41c08306931752bc609498798ea332464d81c51499259e5ca8bad15f235344f4488fa9464bda268c4d1099e2c12252c88f069104ce09984a483930d640e4408995e22bec57e808915e50a9e4f480c3054d20d61dc8039106a3e32488c0391d7524364bf89d707f22cfa2efc5b11b8d16e62dc90fa82af008457c89e917562ec49188b88828f055c246814689e7244448644f1887240ea0b9caf5018627920a3c1570912051c135815702e6008457691d709e224ac4c38be5134e2a941fe80c3090a138477b44f19546185a0b9c29102e506666378c2b0662330a0b9c1470c2d052e0fe9048828f051c14681570296128c0b0c489090a13820a5c28b028f098c0ab8173029a051c0a584f302c220942e486110a92183c010805b09121614270898b142e24ac4d38be50186132c1fe8ef682c300840ab817323e20a440c6818502c105ce0ab8877033213c40b988250c22183c010805b0b0a12142ef887e904b0a4c9af8e6e82e70a440ab887709e2098c45891d71f5200846c280bf10ee4524244847b090a0e3c4b384e1224605540f285c7130e269c5f28173104a0944255496790ee0084244838f2246171c7f28ff1200a3dac7908e7d00aa36922efcaa712cd0a9e57c8baf171228645ca415782ae121c2ef85cb054e09ac50a81570e02008402d8aed021a50f44114ab98666304a50ac2a702ae1c0450a827d0c3617842f194c908ea2b141cb4a15854e055c38080210c3617842f184751a960e5a41fd04307823b922efc617054f166c2cb82a702ae177c2a4860f0e021614411835b0042016c2e4887f11f620fa153c597054d13e632389e8854f055c2ef85490c1e1c04010805b0b0a285423e9135154e26a42e4887f0c6a0a9c0dc805b1316055458689e513e226bc4f989e103e213e2553c60f129d285614885df8b2e177a47fc42f12e9177e2cd85df02ae1c04010805b11fd282e0618a1492930f0483c843b1e9921ee1df8ef508763aaa2efce910b36177c4a4854d02ae1c04010805b10f6208a4a4c1570e02008402d82630bbe23fe411858d10f722c450586188bbf055c3808619219a177c37ed0fb05111a26617832f18e518ee199833518350fde228894e82af0fdc0ab86fd0042016c5f9861a87ef165c0ab42a7850e425a0abc02100b623fc153826b104618ec2e485cb11f60ca419281dd05a213c40ab887f10a20dcc1c1861b0dce31ec3b0868922ea1f843dd82e105c60b9447683f719be21ec231463b8c2e0a9e47f802100b6166c41182a70b0a163430786110b9221fc4c588fb062a18ec0ea42a791fe00844118c7b071e22c4194832503ba0b0c278912305c60b8417288ed07ee118c43d82a7129123fe55388ff15722a8e1468aa291ff00842cd8ab90372285c25888fe95af27b44e489f30e3e278a55cc291154d2ade4f289ed19a227ca553ce910516079427084351b1a3e0c1df8c1e91ff32ec4f248fd91fe23f479d46c18d822c6c5338333166d2a8e2f98b4f165e14ec5518218817b077405e4aa38ea61c2c2be855d1f620f047604a5d816a078a06ec3fd01b9296652c83cb079a413252ccee307923b7a529c45309c1282e19282d110a1267e27084aa91ab267c1e488d4933f41341da9038932707dc0f689ac904b2e2c412498d931a411a4c4c2b306622d8a4c0c7b50195255e4a489ae914b22945cb487b92920cd443d494f8f4617aa4a5c5e5035d252653c82b314e921ee5ce82b316e113ce2f287b887ef23b427983f710f62ea22e3d4bf174a27b2093c5c7043503c6078812692871bac399492d876a3fea495cb1f13e1249e8fc860a9213363473a48f187d603b48e541b99cc206e47f248ed935e27c419a89e4913715a444d41a9802e06a442e48e391f60c9246fd4690f61236e2a5859e915f049ca20419b833645ea444c05510bd21f63d780071a39214e0a7894e907321748e548318bae214a40bc87307c917c622884e08947128c41c413187fe17c205dc0bb07fa506205dcc27145d020604080bb02611f9e1f883ff146d1f26280892b09bd1afe13d88fa8d5720c400e407f80fe1aac52c83f919511aae1fa84011481170620b8c3c8aff26247bb44af885e2132163cf9108723e62147cebf0d7d02ee1e58d6c810b0fa48bd40639eb605045ec4015872a0052022c417095d005648480bb010a018c022848709060054010899b10ae041c084828f0afe1d8401080bf149e1f9c95c9175050a1f8c9be873b1eb63104a0b8bd8851f0cb400a802100e60a149be85c08177005448481070212011433c80410d56120c1638909002a031c0208085008a1aac4998483090e041c08480bf08f20e443e4820d051e215c2708817017604bc6ae84411b9102ee27080bb1f75205e56e8aa08f9300143e482f309c2293c6758fe91f762b723e4c0210b062a8c23146ab85de0cb44848015008a121c042848308f21a5414580c7020e042405f80050d56215c4ab88d9033d0b1e0a888551242049c6e2815d1b9a36dc1638db88d5714bc46f890f11b10abe2fc8f2880c7011400a804100c6026c0838109041e215c355857f055d1aae00a804100c6026c19e82af850a0aba339c45b1c1d) (q (ReplayFast.packedGroup 6 0x14843379468947f17b48614783872a09d205ec0bd0f0513c660f84f12085269e7ca89a71b1928e677e83b920d50ade15b8a1a900b20141324831a2ae13f431046d796de31ec49488ed080220c42d9ca7516e20cd45b3438391f614c4439858b047e0e0c2b941f783ee50ba141c28324ce469493b86d70dba16cc2ca8314930b2c745a483311659249647d878290d34d0c06186c0909f08fc1324283a4ce08dc13c828304c60ca4049816284d34ce413447c19e62410c7998f7c8acb13542b2471193b6191c4ee41d387ca0f9c36981d28d970ae4a474673803e04dc20f83ac8b9b07645d983e681db0fa475c80ec835308ac0ae85211d32244c0d4824c8b5b16b41ff83f3195516b652d83f1147d15462a883ff07e6327a2a8ca5107e228e222fc65b02b6435422f45338cbe2efa234d0651f263f54840821f1e910f8673f80fb1d9d0e9611c88688347098457d40f580b620bc993881702610306060819701822bdc0608015034619cc05b80f5010e025c1d283df0bf90e960608015016e0db20d1c0c1032e030433980f5002a09542f784690522020207ac0c115ee03040cb8673236a15442d68e9f105e030404b805b0d96005412a80870126068c5d9853301ea0a1c1ef83e107a6005412a8533016e024c3718097120e078c1d2843508e2114c35e89850e22082405085cd002a0954421833900be045c02e93451b5917366c68f68874b241c1f0805b05de118c1d2847517ba236459243a5891e13641d2884e8a674a0423441a38522030400a8673034602dc01541a38182005412a8673236a154429986cb052a1f0410c87510eba068c1d88925078233fc77341a3834633fc2e68ee88ce7030457b82ef0182065c00a8255050e0ab41488093010e096c04b805b0d9601cc196833905e22bf423e84710ce604c41f283eb01d216c45d981dd11260eb420f895895fb0ab457e8463005617f426f8745164b0f0435e4a2d91260faa339c197012e01cc1968a2d0ce52c8623e912695fb426c0e591270c8e1ba457e4b1f9b1a3dba58dcf2108763ffa57ed09b06fe12e439f865d02b2433a573c27915cd11a623484b6930f261c5184af7832e0d1400a4673832e005412a825b1f563fc47b58af71b1210d43a88673091d0f7e02d8d8507bd2bee0cb801495ef096c6d34097812e2bce04a8014945b426c1bf8c87257a4e5a365c39101810b7637487268397072c51640c1a402030416e869908fa152465f882f264e46d435882ef0522016c23a825d0672260c36587c901011b2e3658004954f113499641d383a61412522c3f1056a31823f3c7e714920fcc64c42dd85220b722b2c4bf19c10cae99384e101010b7608780c10d321ac406082dd04ba0e3c2a4832d05e20bbc02d882f264e205c52240b3a6be02ca16ec32b01821a642a48485154e43fc897945516de0d242b282dc954f0cac238848501820e3c34c832d04ae016c2a48575003a20bc9938771102e04c457b4987954e28ba195c0c10d321ac41a1832a92db21348934885905e260c355432b81820e3c34c8549091e0cac12b825d050e0cb419c82ef00962bcc643909b06fe12e4893928b0532261a195c05b0a9219c487f945516de0d2444282dd855a25b4141832b05ba0b3c02587b895ef321c84d939718760dfa42fd0e510be3e62579c6211d322b9e39882aa95bf0e0c1cb4acf94c22bfc88f8afa949b29347924a8797822ee42668b0294d7030c57749859b1a3d8a4b3d0011dee03e474746098de2182242ecb03018627c2060c0c109120bc40608cbf10ba20bc1438291051a03044c2826705de0b645358b6f090e11d423e8ad512ce23648078e41005529ae15582ad03ba1b742438a86949b39c407c8eae930b0714143919b27d603024a3d24b1641246e8748ad091df33a464882b914bd21965258c730572331a42ec1ff11d20e5c23a8a6b02251fae3f5882a838b07141cb48358a022612042c085072d11a630e90c8871300cc01e8e6a81830a1c06043879b4e0c1e42e8a3c838b20d475c40c18522043c17880c100b616fc196828d05b20bbc025891b10ca0d0c133834506720804115848f02ba0e5c234846107020e241c3933909c22134477830703c6105c0e248658b7e219248dc32d08c6246c1a18345091e0e5c23088d9060d03b61f383e501da2cc248dcadd194a2adc4be840117762bfc5cc896b05be489a432cab712fa0ae432f8865173123de230842e826323dc09840c185e20a34060485d81f224d241ac3392671030617782d9197e246c0608b6f0267251c13340c1997e12141008483086a16fc19680c104560574099844709ba124461483390eee127c35e8d8d10691af66c68eb4826704cc22c40c18ec2099c55b86c512fa24bc35e883101822d9a099c2010456057442e833902661dda42ec22b02ba0804124885d026704cc6964a4588c64ef45268130930f072c51a45fd99960f2e1e583bd1d9907164c381c50bfa31bc66082b9148d17f69e085fc838b32545228c6d038a32f22fecab31a0e2b3a094c2ad0c420aac36e86d90e6204a42fe4add97622eac5d689e9172a491c57c4adb8e62430a562c0b514ed2a9e1fa8401144d28f66c68e7894770fe46314131826228ec1f88a3c8c07180c37686f719d1224e074889280cf019c1f54aa39b1a3e4a526cdb507f60fbc2658b408d7b) (ReplayFast.packedGroup 6 0x2b1446b405f80d20c02022c04b0b361b3c146806104ca08ac0ae826d0126026404385c905220a1c02d8afd08fa11c4100804500be178c8918d0f0b9a28b40ee85df083e12aa02fc22b0b92172c02d805f124a08fc05e81d710fe432c1d3405f82ba016c0408bb300bd0116025828d0b360184136809908fa08042388afd086a1b3c1328093010e01cc2e485cb0522016c25884510ef2294c22384170602011403491230706033412685570112163c9a18869126102263e08a5d037e2d3c63b8b2e80d308ac0ae8ac51256017e56283ab003e017a030c04b0b36172c148828700b60b641788aed0d9e01842f290972336138c775823b10fe0404040406185e20b64025859b0b960a4402d80612312178c594886d005639cc24b85fc80c3012c2cd86cf15da0bc416c83430672172c148805b0402018443f81010c7e1084044848f08c2244c0d4945d012601a2044c04b0686016c030887f05e2166c57686cf05b218fc21085cb02020ce4148828d083a2514049839100d302246af808080c3012c2cd828d15da17842b8813280970184025828700b601a41c786b10d1a1a5c24380f480d30e542a485c90b0a18443078147113613dc2e9919d03ba25ca030c06100d2123400a406180d20054030804b05220a34242848908f6063c0e384e1060210bc42681050bf901a60348061052216fc2428489012101a603082910b7e06242df8291009601a4030828702ae11f40e3419589aa1cca034c061052216fc03481898906121c048cadd15ae138418a40698b7e0a1c148804b00c2055c23e806911a623b44948475012220bc65f83ff04860e5c4238683034a2dbc898832282af25f43b08ad7037231ec36b8603080213fc8cd88bb0fc60ae432f881115ea13347c7409180960a442df882300d306e456b89af00d211f44f440898bc628b2030c0610b7e0a34148804b054e0bf424482e50b92172c02d896f060e067c04886cf050e121423d85f1032a0624701932d094e44ec25e909702ae2b5c0448081018600142ef419f890a17c456b81b912ce4ae45f24061854e0bf4172804b05220a342df805b002a2bb4367830700c204348c484e30c9e29440cf43078c9a1dea153c04b050e0a9c18382e3031e264c1cb4307854e122402585c905220a342df83010d9e0c1c048848900b6121423d84e1085e129c42684bd1b1a3e4c1e08ebc860f4524242847b15ae13842178967095612f2153c05b009619941488015060e254c00a892f154a0a9c5298966860f012c146805b0cca0c043678aed00960a3400a82910b7e016c030847d021a462427182d1033f091c41189a50372255c034815480c300540308ad70372259c63d84e1088e0ff421a8307106d012e0258291091a067a18dc4e10ce630ca0cfc489090a065c270832d067622340cf831589a2259a153c9af139227c44f294ad13d9090e74a8efd01f2401a0abcaf902aa0a9a034c9c913e651d44f2404b818200541488287051a16fc02d82ef05b20bc4025838700d217948ce8adb03b2077409b8157050e030484b919d01d60c6c1a4824310fe18e421384e3091d01a61c382f105de030400a82910b7e01a40abc48702ad01a61c382f105b20bbc06085c90b96005414885bf00b60d241ad88fb00d20c5422c86110c1e18d442681550bf9116600a81570e0207142524315852216fc02d810d02ad01a602d85cb0b9223ec1ad84e109be1c0408685210d4e244c306863f062a0e5c24d8ae3120e01a2086c7010b9621fc2c2810c870f120c17882ef002a0cb4148838708b211f44bc841d097a259c55b497985e20bbc1c38459080a11c423e80c1002a0cb4148805b10fe293455b85c712f2259a1c3c05b0182172c2e4834911f60bc416c83870a4211f4080438780b6030400a887f070e29362c28ade870f030402d887f0b0a172c4289189086a00541968291051a2adc2e38386946f04c460f8131207a10dc81d4a198b1608ec13249a5802a208c7b38fa71fd639ec0dc89a4941b0e540a347eb8a721faa41bcb1b1b4d15965528837160912f62b28b5716ba12f45aa499395ca051a495c31d03c522364f089e913da27944f989f1125619740fc8d2087c30acc5b1415789c22b5c44680e707c2055a446c4d11119129e25588b5094e02e492b83aa911b22342228a4c8a5b14b4073497f92fe291c1f98c9692ff0fbc1fe8a3692f32a1c5678aa5106f132c5dd410189ba040441b496792ce0f8658e83e092a72bb436784e312a503d62a486ab01ea0d745b78dc08ccb172c2e485970cca2ab22eccafd255912961a485d90949254e1cb8eb9028d03c66b780f102a1229e4bf88a68fd700cc3f543df9b460f7a2b2c4cb0ac924ce19e89329277006c49d460389ea180a3b8c01b0ee122e610988b8922f016c0108978889f221c22748cd8dba254a3bdcb510c2d174e10988cc8ba317442e9851284071dec10189168ae7162c29840bd91f602f22b8c58b072215ca133c58b072e15c4133445f8c8e117a4a2c94504cd25fe19a8a0c87070b441c144ff932613fa47bc44b11ed24364bf890d080225fc50c890c8407100410148bb925231ec45d87f317252bf61c88afc8ae709542b94b1d81fe03f47324afd871e09b257bc02f1cb2111488b8022932707cc4c94a5d9b1a3ada2efc5df14ba1da253ac2371dd9216e33e885a94a3)))) (q (q (ReplayFast.packedGroup 6 0xd1419c832d052a447411c81c72372466c01485e92992256418d833f097a11a40cf90131e4a3db47e5821f1ff1067e88e8021277a025406d84bd045603cc463891d033e2d6c2ff872483ab24246c68a94838f1b6414291b88317038407289a317a10586232890e821b0a5c02e842281bf2af4973838c812b025447380de82170a2c00240dfa7b6043406f848d0912025424281fb0042042c06380c905160a448ea88e909c2071c33488748217043404a81fb0042042c3298968821b05840c581fb012a469c0f192cd0c0a008406080df091a1224a15828b038e19c45e8836d19c604346b941c781c202540ba80f3297a147c5e881c681bf475406f809528ce07ec47483432916258208cc119254d071e5e58f8b00fa438c6c441b5853e2e3a0d4cf31087640ea0d3c8f504d906260c48c6e833f3a6c7cf905f27ae42420c9cf4d0886421a0c4cc6107ea31c20becd0d1bf902e605c83aa82af106c5ac414f81820a4a0a4c5430e1904ce41e81330a82424a099c545107904367ad84cb151104064bb8f710a6a3dba07ad411186a1e22078cd8d26f103a65db85c5177503564f785c513e502f68fc869081271df4394406d803a477c036801d086a0bb4048cda701130efc1b1406d803a021c458858d071e11f4241848505da0d24044834906b622c47d484350b8e0b64497806d154a2a8a044d257224603bc0ee91cb1279021e00e861680db0cb44978aa50ec2016c22388710c7e1604373806d0c3a035405f8087143a2e62043c365271e1e845c68aff0e8246b2036c05b00da1bec0ea886b03b24672036cab719ea064c9c7817280bf400c1f68ff0809728842064045930e4ee42008a3a803b012c00e859d051a01142a7805f01823a7c8da82650b5e08ac0ae849480d3492c533405f8096007402d80450a9e01b2022c04b003a16741488287051a016c8d583451122120c043809304ca19944648479090e20bc27082010656145c04085fd00b62ecc02291331ade22d43b44045860201a4217919b12d900ae5368ab0803b00ac00e8045090a071a015c04b051a022457e801d0a9e011402d81c7005610d4224845108fa02f2015c82f264e205a00ec0910096011414880f5051a0a44022808901220a1c02f919b01e204342df801d0bfa0f2c4d4802b12e2137c44f8745027203a40808a1514bd040608083ff191a2d7c62f86ef141504064e28a5b0e22289439f894281d30f044d9401d851a0a44025804501120244143805f233603c40868afd0b7e426c05b81cb02020dfc1f283eb27ba20fc39f87090b6203a44168149190e007439a847504da4e5c03985bd02b605f416790d2821b449c59240f18122012c022829101e203d604c848929b2152419540f1808a20bc143805f23360244146804b0112201457e8291021a03c42fe84630056401c2d0832281e308ac0ae85bf213602dc0e5837f02020f941f584cf0e12410c77e8f990b6203a48408c871b120ccc434934f106a1d4483d831f022a1f3c813405f81ea11d424480910112012c022829100b620bc02f87e70266052414180f10bfa00ac7208a771ade23620a4c8a907fe4d0a078c5ad06fe040419a80f107e20fcc5184133942e09f47208a771ade25d202fc0f509120244146829100be118c0158d6f14ed017e146804b0112024407a8475008a20bc0998489021a201457e829100b6052413680870126053c4348283039604042678a39210216c453b85c1120e35bc02f414f9df23ba475d93fb1c15052623a828d00960224402822b02ba0114148805b0a924c9c0408a390a020404141888482671f0489984f0821b012c148828d00b6307c49a8da710d20a0c89341018396191c84d40f581220a340258089100a08ac0ae804505220cac41784e10a2e1524040826d074e29dc5628099003e35bc0d3848f040223cc16b4091851a012c0448805090a11f4025828d01122bf4148828700b60244229844b029e052407a919b145a02dc2fe40f5886a02f6044804500960a44146805b146e04c449a8da7154621a41418c8706fe426c9ca84b2812308ac0ae848508fa08042388089051a012c022828700b60c0404885b1197e007405e826d2336021c049824d17660b3c18e889303c502f62d883a7075600740d3806904d902461488081051a022423e804b15fa111c04883e507ce1b640ec86fa8123121423e8435051a0224180822b02ba0114381804b0522016c09887c1126a369c51c886905060c7c84d86ab0cfa269a044c04501810186291821a808b012c2cd8287051a016c030826d0132024c57686cf008a17948ce8a1915b607640ee887f260605243c340458096166c3678aed051a0184132826d0126026404380730b92172c14885bf00b6011404491890e0204342e785e3165252ec1688f230f0e1b1c0e883010a0a190431884b1106e1f744d4809107e602f480480f103ea03d465781b518ad03d619a86f50cf62aaca2c8aca81e331a45958c6718922ac435186e903ce0e6a05ec6bd01862cea048c091201202f492580f1066a297c0da8a2481e3271c0da89b4817b28cc50d8a350dd252ca048ca431452292c4d889ba81130114270804b051a166c030826d0126172c57682650456026404385c90522016c57e848f0d8e0934a5d85211c0602241bd912301d222aa044c20102ba03c418082d70102) (ReplayFast.packedGroup 6 0x1c17c8d98800f395c00082e31bc637340ae822b06b60d7410a82ef04ca37dc36f830505062e040a68b77170602544c484f8800305746e684571b3236243ab88010eb21cb43a881150eba1d9c10e8d750b4600e405f8cfb00b2395c222803519e20a1c6d880a1052e0e2c13b800700ae000428685110b4e16a486b81e7046200dc16e864a80b305746e68d9919f608ac1ad864105ca0bc46f182651bee047418282c900b20b2c5788b7717060a7431481ad06c251622d1cd4905a70024085423582ba15741178bc305a6001401f87df00121d446a98d310eba0c1411a4473888a11ca2d0c009000915ce31893188ae315a446f4561841e21442f28a5118f9157e230825087cf224c1f340fb9da603ec802455981f203fc77d43118042025454040a588c20292151c61713dd013e29e8625005e052420d8a2b0d5e1ab43d3804f0f51082e330873d0e721e143f7855f0621046e01e84450291035e1df8e94814b111c397801f1a49013e08d83c703ce04549b9819d26e2189408e820b088a00f406b834f0b4a144c02785610ab21c9a027c04f014a1c1206bc65d06ae056408e820b007a1e443c9878f0f0a206c0e687ff1c724f7c06b85590bea168c15185dc8ac31d2441093de8137025c04d41498292008a2a2c25b002900c60188f0d005e39e2152c5d7054914d619e802c846b09cc00382348a5f150499887ca8a470edc1df90668a2b14e432241fb877e07ea21bc52f086d13fe004865489eb1c0486641f9849614841078515147e09120fbc1f909ea1d8404a81f689ef1f2427043f78d260fda272c3cd1291133e1e6887a886f148421b4211842221aa265c1c301ed12ce266922d12a21e543f185bf04de1cec6c98292894f16641a28bf287df1fc4340415782ae0fec1f78b40894b0efc1de83b120dd11a62ca857288cb079c0f481eb136d118e18a801c806300c401d8e6c88bb3d3c22e83bf1eb911767a783c105223aca22cc395010f00840434061807e14ec030444ba17e1d7a0d8c7010361110e229800923e2011c0c68d6e886f19b448941618c620582193c1dd064e24fa1c9c3c91259090e8ab867111c505f659a86cb139d002605f800905f20b4a004c009017e08bc17e80471b121d4408a84891b1a057421a892102a20bbc0be811704860e1c1c98e44848700fc0ae843904863772004ca53001237241e482911b9d002605f82f905a608bc22182fd02ba0d6c1ae804700120bbc2258435087e10dc1c38dfd1c8a0c1449080950971112e05f82f91b1a0b4a004c28502ba36243a88767007e02fc11782fd1ca2377c6d782970522392c17785a51be609dc182800904e5110e37186d50c3606462cd815d04560d6c1ca8191028d10ae29d923316e90aa613c82a90dba256c1118880860f038c18344279b1a39dc7bd88891f09109663d83fb1251108e025826c883f133c4cc441d89aa2662168c2d114a1063604a818d030a260220dc44510b1105e0798857009a20f21fac3f114f50eb6316817907590fb62a283e58062086a1d6d0e300f90e863ad86450ebe4c7c3e98dfe870f0e847bc803f070e3eb41d6902d0aba0e847bc9027182a3f821ecc55d1b121d4c38587510eba151c6eb936f1bf10f2e021818f16310e1e1c380f307423de47f083cb205e409c07e8ed91b1a0ef41d8902b2042101c2d8933508490e1e1d08f791fc20eb48168d890eaa1dd41f283d91d064f5c80f8eb9052a0e1c15f43e587ca3a0c1ecc09707b10f961d083ad1bd201cc136804b07b3007481783cb877e409a1d6cfe1072a3a0c1d08f790a8e0e3c813901f074f03fca83409f8faa073404f845c832714ec02a819287430a34817828b079a3b621c3c601204d0e0e00a80950039061e0c382d486f7025c00e40c1a10a17cc2fd80c1210d067e12e819e824f1504093436d8442208a1b1c26500290cfe08f802f0ab61c1c3e185d10a261d7c20983a101ae0f6219dc00f133e0eb2036c02100d9023e0478730865705d400a432383e2196c19a8d26863720343d087230f7e4e840814315812a478400a810e860f025400a8112854f0a9c37b93fc854f2edc3788bb885070d6c411427d807e2762054ccef015234e2121c30504e508ee1b693590bf904362b0810c83f70f246b441c5821e00720cfc25304be051a0c9c03125e5019e99c8067049904ce591836280970bbc02540f587e22ac415a8a8c8097043c1a2819f04ae09740798291050a4df44b280f502660e3c44e804b0bcd04ce05b84e481eb0a440cf825704ba259407980f5071e2274883804b8e8a012c48440f5833e064c04a876128ce469c12b828526fa0a441a2833904ba15d4196802101e60e3c48f81330962138421a8471088e08ec4ac93bd10ae265407a89a0826702543b08965004203cc09993bd077a07144ca85ff254e504461f4193833e0a4412b828526fa07fc0898345016e519c8d3825d12ca032419c80f308fa11d41c781930a02090c0fd89590476219c0058a45122d090e31a842b0de5064e4b280f302660ef41df81c4826708ec09983c9032504ce7478f93142204ca11fc1ff23b908ee51e8a1110bd087e83c83b720c5067e16c819e83f73c5455a8053152220f455a41c59d363e7c6fc8fc4833f0bb4a2e819f0389071e7b58e7d20064f5c7f8419f821e0a14063829128ba083ca3391a72422)) (q (ReplayFast.packedGroup 6 0xc1c8874287b710ec94a882a85d7011c04a8920820f2a6c04a91f08007000c1ba80a90e9e041c28b854f0ed60edc3b183c9266a1f5a083c0030e9e0bac04b805b06ea0074083876a85d702a4001874f08920dcc99783968007000c21d82eb07b6048a175c06503fb02a417587cc8007000c3d3870703f9000e27384e907b6104420780030a160dc21edc7c50efa07f694b81fd072a1f621bac3750ed9048e3158123082902a61ba874d0eda0f6c05484390e9e1114032812f808e063454d40a987b61d34133876b06ea1db4084876f025e1d3c22583b70ec64cd42938d850151112e1db8763092e441c05285e6825f00fc2978d9e82130dd4145876c820f0edc3b180b107be041c0848af3025e212a1edc2670ed60f243eb437584ce0f343b542678522118a116c543004644043d4850f0f6507f63ed84eb09d2396a0f9c5fb00c106463e38812820b152c349859e8207148c84140dd97b2041414a80e680eb01d40aa807501ce06b4893407597fe01d42ba81f317f6039c4fe8be3020620543cf88070b8a181a03acbe317fe07cc5fd86f901ce27f45ea88150d461e6c40880750c821714359407583e62fec03a80dd03fa2a3c5f1832f178e19ac19680e713fa1a6c37f819083e701d406e81fd151e2f8c1978bc70cd62da4196800b0b321284253864d260e0884427887e8207039c4fe8075090e11aa06ecbe300ea121c07389fd01ba2fe203ac07517c5027e1c78069141901d65b480e713fa01d407389fd03ea2ff437a826703e611cc5fc8701092a0da43ce881b0fa21cd42448a8f0be611d45fb832325ee50cc8e48537089501d61f980e713fa07d45fe86f504ce07cc2398bf90e0212541b487a10f7e1c8c3ce881b09122a3c1a985f3120a13b42e785e317de13ac069822d02060f6c03b807508ea2fdc32d815b064650cc04f83750a6e1fea276c1f308e649345fc449596524822239c47304ce4e3a239c0e707fa27f2235c3fd17f1099e5fe81fd151e0cd45f141fd83e6067c5b441f3961e2ffc5f18bfb01ce35344fe4191853a2fe20c4c4cd0321039e0738b69031207f45d5418995f200845d683fb176217144a88b8881cf062413391eb02fe02540f98021001232e4004876101ce1be462287a10f361fa4408846b198a320462c426782fe0254547818917fa0cd40108bfb04ce4f845fc4267812e11cc0ff810f240e23a41cb8d290516099a239c49517f2062404a8a8f17fe11cc0108bfb012e08fc5f785d50aea062437c8b0f07e217146b8929c892b06245ff8495277e2c3a24ac189012a2a3c239c3350b3a2ff219fc5bf032108ce37592dc83130624639817f172906260c48be283e7038c11b8f1906720f5457082ab1276025c2a6895a831306246358b95012e008463880e3129a19e404a8ab301e647ac637833f07f607cc0ad865b0de24f9492c921d0fca1f8402a881b0f7608ca19fc32d001208dc78c933b127508ce0ad865b03e6496488f86f1258a287c119921d0c4615e4017833f1eb1062604b8189172a1196178804a831306245ca445d812e44720c4d165012a2acc01091eb14ea0624637915b1835115e5d08bad172a2b0c4f4416182c20f041e68fc082c33b1c1df8ec4800300040b044478002230a211c00108450636000818c809700040254431800222ba0d3c001034d100e00089808803000441a43f78002253a1f0c00107ed0ee60008838876b000427b43a58002235a1cec00111150e2e0008402870700044b14363800223821b0c00111790d76000849486b700043da431b80021e8a179c0010eed0b7600086e485a7000417942cb800218da097c001025d0b26000858083c700040f1429d857210043f94287899a07b4916910d23590176220805c850707d415c85d501a60c6c27642778042338a11ac5ed23710486090857a846300043f641878002061ca0d421d801e007c10e422f801e08ba0c8c7e30e761f843c68191235908be00f8ae6843b0e943dc408fa70208dc36e82750562069404741fd83fe0c1a0fdc01d21c107860fe90c0835b00748ef419f8b3645720c8c7fd2455057630b8130829f122400a410b88f610ba054c447086102860fd9069076a41fa034c5e3255a23c202ec43f08b90166129915680af02540108243104500de9ea8514806b025c11f402ba006156c7f84009801218ec54f8331156500263448ad2800f229c0158ac8800b119439f8068800305740008005000e36e401a822f1a5e08d46db80091aba11cc17d8dd2806b001401a4007800a0bb400380351a5d001e05f85a0800b001405f82d2800b0d74002935f050e02a2002c005000e0cb402b8095003a0a4a002c005006e36aa002c00702ba0a5c01b80051a66360c1c8838b00ba37aa01bc007006e053a02bc0010aea057411583630009001e1768005012e0bb40028221000d00de00085750739001e00085750dc61b541ae8b6f07061852002c0010aea0574115835d04d6051c0f08b6e8003001c0008005017e22cc00e835d217a02a2000c03700020a2c459805900ae0a341708d31079a379202cc2ed2269015e0ae835b06ba0c1425c819f16ee0f844f04037800e00d40858d2e806b0f046e04007800200240038d2f006a373c0c883b9113e36ea01ac001000e00245b54007801222cc0ae822b06ba0bbc0c8878316dd000600082fd0002) (q (ReplayFast.packedGroup 6 0x3f7c08e8305024a39f4017817900a60d34389807a824b3f7c0b28f6b060a3624092875082cb097c8018fdf02ca234480341658aea0cb411582fb04c904963ae830f07223fc2071c097228d03161cb8085267101e60fb82df166501ae791821080cb14d40b681a5008b215c9c64019808a2b4415a8ab28023143c00c8569061612d412682950022019401e8f671cee0e3c7bd8c1f00aa03fc03c939b0e261c5c28387070eea0df41f882be80cb00446c6404581ce246a008c01100320c2c180813512e90046032856b0032466421a8011004f16742f5401180ca01140088027039e100a032c56900320934071919900ca152c25a8095086a0e3c349911d091e3a643194065803215a412684b50a1e442c0ff8b0d187223f2022c169096a519c035816903a20c2c03281250632077402283a506010116035816903ae07441c1830b008a05940b5817100ca0c64092822b0406090c2ba830105ae0b0c142863d23360314125886504a61a2c1288c2c84a7306c6258b2d098a31d2128c68b0572283a125c9bb15a22acc4058ac08487143c18082d70c7a2c32101c3190ad505a60328319024a05a20b8c06b0ad200842cd91cb049605c4247870103f505ae032812500d60c642b4859d049605a618e830105160a34748416580ca049403583190ad205941258169063a15a412591cb06021534113894b0906167a0b2c065024a0114035831904a6059411b830108e222b20b2c25300ca0c6409281d103ae15a40b282f280cb152c3208319024a011403581dd03a2075c115820f0aea01940b8816b23320c2c25a83830b3618cc2b686310ad6167406280050c9e0a14861919b0b9e080c23a81310351080e1018c7115a2331c3458c2c8407080c62282b90df21e7450789bb1b36292a101c353183631cc6258c750cba1bc435183ee80cb0c640ee81d103ae019425a83830406430ca3382850ad5080e18c81d100d601948cc81d7070617bc2a581dd0c66149c25a9467003a1bf42b540658a960c640eb8569041e05a418e80650406090c12985610d260162121c54b0d260c740928319048615848ab4243846e02dc06242038c62094422684330a6216d4450406583ba0744169816900d6083c032824304b2080c42b85690d1e1904092804500d60c640ee81530aea430c124859b018a1c0c1bf909b272e1a1432d881f0d761cdc0be92051641096614282028487152c347806b03ba094c02c855f2395019619082c90ad2083c032839d0a96221c2d7831903ba200c1f0855882cb0c74180412583ba01ac0b291cb024a467413c806b02ca472c18c8125071e07740e8919d09fe21245eb8e90824b04940238203863206162318e90824b0c640358045024a05942b4824b063a472c0ee81d103ae083c01481850486120c27541858a92153413c8293016235bc22988d482cf02c400e828882cb0964129859b024a0114035831903ba0744107838f022615ac0238029016210c41f3843508fa04c460f40c59ece26746c64045863215a456c825303ae074412c8165034e166c0b3809503ba083c0c286410a9618cc2938631018a193c2b5801d050a466c17e8489008a080c60f4045933a26340d485ff255e0114486866305be0d420c2c3190ad22b6412981d703a209640b281a70b3602540ee81850a1e0e3c2ca8485091218cc9568527060250e4586820309e115b642b856c8ad70074748455f84fe4672047ccc718e20cd4568808f09123302047d3cd18e2331c5d6832d066a2b440478a49264231c45a3914d099a33221c4c03f0711156652c910711a9153e159908c8a871bd43778ce88393030c79581c9033a315229bcbeb13f22fa45f68b0b17a61bc406194e8816702cc149452f831a35ba254c4ab09521b640588ca1106513e6291909087eb0fd454043f3812a00841888a8514c2310485a8a7e869713e41a540d981b22b1c1f989c28a2b289c1f88a3086af0ffc1f889d081674ab4059434d8eba04541a692a4839b06740e68793069d0d4e1ab835306aa304a090c53b0241144654285c51501143e798850f077e3ce2287c3c105223a9a286c22f194504362d5810c8a1700e4019803f1cbd13e654c833515710d2e1a58c5287a349741e841ad804206b227bccf513d913b60c7913e89d70d8c22344e997422e4c5d48a7b0b262e8a273c6010bfe3c1a253cc6914820ae465644a1831e4daa24acfe51cfa3c844af8ffe88e7012c131446b908a02da120c24112650b161e483bf1f2503ee2ac80fa83c70c840f1427184e20b12225c18d00e10c7e36589f4862f0c5c18f8262888315ac1244411a0f23e5c8208f4d12be3a4a105c02100b62142005c295001617b2001c00304150fbe00183ee809f000c02741c980060722207c003261d05ee001817a87b7000c93643d180061d1a0e6c00303990eb6001870e86eb000c3f7436f807e25ea123c247200a0ef48084247877e0f420eac36f03a907f62f28a51048e051a091cef90bf63bea084c44904a102a619390c30ae101962a5831b0a61000e032838f00061d0a032c0030e861f6420781090ede10443de83750152048c3a78573082a01941d680f31b09048e1ed806503fa36249a08122882b11242af4411881e0424054876f0fb21a54208806507b61d3c31884491b1a11043eb80a5214a1d8c1db876a88230bdc054440f8fb6) (ReplayFast.packedGroup 6 0x11f42b241fb866a07ea0ddc1bb238d084637684cb0e95083680b84451e4d081e26a86488407114c27640698b3601a20fdc3f1050507e625280a08037006c11a418795e6061a0edc2070a51072637c854280b3153402c41c783e2379a000c4490001070e28c843680eb039c03a400183ba00020c6c047031906ce0e181b2804b00945f841c383862c0a0e2c701004207ea0e1c02103862ee438081fb17821354010885d173a1bbc4f881c317722dc42a787a10e8211f42448baf282e2a0a0e1c1c5177a0fec5818bc1172207145de86a303da070a0e2cb03172206745e086ed004203dc4f841c389921b320d9cbc1160607140d98bbd173a025c0e182b5223a2dc20e1c1b3177a2f040e18b02838b130c5de41c38386134c95041c3973a48d43cd881113322e420d9cbbd178217140d9413f827e203a0d9cbbd16062f045dc83fb12a22e420d8d23524a21b6a0cdc381021905de02a92f4821b21cc65040af8b8a08ca015c02b013b025c1ef4067852a019a015c06b012e00aca0d826102cd00ae04b801d0056040c29183b120e500ae01580230056025ca0d80af013a01ac0bb8255003a0bbc1c893551b121d4c385935b021a41a20bbc291051100ae04b941b00d600ac0b38255003a00fc1df8c150aba2642015c09700550436086905b1f6e3cfc2ae8e46821b156c0bb810d1fae391c78d41779f82391c78b406b95e6506c16a80ab015a0d82024c005009201ac0b887a10f321d0488781b7036645bc06181c313ee0a94511417186ce46f42a1406b810201ac5a58a7316c2164c5a9406b8dde0d9c3cd879f1022201c4cc806b161102065af833514dd01ae4cc821713990126002853700922ce44e78b37166a03441ff86e903b501260248abf191e31fc51a815b07fe0722024c049146231c46468c5101861ba4323816e809300ec7958a1a8027128c9938080801b0124023800f05de0034231829302ee233c2ec91da801b011c02482ef001a004c00788531832010c09c810f003a0a4c1378197028e185c8cc85970b1a05c403591ca832f001406e8533031e065457a8b01057227220cac4d32381063e4f18b8505722e3a0bdc23704e905de2dd8e6e82d7330415c8c6e82d310e47cd41218aba04820a1c1f9055504f65b7826d04c615a4126412f85ee012a092c03f1221047e9b588b4823b17942f085e314fa5322067c3bf1d09029e8e58b310c25028e2a682dd0b3d01ee5db938b1735017e34985ea807b166c0d8403b8dd617140ca402f867e182a015c01d1139008e01e8023005e00ac800843f200e1a4c01d402b80be00f4097846300be0be402f802f005639f401e838f1fe201547b58071153605d4292405f805e008c21a803d1e42111438c9006805f008c03d8f21005e047c051802b1cfa400c7b58f21086a00f49a987590c62017c34a90a5033500be03d802f1e42008c051c445200d00be011807b05f63c848018f6b0a7608140158e7d1fe20154017803d080a36fc9a981c703261d443ac875303de04f40bb87070e361c2c38283a1019e029c051817a80f70be40e2402380463c8417c8f6b00f61024803403b889218c42f54023805639f4011817902d63f92011cda702d21cac0158e7d005e008c1748143023a3f7a011c02b1cfa00bc80380230f5e1c74092803b200505a60b487ab0bb63daa0b4c7ab005639f401782fb0046401a0b2c5fd026b0a44123403d9ffe00f480381350872369a09ac765007a05a408fc02b024a400a01ecfff007a0bf421d8f20807b00f4790807b9b1a0bfc7b5403d9ffe047c0158e7d005e0bc47f2817902861ca438a803d1ac6400a01ec02b00770e3c0b28e7c805704d4790802b032e068c00a900304b63dac01d807b005604d4790844505e2401a015cfe5026a3c841ca9003007a3f7c01590070cfa4dd2015c39505f600aa01ec395005600f41749006807b04d47908395200600f4222807a826b0e5409a900705ee0bfc0154135831e0e548018203002a038c12d8fab1fca234409a4203872a0716177802a80df114c250402b80de00ac8018f6b007e0f2c7ff807b08720bf4803406f80de058e231807080df058c01590031ed607140378396838b39f42a38fe51f56381c4158435008e14bc87341639cfa014c02a8fab1fe201be015826d041e01bc75c90b102c60a440e24163913a091c03884530162011c20388b902c6112c88e90df0a12123a015c02b1e41066e44e80a5048d04d61738fde824b066c2ba8397041a10d40928f2100920bfc803843f087240047ff82ed08c204ac216849b11ee3f7c8038fe511a23eac463889306c60542092c575072e39f4222843b200e3ffc17a84151fca04d4092419b9cfa00cc03dc19b1e4214e46c68f6b05da3f940eb900705d23f7c08e91451ac605d473e801501c601ec7d541d78cfa08b20cdc53906e236343d58f6b10020b9c17f8fdf200e18941768d0b1fc905a67ff843b072a401c0b4816b85da369a0b4cfff0876047c73e84ef1fc900ae7b58d890eb200ac02fcfe50e363dac09c8e7d04da12546d381791cb20f0c80d8ff11f561184052819a80573dac6c48169200e1d44383813900be19e46c68435203610ec7ff83910c623fc401590a5113a01c472084970162116c1d483d306f1017e1c8805e82d311146d341659bfe3fc2092cfdf02f20f1c17d900680f7))))) (q (q (q (ReplayFast.packedGroup 6 0x79407382892062410488384970a7e015420681a914ca0bfc7be411581b64ef408c833503ca0a242288d0521f5015e12c80210d26045417880210cd2152c0f282e500ad04161ca86930a9611f408286571b2a1c040fe831a81cf3a141df8e86811f31c404781b701ce2b4448081b10369023e0db848d011d06de0738a49168e07a466481b70375023e04780e781ce31c404a8ad1066a034c0bf8cc681cf31c404a8ad1042632d40ad8b4703ce039c65c8487198e1bd432d835906ca332462d87990d460674207878d069e0a841d64213968e11d465b41ef833a07343fe83d083ab03940ff80950862111c0218c4c805f00bc38f41bb8186081a0dbc19d18b506d65248c71224e33240fa81b50dde316c1b487a10e8236445a341b5949201d4068912703ea0cb40478b47199206d491a89010f3219ac62d86a3033a0f6a0dac48d011d06c648b832d066a034c66383d524ce3c6413d858880773d6c0da803b1355066604b8464827f04fc87d88b6832b04c4050414586960ae4057856e827f0e4c1bb40f7919a0b344c140d3977e04fc4f780f7150207bc0cc8bad17362c045c786ef0282134ca55819d0d4606548b68145036606c41378739065a2dfc5b7919b0cd62e9c06983da81ef2c0409f89ef036e2e3c0ce8489176e0a9c07b41b7971e122c5db813f13de249c5df419996022efc23e8bb7027e27bc30591f9171d04fe5cd8b0103320c440f88bbf036e2edc266860b277e1f8c39d8b8f12fa0c348b684bb0a7a04fa0dbc19908fa2eb20cfc233229906661888199176e121c0d98b010466189a0cccb01062245cc5c7418b83e2223c684417d837648d20b4c5fb07b23f02004c9850012025449188a30442067c00e93cd02d206640be84cd0b6e31d41988c3082fb07a488891f718ea06246254169891200220b2d16f221a452a09bc2cf026d045e0be831f194d042e8508bdb0566288a048d2ad016e3282045c8cf0525022693486bf24cd014e154926680930e3c1ca802300be4ab4085816504ce226403880b100923284a33823f0bce1b7436985b5092e11b4044808b090602442ca804b1542522c44180c90442014a048c05f04ce0e3c024808b090610d40858ca1013e2fd4048408b80be05941ca8049047e1382044c4510d26123a024c05f02ca099c085809f011604541c7854b0d264ab41ca802308a24cb4258822105e217c4550826308ea08ac0248089077e10ec806411588a20412045c02304ce01c408a8899080e0a2c6c280890e8a236404590fc822b10d4145808880bf017c11d824680bf008c1ca805f04b2043c44c85b9297243ec118801a80bf0074011889900e243ec20391070a4e0454098847d00be1d143f341158046226403894b90162166c45884010b8d042e011809500b61214244810b003a226408b85850b1a04540b48530822f008c04a801d113201c408b809502160074011889900b6121424486c508d205a61d184d8822f02c404a8407071e4ab424684fd022e077c1f580950196368c111851d1de252ea08bc34309f9045604a801d0a32148402d84850bc622c41da410b803a091a04fc8b10b2e166c1c7809f1092448c03d81dd127a0d2203dc59b1d7201a2003d34311520fe4003403780f63e9408580e31f8e0e541c89095210e418480c8601078200dc784829705023f6a085c3950132025c24490870c2e1b12040c485021501ee10a901912ca36243a9870b072a42541c890871a064182029c213012e0254010826d08d215d435b82cb0d82163c45485cf016e12b200dc053012e031c040811509ba0e8c258802100f6006c381839c8037145c01082850a4e006c05f8095022e06cc671892f07e63d6c54494ad050e2e1208bc5270a3e0a2c04b84710cee11442298317060101ee14285270a2e006c04b846500420cb405f809500f61d84497829f015e3d6a029c097018e020408a84dd0746014c04b802105e2012c129405384b2020421a828b0042025c063811509ba0e8c24f80f30e060e7448481170456014c13186711792103208bc4350a4e14ac28f828b012e0084079884308ce11c40ea86770ce208f418b887910ad045626b826081030a142938517003614ac14580c70962032405f8259012e025401084e11a0a137c0ff823f12ca124424f849711d2044c42b80cd0316045c02581a708e60c0c1158955059e0c0409c811502d2022455081b704a20fc40408b3484a329a45958b430b262cf20dbc095004206dc39c873b221e1e6c132817104a231941528be084a30fc4333825084cb07ac0f38a8b0cce2ac20b4c0f3012e341412c8965022e07fc29385170036012c0d38303059e08fc474851f0a5625541c68115012a00840b480e7084e00645228cc7066a31c208ac26504321d4408a803f1b1a09cc1c38439204509ce13987cf20f509967bb8f91058e0e620b4c25904ca0efc0b4426583fe025c02581a7059e0c0c12c896504321d4408a8265070e1f3c1df908e84cb09644b28097009607fc0d382190ea204544748955071a0b3c181811701e644e41df89972a0e10e480e418b88ea062a0b4c1691f49062e04b802103162f44338839684c308fc1d44259812e4802129cce3004504163498e030209094604a802115262fa419a8c0c849707a406180ae848711d456a4235847e2e82119c23309a22be426a8bb08467) (ReplayFast.packedGroup 6 0x3634774843503e601841cf8efa835300cc0a288dd072a066601981451dba0ccc0ba8e6302f23aac0cc82671df50666011800d1d760b8c58c81db1dad05a61c78ee88247008c30b812301a504861778168806700cc0cc801303520bd434a8121036506a60cc80131df200cc0ba8edd0352038c762855d225a1fd43ae83911dd20c3c18282e91dad005e0078017013506a60cc80331d76004c77c8539024a086c3a9870b263604aa0ccc033072a00cc0ba81990a8a0054090c1251d76099c77c825500463b14091812083333be477e803302ea3b7409b8ebb01c63b1442d88d10ff23b5c3d6841b05ce3aaa09bce0b02570e44774403382ea398c019813703323b740bc8eab03523be417e8efd025608b20d4cebb00263bf41f687571002151c1718ed7262a04ae21a83d7025605440068022833304dc0a241699dfa052675d8f331d55051675d82ef1d560bc47998efc826f0bb47318edd02f20be4755412f84ce186208ac6a310c1041e24e84dc820b0efc5e2828f080e3c4207bc19d040d03ce67e8cb280fb3bb421792912261014675d8f97079e3e4a026c01304d9012e04b8315009601341458e78809b0c54063804b012e013402882591b1a2f2c0d48435092e007411f84da80a3025c12c8e9503523ccc0838e6c809b025c0258e8d009a3a5421c8d8c809b025c0258e8d062a008c025809704b2008400986c31b1a034c21d823b1cd9012e07b8033062a032412c8095036a0144025804d00fa004c1c78453223221540798f971f320b1c2bf85c5029103ce07995070332363203ec097234e0c5412c80a1071e0412026c3150192025458c404b809601440da8315018e013403e801304b200841c786990ce244640798233022a04bc99a8b272a0e225a097c0f31f26541c82c4115a9c24d3c7a4407d809a012c02881b5062a025c12c82330026446403e838f04a2334c0bc94e1092e0452026c051036a01340098259012e104429f80f309e201f40bc838f02d10136028869900a2004c01080230096266c0da8315012e469ca3380f70066096404a80f3069204dc42b804d21ca3e5c7cc8f91058e17140a2404b825e014400981b5062a03dc01980c70192096404a804b1f2e3e642e282c508a6041c42a82c70afe0522025c2592232025c028804b29160c540798d8d2a0e105c095838f0333415c21c905c825f025c028804b036a0964079812f22320e3c128807d02f205a678695071e7901f6079807d1aca1c747868f990f5e106a097c01300a306d404b821304b203dc01181b526f22f240798df9025e025c6c487550eea20f40268d65072e0c5406380c91d7242c414a82bb02d201449e34169866a24cc0d94051812e0e5c12c80f7004606d49bc8bc901e637e40978eb908ba36243aa8775052a0aec18a8233107a01446b28d8d017e0cb49c594a115fd04be0b48fbe81ef00840698199062a08ec00980c9012a2c642ca859d012e04bca459467018e09640108275044213c445486b7124a08f41f1895510a61b4424781ff0a0a0a1400d80f6847704bc04b88c4825f025c097419983320c5404b823b0026231211dc097062a08ec2ce88c484770c5411d828b15f908ee123825922320c5404b8251018e0324010828b04764c8a128c0f3206204449cf424784b244640118033062a031c0648097012a0084079807d15d21c5c38e87750f5e0b041b881110516225411dc275060208f418b83e2846300cc1b8404b8026012a109c42305e209b20fecbab01ba46c45ca41f988b64c7a0edc2711de9074e27084a2839f4ab40dbc2670115069e8d3910b034d06d604b828b021d06c69e38a9c805f07b4017410b82162f4c15b810b18a105163118148823f232c08c410589520452073c7a70b4a076a054cb6f0045015e45880a8804f072c26a81168027004c01385f0803b125c370801f0751004e0138057072a1a4c2a582db01ce00740098703020a04c408f80a10a3e149c3388d05073a101c21a8471044219dc551833907921042082c057003a07e402b80e7071e4ab408280270a961a4c16d8013072a02c420380cb028a12141a186571a0a4524317833a828b039c02b838f255a1a4c013801d0c820bc402481e50396426c643837f022e0cd4352830d18a1039e13384a300ae368c2c2859b072a22c4073814505ca0a148ce82f1064d0516142909681cf16142cd824901cd047e09890fb014104165b78048804f009c178810481cf0bc40a3402788fa0e3c349854b04ce039c251811f004e0b6c32b8d050c5e43f425581cf03b247bc2824027a1f6149c013411f8b36015c073838f03a61a4c13380a10b5a11d42a8865b091203641ca8bcb0aea012407f86bb0a29039e178850104ce166c244847d00ae0e3c349854b05f6195c68283f701ce3c649568049100a11ac05f90fb000a0a244549343028a1b02073c5010d2611f41fb80b70091015e178805701ce041208ac5e7220d039e02b81ff072a47ac8d380e70442069a073c54b0d26015c23e83952916519c682892480af0e540878057071e1a4c07380910091039e2f8854b0d260e3c1ca825900ae162c1788021012a045407980e7023e028487d9107036206d422491a7095106d600c8246836310d468241a9a1523a4a08fc5f10142202487d91070a56047c66983c912ba3a4a08fc09508aa011c175811e81cf)) (q (ReplayFast.packedGroup 6 0x1f600d89ac80df006c4ed40658036275a031c01b1405017e00d89b680b7006c517405780362752028c01b13b9012e00d89be808b006c0ca40358036045c01381cb190e00bc085402180b6006e00d809708ca011401080d3006a012c1fd8bba808b00d42b28315017e00d400d832d012a1d840228b9915fe20743d0874122fe2e32022c02101a60fec025403b8c8e159a01ac01b012e119401a804b012a0084022847d047e447402f80f51eb6018c0f3803a808b025c1cb801b012a121c232834905b207fc23a811303ba0394070917b01bd00d6010801b012e1194069401b80a2011418a8259006a079414484e121f6120c00d4051812e043c0228259006a0144238805680a3011412c804b004201441b580d320a22a82028c035004201140288703012a1d8412c804b03ca0a2425884e109ba041c1d1849f05ba019405188db00fa180c1fd9175071e114c3f092ad060206fc3c6938b05863d6c03792e9191d01f60108051006a09640f284e1051213741d1849f00ca1c0c08382dd15422a2414286832559019606380c904b2025c110948b08d2519c5508091070a214c81a405789c20792028c259006a240c0f24045812e01140bf807d02460144420805700ca043407683dd1d7243cc96b80c9048101460bf803500a1043608693ad1941048e0bf803504ee012a03ec17f006a012c13b8051108205fc02b85910b0e025c03280ed2286066c423810c80af0b4479181d1060d0146025809500422c1c1fd8b7e808b00d4022836b012e519c01a80450b2a522c02b804b012a01f41fd80510b1d01f601a80450b2a015c04a802111520146791838f0219011602580950042109201ac1b5090e07fc0228097034e0c5401a8ccd018e48443508113041e219c13680130ad2469c02886d1062e19d48d488790b2a11a426f83010036113a028c1ff008a025c0d38315006a083c90880c71075011601a81ff012e469c1838eb90772025c1cb4035890e025c087809502461ae401a8823012e031c11f84750042012c12c80d3086a0a241f88124806b008406984350096025477680450dba19bc335807d03660fc418a80c700a200d41fa83351725014621a804b0042034c1f88259051204940ea8ca1071e0142092c02101a6012c04a84e9075619c48284045a8b60112091c47d0042023c025809707e2098c11a4045812e0c94194816d025a0112090c31303f9047e04380d281f701b424740db83d62b340be83bb1a6901be0258021189e0fec628405780960254010811f01b501464c685f919ed010e6798439088a3d1a018c267008600c402b805100de015e018805701f60a141e48fd50b4a00fc2f98127010e099c8ef85971b1a06cc3238013210103ee13391df046641fa02bc0310086099c1628f968063099c07d80570062021c0908f4d076e004c7a08123092e3d1c2058d8c8243008422140fb80de015e021826701f6015c41240fb8062010c7868021080e099c737828b164d00c622c8267006203ec021806f1f2d03ee133803105163e5c043801300673ccc843403181f60a2c14281210042368c13388b11f52021c8ef8031028e472c271842880630edc0438013024215041338139006212c48ef80330be60cb434c8f331fb23a5483585a507ca048c09381b30ea2124424b86e90d0a1f0c83d88190876104c408869f0d69048613381390062021c0098f99164e048c24b81211f21048e133910709ea1372090c4450026099c4b28491032210f207dc3cd0039038e222804e81373e4c8408f331e9101eea708f3320d501be043854708b2099c00e90f9079a01bc0b080fb1bf101be133804300ae01ec045405780ae010e021808680af021c1c781ce80870bb42a685850b36015c1ca81470f620b44105804280af16142f2839505da051c021c59b04ce09fc1708056806715d4043401d803a026c77e401d80de398c0198ebb0a8e007402187590f5a08c2021c0331d76151c1f2401d80de398c32080430be600cc75d801d088a3aac177817707da3ba43a9838f0e163be446e81a080df1904037839501c501be02181a3010d010e0218edd013600cc0904043808600cc75d8547024a048c04d821b0ea61c2c3ab878b065a01bc00e8ef911ba4c6c19b8ee90606038c1344043808600cc75d809b1dfa00740bb81688247048c037810f0151048e091809b1dfa00cc75d80971b1a10fc1018ef68247026c77e80330291038e0198ebb1df2237409b409b84ce3bec04d83951df204ac0198ebb03e6008a04dc06f00263be473180331d76151c00e819307663ba4762809b1d7101be03792ad006606da037c09b071e01ba04dc0331d762bf46c682672206128c05282f107ad00ce110803300df099c091403385da00cc0098efc806700cc021c3951cc500ce76e82f91d562bdc0b4401d80660be400e40339d5600cc13384a280670074021806f05ea010c03780131df200742a980330cf205d476e833302f2398c0718ec507223ba41e2843b154e3bd2037c01d00663bf4222806f1dba23740bc825f1cc501be12d825d049e398c77c80230fd63b12021c01d0656398c0bc82ed1db900760198175028a06a449a82331dee066400b839506f6237477d8e6f0086133c370801d014a4d3c43185b51941010e021806f013506a60d48ebb0066051433c801304da008c0098ef90722) (q (ReplayFast.packedGroup 6 0xac4069826f019a07740c7802d06aa1a8c0238005039a03cc0ac8b7b08ee2df2027c04f0516099c243848303a5013e02782e3009e0b940278487008a120c23c84e1095e037202dccf901c9013e02780130601013e027818d009e068c006848302a1013e133829304de04e4022848d0906065a023c17d05722bd2022c267199d00a682e84451e790046133801104ba000c14940118b3606a48cd82670b3a15d4933801300221214014822b00b20a4c0c68045008e05ac18093290085011e06480df00b6048c1988110808b4ef408c8687187e0ae406f40298026165440282ab044604a40ef401180260e3c1ca859b0352499c8cd82670b2a16742c78011045e20141558621044603ac30f8129005210844ba81311d0a41047e8903122323ec407382308023166c0d492670b3a163c009919b04ce016411c8e9102ce0114014820f0021011602381310f8100fe04384750b3600d401ec247006100d60438459007a051c01a801300d900f6043838f00d100d622c8147006a099c244800303a500d6133809f010d00ce1578022805707d403240038006012400182ef05160a1416c82f10056083458f402b84ce04cc080832d00663dcc082802b04320aa406b87f71fe900ce1338133054e00cc6c68f631eca08242d2804f0c4a39d411283911ed100ce6c68f0a801f3e7c7aa8f332125000e01a80ab0006010400780a705de0a2c14280bf04ce0bc41a18345067200f401f919b00664f8ca2e403384ce0d141a18339007a00fc8cd82570ee2328c2ba8267007a0cb423e82810c3e0114019829707e25384593811b00f60edc8434033800a099c19685c5015a0a7c01940ad815a02bc06280d105720a640ba40d19316312a022c0050cc6124c04787891842323c59a94af157500d605580030082003c053828b050a099c17880d10b36095c01a919b19460ab402282aa81a30d141a1945d01f600d48cd93e28157029c177828b050a0bc423a80aa818b2aa40a48ac3155502b612f80ad191a03dc62f40ad815e314c62b8ac302d902ae13380ab0b36095c01a919b05561434156804583b2011436c86fa8157099c055919b23be00d2055c26702ba11c4270852d0135000e06580b1014e0a2c05f8267068a000c1a1833910520d6c0d0803d007e08bc12a8257018900fe1a98005036e07fc0138117039602240da81d5034e0a640ad8be901da1a8c06881ee8007032c07882f1065a00ac01f82050516099c4b2821b0ea21d4c385828b04ce25940538345016202b40558285037e02fc19682d906860ce400283530216054c2588187022e072c04481b503aa069c37486a323ca46b40b784c502b2170c00186250a25061e10e81870dba1b6431f81c30832137a0ffc117039602bc044418784ce08bc31982570aa9054e058826708ea01148cd8034821717cc8ce859b1f6a00f428d91fb049a137425e85570afa13e2078c0cb0162099c14580c1978a2c9a053c0c100260a8c177828b050a099c05381db04ee466c34c867121f603c2053c0c10546042c0098187037e02fc133832d006222c434c85850b1a01b411f84e10da6178c2f2820b297212240538155117e2f2c0a980ff04a652840be40f181a607fc2e28033a9c200cc59340c185460bbc14582f1010e034c13380f11e9611149f980c08547061c152839705460bbc085826705e20aa66c68b2311b20edc0528f1f1e663ff2152c2a304ce004c177828b054a0a9e1508b22854b099c009897706de4c92151c28b030e0bbc7858e750546111415242a384ce3dc417882a31ee50a961788f728547013c16c8f6485430efc011410b85160bc4177823304ce042c1df809a82170a8408582331ea90a861199092821708cc7998f9e820b0f24809401b80360412054c01b0151022600d810a804f006c01340078036001a010c0210111063e00d818e832f006c0cb413d803604f203cc01b00f1059e00d8166853f006c1ab42978036129a101c01b04050a3600d84568513006c27b415d8036057206cc01b01b1001600d80048507006c1514281804211a208bc01b022d09de00d853284e7006c2214271803625fa06ac01b01a909a601088e284cb006c20141cb8036072a131c01b10d1098600d894684bf006c477425980362ada0b9c01b02e5094e00d895684a3006c95a42478036171a11fc021076908f600d88ec80ff006c03f423b80361dfa098c01b026102ee00d80ba82ab006c0aa42358036241a116c02111c9084e00d8406841f006c8f8420780360b7a100c01b217107fe00d89e683fb006c64e41f38036197a0f5c01b0d89079e00d8f8e83cb006c88d41db80362dba0eac01b0971073e00d9126837f006c6d141b780364e5a0dac01b06fd06a600d8c86834f006c84d41a380363612065c01b0195068600d82008337006c4dd41998036270a0cac01b13ed00a601080288327006c4f541918036277a0bfc01b13c105f600d89c882ef006c4f24175803628220b6c01b144905a600d89e28293006c4da41458036272a09bc01b140d04b600d89f88257006c5004127803626e2092c01b138d048e00d8a568227006c4e9410f803627a2086c01b141d041e00d8a4a81eb006c52a40ed803628c2072c01b13d9038600d89ae81bf006c50940c98036291a063c01b1409028e00d89c0812f006c4de409580362712048c01b13e5) (ReplayFast.packedGroup 6 0x20b4413881b090e025432d8647081e421c33f82fd0bee00f2018c07d09aa03842e2803100c301f407080d90b8a135402ac0e10dd601f48cd826f25660522027c0e107f6013c3f9805e809f0404a7c807d044212cc0a4404183ea0da43ce881b0fa21cd40ad91c928660c8c05392e102be015403b857706fa024c86d4039800202aa018c26720fd00b62b788eb037900a686181430dba47d200bc601016100061ca8001002e00a4016825504b6099c3c0816100e20a3c2ae8c1505de09f2016c0290442005c016810f04ce00041c880b2805b00b424380290132005c0008391072a099c3c080710c02013c0c0402d80020612014c017029e03da00bc02915f60dec0008e91005200b4101839100624ab41bd8001003a00e41ca8041090611e424680171cde1e0453884b7027e0d7427281d70f6d01060168391005200c49568001072a06cc1bd801d1cde0f3403d891508a23412016c37b0002128a014c0010722099c1108180800301ac030828b005a099c02080991b1a10d404e80c10142538421d821f046a008c1328001005103060d1815080c3099c1ca828b072202741d883bf20e64154060855b08562272016c267013a0302014c395072200a4133802d1cde0a2c0608061020500b69d78445005904fe24b8e410e5e149c1d740ada78e02b209ec395001904d601f8aa082670a8405a403f84ce00fa097c0d30dd61fcc266922d0fc6204435a86a3025d04862e280b4806b00d40904089806a0222013c035004d023e01a808e81a700d40694007806a001a098c03502e104be01a818e825300d409e4123806a072208fc0350a21006601a8018823b00d414640d9806a036202cc03500b1045e01a811681d300d407440d5806a035208dc0351061046601a81ca822b00d412f407f806a01fa088c0350475043e01a8130821700d40ab4109806a13f206ec03501b9041601a88a8813f00d404f4101806a07f207dc0350ce103de01a81ea81eb00d40ea40f3806a073a078c035036903b601a81a881d700d40d340e7806a1c0a070c0350331037e01a8be881b700d454940d7806a300a068c03501e9033e01a8c0c80c700d403140cd806a2f6a065c035180d032601a8b14818b00d45e640bd806a2baa05cc035181d02c62fc80b4809f00d41108928806f00d4027400d85f2099c006801b871e0602006c0b7001a099c00d82730162028200dc273016e099c0098965071e0efc00d80b9006e363205cc3a7077a417a01bc037087e3a6a00dc2670272006a05bc16304e604d205ac03d00460ec47fd821300e1021e17c803d807a00fe0018070807b00f47948fed1ee202d480a862d010e3a0403881a3007d02d60438e811e5205e4009901925ea01541c78ff2810f01c404e889c807f1d643d687510e0e3ca44158b230876403420a810903f23fca01ec28b00e100d601a803f04ce39ba01ac035007e099c30e803d052501ee1d580b9016a01ea01ec2ed035a11640a3811d007a1c04097403d835a00f203dc361002d011657f80e512722eea01fc087072a000c022803e80d336347c1403f835a00fc01a847d007900fe0a380b7035a01a403d803f0e02138c0df8440816f06b405b818d028e02f413381bf048a09240a5851f09c200d409f40b790de02da05ec0bd007e06b40e2801e817b06b400f85e525ae083c0d6801f10ee02de142919c807f00fc24740b18162032a056c26d023d02ae06782671d0d02a625f80da814f0cd40c54031806202a204fc00b040100de01b8ea080030744000407b84ce22c203cc0b7003d01a61338fa880cb07b40c44047867205ea01dc44509dd00ae10381f7005601e2019c42f152100b67a580331e4d007e00581b3005a01940ce801f032207a45b380470dea00ec5b68a6b046606ec0b785b30c8e120403a403b803e011c0c88065124e00b200fc02d00ca007c03d82b3173d007e03d801f124e0a2200fc07b003e07a400581b30dd20acc1198173090205bc3238154803f0674351807b001606cc1598a790076055405e8289003e1ce46c8401f801606cc37480690cb6007a03dc00b036601940bb802d008e1bd403d80e5014e027c11e8258814f1f84305407b80ca05dc00581b30dea011c016807b013e209c08a8481021d027e00581b30f1a01a497486590cba0b0c49b817e80f7099c0f282830aea01940238177001606cc37a80e1047a0984a55879d021e206ca19801e80771ba401d406d88e201d2034c6a306b21e341ba829b245501965778af5056605f200fc46f003d011e5cf8b7305660242016cb8516ca0acc0b4401f914a064a005c04503b60114069804700160cf41a381fd005a002c34c8267008a3d2c0a0801e805b0bbc005401f86120372005c02d003e1934328800b06b900b6241801f091a011434e802c809f011c069402d81ba09dc0fe864101a6063c37580050736011a00fc48d009e160c0328227045200b400f806d0dfe01a2036c5831192250413d822c80d301140c7804f0b0600b4032822700d2007e120801f035d01a602280d3008e067401690b11182120c069804704ee1bac0fe80dd0626293c0a0872080cb011402780d3005a07f413b85831192063c0238005033a0194861826f245603cc3c987410db6037423f805a80cb011406980eb01de0e2c37f8ce30966016a016c04503fa013c13b8583055a)))) (q (q (ReplayFast.packedGroup 6 0x99c60b8037002e03740d8943501a100fe176802e807b0004034402f84ce457401e8033008600bc022403da2ba099c01f804d01a5009614a8024803b0a5400e4019807a0062003c0070031005600a8018803f0a5400f405d852a022202dc295022d015e14a8118801f003c5484055801e0a3a029c29500f1014614a80f2809b003c9bc4049a55a0062023c621003101160078f808087003c7c14041801e3c2a01ac00f1ce900ce0078f668063003c7b94029846e0062010c00f00660c0200dc1b300560c4c01684fb177625ac0d5400f84ce003400d8001006200d4004887700be010414281bf001e007c01080b4801f00c40078028808300c410a8009052609bc244805f01a6190407b85f1116e011401b812f03e500d610a801b001e00d2010c0d30012035414e8020806b00341804031801a006c10a8001001e0134180401b801a0bc413382150006006c0018267006100be2fd80d2805b044401a400f801a003a013c00b0211003e172802d0006099c10a802d0586363402e84350266003c021809b085e158c5578475093612648fd400f842a02fc1df800f037e009c00384e0804f009c00082150232045c044812925d249cc08b8001042a00bc07681e1000a46b2016c2670a8e08540008389043636343ac84350f5a01040168aaf094500c600080311b19010647c841b027500c601684a31cde02941cb402d80860f04279402581e203d40758117023252bc0794023800a098c01686c1069602bc08240098012121c012400980120244011805f03660cd40f88031103a1e6c40880d301aa08cc0f340318012008c0d9805f066a07c406989ff0f3620440488233133205a2004c0d3004a008c02f81b30c861e7c403800908fa006410b805f01a60ae41218025804a03dc011805f046600c419a809f236100c611980f70f4a017a012c26701a603a402d80b48047017c080803103ea2a14069811f04660ffc012401d803e099c05a801d00431224074401d833e017a00cc019161600645f6812d01be092c02a40198046122400c801d006100660208021003201040288c110232164c023404180ae00660288053009204ac00c80610c861e7c403879d10360cd407686f907fe35340fd85c50082182460086c9289e01b2024c47d0032018c6a680750032018c15c806b0b260122035c051162d018e02880c708fa01d4a55814480c3014c604405780a6302a00ec01d00310146243802380a60064605812b1a9a2c4a00cc0b90192014406d806300320314197805701960ff49c7401980a2036c0318019004601cc8d580cf038e1e843a08d9100a9008e02980cb00a2036c00c80610682033ca5589b1004601d2030c039066a018202bc05700c3121c067405780a2036ca55802080a3014c0284055961206540668bdf1a9a2f4a029c05500a62fb414e80b880ab04dc029c05300c60fec2e2814512a20652029c05301920a74585405387fa030c1438211019a0ae45e940518912032a024c4751621011e23a8c04804711bc06b402188fa01d200eca971a9a298a00ccb7301a6007c030400b8b3a002c024401580a60082006c2ef001a0be4000813d04d9003605b805f002e04e40068015029a00dc06e80e502d2131c0b2401585f202dc133813d00be005c0058015047a0bbc056400d801a02da00bc2b901a5003600f8007800e0004006801d001201442448487004600fc07e826701fe0efc733400d801a466c13f800108fa121c003826700120074028839706e6006423a82950a1609b4196803f094612c43c0828f008e005c15e400d800201441cb8267000e0032028c00904ce001c1c792ad0442022a00cc01d091200641c792ad01b100662448031003a00241338007090e11f40008023007e03f407f80190106139c05e864705e239a2011c05503710076133800709120004011801d00a200c200ec00904ce001c2438489000200741968e6f00ae0e3c956861d0526499c1b64057865a015602a823704d500760048267000e121c23a847d000239bc00e838f255a18741108292803b00740118267052a015c02882bb0ee61d4c1e68d8921063a4c8208f971c4a093c0b0405180a2007202bc39706e6008c13384a309620074023805181f243e2023c123008e01ac02b805108be044a035c3d504420a64313810c808f0454083947500dd00261338007001203bc8cd92810bde0fa40e0827904f6128c28184012432078a004c00904ce001c0008397001b4fa43b8822f131d00261338007090e0e3c046811b0a9a0a4a003c28523360a44004848708ea11f402380030516121c23a848908fa00040038069001a23fc1804069815a04d2003c28b0002001c00682132882015404281a4808f00040098e031231001e180842f156a010c46c800701fe011c11e4009851611f405f8009050a466c08e4009800211f42438069008e0024001890a80d311f406e82910516023c2438001008e002400180690bfe307a030c2670241017e5cf80d302ee2bd41258b8480ab208c1b6826c809f0004136404b80860024278403d88e245941384031824a03842e2803d0062012c03e805f01521e5c0788055024d00f6018804b00fa130409240318292049403e803101e2017c91a879b102210740704031824a013c051847500c2013c051803109ae05240cd809704ce03842e286eb083e) (ReplayFast.packedGroup 3 0x121423d802101b9006e0008013003608841c48003006600d4018804102f200ec43e841a8037000400980010006002c07d802704ce006c114808700b209fc1708269008e00741b680390a1e3f740718fee803700240018485091211ec010802c802f02ec085807f04a21e249df89fa8003005c00d8009000246aa00dc48d002f00bc1968017007e013c0044017803600bc133915d00be005c1af828303e612240b492d501c9006e8ae8485091200ac02f81310f421e6c3f48811003500be001802f04ce00f401fc2210011001e003847500a210bc007400380060bb401bc26700a900be8ae8489090a00fc02f802f0516)) (q (ReplayFast.packedGroup 2 0x60c02986a90591003e1808007091e0094994804b001e0062002c0010006002413a801d071e16542c5800b0aea099c21a847d08e200dc1428011000a005402b805b00ba01943054005800a01240298066800b00140118017183d0076180800b090a122423d8081071e00840288049005209c402540098012) (q (ReplayFast.packedGroup 1 0x6c002801300050016000800b044208a402c827f004e007c02340038002000c00583010012165413a801d071e001400380e7091e003c00a86c7062e) (ReplayFast.packedGroup 0 0x41ca800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32868 : (runProg 6 (evenMask 217) (s32868,get4 s32868 0) p32868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R (R Z7548 u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4809,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2050,Z5495,Z2050,Z2050⟩,⟨Z2878,(R Z6575 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z172,Z4062,(R Z7829 u104 104),Z172⟩,⟨(R u86 Z1108 86),(R Z4934 u20 20),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2281 108),(R Z5744 u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3093,(R Z6804 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z375,Z4338,Z375,Z375⟩,⟨(R u90 Z1338 90),(R (R Z5070 u20 20) u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2492 108),Z5955,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3298 127),Z7026,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4678,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1796 100),(R Z5245 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6182,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3561,Z7235,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7611,(R u65 Z29 65)⟩,⟨(R u90 (R u86 Z901 86) 90),(R Z4845 u93 93),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2119,(R Z5605 u96 96),Z2119,Z2119⟩,⟨(R u49 Z2917 49),Z6623,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4120 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1145,Z4987,Z1145,Z1145⟩,⟨Z2331,Z5826,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z6883,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4446,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1387,(R Z5124 u78 78),Z1387,Z1387⟩,⟨(R u113 Z2531 113),Z6026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z7088 u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z632 15),Z4722,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1885,(R Z5285 u20 20),Z1885,Z1885⟩,⟨Z2700,Z6230,Z2700,Z2700⟩,⟨Z3618,Z7290,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3902 u78 78),(R Z7671 u104 104),(R u65 Z62 65)⟩,⟨Z960,(R Z4882 u126 126),Z960,Z960⟩,⟨(R u34 Z2154 34),Z5648,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2965,Z6666,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z256 38),(R Z4178 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5029,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2358,Z5847,Z2358,Z2358⟩,⟨(R u63 Z3236 63),Z6920,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z472,(R Z4504 u93 93),Z472,Z472⟩,⟨Z1429,(R Z5169 u78 78),Z1429,Z1429⟩,⟨(R u49 Z2548 49),Z6078,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R Z7145 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),Z4747,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R (R Z5312 u20 20) u126 126),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u38 Z2756 38),(R (R Z6374 u88 88) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3694,(R Z7381 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,Z7796,(R u65 Z116 65)⟩,⟨Z1016,(R (R Z4904 u20 20) u78 78),Z1016,Z1016⟩,⟨(R u108 Z2217 108),(R Z5725 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3036 63),Z6719,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4228 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5049,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5865 u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3260 127),Z6979,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4550 u96 96) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1624,(R (R Z5192 u78 78) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R Z7181 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),(R Z4771 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2019,(R Z5456 u96 96),Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6435,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3758,(R Z7500 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7553 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4826 u93 93),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2086,Z5504,Z2086,Z2086⟩,⟨Z2883,Z6591,Z2883,Z2883⟩⟩,⟨⟨Z178,(R Z4076 u93 93),Z7838,Z178⟩,⟨(R u86 Z1112 86),(R Z4954 u93 93),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5748 u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6856 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z390,Z4354,Z390,Z390⟩,⟨Z1345,(R (R Z5090 u78 78) u93 93),Z1345,Z1345⟩,⟨(R u49 Z2510 49),Z5978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z600 108),(R Z4690 u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u100 Z1800 100),(R (R Z5251 u20 20) u93 93),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2682,Z6202,Z2682,Z2682⟩,⟨Z3579,Z7266,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7622,(R u65 Z34 65)⟩,⟨(R u90 (R u86 Z908 86) 90),(R Z4852 u96 96),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2128,Z5630,Z2128,Z2128⟩,⟨(R u49 Z2927 49),(R Z6639 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4132 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R (R Z4991 u93 93) u96 96),Z1168,Z1168⟩,⟨Z2343,(R Z5834 u126 126),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6893,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5132 u78 78) u93 93),Z1392,Z1392⟩,⟨(R u113 Z2535 113),Z6035,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,(R Z7093 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4730 u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1919 u102 102),(R Z5290 u20 20),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2718 49),Z6298,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3633,(R Z7311 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u78 78),Z7677,(R u65 Z69 65)⟩,⟨Z966,Z4886,Z966,Z966⟩,⟨(R u108 Z2165 108),(R (R Z5655 u93 93) u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2989 u26 26),Z6691,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4186 u78 78) u126 126),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1256 u26 26),Z5034,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2362 38),(R Z5851 u126 126),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3241 63),(R Z6947 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4522 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1445 u96 96),(R Z5176 u78 78),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2568 113),Z6090,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R Z7154 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4751 u20 20) u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5437,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u86 Z2783 86),(R Z6386 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3704,(R (R Z7404 u88 88) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R Z7801 u104 104),(R u65 Z127 65)⟩,⟨Z1020,(R Z4913 u78 78),Z1020,Z1020⟩,⟨(R u108 Z2224 108),(R (R Z5731 u96 96) u126 126),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3050 127),Z6730,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4238 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1323 90),Z5054,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5872 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7002 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,(R Z5215 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2624 113),(R Z6142 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R Z7206 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z760 15),(R Z4777 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R Z5461 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6446,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,(R Z7508 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7562 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4832,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2105 u33 33),(R Z5508 u126 126),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2896,(R Z6602 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u100 Z182 100),Z4096,Z7849,(R u100 Z182 100)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z4962,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2295,(R (R Z5752 u96 96) u126 126),Z2295,Z2295⟩,⟨(R u108 Z3109 108),(R Z6866 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4362,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1366,(R Z5096 u78 78),Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R Z6002 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7051,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z607 108),Z4704,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5256 u20 20) u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2687 100),Z6210,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3593,(R Z7272 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7653 u104 104),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),(R Z4856 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2134,(R Z5637 u126 126),Z2134,Z2134⟩,⟨(R u113 Z2946 113),(R Z6646 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4148 u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R Z5004 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,Z5838,Z2348,Z2348⟩,⟨Z3198,Z6899,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4472 u93 93) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R (R Z5143 u78 78) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z7111 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z693,Z4736,Z693,Z693⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R Z5297 u20 20) u126 126),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u113 Z2732 113),Z6338,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,(R Z7336 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,Z7685,(R u1 Z90 1)⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨(R u108 Z2174 108),(R (R Z5660 u93 93) u96 96),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3006 90),Z6698,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4204 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),Z5039,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2366 38),Z5855,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3249 127),(R Z6956 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4532 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1553,(R Z5181 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2574 113),Z6096,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,Z7159,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),(R Z4760 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1948 38),(R Z5442 u126 126),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2808 63),(R Z6395 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3719,(R Z7427 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4040,Z7814,Z139⟩,⟨Z1037,(R Z4919 u78 78),Z1037,Z1037⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5735 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3061 127),Z6744,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4246 u20 20),Z349,Z349⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5060 u20 20) u78 78),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5903,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7014,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4650,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z5220 u20 20),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u113 Z2636 113),Z6154,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,(R Z7213 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z764 15),(R Z4782 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2033 38),Z5484,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2855,Z6470,Z2855,Z2855⟩,⟨Z3773,(R (R Z7532 u88 88) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R Z7566 u88 88),(R u65 Z25 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4837 u126 126),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2112,(R Z5600 u96 96),Z2112,Z2112⟩,⟨(R (R Z2909 u88 88) u104 104),Z6615,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z187 100),Z4112,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1132,(R Z4979 u93 93),Z1132,Z1132⟩,⟨Z2327,Z5820,Z2327,Z2327⟩,⟨(R u108 Z3117 108),Z6873,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4426 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z5101 u78 78) u126 126),Z1375,Z1375⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z7067,Z3355,Z3355⟩⟩,⟨⟨Z612,Z4714,Z612,Z612⟩,⟨Z1871,(R (R Z5264 u20 20) u96 96),Z1871,Z1871⟩,⟨Z2691,Z6222,Z2691,Z2691⟩,⟨Z3614,(R Z7277 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3882,Z7665,(R u34 (R u1 Z42 1) 34)⟩,⟨Z949,Z4877,Z949,Z949⟩,⟨(R u34 Z2144 34),(R Z5642 u126 126),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2955 113),Z6658,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4168 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1202,(R Z5008 u96 96),Z1202,Z1202⟩,⟨Z2354,(R Z5842 u126 126),Z2354,Z2354⟩,⟨(R Z3203 u30 30),Z6909,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z459,(R Z4496 u93 93),Z459,Z459⟩,⟨(R u90 Z1422 90),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6070,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3451,Z7116,Z3451,Z3451⟩⟩,⟨⟨(R Z697 u30 30),Z4743,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5308 u20 20),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u113 Z2743 113),(R Z6354 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3672,(R Z7370 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4002 u93 93),(R Z7778 u104 104),(R u1 Z102 1)⟩,⟨Z1006,(R Z4900 u126 126),Z1006,Z1006⟩,⟨(R Z2187 u98 98),(R Z5689 u93 93),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3018,Z6710,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4212 u20 20) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5044,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5859 u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3254 127),Z6970,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4542 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5187 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6103,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R Z4765 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,(R Z5450 u93 93),Z2001,Z2001⟩,⟨(R u63 Z2821 63),Z6418,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3735,(R Z7473 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4048 u126 126),(R Z7821 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1052 86),(R (R Z4926 u20 20) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5739 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,(R Z6757 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z365,Z4318,Z365,Z365⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5066 u20 20) u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2476 u44 44),Z5939,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3273 63),(R Z7019 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,Z4662,Z579,Z579⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5240 u20 20),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2658,Z6163,Z2658,Z2658⟩,⟨Z3550,Z7226,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z768 15),(R Z4802 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2040,Z5490,Z2040,Z2040⟩,⟨Z2871,Z6486,Z2871,Z2871⟩,⟨Z3799,(R Z7542 u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R (R Z7549 u88 88) u104 104),(R u1 Z5 1)⟩,⟨Z811,Z4810,Z811,Z811⟩,⟨(R Z2055 u36 36),Z5496,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2879,Z6578,Z2879,Z2879⟩⟩,⟨⟨Z173,Z4064,(R Z7830 u104 104),Z173⟩,⟨(R u86 Z1109 86),(R Z4935 u20 20),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5745 u96 96),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3094 u44 44),Z6817,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z377,Z4340,Z377,Z377⟩,⟨Z1341,(R (R Z5071 u20 20) u78 78),Z1341,Z1341⟩,⟨(R u108 Z2493 108),Z5958,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7032,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R Z591 u44 44),Z4680,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1797 100),(R (R Z5246 u20 20) u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6186,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3572,Z7236,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7612 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z902 86),(R Z4846 u93 93),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2121,(R Z5606 u96 96),Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6626,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4122 u20 20) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨Z2338,(R Z5827 u126 126),Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6884,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4448,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5125 u78 78),Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z6030,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7089 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),Z4724,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R Z5286 u20 20),Z1911,Z1911⟩,⟨(R u49 Z2701 49),(R Z6266 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3970 u126 126),(R Z7672 u104 104),(R u65 Z63 65)⟩,⟨Z961,Z4883,Z961,Z961⟩,⟨Z2155,Z5650,Z2155,Z2155⟩,⟨Z2966,Z6667,Z2966,Z2966⟩⟩,⟨⟨(R u38 Z262 38),(R Z4180 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨(R u38 Z2359 38),Z5848,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3237 63),Z6924,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4508 u93 93),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1434 90),(R Z5170 u78 78),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6079,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3458,Z7150,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),Z4748,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1938 38),(R Z5431 u93 93),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2761 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3697,Z7387,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R Z7797 u104 104),(R u65 Z117 65)⟩,⟨(R Z1017 u88 88),(R Z4906 u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 Z2218 108),(R Z5728 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),(R Z6724 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4230 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5051,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2401,Z5869,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z6980,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4552 u96 96) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1627 u30 30),(R Z5209 u20 20),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2621 113),Z6134,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7188 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4772 u20 20) u93 93),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R Z5457 u96 96),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6438,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3759,(R Z7503 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3831,(R Z7554 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z5505 u126 126),Z2096,Z2096⟩,⟨Z2884,Z6594,Z2884,Z2884⟩⟩,⟨⟨Z179,(R Z4078 u96 96),Z7839,Z179⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z4955 u96 96),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u108 Z2287 108),(R (R Z5749 u96 96) u126 126),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3100 108),Z6861,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z400 u88 88),Z4356,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1355,(R (R Z5091 u78 78) u96 96),Z1355,Z1355⟩,⟨(R u49 Z2511 49),Z5982,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7039 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z601 108),(R Z4692 u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1808,(R (R Z5253 u20 20) u93 93),Z1808,Z1808⟩,⟨(R u100 Z2683 100),Z6203,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3585,Z7268,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7629,Z35⟩,⟨Z917,(R Z4853 u96 96),Z917,Z917⟩,⟨Z2130,Z5634,Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R Z6640 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4140 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z4994 u93 93),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z6894 u104 104),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4466 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5140 u78 78) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z6038,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7094 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z676,(R Z4732 u126 126),Z676,Z676⟩,⟨(R Z1920 u102 102),(R Z5294 u20 20),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z6302,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R (R Z7313 u88 88) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3980 u78 78),Z7682,(R Z87 u98 98)⟩,⟨Z967,Z4887,Z967,Z967⟩,⟨(R u108 Z2166 108),(R (R Z5656 u93 93) u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2990 u26 26),Z6694,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4188 u78 78) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1259 u26 26),(R Z5035 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2363 38),(R Z5852 u126 126),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3242 63),(R Z6951 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4524 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1464,(R (R Z5177 u78 78) u126 126),Z1464,Z1464⟩,⟨(R u113 Z2569 113),Z6091,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R Z7155 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z738 15),(R Z4753 u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5439,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u86 Z2792 86),(R Z6387 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3706,(R Z7407 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R Z7802 u104 104),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),(R Z4915 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2229,(R Z5732 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6731,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4240 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1324 90),(R Z5055 u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5879,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7008,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5216 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6143 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z7208 u88 88) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z4778 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),(R Z5462 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6458,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R Z7509 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7563 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4834,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2108 u33 33),(R (R Z5587 u93 93) u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2906 u104 104),(R Z6603 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u100 Z183 100),Z4104,Z7851,(R u100 Z183 100)⟩,⟨(R (R u86 Z1125 86) u88 88),Z4963,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2318,Z5817,Z2318,Z2318⟩,⟨(R u108 Z3111 108),(R Z6867 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4364,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,(R Z5098 u78 78),Z1369,Z1369⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6003 u104 104),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3351,Z7052,Z3351,Z3351⟩⟩,⟨⟨Z608,(R Z4708 u126 126),Z608,Z608⟩,⟨(R u100 Z1854 100),(R (R Z5260 u20 20) u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2688,Z6211,Z2688,Z2688⟩,⟨Z3595,(R Z7274 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3879,Z7656,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z940 u20 20),(R Z4857 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,Z5638,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6647 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4158 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R Z5005 u96 96),Z1190,Z1190⟩,⟨(R u38 Z2350 38),Z5839,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3199 u30 30),Z6900,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4482 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5144 u78 78) u96 96),Z1404,Z1404⟩,⟨Z2541,Z6054,Z2541,Z2541⟩,⟨Z3433,Z7112,Z3433,Z3433⟩⟩,⟨⟨(R Z694 u30 30),Z4738,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1928 38),(R (R Z5302 u20 20) u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,Z7341,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R Z7769 u104 104),(R u1 Z91 1)⟩,⟨Z1000,(R Z4893 u126 126),Z1000,Z1000⟩,⟨(R u108 Z2175 108),(R (R Z5661 u93 93) u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3007 90),Z6702,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4206 u20 20) u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),Z5040,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2367,(R Z5856 u126 126),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z6957 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z4536 u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5182 u78 78) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z6098,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z7162,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R Z4761 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R (R Z5443 u93 93) u96 96),Z1977,Z1977⟩,⟨(R u63 Z2811 63),(R Z6398 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3721,(R Z7461 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,Z4042,Z7815,Z141⟩,⟨Z1038,(R (R Z4920 u78 78) u126 126),Z1038,Z1038⟩,⟨(R u108 Z2272 108),(R Z5736 u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4248 u20 20),Z353,Z353⟩,⟨(R u90 Z1328 90),(R (R (R Z5061 u20 20) u78 78) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5907,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7015,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨Z1765,(R (R Z5221 u20 20) u126 126),Z1765,Z1765⟩,⟨Z2645,Z6155,Z2645,Z2645⟩,⟨Z3546,(R Z7214 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4783 u20 20) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2034 38),Z5486,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,Z6478,Z2859,Z2859⟩,⟨Z3774,(R Z7537 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7571 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4838 u93 93) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2113,(R Z5601 u96 96),Z2113,Z2113⟩,⟨(R (R Z2910 u88 88) u104 104),Z6616,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z188,Z4114,Z188,Z188⟩,⟨Z1133,(R Z4980 u96 96),Z1133,Z1133⟩,⟨Z2328,(R Z5822 u126 126),Z2328,Z2328⟩,⟨Z3119,Z6879,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z411 1),(R Z4428 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R (R Z5116 u78 78) u96 96),Z1376,Z1376⟩,⟨(R u113 Z2528 113),Z6019,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7080,Z3357,Z3357⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R u38 Z1873 38),(R (R Z5265 u20 20) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2692 100),Z6223,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3615,Z7281,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R Z7667 u104 104),(R u1 Z43 1)⟩,⟨Z950,Z4879,Z950,Z950⟩,⟨(R u34 Z2145 34),Z5643,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2956 113),Z6659,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5009 u96 96),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2355,Z5843,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z6910 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,(R Z4498 u93 93),Z460,Z460⟩,⟨(R u90 Z1423 90),(R Z5165 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2545 49),Z6071,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z7117,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),Z4744,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1934 38),(R (R Z5309 u20 20) u126 126),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2745 113),(R Z6370 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7375,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4004 u93 93),(R Z7780 u104 104),(R u1 Z103 1)⟩,⟨Z1010,Z4901,Z1010,Z1010⟩,⟨Z2189,(R Z5690 u93 93),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6711,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4222 u20 20),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1316 90),Z5045,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2397 u78 78) u126 126),Z5860,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4544 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5188 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6110,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,(R Z5451 u93 93),Z2002,Z2002⟩,⟨(R u63 Z2826 63),(R Z6423 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,Z7488,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4052 u78 78),(R Z7822 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1053 86),(R Z4929 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5740 u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3080,(R Z6794 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z366,(R Z4322 u93 93),Z366,Z366⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z5067 u20 20) u78 78),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R Z2477 u44 44),Z5943,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3274 63),(R Z7020 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z586,Z4664,Z586,Z586⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5241 u20 20),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2669 u20 20),Z6166,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3553,Z7229,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z789 79),Z4805,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z2044 38),Z5491,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2872,Z6487,Z2872,Z2872⟩,⟨Z3800,(R Z7544 u88 88),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R (R Z7550 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4811,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,(R Z5498 u126 126),Z2083,Z2083⟩,⟨Z2880,Z6587,Z2880,Z2880⟩⟩,⟨⟨(R u100 Z174 100),Z4070,(R Z7831 u104 104),(R u100 Z174 100)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4936 u20 20) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z5746 u96 96) u126 126),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3095 u44 44),(R Z6822 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z378,Z4341,Z378,Z378⟩,⟨Z1343,(R (R (R Z5072 u20 20) u78 78) u126 126),Z1343,Z1343⟩,⟨(R Z2504 u104 104),Z5962,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,Z7033,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),Z4684,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u100 Z1798 100),(R (R (R Z5247 u20 20) u93 93) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),Z6198,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,Z7237,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7614 u104 104),(R u65 Z31 65)⟩,⟨(R u90 Z905 90),(R Z4847 u93 93),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2122,(R (R Z5607 u96 96) u126 126),Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R Z6630 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4124 u20 20) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,Z4989,Z1154,Z1154⟩,⟨Z2339,Z5832,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z6887 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4456,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5126 u78 78) u126 126),Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z6031,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7091 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R Z4726 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1912,(R Z5288 u20 20),Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6286,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7292,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,Z7675,(R u65 Z64 65)⟩,⟨Z964,Z4884,Z964,Z964⟩,⟨(R u34 Z2156 34),(R Z5651 u126 126),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2968,Z6670,Z2968,Z2968⟩⟩,⟨⟨(R u38 Z265 38),(R Z4182 u78 78),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1247,Z5032,Z1247,Z1247⟩,⟨Z2360,(R Z5849 u126 126),Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R Z6925 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4510 u93 93) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1435 90),(R Z5174 u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2550 49),Z6087,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),Z4749,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1939 38),(R Z5432 u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2767 38),(R Z6378 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3699,Z7393,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R Z7799 u104 104),(R u65 Z118 65)⟩,⟨(R Z1018 u88 88),(R Z4908 u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 Z2219 108),(R Z5729 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3045 127),Z6727,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4232 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5052,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5870 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6981,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4624,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1629 u30 30),(R (R Z5210 u20 20) u93 93),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2622 113),Z6138,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,(R Z7202 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z758,(R (R Z4773 u20 20) u96 96),Z758,Z758⟩,⟨(R Z2024 u104 104),(R Z5458 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6442,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3760,(R (R Z7505 u88 88) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R Z7555 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4830,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2099,Z5506,Z2099,Z2099⟩,⟨Z2885,Z6595,Z2885,Z2885⟩⟩,⟨⟨(R u100 Z180 100),(R Z4080 u96 96),Z7841,(R u100 Z180 100)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z4958,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5750 u96 96),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3105 108),(R Z6863 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z401 u104 104),Z4358,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1356,(R Z5094 u78 78),Z1356,Z1356⟩,⟨(R u49 Z2514 49),Z5994,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7046 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u108 Z604 108),Z4694,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1817,(R (R Z5254 u20 20) u93 93),Z1817,Z1817⟩,⟨(R u100 Z2685 100),(R Z6206 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3589,Z7269,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7631,(R u1 Z36 1)⟩,⟨Z937,(R Z4854 u96 96),Z937,Z937⟩,⟨Z2131,Z5635,Z2131,Z2131⟩,⟨(R u113 Z2940 113),(R Z6642 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4144 u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z4998 u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z5836 u126 126),Z2345,Z2345⟩,⟨Z3182,Z6895,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4468 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5141 u78 78) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩,⟨⟨Z689,(R Z4733 u78 78),Z689,Z689⟩,⟨(R Z1922 u102 102),(R Z5295 u20 20),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),Z6326,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z7331,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u20 20),Z7683,Z88⟩,⟨Z969,(R Z4888 u126 126),Z969,Z969⟩,⟨Z2168,(R (R Z5658 u93 93) u96 96),Z2168,Z2168⟩,⟨(R u90 Z2995 90),Z6695,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z300,(R Z4194 u20 20),Z300,Z300⟩,⟨(R Z1260 u26 26),Z5036,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,Z5853,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4525 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1470 u30 30),(R Z5179 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2571 113),Z6094,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3465,(R Z7156 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4756 u78 78) u93 93),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5440,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6390 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3716,(R Z7416 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,Z7807,(R u65 Z129 65)⟩,⟨(R Z1022 u88 88),(R Z4917 u78 78),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2241,(R Z5733 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R Z6741 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5056 u126 126),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5883,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7009 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4646 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5218 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6146,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7211 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R (R Z5463 u96 96) u126 126),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6466 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R Z7510 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7564 u88 88),(R u65 Z23 65)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨(R Z2109 u33 33),(R Z5591 u93 93),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2907 u88 88),(R Z6604 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u100 Z185 100),Z4106,Z7852,(R u100 Z185 100)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨Z2319,Z5818,Z2319,Z2319⟩,⟨(R u108 Z3113 108),(R Z6868 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4366 u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1370,(R Z5099 u78 78),Z1370,Z1370⟩,⟨(R u113 Z2525 113),Z6006,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z609 108),Z4710,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5261 u20 20) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2689 100),Z6218,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3596,(R Z7275 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7660 u104 104),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z4858 u96 96) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6648 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4160 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R Z5006 u96 96),Z1191,Z1191⟩,⟨Z2351,Z5840,Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R Z6903 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4484 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5145 u78 78) u96 96),Z1413,Z1413⟩,⟨(R u49 Z2542 49),Z6066,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7114,Z3434,Z3434⟩⟩,⟨⟨(R Z695 u30 30),(R Z4739 u93 93),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5303 u20 20),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2738 113),Z6346,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7363 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,Z7774,(R u1 Z92 1)⟩,⟨Z1004,Z4898,Z1004,Z1004⟩,⟨(R u108 Z2178 108),(R (R (R Z5662 u93 93) u96 96) u126 126),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3011 90),Z6703,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4208 u20 20) u93 93),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1277,Z5042,Z1277,Z1277⟩,⟨(R u38 Z2368 38),Z5857,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),(R Z6958 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4538 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5183 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u98 98),Z6099,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3491,Z7168,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),(R Z4762 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1978,(R Z5447 u93 93),Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6402,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R Z7470 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z146,Z4044,Z7817,Z146⟩,⟨(R Z1045 u22 22),(R Z4922 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5737 u96 96) u126 126),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6750 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z356,(R (R Z4250 u20 20) u126 126),Z356,Z356⟩,⟨(R u90 Z1329 90),(R (R (R Z5062 u20 20) u78 78) u96 96),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2454,Z5923,Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R Z7016 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,Z4658,Z565,Z565⟩,⟨Z1782,(R (R Z5235 u20 20) u93 93),Z1782,Z1782⟩,⟨Z2647,Z6158,Z2647,Z2647⟩,⟨Z3547,Z7219,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z766 15),Z4800,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2038,(R Z5487 u126 126),Z2038,Z2038⟩,⟨Z2860,Z6479,Z2860,Z2860⟩,⟨Z3793,(R Z7538 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7599,(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4841 u93 93),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2115,(R Z5603 u96 96),Z2115,Z2115⟩,⟨(R (R Z2911 u88 88) u104 104),Z6619,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨Z1136,Z4983,Z1136,Z1136⟩,⟨Z2329,Z5824,Z2329,Z2329⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4440,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5120 u78 78),Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z7083 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),(R Z4718 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1874 38),(R (R Z5266 u20 20) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2693 100),Z6226,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3616,Z7282,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3885,(R Z7669 u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z951,Z4880,Z951,Z951⟩,⟨Z2146,Z5644,Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6662,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4174 u78 78),Z244,Z244⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5010 u96 96),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u38 Z2356 38),Z5844,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3234 63),Z6913,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z463,(R Z4500 u93 93),Z463,Z463⟩,⟨(R u90 Z1424 90),(R Z5166 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2546 49),(R Z6075 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R Z7138 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z727 15),Z4745,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5310 u20 20),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2750,(R Z6371 u88 88),Z2750,Z2750⟩,⟨Z3684,(R Z7379 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u96 96),(R Z7781 u104 104),(R u1 Z104 1)⟩,⟨Z1011,(R Z4902 u126 126),Z1011,Z1011⟩,⟨(R Z2212 u44 44),(R Z5694 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4224 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),(R Z5046 u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5862 u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3257 127),(R Z6975 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4546 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5189 u78 78) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6114 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7172,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4767 u78 78) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,(R Z5452 u93 93),Z2015,Z2015⟩,⟨Z2829,Z6426,Z2829,Z2829⟩,⟨Z3739,(R Z7489 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4054 u20 20),(R Z7827 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1075 u93 93),(R Z4930 u20 20),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5741 u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3086,(R (R Z6799 u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z369,(R Z4326 u96 96),Z369,Z369⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5068 u20 20) u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2478,Z5947,Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z7021 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4668,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5243 u20 20),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6174,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3555,(R Z7231 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z791 79),Z4806,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2045 38),Z5492,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2874,Z6490,Z2874,Z2874⟩,⟨Z3813,(R Z7545 u88 88),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R (R Z7551 u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4812 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z5503,Z2084,Z2084⟩,⟨Z2882,Z6590,Z2882,Z2882⟩⟩,⟨⟨(R u100 Z177 100),Z4072,(R Z7832 u104 104),(R u100 Z177 100)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z4953,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5747 u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3096 u44 44),Z6827,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z380,Z4342,Z380,Z380⟩,⟨Z1344,(R Z5089 u78 78),Z1344,Z1344⟩,⟨(R u49 Z2509 49),Z5963,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨(R u100 Z1799 100),(R (R Z5250 u20 20) u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6199,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3578,(R Z7265 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7617 u104 104),(R u65 Z32 65)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z4851 u96 96),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2125,Z5628,Z2125,Z2125⟩,⟨(R u49 Z2926 49),(R Z6631 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4130 u78 78),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1155,(R Z4990 u126 126),Z1155,Z1155⟩,⟨Z2342,Z5833,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4460,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6034,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7092 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R Z4728 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1918 u102 102),(R Z5289 u20 20),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),(R Z6294 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3632,(R Z7308 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,Z7676,(R u65 Z66 65)⟩,⟨Z965,Z4885,Z965,Z965⟩,⟨(R u108 Z2163 108),(R Z5652 u126 126),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2977,Z6690,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z276 86),(R Z4184 u78 78),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1248,Z5033,Z1248,Z1248⟩,⟨Z2361,Z5850,Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z6930,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4512 u93 93) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1436 90),(R Z5175 u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6088,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3462,(R Z7152 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),(R Z4750 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1940 38),Z5436,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2775 u22 22),(R Z6379 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3703,Z7397,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R Z7800 u104 104),(R u65 Z126 65)⟩,⟨(R Z1019 u88 88),(R (R Z4910 u78 78) u96 96),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 Z2223 108),(R Z5730 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4236 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1322 90),(R Z5053 u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5871 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7001,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z545 79),Z4636,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1630 u30 30),(R (R Z5211 u20 20) u96 96),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7203 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R Z4776 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),(R Z5460 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6443,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,(R Z7506 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7556 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4831,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2104 u33 33),(R Z5507 u126 126),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2886,Z6598,Z2886,Z2886⟩⟩,⟨⟨Z181,Z4092,Z7842,Z181⟩,⟨(R u86 Z1121 86),Z4959,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u108 Z2291 108),(R (R Z5751 u96 96) u126 126),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3108,(R Z6865 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4360,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1364,(R Z5095 u78 78),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7047,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z606 108),Z4696,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5255 u20 20) u93 93),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2686,(R Z6207 u104 104),Z2686,Z2686⟩,⟨Z3591,Z7270,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z7632,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4855 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2133,Z5636,Z2133,Z2133⟩,⟨(R u113 Z2943 113),(R Z6643 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4146 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5000 u93 93),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z5837 u126 126),Z2347,Z2347⟩,⟨Z3188,Z6897,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4470 u93 93) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5142 u78 78) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2538 113),(R Z6046 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z7106,Z3420,Z3420⟩⟩,⟨⟨(R Z692 u30 30),(R Z4734 u20 20),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1923,(R Z5296 u20 20),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6334,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z7334,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3984 u20 20),Z7684,(R u1 Z89 1)⟩,⟨Z998,Z4890,Z998,Z998⟩,⟨Z2169,(R (R Z5659 u93 93) u96 96),Z2169,Z2169⟩,⟨(R u90 Z3001 90),Z6696,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4196 u20 20),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1264 90),Z5037,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2365 38),Z5854,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3248 127),(R Z6955 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4528 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1471 u30 30),(R Z5180 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2572 113),Z6095,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7157 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4757 u78 78) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1944 38),Z5441,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2806,(R Z6394 u88 88),Z2806,Z2806⟩,⟨Z3718,Z7426,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,Z7813,(R u65 Z130 65)⟩,⟨Z1023,(R Z4918 u78 78),Z1023,Z1023⟩,⟨(R u108 Z2269 108),(R Z5734 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3057 127),Z6742,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4244 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5058 u20 20) u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5887,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4648 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5219 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7212 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),(R Z4781 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2032 38),Z5481,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2852 127),(R Z6467 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,(R Z7511 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7565 u88 88),(R u65 Z24 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4836,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2110,(R Z5596 u93 93),Z2110,Z2110⟩,⟨(R (R Z2908 u88 88) u104 104),Z6607,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z186 100),Z4108,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1130,(R Z4965 u126 126),Z1130,Z1130⟩,⟨Z2326,Z5819,Z2326,Z2326⟩,⟨(R u108 Z3114 108),Z6872,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z406,(R Z4368 u126 126),Z406,Z406⟩,⟨Z1371,(R Z5100 u78 78),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z7066,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z611 108),Z4712,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R Z5262 u20 20) u96 96),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u100 Z2690 100),Z6219,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3613,(R Z7276 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7663,(R u1 Z41 1)⟩,⟨Z948,Z4876,Z948,Z948⟩,⟨(R u34 Z2141 34),Z5640,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2953 113),(R Z6651 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R Z5007 u96 96),Z1192,Z1192⟩,⟨Z2352,Z5841,Z2352,Z2352⟩,⟨(R Z3201 u30 30),Z6905,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z455,(R Z4488 u93 93),Z455,Z455⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5146 u78 78) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2543 49),Z6067,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7115,Z3437,Z3437⟩⟩,⟨⟨(R Z696 u30 30),(R Z4740 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5307 u20 20),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2739 113),(R Z6350 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,Z7368,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4000,(R Z7776 u104 104),(R u1 Z100 1)⟩,⟨Z1005,Z4899,Z1005,Z1005⟩,⟨Z2181,(R Z5685 u93 93),Z2181,Z2181⟩,⟨(R Z3012 u126 126),Z6706,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4210 u20 20) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1287 u93 93),Z5043,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2375,Z5858,Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R Z6964 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4540 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5186 u78 78) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6102,Z2594,Z2594⟩,⟨Z3493,Z7169,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1983,(R Z5448 u93 93),Z1983,Z1983⟩,⟨(R u63 Z2815 63),Z6414,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7472 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,(R Z4046 u126 126),(R Z7820 u104 104),Z152⟩,⟨(R Z1046 u22 22),(R Z4924 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2274 108),(R Z5738 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,Z6752,Z3068,Z3068⟩⟩,⟨⟨Z359,(R (R Z4252 u20 20) u126 126),Z359,Z359⟩,⟨(R u90 Z1330 90),(R (R Z5065 u20 20) u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2475 u44 44),Z5931,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7018 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z567,Z4660,Z567,Z567⟩,⟨Z1783,(R (R Z5236 u20 20) u96 96),Z1783,Z1783⟩,⟨Z2652,Z6162,Z2652,Z2652⟩,⟨Z3548,(R Z7220 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u15 Z767 15),(R Z4801 u93 93),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,Z5488,Z2039,Z2039⟩,⟨Z2866,Z6482,Z2866,Z2866⟩,⟨Z3794,(R (R Z7539 u88 88) u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,Z7604,(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4844 u93 93),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2116,(R Z5604 u96 96),Z2116,Z2116⟩,⟨Z2912,Z6622,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z199 1),(R Z4118 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,Z4984,Z1141,Z1141⟩,⟨Z2330,Z5825,Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z6881,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4442,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R Z5121 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R Z4720 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1875 38),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2695,Z6227,Z2695,Z2695⟩,⟨Z3617,Z7288,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3886,(R Z7670 u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨Z952,Z4881,Z952,Z952⟩,⟨(R u34 Z2153 34),Z5647,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2961,Z6663,Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4176 u78 78),Z247,Z247⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5011 u96 96) u126 126),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u38 Z2357 38),Z5845,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3235 63),Z6915,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z470,(R Z4502 u93 93),Z470,Z470⟩,⟨Z1428,(R Z5168 u78 78),Z1428,Z1428⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6076 u104 104),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3455,Z7143,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),Z4746,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z5311 u20 20) u126 126),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2753,(R (R Z6373 u88 88) u104 104),Z2753,Z2753⟩,⟨Z3686,(R Z7380 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u96 96),Z7792,(R u65 Z115 65)⟩,⟨Z1012,(R Z4903 u126 126),Z1012,Z1012⟩,⟨(R Z2214 u44 44),(R Z5705 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3031 63),Z6714,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4226 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1318 90),Z5047,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5864,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3259 127),Z6978,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1623,(R Z5190 u78 78),Z1623,Z1623⟩,⟨(R u49 Z2607 49),Z6118,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3500,(R Z7174 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,(R (R Z5453 u93 93) u126 126),Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6434,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3756,(R (R Z7494 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4056 u20 20),(R Z7828 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z4933 u20 20),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u108 Z2280 108),(R (R Z5742 u96 96) u126 126),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3092 u44 44),(R Z6802 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z372,(R Z4328 u96 96),Z372,Z372⟩,⟨(R u90 Z1334 90),(R (R Z5069 u20 20) u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2479 u44 44),Z5954,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),Z7023,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4672 u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5244 u20 20),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6178 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3560,Z7234,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z793 79),Z4807,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2046 38),(R Z5493 u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2875,(R Z6574 u104 104),Z2875,Z2875⟩,⟨Z3820,(R (R Z7546 u88 88) u104 104),Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32868 ok32868)
