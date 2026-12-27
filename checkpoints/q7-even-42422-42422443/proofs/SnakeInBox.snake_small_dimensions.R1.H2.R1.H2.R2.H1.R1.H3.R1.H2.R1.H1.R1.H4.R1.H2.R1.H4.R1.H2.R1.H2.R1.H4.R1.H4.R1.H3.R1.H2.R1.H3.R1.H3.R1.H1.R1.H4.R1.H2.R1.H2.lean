import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s24763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886984287633466) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 9297996781644673400884) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849485) (lf 909834889686761540) (lf 121509793849485) (lf 121509793849485)) (node (lf 139105067245805) (lf 97859890626596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11476885643) (lf 927820693310603280) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 981896874993221704) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1098959680723648520) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 120952453529638) (lf 3260685) (lf 3260685))) (node (node (lf 83418980840616371656237074) (lf 7516880920) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33539064438813) (lf 1004413776973873164) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 666609714423037964) (lf 1827023) (lf 1827023)) (node (lf 3162439) (lf 1098999263142838328) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638221) (lf 1135006070465789996) (lf 103914654638221) (lf 103914654638221)) (node (lf 13222035588) (lf 105015977410598) (lf 13222035588) (lf 13222035588)) (node (lf 1990771) (lf 765693303332306964) (lf 1990771) (lf 1990771)) (lf 89619861700624))) (node (node (node (lf 1204363) (lf 13086916680) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 927840486801653812) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 1099000917913403462) (lf 113813078204559) (lf 113813078204559)) (node (lf 1056887) (lf 1062942977795899428) (lf 1056887) (lf 1056887))) (node (node (lf 702640716170477700) (lf 85769423388696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573461) (lf 981896876469731404) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 909820588183601160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440927) (lf 7748479281151949111338) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 6715425576528734748700) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 81368088772628) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 972854491231846412) (lf 7852630117) (lf 7852630117)) (node (lf 3539287) (lf 8117540277710028996676) (lf 3539287) (lf 3539287))) (node (node (lf 10551816850932691550222) (lf 918839882200645676) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166964805) (lf 1004413778987139114) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727329169461) (lf 7969759133148945661972) (lf 68727329169461) (lf 68727329169461)) (lf 117660831105048))) (node (node (node (lf 4630814725) (lf 1135026963804553306) (lf 4630814725) (lf 4630814725)) (node (lf 1433745) (lf 1135007169977581622) (lf 1433745) (lf 1433745)) (node (lf 630801) (lf 990910678095855704) (lf 630801) (lf 630801)) (node (lf 1958111) (lf 129749620293668) (lf 1958111) (lf 1958111))) (node (node (lf 13892706443) (lf 864790088797028376) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 14965571592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 120952453529608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 972875381952938034) (lf 3391789) (lf 3391789))) (node (node (lf 6107144219) (lf 864776897878818844) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1062954525352886292) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 8707628891700623392780) (lf 16846266603) (lf 16846266603)) (node (lf 3178861) (lf 9003074078436385194076) (lf 3178861) (lf 3178861))) (node (node (lf 1318945) (lf 119852807913516) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1062954527366152242) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 990873288056438804) (lf 16577880279) (lf 16577880279)) (lf 105564055535660))) (node (node (node (lf 40133852209159) (lf 783705507516235792) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816485367955) (lf 102262098264122) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 972854491231649800) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3227907) (lf 972892974139195428) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 105560632983576) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 122610311200776) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 1098986069003108360) (lf 8389369885) (lf 8389369885)) (node (lf 3506491) (lf 1098981670956531768) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 1134992876326518812) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 122608834625572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 110016824868412175078228012) (lf 7748515293456293724172) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3252619)) (node (node (lf 417827) (lf 864786793483468846) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 129755190755384) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980599003) (lf 9002893894868871446548) (lf 16980599003) (lf 16980599003)) (lf 107214463893556)))) (node (node (node (node (lf 548871) (lf 927847087293972544) (lf 548871) (lf 548871)) (node (lf 90068884532266470469812234) (lf 864790090139303988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 972885284470063172) (lf 130305886822541) (lf 130305886822541)) (node (lf 139105067180221) (lf 111055640772644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 80999653353768227677749252) (lf 1134986279256653840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 113257214492744) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 103358119837704) (lf 64327672045589) (lf 64327672045589)) (node (lf 3195157) (lf 1062957271447273510) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626131) (lf 810733698323677212) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738221977629) (lf 1004423672578670604) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 7969660049559096819724) (lf 942181) (lf 942181)) (node (lf 3244363) (lf 8707746011679214305340) (lf 3244363) (lf 3244363))) (node (node (lf 121508719730829) (lf 918834384642424876) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 111063492804646) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 882786895388770324) (lf 7718199347) (lf 7718199347)) (lf 878307490117713936))) (node (node (node (lf 1597587) (lf 13087146056) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 1135006070466052148) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1004423676739420234) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105595) (lf 882803388063301668) (lf 2105595) (lf 2105595))) (node (node (lf 918820095354028164) (lf 102258474057752) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134152566751380) (lf 1135020364117213262) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973401685) (lf 1098971775351734280) (lf 5973401685) (lf 5973401685)) (node (lf 3178789) (lf 9002857878166480322602) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 8043591149838238384156) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 1004406080929234964) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 765688905285812236) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 9003074065242245660740) (lf 3375457) (lf 3375457))) (node (node (lf 1564833) (lf 1135012667535654956) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 1004423674591936554) (lf 48933166964745) (lf 48933166964745)) (node (lf 13724904574675183108148) (lf 801722101290909716) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 810737553593761820))) (node (node (node (lf 107762072780933) (lf 981863889643962384) (lf 107762072780933) (lf 107762072780933)) (node (lf 32439284441139) (lf 9298086854736732602422) (lf 32439284441139) (lf 32439284441139)) (node (lf 925713) (lf 1062972122370768988) (lf 925713) (lf 925713)) (node (lf 8658067569) (lf 990895278289027108) (lf 8658067569) (lf 8658067569))) (node (node (lf 7600842263877932630150) (lf 963869282075574296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 12818251784) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 891816085010481160) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 8707709977384637136946) (lf 3457327) (lf 3457327))) (node (node (lf 10537361547) (lf 85767544700956) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 12818104356) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 846753699786588172) (lf 16040943787) (lf 16040943787)) (lf 3342701)) (node (node (lf 270365) (lf 119854284357676) (lf 270365) (lf 270365)) (node (lf 8043708269824413548682) (lf 122608163455032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023641) (lf 7305757411287486660628) (lf 2023641) (lf 2023641)) (lf 112155286855724))) (node (node (node (lf 9740205143286557491204) (lf 810727105280507920) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6863008549520194945170) (lf 105560633049152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610195) (lf 81366276538376) (lf 64327403610195) (lf 64327403610195)) (node (lf 3326211) (lf 1062968266563715108) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 5637734424) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 134153237331976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766861) (lf 1098989367538040840) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408193) (lf 972885277557686328) (lf 3408193) (lf 3408193))) (node (node (lf 85835946946058649289785356) (lf 819750793317302316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 122609640030244) (lf 680003) (lf 680003)) (node (lf 15906717900) (lf 8707754992490189996044) (lf 15906717900) (lf 15906717900)) (lf 3375485)) (node (node (lf 10773348927599370608674) (lf 981880382318870574) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5167947789) (lf 882810542942093372) (lf 5167947789) (lf 5167947789)) (node (lf 16846250203) (lf 9002920916466635718676) (lf 16846250203) (lf 16846250203)) (lf 1135006070465912884)))) (node (node (node (node (lf 1138821) (lf 105564055928896) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 927840484519903284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062962225558880396) (lf 1062957277017636932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664527037) (lf 93462246801444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 81000834017453136196747268) (lf 981863889644453904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 7516880968) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788950) (lf 118753161674760) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3424537) (lf 9002812842170206535722) (lf 3424537) (lf 3424537))) (node (node (lf 98966516703378) (lf 85766739165212) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311901) (lf 105013292859412) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 765688905285795852) (lf 942187) (lf 942187)) (node (lf 3490127) (lf 8707854098070271393852) (lf 3490127) (lf 3490127))) (node (node (lf 8117414157133615939724) (lf 100063074762796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 122610311200806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662515) (lf 1062930883167944724) (lf 16443662515) (lf 16443662515)) (lf 89619862257680))) (node (node (node (lf 1409359877) (lf 112161125695564) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 9297996782744185028662) (lf 61026049810471) (lf 61026049810471)) (node (lf 647241) (lf 972892981051457618) (lf 647241) (lf 647241)) (node (lf 2105535) (lf 1062947375842476068) (lf 2105535) (lf 2105535))) (node (node (lf 3154239499) (lf 5637505048) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 119854284357716) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 990889780730806280) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 9002902914162754109482) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 819740901605031964) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100905971869) (lf 1004411578487455764) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 1062926485121449996) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 8117540285406610391122) (lf 3490145) (lf 3490145))) (node (node (lf 1564827) (lf 7516782636) (lf 1564827) (lf 1564827)) (node (lf 5973286921) (lf 860290894866645042) (lf 5973286921) (lf 5973286921)) (node (lf 16443662517) (lf 7969795161945964691476) (lf 16443662517) (lf 16443662517)) (lf 981874339434151964))) (node (node (node (lf 4764803079) (lf 837748699420786704) (lf 4764803079) (lf 4764803079)) (node (lf 63225878470707) (lf 7527136375461634375738) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438002440724053245970) (lf 666609712007053320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969217) (lf 945863679390810148) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805715085) (lf 100061195714584) (lf 10805715085) (lf 10805715085)) (node (lf 33539064487979) (lf 122608700391432) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 990895278289027080) (lf 6241869853) (lf 6241869853)) (node (lf 3309875) (lf 7969939293626715226162) (lf 3309875) (lf 3309875))) (node (node (lf 14698111123) (lf 8043699236229295472668) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 105015306240036) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 972854491232010252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 532513) (lf 810743596075876398) (lf 532513) (lf 532513)) (node (lf 1679437) (lf 111063492804664) (lf 1679437) (lf 1679437)) (node (lf 140753999134936) (lf 8117414150532183326740) (lf 140753999134936) (lf 140753999134936)) (lf 10939662380))) (node (node (node (lf 2885787659) (lf 837748700360425488) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9298077853035035983936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 846758097832804360) (lf 51132995624981) (lf 51132995624981)) (node (lf 3211529) (lf 93462246801446) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 927853678659469336) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 105012756004876) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 1098993765584617480) (lf 138553297944780) (lf 138553297944780)) (node (lf 3522881) (lf 972888576092618808) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736230924) (lf 819754091852234796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 122610311200804) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 9002920912068589207564) (lf 7584211023) (lf 7584211023)) (lf 3359103)) (node (node (lf 30239724199943) (lf 819754093060210740) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468997) (lf 972882535489667132) (lf 59929625468997) (lf 59929625468997)) (node (lf 70926889558077) (lf 9002956945263654748180) (lf 70926889558077) (lf 70926889558077)) (lf 918834390481076278)))) (node (node (node (node (lf 1138823) (lf 112163272884296) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 7600977391653600460852) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 972886383981690950) (lf 1695823) (lf 1695823)) (node (lf 9445872513900345131196) (lf 909820588183601188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86321394720901) (lf 1134986279256981520) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 927853679062138956) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 103358119854088) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490077) (lf 990885382684344362) (lf 3490077) (lf 3490077))) (node (node (lf 3691192343) (lf 6715398554930970476572) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 860280997248581652) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 882782497342259212) (lf 1925283) (lf 1925283)) (node (lf 3293523) (lf 7969939303522319876164) (lf 3293523) (lf 3293523))) (node (node (lf 270351) (lf 102260219002924) (lf 270351) (lf 270351)) (node (lf 113263053914246) (lf 860285396771553322) (lf 113263053914246) (lf 113263053914246)) (node (lf 16846315699) (lf 1062930883167961108) (lf 16846315699) (lf 16846315699)) (lf 10939334680))) (node (node (node (lf 2483134469) (lf 117660831105108) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 864791189650931766) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 1062964973599031378) (lf 7583948817) (lf 7583948817)) (node (lf 2056383) (lf 108856349229092) (lf 2056383) (lf 2056383))) (node (node (lf 9731956871) (lf 810743593928343576) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 105012755791880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 108856349229064) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 8707854088174666743850) (lf 3326247) (lf 3326247))) (node (node (lf 84628054144109948558278664) (lf 9297996768450533867548) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1135012671898730652) (lf 1004418175557320724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449960491) (lf 7305676342096147333132) (lf 7449960491) (lf 7449960491)) (node (lf 3228003) (lf 9003074072938827055186) (lf 3228003) (lf 3228003))) (node (node (lf 1826967) (lf 1135019264605519916) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1004413779524010034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 891794094777892884) (lf 7986667575) (lf 7986667575)) (lf 98960543219756))) (node (node (node (lf 79187223900077411688054791) (lf 927820693310373904) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 92487031319405306755432466) (lf 102262098165818) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 846753699786227720) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105537) (lf 972886377069330468) (lf 2105537) (lf 2105537))) (node (node (lf 5570207763) (lf 105557948629016) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 115461539381256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 909834881834975240) (lf 8389369941) (lf 8389369941)) (node (lf 3277113) (lf 891816085010481208) (lf 3277113) (lf 3277113))) (node (node (lf 8043618171440365453450) (lf 8043708243428550230044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 105015977410596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722466349) (lf 7969840193544191967244) (lf 62129722466349) (lf 62129722466349)) (lf 3228021)) (node (node (lf 105563922071696) (lf 7084369475098456277038) (lf 105563922071696) (lf 105563922071696)) (node (lf 5167996941) (lf 118760074313784) (lf 5167996941) (lf 5167996941)) (node (lf 8255332443) (lf 7748515297854340235284) (lf 8255332443) (lf 8255332443)) (lf 95668451278894))) (node (node (node (lf 10403029131) (lf 864770298930003984) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 105560633147456) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 945837291111350280) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326217) (lf 1098976173398310950) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 963883575726948376) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 122604942196748) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763637916) (lf 1098999263142838280) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227973) (lf 1098993765584617528) (lf 3227973) (lf 3227973))) (node (node (lf 103914386186381) (lf 918833285130780716) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 134155384815652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943791) (lf 8707836057283482812428) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 10846928735012479320070) (lf 9297978767246163886132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 1098983325056270396) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792364093) (lf 8707854076080038838292) (lf 68726792364093) (lf 68726792364093)) (lf 102265520717882))))) (node (node (node (node (node (lf 155653) (lf 102265521045562) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 864790089333997620) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 1004413780731969604) (lf 130305886871693) (lf 130305886871693)) (node (lf 139105067245789) (lf 3758407716) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13624500363) (lf 79170474934288) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 112157702848584) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 93461307228168) (lf 64327403610133) (lf 64327403610133)) (node (lf 3293453) (lf 129749620293670) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840614172431630340) (lf 138546787287064) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860077) (lf 945860934504169484) (lf 68723570860077) (lf 68723570860077)) (node (lf 761945) (lf 6936642381429482881036) (lf 761945) (lf 761945)) (node (lf 3293511) (lf 1099008059235991608) (lf 3293511) (lf 3293511))) (node (node (lf 103914386137229) (lf 837769590141796396) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163408068740) (lf 107764957872166) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852679251) (lf 801722100888141844) (lf 7852679251) (lf 7852679251)) (lf 810737552788455440))) (node (node (node (lf 1335435) (lf 117660831105096) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 963869282075836468) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 1004418179181199434) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007735) (lf 1098971775351734308) (lf 1007735) (lf 1007735))) (node (node (lf 7526974222789667537028) (lf 1134992876326060056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702859460757) (lf 9298140910026889052236) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 972870983906312200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473695) (lf 7969840210036866383914) (lf 3473695) (lf 3473695))) (node (node (lf 14429642899) (lf 6862999529118679597084) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 105013293023252) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 990868890009763852) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 8707836088069808390212) (lf 3359067) (lf 3359067))) (node (node (lf 1319067) (lf 927847081589604396) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 945860936517435434) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724936101522781798484) (lf 8117333085738890510356) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939662360))) (node (node (node (lf 10000375941) (lf 138549404860528) (lf 10000375941) (lf 10000375941)) (node (lf 1581201) (lf 918834387058524214) (lf 1581201) (lf 1581201)) (node (lf 925769) (lf 1062968272133914712) (lf 925769) (lf 925769)) (node (lf 1958079) (lf 134148203675684) (lf 1958079) (lf 1958079))) (node (node (lf 11745222791) (lf 98960878764056) (lf 11745222791) (lf 11745222791)) (node (lf 135252682399894) (lf 12818104328) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675162) (lf 129749620293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457325) (lf 1062947375842525234) (lf 3457325) (lf 3457325))) (node (node (lf 3959644179) (lf 9298023790048298139676) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1062972117538930708) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091)) (lf 3244397)) (node (node (lf 2214830105) (lf 7516880940) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 1098983324385181746) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 1062930883168108564) (lf 16577880247) (lf 16577880247)) (lf 10939334700))) (node (node (node (lf 40133852274697) (lf 810727102596153360) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213615283) (lf 918839882200711232) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 990868890009567240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3285391) (lf 1062964968028782628) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 1135012667535654936) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 129755190755336) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 972886377069330440) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277117) (lf 891820483057057848) (lf 3277117) (lf 3277117))) (node (node (lf 51129237020685) (lf 981870488190664732) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 111063492804644) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 7969876222341210996748) (lf 139104127639757) (lf 139104127639757)) (lf 3449251)) (node (node (lf 1400995) (lf 927837185985019950) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 129757338239032) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980598971) (lf 9002902902068126203924) (lf 16980598971) (lf 16980598971)) (lf 981883685752750132)))) (node (node (node (node (lf 155659) (lf 927848738507571264) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 864790092018352180) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629901) (lf 1004421477313478724) (lf 130306960629901) (lf 130306960629901)) (node (lf 141304224653533) (lf 129749620146212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 81000833945388945089052676) (lf 7600977371862391160848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524332597) (lf 1135020364117164104) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 107756703219720) (lf 64327135043605) (lf 64327135043605)) (node (lf 3277077) (lf 1062970465587003430) (lf 3277077) (lf 3277077))) (node (node (lf 99516339626117) (lf 819740897712635932) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311925) (lf 1062954524816015372) (lf 68723839311925) (lf 68723839311925)) (node (lf 827459) (lf 8707529812508821061644) (lf 827459) (lf 827459)) (node (lf 3260747) (lf 7969885255928744820796) (lf 3260747) (lf 3260747))) (node (node (lf 6936696433977169445004) (lf 927841584031383596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 115461539381286) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577896691) (lf 945837291111481364) (lf 16577896691) (lf 16577896691)) (lf 89619861930000))) (node (node (node (lf 7158066364012550996100) (lf 138549404860488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 9298140896832749518900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998018190) (lf 1062960575552520266) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105591) (lf 909824986230177828) (lf 2105591) (lf 2105591))) (node (node (lf 918820095555379332) (lf 105557411594264) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098981675319574676) (lf 9298140911126400680014) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106603545) (lf 97860293378056) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195173) (lf 8117450191423830261802) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 810733702350274588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557138589) (lf 882810540257738772) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778560549) (lf 76969572352012) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 7969903275824812474438) (lf 3408225) (lf 3408225))) (node (node (lf 1826977) (lf 112155286896684) (lf 1826977) (lf 1826977)) (node (lf 5973286981) (lf 1098983323848310826) (lf 5973286981) (lf 5973286981)) (node (lf 112434676543674628493180980) (lf 6936777493816350752788) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 819744752848519196))) (node (node (node (lf 1105927) (lf 79172353589264) (lf 1105927) (lf 1105927)) (node (lf 32439150206995) (lf 100063075008566) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 1098999268176199772) (lf 1728595) (lf 1728595)) (node (lf 1056893) (lf 1062952873400696868) (lf 1056893) (lf 1056893))) (node (node (lf 1187857) (lf 98963563118616) (lf 1187857) (lf 1187857)) (node (lf 35737953542169) (lf 14965735432) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869909) (lf 909830483788398600) (lf 6241869909) (lf 6241869909)) (node (lf 3162419) (lf 9002857882564526833714) (lf 3162419) (lf 3162419))) (node (node (lf 12550643867) (lf 981870486714122268) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 14965588004) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 882782497342423052) (lf 16846250187) (lf 16846250187)) (lf 3285391)) (node (node (lf 4362346521) (lf 138546787516460) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 107764957872184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105589) (lf 7453331363877431509012) (lf 2105589) (lf 2105589)) (lf 10939433004))) (node (node (node (lf 1138699) (lf 819734302656217104) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 1135012667535720512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369429) (lf 765693303332175880) (lf 48933972369429) (lf 48933972369429)) (node (lf 3350935) (lf 1098997064119549988) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 117653516124184) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 860268902083624972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733389981) (lf 972892974139195400) (lf 121510733389981) (lf 121510733389981)) (node (lf 3440961) (lf 990899676335603768) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736280084) (lf 864786790262095916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 118760074313764) (lf 1614019) (lf 1614019)) (node (lf 138554371817676) (lf 9002902897670079692812) (lf 138554371817676) (lf 138554371817676)) (lf 3391869)) (node (node (lf 10773348923200854310916) (lf 95665028497454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315628109) (lf 1004410481660166204) (lf 7315628109) (lf 7315628109)) (node (lf 16846250171) (lf 7969939277134040809492) (lf 16846250171) (lf 16846250171)) (lf 837769597188259894)))) (node (node (node (node (lf 1204357) (lf 107215269527616) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 98961684234292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097464460) (lf 1062972120760156228) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664395965) (lf 846770192460890148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 81000834017453136398098436) (lf 79172354080784) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538661720085) (lf 138546787287112) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 120952453365768) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490073) (lf 846770192461004842) (lf 3490073) (lf 3490073))) (node (node (lf 98966046916740) (lf 85767544471580) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661785629) (lf 122605478903828) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 801717702841630732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162451) (lf 9003074060844199149628) (lf 3162451) (lf 3162451))) (node (node (lf 8117414155484147122316) (lf 864793387331960876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 129755190755366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 1098959680723779604) (lf 16577880275) (lf 16577880275)) (lf 89620666875928))) (node (node (node (lf 2483101701) (lf 113255335444515) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 864791188845625398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302198289) (lf 1004421478253002834) (lf 5302198289) (lf 5302198289)) (node (lf 2056439) (lf 1098976173398310948) (lf 2056439) (lf 2056439))) (node (node (lf 3154239495) (lf 117653515894808) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508531) (lf 1135026961187029076) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385241) (lf 1098976173398310920) (lf 5973385241) (lf 5973385241)) (node (lf 3326245) (lf 9002920928561263624234) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846101) (lf 7084387479601361141788) (lf 48932092846101) (lf 48932092846101)) (node (lf 864795044787683484) (lf 909832138022010900) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925227) (lf 765688906225369100) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 8707836095766389784658) (lf 3514795) (lf 3514795))) (node (node (lf 1826971) (lf 138546787188780) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1004406082942500914) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 9002812830075578630164) (lf 139104664576181) (lf 139104664576181)) (lf 89620667564060))) (node (node (node (lf 2617368583) (lf 864770297587662864) (lf 2617368583) (lf 2617368583)) (node (lf 92484965266054652776169490) (lf 864793388674187322) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020455122562727954) (lf 76968229961736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1056833) (lf 972885277557686308) (lf 1056833) (lf 1056833))) (node (node (lf 87970662170764) (lf 100063074762776) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 108864469516296) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294557) (lf 1062952873400696840) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326259) (lf 9003001997752602951730) (lf 3326259) (lf 3326259))) (node (node (lf 12550627467) (lf 918820093407363100) (lf 12550627467) (lf 12550627467)) (node (lf 70922862534689) (lf 122607492284452) (lf 70922862534689) (lf 70922862534689)) (node (lf 1941613) (lf 990868890009927692) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 10805813393) (lf 8043591159733843034158) (lf 10805813393) (lf 10805813393)) (node (lf 5167996997) (lf 122609103093816) (lf 5167996997) (lf 5167996997)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315)) (lf 138549404860460))) (node (node (node (lf 5033271307) (lf 837748701165731856) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 927847081992372288) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 882786895388639240) (lf 64327135158341) (lf 64327135158341)) (node (lf 3227913) (lf 846770192460890150) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 112155823800344) (lf 1220629) (lf 1220629)) (node (lf 35738222026805) (lf 122604942049292) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666272924) (lf 1062968266563715080) (lf 121510666272924) (lf 121510666272924)) (node (lf 3547567) (lf 1062960569982206008) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 837768490630152236) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 129755190755364) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 7969939272735994298380) (lf 7584210991) (lf 7584210991)) (lf 3383707)) (node (node (lf 56628540203047) (lf 7527091336166825705524) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 990896933999181884) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329366109) (lf 8117540251321749930004) (lf 68727329366109) (lf 68727329366109)) (lf 100066497790006)))) (node (node (node (node (lf 1204359) (lf 113262784528456) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 918833287546896436) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 1004421477447696454) (lf 5302214727) (lf 5302214727)) (node (lf 9445872513900345000124) (lf 945849385739436068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 112709673787525) (lf 85764859985944) (lf 112709673787525) (lf 112709673787525)) (node (lf 93089501971846011145191444) (lf 8043708269816829296716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 93462246801416) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522845) (lf 1062942977796014122) (lf 3522845) (lf 3522845))) (node (node (lf 5838675991) (lf 7527055294175667142684) (lf 5838675991) (lf 5838675991)) (node (lf 95507501207548606221221916) (lf 1004396185324437524) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990851) (lf 891789696731217932) (lf 1990851) (lf 1990851)) (node (lf 3342675) (lf 8117513256112264724548) (lf 3342675) (lf 3342675))) (node (node (lf 221207) (lf 102262098051116) (lf 221207) (lf 221207)) (node (lf 117661100425350) (lf 105014769418282) (lf 117661100425350) (lf 117661100425350)) (node (lf 16309182643) (lf 1098959680723795988) (lf 16309182643) (lf 16309182643)) (lf 13086818328))) (node (node (node (lf 4630618117) (lf 119857706909780) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 864791191529979958) (lf 131403384971407) (lf 131403384971407)) (node (lf 630857) (lf 1062972121699680338) (lf 630857) (lf 630857)) (node (lf 2023663) (lf 111055640920100) (lf 2023663) (lf 2023663))) (node (node (lf 11745239183) (lf 95662343831576) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418967) (lf 122604941836296) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 111055640920072) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162411) (lf 9003074050948594499626) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107210772) (lf 864776895194464284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135011022429913244) (lf 972882532805312532) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8255266859) (lf 7748398199865981878284) (lf 8255266859) (lf 8255266859)) (node (lf 3260771) (lf 8707854113463434182744) (lf 3260771) (lf 3260771))) (node (node (lf 1564815) (lf 981897974504865836) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 972882534818578482) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023667) (lf 909808493555810324) (lf 2023667) (lf 2023667)) (lf 100066497314860))) (node (node (node (lf 13355835527) (lf 79172353753104) (lf 13355835527) (lf 13355835527)) (node (lf 102816619602099) (lf 9298077849736501100602) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 882782497342062600) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3162371) (lf 1062958370958917668) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 918839882200645656) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648939) (lf 118760074313736) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 945863679390810120) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 972880879511109688) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 927827292662120476) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 122608163455012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68726792429613) (lf 8707709956493916209164) (lf 68726792429613) (lf 68726792429613)) (lf 3277173)) (node (node (lf 303139) (lf 819750795330633774) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 122610042732600) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255135803) (lf 7969876226739257507860) (lf 8255135803) (lf 8255135803)) (lf 837768497676632116))) (node (node (node (lf 11476770955) (lf 864770300809052176) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 1135012667535818816) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 972858889278226440) (lf 64327672078421) (lf 64327672078421)) (node (lf 3178765) (lf 103358120001574) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 981897974504865816) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 860290892316508172) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297830044) (lf 1099008059235991560) (lf 138553297830044) (lf 138553297830044)) (node (lf 3260741) (lf 1062968266563715128) (lf 3260741) (lf 3260741))) (node (node (lf 88521223348365) (lf 98961684070444) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943859833552900) (lf 105014769303590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040714415) (lf 9002983962463372509196) (lf 16040714415) (lf 16040714415)) (lf 3539327)) (node (node (lf 10847144907794593103878) (lf 7084387492795500675124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1099000917242314812) (lf 130305886871749) (lf 130305886871749)) (node (lf 114852675792889672658288700) (lf 9003001981259928535060) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214866546746))))) (node (node (node (node (node (lf 90119) (lf 1135009371618508858) (lf 90119) (lf 90119)) (node (lf 90067113590792198824411146) (lf 7527136372163099492404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306960629957) (lf 945863686705791044) (lf 130306960629957) (lf 130306960629957)) (node (lf 139105067245757) (lf 103358119854116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1155085) (lf 981863889644355600) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1135019264605519944) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 97859890610184) (lf 64327672045637) (lf 64327672045637)) (node (lf 3326221) (lf 990895278289027110) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840616371454885892) (lf 117655261069336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860061) (lf 972882532268441612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337443753328672) (lf 7231790286609372577804) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3342663) (lf 7305793462074738245692) (lf 3342663) (lf 3342663))) (node (node (lf 121506572181645) (lf 864791188308672556) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 122608700391462) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852679219) (lf 81367618846740) (lf 7852679219) (lf 7852679219)) (lf 819744752043212816))) (node (node (node (lf 1597579) (lf 119859854393416) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 981883680853753908) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 972888583004946506) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007727) (lf 97860293378084) (lf 1007727) (lf 1007727))) (node (node (lf 918813498284261508) (lf 98959536521240) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103366241173652) (lf 981897974504915022) (lf 103366241173652) (lf 103366241173652)) (node (lf 9076798001593970114710) (lf 990885382684229640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490079) (lf 8117414162626811232298) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 7084360458003596869660) (lf 12282159239) (lf 12282159239)) (node (lf 103916399665309) (lf 122605479067668) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693605) (lf 1062926485121433612) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 9002983993249698086980) (lf 3391835) (lf 3391835))) (node (node (lf 1319063) (lf 105558753935404) (lf 1319063) (lf 1319063)) (node (lf 5973286983) (lf 972882534281707562) (lf 5973286983) (lf 5973286983)) (node (lf 13724936101522781798452) (lf 8707628896098669903892) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 138549404860440))) (node (node (node (lf 13221601413) (lf 79169669234704) (lf 13221601413) (lf 13221601413)) (node (lf 12886327440) (lf 9298077847537477845046) (lf 12886327440) (lf 12886327440)) (node (lf 598033) (lf 1062972122102333528) (lf 598033) (lf 598033)) (node (lf 1827007) (lf 882808885621522468) (lf 1827007) (lf 1827007))) (node (node (lf 13892706439) (lf 918833285130780696) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 105014769303560) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 134148203675656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359023) (lf 1098976173398360114) (lf 3359023) (lf 3359023))) (node (node (lf 6107389979) (lf 918820090991411228) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 1098983322371915796) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 801717703244398604) (lf 15906726059) (lf 15906726059)) (lf 3260781)) (node (node (lf 2214830097) (lf 138546787287084) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 1099000916571226162) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577650871) (lf 1098959680723943444) (lf 16577650871) (lf 16577650871)) (lf 13086818348))) (node (node (node (lf 9739988966106397196292) (lf 810727103401459728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 927847081589669952) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 1062926485121237000) (lf 51133264076883) (lf 51133264076883)) (node (lf 3293443) (lf 1098993765584617508) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 112155286896664) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 129757338238984) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 972888576092618760) (lf 51132995575837) (lf 51132995575837)) (node (lf 3350935) (lf 909834881834975288) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569877) (lf 9298140883638609985564) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 122609103093796) (lf 581699) (lf 581699)) (node (lf 138554371817676) (lf 8707745985290935238668) (lf 138554371817676) (lf 138554371817676)) (lf 3187075)) (node (node (lf 1466531) (lf 95663149350958) (lf 1466531) (lf 1466531)) (node (lf 6241755205) (lf 134153237332024) (lf 6241755205) (lf 6241755205)) (node (lf 16846315739) (lf 7969903248337021779988) (lf 16846315739) (lf 16846315739)) (lf 98966986162228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055699520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 9298023803242437673012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464516) (lf 990899682979577924) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141304224653501) (lf 134148203528228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 81000834017446539126980612) (lf 918813496337596432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 117653516222536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 108856349065224) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 1099008059235991590) (lf 3293461) (lf 3293461))) (node (node (lf 810733704834072708) (lf 837755296490553372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221912093) (lf 1062972117002059788) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647)) (node (lf 3293515) (lf 8707836083671761879100) (lf 3293515) (lf 3293515))) (node (node (lf 8117288054694580748428) (lf 100061195714604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 118760074313766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846332147) (lf 972858889278357524) (lf 16846332147) (lf 16846332147)) (lf 107212047974416))) (node (node (node (lf 1089541) (lf 138551552344136) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7084387493895012302902) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1062972121162809418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105583) (lf 972875381952888868) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 4832198680) (lf 3154255887) (lf 3154255887)) (node (lf 134153036538004) (lf 1135020364117442638) (lf 134153036538004) (lf 134153036538004)) (node (lf 5973401625) (lf 909824986230177800) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 8707746001783609655338) (lf 3227941) (lf 3227941))) (node (node (lf 31338296188949) (lf 9297969746852769595420) (lf 31338296188949) (lf 31338296188949)) (node (lf 139101174472885) (lf 1004410478975811604) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449927719) (lf 846753699786440716) (lf 7449927719) (lf 7449927719)) (node (lf 3440993) (lf 9003074066341757288518) (lf 3440993) (lf 3440993))) (node (node (lf 1269911) (lf 113254932742188) (lf 1269911) (lf 1269911)) (node (lf 4899512329) (lf 1099000916034355242) (lf 4899512329) (lf 4899512329)) (node (lf 13724936101521842143284) (lf 7231925398996240449556) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 837759151358033948))) (node (node (node (lf 1006706695) (lf 6641530507245635469328) (lf 1006706695) (lf 1006706695)) (node (lf 63225878454323) (lf 1135007169977679926) (lf 63225878454323) (lf 63225878454323)) (node (lf 50033618231379) (lf 1099000919389798492) (lf 50033618231379) (lf 50033618231379)) (node (lf 8658067521) (lf 1098981670956531748) (lf 8658067521) (lf 8658067521))) (node (node (lf 1140957193) (lf 100060390408216) (lf 1140957193) (lf 1140957193)) (node (lf 1405158271937331252) (lf 105015977410568) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241869901) (lf 945859281344233480) (lf 6241869901) (lf 6241869901)) (node (lf 3227955) (lf 9002893911361545863218) (lf 3227955) (lf 3227955))) (node (node (lf 14698127515) (lf 85769423749148) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 105014769303588) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 891789696731381772) (lf 16846250155) (lf 16846250155)) (lf 3408241)) (node (node (lf 270361) (lf 7084360467899201519662) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 122608700391480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007257) (lf 7748479269057321205780) (lf 2007257) (lf 2007257)) (lf 117658683621420))) (node (node (node (lf 1006739467) (lf 819734304535265296) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 7600977398250670227520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995625029) (lf 801722100888010760) (lf 51132995625029) (lf 51132995625029)) (node (lf 3457287) (lf 1062970465587003428) (lf 3457287) (lf 3457287))) (node (node (lf 12013756563) (lf 7516782616) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 105012755988492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 990907372917112840) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473729) (lf 1062957271447273528) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663781805736280076) (lf 95662343831596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 122610042732580) (lf 1630403) (lf 1630403)) (node (lf 16913375436) (lf 7969903243938975268876) (lf 16913375436) (lf 16913375436)) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 6863008549512073887796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6241755149) (lf 909832140706365500) (lf 6241755149) (lf 6241755149)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099)) (lf 864791194952532022)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 98963563282484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 1098986074036666436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127525053) (lf 882798990016725028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86321394720907) (lf 1134986279256752144) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299813) (lf 119854284357704) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748119) (lf 129749620129800) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375389) (lf 882798990016839722) (lf 3375389) (lf 3375389))) (node (node (lf 810733704834072708) (lf 85769423519772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810925) (lf 105013292875796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 76969572335628) (lf 1990891) (lf 1990891)) (node (lf 3227987) (lf 7969885260326791331908) (lf 3227987) (lf 3227987))) (node (node (lf 8117414157133615890572) (lf 102259413696556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 134153237332006) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880243) (lf 81367618863124) (lf 16577880243) (lf 16577880243)) (lf 10939105304))) (node (node (node (lf 4630585349) (lf 113260637323342) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 7527136373262611120182) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 925775) (lf 990907379560972370) (lf 925775) (lf 925775)) (node (lf 2056431) (lf 103358120001572) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 7516553240) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 138546787516500) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 103358120001544) (lf 5973286937) (lf 5973286937)) (node (lf 3162407) (lf 8707809052178392956970) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846089) (lf 837755297430192156) (lf 48932092846089) (lf 48932092846089)) (node (lf 1135012671898730676) (lf 1004413777510744084) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315742795) (lf 6936741460621285212172) (lf 7315742795) (lf 7315742795)) (node (lf 3539297) (lf 9002984000946279481426) (lf 3539297) (lf 3539297))) (node (node (lf 1237135) (lf 927853678659469356) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 882810542271004722) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980549813) (lf 846758097833099284) (lf 16980549813) (lf 16980549813)) (lf 1134996726765027356))) (node (node (node (lf 2617434119) (lf 79169669398544) (lf 2617434119) (lf 2617434119)) (node (lf 92487031319406406334308386) (lf 864793390553235514) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 765688905285599240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105597) (lf 1062957271447273508) (lf 2105597) (lf 2105597))) (node (node (lf 1204243) (lf 864793387331960856) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 122608834625544) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1098981670956531720) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424565) (lf 9003074055346641010738) (lf 3424565) (lf 3424565))) (node (node (lf 14698111115) (lf 9298077833243826683932) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 12818251812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930637) (lf 1062926485121597452) (lf 68727060930637) (lf 68727060930637)) (lf 3539313)) (node (node (lf 12953329821) (lf 9297969756748374245422) (lf 12953329821) (lf 12953329821)) (node (lf 6241755211) (lf 115461539381304) (lf 6241755211) (lf 6241755211)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707)) (lf 95668450951214))) (node (node (node (lf 5033517067) (lf 837748703044780048) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 927847083871420480) (lf 33538930286643) (lf 33538930286643)) (node (lf 46734814781461) (lf 891794094777597960) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 882798990016725030) (lf 3260681) (lf 3260681))) (node (node (lf 29138736029715) (lf 112157702848536) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738222026797) (lf 860285394758287372) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 1098997064119549960) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178821) (lf 972892974139195448) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186389) (lf 864790088797028396) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926090784102505085681668) (lf 129757338239012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449731119) (lf 8707809035685718540300) (lf 7449731119) (lf 7449731119)) (lf 3441023)) (node (node (lf 56628003266567) (lf 819754093865517108) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551661581) (lf 1004423675799896124) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329366077) (lf 8707836061681529323540) (lf 68727329366077) (lf 68727329366077)) (lf 1135007172595253302)))) (node (node (node (node (lf 1335431) (lf 5637734435) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 927840484922605620) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920480632667160590) (lf 1004423676470984774) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445872513899808129212) (lf 972870983906312228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 112710479126669) (lf 864776894657298456) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996995733) (lf 927853680941187148) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 846770192460890120) (lf 135804116066455) (lf 135804116066455)) (node (lf 3359007) (lf 1098971775351849002) (lf 3359007) (lf 3359007))) (node (node (lf 5838659591) (lf 7600842270470639566876) (lf 5838659591) (lf 5838659591)) (node (lf 95509714816837451367415836) (lf 860285395295158292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990819) (lf 909804095509135372) (lf 1990819) (lf 1990819)) (node (lf 3408215) (lf 8707809066472044118084) (lf 3408215) (lf 3408215))) (node (node (lf 221199) (lf 1135009369000722476) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 860290894329774122) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224480056519836713138) (lf 765693304271880212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13086916632))) (node (node (node (lf 2483200005) (lf 10939662420) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 927841584031531062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167980561) (lf 1098993770618060882) (lf 5167980561) (lf 5167980561)) (node (lf 2023647) (lf 118753161838628) (lf 2023647) (lf 2023647))) (node (node (lf 13892722831) (lf 819754091852234776) (lf 13892722831) (lf 13892722831)) (node (lf 104465887019158) (lf 105013292728328) (lf 104465887019158) (lf 104465887019158)) (node (lf 12765696388745191374874) (lf 115454224302088) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3244331) (lf 846774590507515954) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 864776895999770652) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681500) (lf 990896931314827284) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7181262891) (lf 7969759128750899150860) (lf 7181262891) (lf 7181262891)) (node (lf 3309923) (lf 9003002018643323879512) (lf 3309923) (lf 3309923))) (node (node (lf 1826959) (lf 113257214492716) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 990896933328093234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023639) (lf 945837291111645204) (lf 2023639) (lf 2023639)) (lf 100060054863916))) (node (node (node (lf 13355901063) (lf 1134986279256424464) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 927843783457488954) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 909804095508938760) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3187075) (lf 972888576092618788) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 927847081589604376) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648923) (lf 122610042732552) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369933) (lf 972885277557686280) (lf 8389369933) (lf 8389369933)) (node (lf 3391803) (lf 990895278289027128) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 981870486714220572) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 107764957872164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792233005) (lf 9002857861673805905932) (lf 68726792233005) (lf 68726792233005)) (lf 3309941)) (node (node (lf 319523) (lf 8043600166933097791534) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 120959097602104) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980599027) (lf 8117450179329202356244) (lf 16980599027) (lf 16980599027)) (lf 864790095440904244))) (node (node (node (lf 13624254603) (lf 9298023783451228373008) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 927853678659469384) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076821) (lf 990873288056143880) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195149) (lf 107756703383590) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 113257214492696) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 882810539720867852) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 666609713080860684) (lf 1827035) (lf 1827035)) (node (lf 3293509) (lf 1098997064119550008) (lf 3293509) (lf 3293509))) (node (node (lf 103914654638229) (lf 981883680853491756) (lf 103914654638229) (lf 103914654638229)) (node (lf 13691822274) (lf 105015306240038) (lf 13691822274) (lf 13691822274)) (node (lf 131407344681134) (lf 8707854071681992327180) (lf 131407344681134) (lf 131407344681134)) (lf 10939293740)) (node (node (lf 10847144912192639614982) (lf 837768491569725492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 891820491177246788) (lf 112713566560397) (lf 112713566560397)) (node (lf 114852675792889672121417788) (lf 9003074038853966594068) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 918836589504331834))))) (node (node (node (node (node (lf 155655) (lf 918839888039215168) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 7600923348458071916596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 1004418178778546244) (lf 121509793800333) (lf 121509793800333)) (node (lf 139105067180253) (lf 108856349081636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 24740957921293) (lf 79172353982480) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286629) (lf 113255335444552) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 3758391304) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178773) (lf 1062952873400696870) (lf 3178773) (lf 3178773))) (node (node (lf 83418980840616371656237060) (lf 138546787516440) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738221977645) (lf 1004421473555382284) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 7453151215494289850380) (lf 843877) (lf 843877)) (node (lf 3162443) (lf 7969876248729490063420) (lf 3162443) (lf 3162443))) (node (node (lf 121508719730837) (lf 100060390408236) (lf 121508719730837) (lf 121508719730837)) (node (lf 56629748359175) (lf 108864469516326) (lf 56629748359175) (lf 56629748359175)) (node (lf 7986896947) (lf 846758097832935444) (lf 7986896947) (lf 7986896947)) (lf 864780748316999696))) (node (node (node (lf 1335443) (lf 10939662408) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 98963563380788) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 1004421477716131914) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 14093889000144529899582) (lf 846774590507466788) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 918820095555379338) (lf 100059182366744) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134153036538034) (lf 113257214541902) (lf 134153036538034) (lf 134153036538034)) (node (lf 1777753) (lf 1062942977795899400) (lf 1777753) (lf 1777753)) (node (lf 3522847) (lf 8707709972986590625834) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 810733699665920028) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 860290892853379092) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 1098955282677268492) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9003002007648207601732) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 105560632983596) (lf 1319055) (lf 1319055)) (node (lf 4899528713) (lf 990896932791222314) (lf 4899528713) (lf 4899528713)) (node (lf 13724936101522781667380) (lf 9002776801278559600660) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 89620667007004))) (node (node (node (lf 13221666949) (lf 79170474541072) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 927841586313281590) (lf 1466419) (lf 1466419)) (node (lf 7583899665) (lf 1098997069152944216) (lf 7583899665) (lf 7583899665)) (node (lf 9445859000902036996286) (lf 972880879511109668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892968591) (lf 98961684070424) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 105015306240008) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 882808885621522440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408175) (lf 8117414167024857743410) (lf 3408175) (lf 3408175))) (node (node (lf 10537361555) (lf 927827290380369948) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 9002812825677532119052) (lf 16040943819) (lf 16040943819)) (lf 3309933)) (node (node (lf 4362346525) (lf 117655261069356) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 105015977410616) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023669) (lf 7231970434992514236436) (lf 2023669) (lf 2023669)) (lf 112161125400620))) (node (node (node (lf 9740205138888510980100) (lf 8043591143241168617488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213598867) (lf 105558754000960) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369477) (lf 1098955282677071880) (lf 48933972369477) (lf 48933972369477)) (node (lf 3318163) (lf 990910671452045348) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 113254932742168) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 134148203733000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 1062960569982205960) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375425) (lf 945863679390810168) (lf 3375425) (lf 3375425))) (node (node (lf 51131384569869) (lf 810743593928343596) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 115461539381284) (lf 614467) (lf 614467)) (node (lf 16913375466) (lf 9002893890470824935436) (lf 16913375466) (lf 16913375466)) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 95665028399150) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7315497029) (lf 134155384815672) (lf 7315497029) (lf 7315497029)) (node (lf 16846315707) (lf 8707773011286746021908) (lf 16846315707) (lf 16846315707)) (lf 1135006073083625524)))) (node (node (node (node (lf 1106053) (lf 981890282822516800) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 918833285130944564) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990904631520952460) (lf 1004423676336767044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664527069) (lf 801734195516096548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 81000834017453136398098442) (lf 927820695592353808) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64325255864357) (lf 119852807913544) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 111055640756232) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326229) (lf 6936777505910978658346) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 864776894657429532) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311917) (lf 1098983321835044876) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 76968364376076) (lf 942183) (lf 942183)) (node (lf 3342667) (lf 9002983988851651575868) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939732) (lf 963870381587218476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 120959097602086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662547) (lf 990873288056274964) (lf 16443662547) (lf 16443662547)) (lf 927831143100301328))) (node (node (node (lf 872488965) (lf 927853684363739212) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 837769591886659638) (lf 25841409253391) (lf 25841409253391)) (node (lf 647245) (lf 1099000918181838922) (lf 647245) (lf 647245)) (node (lf 2105567) (lf 990889780730806308) (lf 2105567) (lf 2105567))) (node (node (lf 5301739535) (lf 113254932512792) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 117655261069396) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 972875381952888840) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260709) (lf 8707755008982864412714) (lf 3260709) (lf 3260709))) (node (node (lf 31337759285257) (lf 7527091322972686172188) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472861) (lf 891817739512496148) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 882782497342275596) (lf 7986798631) (lf 7986798631)) (node (lf 3473761) (lf 9002983996548232970314) (lf 3473761) (lf 3473761))) (node (node (lf 1269903) (lf 5637734444) (lf 1269903) (lf 1269903)) (node (lf 48933166948361) (lf 122607492333618) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980549875) (lf 7748434233061047418900) (lf 16980549875) (lf 16980549875)) (lf 864780749122306076))) (node (node (node (lf 2617319431) (lf 702640714223419408) (lf 2617319431) (lf 2617319431)) (node (lf 32439284424723) (lf 864793387868880954) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222141603906) (lf 1099008066416705644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1056881) (lf 909834881834975268) (lf 1056881) (lf 1056881))) (node (node (lf 9731956877) (lf 918834384642424856) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 107764957872136) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 972880879511109640) (lf 8389369947) (lf 8389369947)) (node (lf 3277107) (lf 9002920932959310135346) (lf 3277107) (lf 3277107))) (node (node (lf 12550627475) (lf 1134992876326420508) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 122606955348004) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 909804095509299212) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 4362346513) (lf 810743595270570030) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 122608834625592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105561) (lf 7969840197942238478356) (lf 2105561) (lf 2105561)) (lf 119857706909740))) (node (node (node (lf 1812045835) (lf 7084387473004291375120) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 918839884616663104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045651) (lf 81367618715656) (lf 64327672045651) (lf 64327672045651)) (node (lf 3178761) (lf 1099008059235991588) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 138546787188760) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 122604942032908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053652125) (lf 1062964968028782600) (lf 139103053652125) (lf 139103053652125)) (node (lf 3506497) (lf 1098986069003108408) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663780156267462668) (lf 95665028186156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 120959097602084) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 8707773006888699510796) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 88255274414894044026257412) (lf 7084369478396991160372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315496973) (lf 945860937725395004) (lf 7315496973) (lf 7315496973)) (node (lf 2072701) (lf 8707809040083765051412) (lf 2072701) (lf 2072701)) (lf 107214598111286)))) (node (node (node (node (lf 1597573) (lf 112161125400648) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 1135006070465953844) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097415308) (lf 1099000917779185732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9445872513900345131228) (lf 891806189405683748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 112709673787531) (lf 9298140877041540218896) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299797) (lf 138546787516488) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 134148203511816) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 972870983906426922) (lf 3391773) (lf 3391773))) (node (node (lf 98966516703364) (lf 1134992876326191132) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570810909) (lf 122605478920212) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 846753699786424332) (lf 1925315) (lf 1925315)) (node (lf 3277139) (lf 8707773037675025088580) (lf 3277139) (lf 3277139))) (node (node (lf 270363) (lf 918836583665713196) (lf 270363) (lf 270363)) (node (lf 117661570228418) (lf 134155384815654) (lf 117661570228418) (lf 117661570228418)) (node (lf 16846315731) (lf 846758097832951828) (lf 16846315731) (lf 16846315731)) (lf 13086588952))) (node (node (node (lf 1409392645) (lf 113262784806990) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 7600923349557583544374) (lf 11745452175) (lf 11745452175)) (node (lf 647185) (lf 1004423677276291154) (lf 647185) (lf 647185)) (node (lf 2056415) (lf 107756703383588) (lf 2056415) (lf 2056415))) (node (node (lf 9731956875) (lf 138546786959384) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 1135026961187209306) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777878) (lf 107756703383560) (lf 1777878) (lf 1777878)) (node (lf 3309863) (lf 8707836073776157229098) (lf 3309863) (lf 3309863))) (node (node (lf 84626873552489231146975240) (lf 837755300114546716) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9298023808194401697948) (lf 945860935041040404) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742763) (lf 7231889365801174908940) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 9003002015344788996178) (lf 3162467) (lf 3162467))) (node (node (lf 1564823) (lf 112157702848556) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 909832140035276850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554908754100) (lf 882786895388934164) (lf 138554908754100) (lf 138554908754100)) (lf 98966985670700))) (node (node (node (lf 4765048839) (lf 918813493921415184) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 9298023806540972556346) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 76969572139016) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249050817) (lf 1098986069003108388) (lf 17249050817) (lf 17249050817))) (node (node (lf 3422724115) (lf 1135009369000722456) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 122609103093768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 891820483057057800) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 882808885621522488) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 927827290783072284) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 14965735460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930605) (lf 1098955282677432332) (lf 68727060930605) (lf 68727060930605)) (lf 3178869)) (node (node (lf 12953329809) (lf 6863008546213539004462) (lf 12953329809) (lf 12953329809)) (node (lf 7315497035) (lf 122609640030264) (lf 7315497035) (lf 7315497035)) (node (lf 8389615675) (lf 7453367392674450538516) (lf 8389615675) (lf 8389615675)) (lf 107214061240366))) (node (node (node (lf 9597722763) (lf 9297996761853464100880) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 9298086860234290741312) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 909808493555515400) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293449) (lf 1062942977795899430) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 1135019264605519896) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026781) (lf 105012756152332) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763637916) (lf 1062970465587003400) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195205) (lf 1062964968028782648) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230805) (lf 98960878764076) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 134153237332004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943823) (lf 9002956940865608237068) (lf 16040943823) (lf 16040943823)) (lf 3473791)) (node (node (lf 56628540137479) (lf 819754095744565300) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468941) (lf 1062954528037240892) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329235005) (lf 9002983966861419020308) (lf 68727329235005) (lf 68727329235005)) (lf 864793393975787578)))) (node (node (node (node (lf 1597575) (lf 10939433032) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 8043708256622689763380) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 1062972120894373958) (lf 131405532717255) (lf 131405532717255)) (node (lf 1056891) (lf 990885382684229668) (lf 1056891) (lf 1056891))) (node (node (lf 112710479093893) (lf 85766739034136) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460787) (lf 112157702914124) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 882798990016725000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408159) (lf 7231970447087142141994) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 783712104586002460) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187765) (lf 1004400583371014164) (lf 106115557187765) (lf 106115557187765)) (node (lf 133056612024482) (lf 945832893064970252) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424599) (lf 9002956971651933814852) (lf 3424599) (lf 3424599))) (node (node (lf 516111) (lf 105557948629036) (lf 516111) (lf 516111)) (node (lf 4899528773) (lf 882810541734133802) (lf 4899528773) (lf 4899528773)) (node (lf 2007157) (lf 6936741465019331723284) (lf 2007157) (lf 2007157)) (lf 117658683621400))) (node (node (node (lf 4630683653) (lf 119857707090010) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 100063074910262) (lf 1581231) (lf 1581231)) (node (lf 925773) (lf 1099000918718709842) (lf 925773) (lf 925773)) (node (lf 2023615) (lf 120952453529636) (lf 2023615) (lf 2023615))) (node (node (lf 11745222795) (lf 837768490630152216) (lf 11745222795) (lf 11745222795)) (node (lf 135252682399922) (lf 12818087944) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439179) (lf 118753161838600) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375405) (lf 882803388063350834) (lf 3375405) (lf 3375405))) (node (node (lf 3959660571) (lf 8043645193033766928412) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1004423673115541524) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 8117333081340843999244) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 9003074076237361938520) (lf 3342691) (lf 3342691))) (node (node (lf 8191210140627507527822) (lf 117653516222508) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 1004423675128807474) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023607) (lf 972858889278521364) (lf 2023607) (lf 2023607)) (lf 102265520603180))) (node (node (node (lf 108861718642823) (lf 783705504831881232) (lf 108861718642823) (lf 108861718642823)) (node (lf 133602945179827) (lf 981886979388637242) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 945832893064773640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3195139) (lf 1098989367538040868) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 105558753935384) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 120959097602056) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 1062957271447273480) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 1062952873400696888) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 85769423847452) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559201) (lf 122608700391460) (lf 12953559201) (lf 12953559201)) (node (lf 110016382146554406048989228) (lf 7453367388276404027404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342709)) (node (node (lf 352291) (lf 9297978763947629002798) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 122610311200824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980599019) (lf 8707745989688981749780) (lf 16980599019) (lf 16980599019)) (lf 864790088998453300))) (node (node (node (lf 11476787339) (lf 918813493921644560) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 112155823800392) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610181) (lf 1062930883167813640) (lf 64327403610181) (lf 64327403610181)) (node (lf 3244301) (lf 118753161838630) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 1135020364117164056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 1004410478438940684) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 6272559594774731063308) (lf 1827031) (lf 1827031)) (node (lf 3342661) (lf 1062970465587003448) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682645) (lf 98963563118636) (lf 121506840682645) (lf 121506840682645)) (node (lf 112163408068740) (lf 12818251814) (lf 112163408068740) (lf 112163408068740)) (node (lf 1657395039200723052) (lf 9003074034455920082956) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 734172510832263184)) (node (node (lf 32438747504683) (lf 837768492375031860) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629963) (lf 1004411581708681284) (lf 130306960629963) (lf 130306960629963)) (node (lf 114852675792886373586534460) (lf 93461307244580) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 102265520816186))))))
set_option maxRecDepth 524288 in
private def p24763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2747fd500d86e240327dcc6531f713fae29e8fea9f9b0dbc7e644638b36118a7dfc36f1f7d3e2e1b18f8a9f3b14947ce4fb586863ed21e5c36f07950e461b28390822f0dac08b4f7786963dda7a8c4ed1ea108f61a7823c885b1404216420d83c60832108c1e30421083e0f1820e9e870dbc7a144c189fa13021bec36b06f90f3e1b783ce87930dbc1e443c786de0f1a213c501084d109628084248857140421542bf869a0afa161c34d0585116e1b8845a85df0d2c17742e986960ba2173c34b05cd084e0f1821284d30794134426d83ca09b222ec37108b90e6e1b6839a894b13fc25244a389fe128a250c4ff09410af61a682bc85830d34160427183ca09c2135c1e504d509be0f2826e842b078c10a439986da0e621cbc36d072d0f361b783cc88c30dc4230449f89fe127a1b0c34906c1131e27e84c6898713f426144c589fa1312804c37120113fd60f18ff4832b07940ca4707869a1c1a81ec0471ed13f6612b8fd9020940ee0c38110a07304ec39686918ec61a4234fc69f03411b5e3b186d6a06f16a41bc90358dfa1d72819c23700fe0842818c0c3017e00aa817cfc520310de61b18378a05b194c282488b887e222a811c6530966136c07c90191f8a408a815d02b08d2120c23f8dd8a05740ac23b84731bb540ae6f5848b1e3140a62f084ed0c35117e1b8845ea04f0c34812c4db2025408e0e382f7204304fc0b5501f88ee3c6a34dc6f30d35404e0e89012a03b113425e501b8bc60ba280cc1c909b61412631d01918c605940b38c5098c731f40b08c62a03331c462c816319a1405e6f08f2508d63c7a80acdfb1e4e11d479b4cf186c600fc0818cf106f1117e2cd80f108bd404e32985051f763d3a808c36f0a9e147a807c0431ef53e260228f8885d70d2c175438387f20e0a806c0e708c1402e805846d08ca394a805ce6108f23942804c4fd09fe116a12bc1e104ad401e235847519b940161b880e708bd400e2f182eaa003195c1b04fff86e2117a33bc7270ced3ff632a8fc31fae147c29f86188cd714bc2c382b70a2607f4335873e9ff7074c19484ef1fed0bb61a582ec9ff30d2c2f182ec9fef052c0c84ff58a9e020c109420583be01c41024ff38af2147a1bac36306e93fc60ef807104111aee11086ba9a13342409a81311a0134266a8812f1a113fbe29b81df00e23f841048f650cf53fb601d8fe89fd7077c03a82089fd3148c1bd46bb87ea148c29b836303be01c401d82090d760dea37ec7270df91a36393868c99e31bfc347c6e50d1d33b6676848908e233c2676cced08ee33e27f3c0fd02d53f963b5876d0e990d6e325834103a20c3c1ad4fe386c60f9c29183769fc301c47d14fdf8a4217d42b04fdd8a4a14dc0ef80711f3a081c7edcf650d513f6636586869faf3f0c32a8646873b0db428084ff07393f5603a82068d971d943654fd3817a034a7e8cfd10a5214947944fd19caa148472b446381e2118a15cc34505711bde33886f69f730d047dc4fcf806a0dda7e6c07d07913f2e27f8f550056051c0df488b889210d44454fc98dce1b163b986c49f8f06a40dd80d29f8b1cac34bc76d0d2d3f0e2ef85dd0a3d02ae2a3857c814f029c00880aa879701f41e54fc18bc213b430e44298a02031c2144fbf80fa0f327dec5430ad13eee37787318e661cc27dcc1d106b93ede0218f7100553ed62ed814505ad06562cd80f104d9064e0c981a303293e7e2898f9f0ac10e46298805707213ece0f58fb180ce1d9e35586718ece19c27d7c295044a07ba7d6c0e51f57010c0c1810c9f5306240544fa78e861ab27d2c5f307ee15827d1c02f07de3e86066808c9f3f1d043b287369f3b076c01c822703dd3e6e0ed8295042e07ba7ccc5370442157a7cbc6f90e871d843a14f95852a3e3e2fa85aa8d773e3c35d46678dfa199c7c9c6b103d5198e331875b0b551c1e2e2812905811976383865d0d5207aa7c8c7071f1f1d9437a4381804a00441c04f8d830a043a7c5c527007e122c1bd4f89880e0e0a7c3c47701b204127c2c529053207ba7c1c1c90342141434e87730e513e060828f7f8d5e1a2e3a5868a9efb1c1c3b2867a86ff171c2e58646822f01141bf4111822e004c0884f7b80f602827bcc5c90b9e191a1f0c53507c215827bbc5eb05d13dd628f857d0b1a191a7b9c10d00423dc406880a09ee3038c07081be885315ec2144f6f843e387a7a6c1e505423d3235cc501085119ae33586b89edb1adc381c7270e053dae3b287068e0319743804f6986d60e0a7b3c5370a6a38627b2c7650d751c5e33187169ec710141c146cf8cc61b3a7b0c7090ec21c527afc36b07013d762b08f5b8e0e1d943a0470d8cce1c3235ac7650d691b3636686bd8ec21af27acc0e702293d5e0e9809903193d56091812700553d4e092812100553d462f0814d0985067e0cf819d0bae0b642fe86db0ee61da27a7c34106b53d36072859104d93d2e0d281ad03213bce7a58ef307ea3b927a5c3e307be3bb2765c1a7035e06420f5c1db03d509fe13f8f4b1e9a393413b8eca84ff09fc1458275050e38ca7a6c27b051e389a7a5cf4b04ff3d3413f82951c493d36721827d1d893d2e71a8ebd05063b8243fc44910fd3d2622088869e8701147a14f47808604527a2cf451e8e00bc0198cfc9e8f3d14634803918a13d160188037007a314a7a1c3fd0705) (q (ReplayFast.packedGroup 6 0x183c2db50df86960d2419a50dd80f6083286dc40506f9436606c90cf8a5227c601e8103139b3dfc0f648bd869e0d2412247df89264012313c493073501865bf862700c11b2607381128c4f17345c6862707622b0a313c34d06920ace4f888c30592280a030c061016300b40208f5f170501865bf8b95117a434c5be85850a5207b435486af0e9616942f78b7f21a62df40ed834b069a0d24561806113da27bc17c8335170101861a5833f069e0d2415982c9139a1f7c4fd8a031416093c2eb80610ae61924313865b0d9202c411a48bd869a0d248698b7d0b0a14a41a5833f069e230445e88bf1172232c15985730ca22b0c01981ed0d5e1d2c2d285d705f2433c31386e70d923d3c0cc8234a1a70d2c1a6826b032a424c2c88b8b162a2e5423b8299007a14a40f686af0e96434a86bc74b0d5d43565c9822715e1434e1a5834d04d616042c885a9172943462c7900ca19f0d0c2eb87389103433c22484351101433e4438437151143361cc845988b212922cac5990b29432e2eb85fca19300f40f350c7813a074c0c850c5806614a414790c380d21d9c0f64f9b82ae17b426140b98c963e6a05bc0b7017200aa860c13f0bae0b5a832c31903fe419285fc4e102d942f6123859f055522be21a88aea17714ac1bc425d9ea600ac12e82c09f6f01ec0f18fb692b7110c218895aa17310d44a6508d839242322ffc5570bfd03be09484a481d703bc07581be89bb137426f84cd12c942de0a582eca16b13642599012a0ef08442bb9076a16715ec063842aa06b40d42d150b18852031c2bd8ff5047942be16c90aba1563d3a856c1d11fab07fc17a85db028a3f5416c90ab8dba1ba2854c07b0dd9429e12290a583aa0cbc80046ed8a8a084235fc57305ea07fc11586bf0d861b14376820903323f827e4cfc9041141c61949070a14707447ea505789d2415a850c14b2005423609f85db09a20b64846816ca12f425c0a88268a12f065484b826aa13f1534109509d81ee070c0b5509b8baa17f284cd08d02d5425e2cc84c2a12b09247da509189b20734848509381ca09a2848c4b31f3714147cd85fa833f07fc0cf43c5878a05560aa84c4a11f13140d786b8a11b1a64370466d8d2219b2845c043014142260d784c4a10f0234842c6850dfd420e3848660a103074c7e9507f896640b283ececb01a541ee7cd8504a0f31a443758232a0ef153c35c50438bc2410a825c211041a153c82550759e9e05b434c86eea0e741441bc4fcb81323f2a831c13f20c5051e0a381490055418e1829062a0e3052c7fc506f812241b62b086850e9141ae2e086468b2b165432350698aea0822833c5850d4d41261889048a0cb04fc831c5d705b141862a2820ea0bf193482ecf4f0bfa1d6c374505b83fe0b6282ccfe10dda1d3c2bf50578bc20534821505583a602747e9505383da414635986fea09f3d4c161504d8bda131a051c0430145099e2f3814f04ce0bba825c15709891a7e34b869e8edf1a6c3b74d3d9a7a089c75b4fdd8d8a1b6c7ee8208a09319347a75047829a1312822c1af01a5410e1df84c4a083149481fc2271f3a40de7d38560833f175c2fe819f0ed21b141045017877e3fbe0ab85ed09893fb607c816a9fd3071c7f0c6511e9d3f7631282d89fab194c7a74fcf80fa02a23aac6f10ea93ece32d86f48d271a4c3774fa58e621d4a7cdc75b0e553e5604e818c9f0b105c20883bf09e93dce0d0873c8ef7149c81b45138e96144a3bcc64b09c214123bbc0f10b3609ba3bac5fb0a4217f23b9c0431ee519ae0ee866a8ee300cc7d9476da056405a3b5c5291f291d962908fa48ec708847f7476187ea3fb21c1c36f07051d461b18fe88e67089c7ee472786c63f3a388c53d1fa91bce1108fe086bb00f47c243418a523e6a129c1e104a5079e0ed81e684670d041ae4209868e08ca0efc1df0411081e0ef8206877b0d9c1de41fd83ba07f20fdc1dd03f507e60ee81f8846b0d1c11a43b986ce0ee20f6c1db03d907a60ed81e883df076c0f7425983c2096212ac1e104a90d661a0835886af0d041ab435586820d521bbc36306ed0dee1b1837a88a30da4228438d86ca0e321c7c365071d0e4e1b28392889f0da4227445586d2115234ec6f30d391bc637986f083431ccc0d046998e661a62372c7330e211a4e3998692801b1b9400646b38dca1aca342c6e50d0919e637286788da71b9436946658e4e1992341c7270d051c66393871880b31d4402c474f8ea21d3a364c7510d911b0e3a886c28dab1d8c36a471f8ec61c7a3adc76d0ed51c963b687248dbb1db436e46c18eda1b0239cc7730e7119a63b986688e471dcc39146db8ee61b6a3a5c74b0eb51b8e3a586e28db31d2c36c47098ec21c2233fc7610cfd1a9e3b286a68cb71d9432d47138eca1c4a313c7770c4d1cfe3bd86268e7b1de4313473b8eea189a39cc7710c4d144e39d85128e6f1ce428946a78e6e144a352c73f0a251a8e39e851283431a940d046a18d46068234ec6a7034119b635081a08cd31a740d040598cda0162006c66900191996332800c8cc31984006465f8cbe003232dc65b00193ebe0ed85211f5d0b5e1a182d685b30d0c16c43b786ce0eda1ddc3670775114e1b48452a067078c8194f6386d63d8a816c1d12059406e1a5901aa0030d248004f8986d63e22808c1e32021400e1a590029ff7) (ReplayFast.packedGroup 6 0x40c0978ace8ed71dac45e4ac9802600840524abd8a6e157a3b5cc350ed644045648b371f1e440459b8abd08ce2b662e68b3a9593018456480cb186a0104880828d03da1ac435786770e9630f45ea914515d211d456c4ae980c20104065828d03da1ac433b8c3d0dfa1a34574837aa25b03548964ae987a20a34020910106960d3456c8ae901b21644082827102b6004c8a3c02101514516880848b15b2446e2c185a897ab018402080cb051a07b43588677187a2ae2564cc350ed6032c8808b2300c22f5456484751f193e3e5a28473157b032c0308abd1f1b013c1d69126986b1dac59588bd0196091c61a803d00c22f2c0f686b10cee2b3c61ec04f025e019261ac27305322e32585c4770b063e3a3b5d10106960d347a691232126160428a8273053a1dac57e8c05182a2f2c5f48b8b06d22e7c10b81e90d521ac435786770e962b3c01988bd00c2013c35a834b069a032c0328b0b186a0b244c18c3985f2169261ac06103ba0d2c1a68349130a264c587c1f304061a9a585c061069e0d240fc82c912d51dae1a6834b212609cc020876b1607446c3af476b80820d341a59093053a09cc89185150b023d348808c3516062c3c57d84730b561dac2f781ed16161ac437e837b07a215aa5c5c34b069e2e2a61ac34d0696424c14e8273224614542c080e51e9a44048a28c3d08e612142d28bef186a17bc2fa8c39081615aa61ed145008630f42368f8d1895451602081ed0d621bf41bc85a922870eb45745141809e01a289fc47317a902c620180b0a27b0d2c1a78545171544ee11381eaa2732bf410c8b9ea26f04cc08151358d063e8a899c00f1ebd431609a90c4a26307b48288376a25f060c054512d81b20d2c1a6910104e2164461e512b81ae03645a8910116cd44a60388073173e2e0c6005127806a0de437b8066a24b061c19c512386960d3488ec0e504e144662fb85aa8797150c1e550f38a2a15aa876c74b0b5143a60288068a1ab00f409790c29f4f184486f4b95801e006c0894b93a0e607b25c7c6fd06f12e361a5834d182a43b45da4b8b80f608525c4c07101192e1e35981ea97070d2c1a78b818a9e020c10a4b7d8d1a04125bdc53d07712d2635481ec962b198c3574af18a520a0c0f64ac38ece01a23efc76703d5199633286b08163150c7df406196fa2c543ef8b83207a2d2405883d10fbe2e0c5c08b9308120fec5788b8915862bc45bd8b4900c209cc0f34ac396f601cc3588683011a03345614b7b9692435410c8b7a97030f443ef8b8322322e3c5a4806104e62e1c57883fd17122e045c590d504362dea5c5c52503de3e9c1f04b81a2322e3c5be8b1500c217cc5c04b87a1d22d242929119171e2df458a806104e6089c7ce86ad0e8615843b28b818bf244923efd119171e0f945a480410a5644645c78b7d162a0184139911d08f211b42428b8d17162e54151858f17021f7c8798b8703de1ac437e837707462b0a88ecb49008214ac030827320a7414c1bd511b8d6607b288ccb4900c209cc88e9123170614ac02081ef0d621bf488d9118a24b2e041518b94a237448c5c1911b16fa2c541f483d315e22e2402181851f9d448e88d8b7d207a2c5288dd11d16fa2c545a4806104e60f4488d8b83008e3d8c1fc840717262e24578852521d200e47ce8073223f1aa435886ad1ed61a0c3a183b9011a10e42af511b87a244745a4806104e614ac02081ef0d621bf488cc377075a2b0a884c5ef09f5441609a806896ff1ac4341809096fb2df45bf8b9509162e0c2448b8f223a447c35886832209441e25f8fbe96ff2df48838b49007a01841398b7f22122e3c2438b8322321ac434684db01fd44265be911b22122e0a890c0750a7a0eea88dd11f0d621a0c88e8f8915e22b0c1be83f9080a2e245c9910380e63e8a5bfd10316fd2df65618b49007a441c030827316fa2e3c88d911fa23a2d2401e81db00c209cc0f7835d0a562e5488c8b82a23b2d241a5834921e643545c08b7b043608645c98af1222f185487ec18906712df65a4803d00c209cc87e8b950a5207b487e8b9516fa2d242949107007a018413986b10d5e1a343a59116a1fb441c5a4803d00c209cc56190fd1706446488dc6b10d1a040c0978b7ea2332d2401e806104e644648648b490a4a2e4c87990d517022dec308821915e210242b651199692018413981eca1fb2d2401e806104e614ac87e86b103d943f65a4852b220e00f403082730d1a1bf4082837b02ca0fc45c08b930c2243f288bc1050b5617bc87e511583120d2c1a491138c260ce2888c3051325443e357910d8e96169286acb4921ea43c486a50fd82b60d2c1a4816521f9442e1f38560a21312042e68b8ca1fb0ce45c04b7d8b0a43f45be5105a20a3e2420283f915e22e4c5c480731f462b0a883c0d901ae2e2c8808b7ca20b122c1be8b82a20704bc561510186960d3487fc0f10b3609c22b2c5430ac943f61a5834d0b02160c13880f1171543ee0238f5ea1d314dc8748b7aa1f3079c873d0e7011943de2048f688d9b000400181df0d9a0962879cb49044a085c87950f586960d3c86e50f397262dec878c34b069e4182877c183066543b62c8826a80c301845a450eb80e20242874c34b069e14cc29a821501062e22869c2d10a6e3fc2030d0d316fa018413b8b7ea1cf19fc35650e5830a3d1a871c58f21c3))) (q (ReplayFast.packedGroup 6 0xf6c37d837a93b70d2c1a6834f145e276c0ff898c968314ac020834b06922f043088335067209cc0c48bbd07b6414a4ffc52b0082086c1ee837b0dfe1acc0f7827305022c9c5b7425184a214ac0208bb716660a0406b8b411856086c4ff4b418a5601041a583490c222dda128c25116e62d045e0852b00820a040f680d70d621a340818be1025e2b8a5bbc33902b627364e6810496e7184458842518a56010410d8251163a297c35486b10e261bf41bd83d107e22cf40c4861309f212e425f8b3713df037c4f74a5f8a5601040f54251843614ac020836314be2c9c5b7828103de09443544b6f8a5601045de83f116c7199c1bd4b2786960d240c48afb8c260cda52fc21b0a56010413989ff83de297c35849ef8b12114a4e8c6450a1627bc5d88be9164e2bec020852b050207b435886fd16c62fdc4e883e70ea127464e890f5173927465938b6317ee01042958bb1050207b43568743043614dc88585ef054a122c5fc847517de163c2db425180c207741a5834d069e27d44ff89d104a22c3a5b1cb27008214ac5d880d7050207b435486b10dfa2b3489e8b9d06c601840ee804f0cb601d45f6854316c60eb41bc4b6388ea121c5f78a3117e527be322850b035206c44f78af5031609f41528b6296cf0f7429a8560969b01840ee834b069e2d325b1c0610eae0ac457b4b4d83e607c4352865b0a6601ac10a4a5386960d244b9897505ee24224f7c6450a1627bc1528a53042e2d32529c50b176a09f41a590f514a62e7a5a6d0f5173d27be15289ee9623100c2b24aed8d621bf41bd49ef869627bc5888b1d04fa27fc1688aec96230d2c1a4829313fe282417a897a93df27bc58e848b178612042e68bba957f14dc88549ef80c20d2c1a6834904fa2afc57684750916121c58882b113dd2c465a6852b00820d2c1a48b1117c2089429a83dd03de1ab43a1856112e62d4617c8974969b44f45d58ba321c62e9a588cb9b17062f42576d0f516312afe13e834b042e294e16889728c8b142c5ae864516a929363a58744946310048834a2d862226723a3c15b0665191657687470c8927a615183368e8f28b43a3834b069228c4588848713d128c61a5834903060ce2516c74716a20184158834b069a0d245ac90f5169a0b445168a31061e260a3a3cb510e8e2d643b5827500c20ac41a5834d069227be4f689ef05ea25c23b5c5b5054d1d1e3b58b670e8e0cc42da82a91243010c435c0e7021d1d1e3b58b6706960d243a38b6f03120cca3a3c4871622010c3a3476b88e611b45bb861316dd1d661a5834906711d5e1a5834d069227b44f782f712411d1e0c18f588c8b2d4403082b115da191428485230a4e2dcc5bb875704f21d1c5884757a27a2d341a583490eae0b445ac8611066a0ce4151815b1622035c01f8fd88eaf0d2c1a68a2e8c8b2d4403082b115da0d2c1a683490c8a2c443a389f5147228bc3ab82a30b6a2d6417c8a4c8eaf2d443a3834d00c20ac44fa804316ee0a9c2c285a903061d5c08786cb01aa095a3a3c34b069209cc13a90ef16b119165a880610562035c01f827914a619140818cf10d161bec1bd834d087a21aa322c12f157d142e1a5834d22021dac2858b5d15da2d9c32282730e8e2ddc1508591053e2c44138912d08ea004c01087590142294e03080cb1f1a2afa3acc759162200fc0d481b102b6063c082860f08161a2c37d837b0ad6150c1e98b628eb32c445ac90f5169a2dcc29b821f07ce00fc1a5834906f61bfc37c868f0e8604142b08311060a294a3a3c76b16ba142c57686450e8e448c588834b069a09c401080d5002644045b384730b0609cc2d4803f08e61d7434686fd020a3e2c0ad83d101511d1e8808b6708e6160c28a8b8b169a1d1c5b987590ad20f44205840316de2d8c03a853d0976114c7b083ba8eb31d1c5b9910116ce11cc2c18273000644ac588829d16b21d6437d874b0b5617bc2fb8b6f081643ca3acc51516ce11cc1bd83d10ad11d1e28a8b8b169a44045b384730a6e1d64001912b16220a745ac85f5043e1d1c52fc6fd07ce0dea3acc51517162d3429b910116ce11cc2c1827314be2c4414e8b590bea087c2d587470eb21c643a184531fbe12e41e88bd494bf14548808b6708e6160c1398b7d0eba16ac2f78a5e96fb160c61a4a5f86960d242fa85f316b227a687e8b6e8c8b44041a5834d069e0d24134909304d6004c06a80210a2a164410a8b4d16fa0cd45b38b5d162211d431c834b0c8a18c41a78349066606247a88b6f0c2e02c45b184bb14be27a40ff89c0986b1bf461a83d11f151d1e3a3910a986b11d438c86fd08a63e2c25c8bd587ba3efc5b14b7d96ee2d9c5ae8b1108ea00fc2c081a903622d6414b8bd516fa2dcc879840b16de063c2fb816512592f5631c86310bde186430d85ab08161d74054868d02b63e1a5bec48b007e0d2c1a482970bea2c2c5008a0d0eba0bdc5be4ae98d6a07ea285c76b0a16149c5ae450b8ed644041a5834d16ba2ddc2c8827104d60a8406a8b67162211d401f85230a12142c03081dd06960d342c8826b04e62bb45b98b55227a2d3457486870e26114c25c80b116c601d432d804f157d2ba608181330b9a2daa3b5d101048e1dac29585290a4a2bf46028b8d182a3044139829f054244f45e58be916562e7c01e912d042e4324358868d15d211ac2e68c0895d3) (q (ReplayFast.packedGroup 6 0x9bc16782db0715057e113821919f632a42a28baa82bb01cc1c3802d070a325c02c85090b0214441be83d10026057c0b18cf9080a33ec59b815c82bf01cc1d98387005a0e1406c8c9700b2142408e8cd50b1232cc2c0851106fa0f4400980910cf61a047b28f6b0d160eec08284bb04e633e4137840502be0b3c67d838b96de32a208ec223173101661c38c97070a03641be83d1005a1b3c674807300b23354149822302c20244082868b0d0101661c3805919521b3c6748c97070a03641be802d002600441c5822719f6101408e8cf902c612ec32e810487170e1c02c8ca90d9e33a4039838501b20df41e8802d02be33e40b184bb08a602420afcce900e6325c1e8802d002600442028cfb0a4a14d408e815da23e3e7208ec273050232cc16d826f0a2a084a02cc3870d9e33a45738c97070a0df41e8802d04321c2c67c840519f61b4c292853d043201cc0ed80d906d23e741db87330d52057c0ae87130cb61a9c3688451023a02cc1c580590d411c2e06c8163097643ac229c4530e2619ea369c28d19891b4629e8f650cb61a9c0fa87108d9f0e1c64b838501b20df41e8802d07f60fe467d8cf9044e14940b18b9919aa0edc1408cb30d1e1a8e3418f928d1f058c8758ca90d0f0b6c7fa43b79f023e721c3c38501b20df41e8802d0022160c23b838707f610141db81db05321a3c0b186a31f0e1a1c34586cb0d5e0d741118219199632842a28213059e0b6c12c8cac8d1f14a414c84770b061a3c3af85a88d1f0a640ed858301b21a3c36986b3174e0d746688219194a151410982cf05b6096465846a388ee160c06c816309763e1c32ec4530e261a1a1dbc0d9191e324c03981630976114c38d87150d0a1c240458437076d0e1e1c2802d070e325414c8529089e1abc0f6444f88ee160c87643878a420e1423b858301b20df41e8802d001e0da42278719070e197464983f9191e01cc3518b0b0e1e1c2c7b587090d0a1c5c3a0808d08a2157c246844707362074646800d07161cda32ec65d0ec90e1e38c802d0a420e143ae837d089e3224008800f0442320c36883f9191e0e1c3858b0b0d47106420d839919190e1e64780730a421d7464484770b0603641b486cf0e2e1144246839b191a106c585870f0e1a1d14106842910662a1c00683870d451d1616782db190a0a1412c46d186fa0114008800f0896104c2a786d120211c660168521070a1d741be844f19120054008800f06d6112c29985370a6a147c6418c8f07f21b46109821105c20b6c11c859d0da217041cd465d8be6148423b85830e8a1d2c2d1444f8a4211dc2c1829916463e721c2c37d008e00b40078c69190214a41c2840507f231fc63b82270cba2c2c20c841b073231d21c2c0471902160c634837d005a31f4237838518fe089c2f9844e8da340cc109842b1f360f3a227c5290b462e1c3af4385808e31f4237858318d214a40ed83d1008a00b4008800f06d2112c1fd8c7700e612ec5bf86d107761c2c38687170d46113c246839b18ea106c1c28a87151e109431a84c08da3160c299853d18d6084c16782db18da0a0c06f825913de1c643684b7f98e2318c5bf4bb7852a088c0f74bab85b6084a5bfc529052a088c5bf81ee974f0a5c0b08f86974717842604b9d8a8a15a25ccc29302c23e040f74b8f8a9e0f325c5c3ef019a024a5bec07307c602325bbc5bd096d2dce16d826e967b0ca41374b0b80e614d459e44f982b613e23aec297161605843ae868d1f0d2dbe29b82211fe12d062f18618966f089c1398281052632cc66a826f059e0b6c59b8ca8967b0f8c1dc4b378a6e07ac7ed8ff081df17140774b33808207ba597c0730a6a0f8c7ae83b8957300e40198c5a93ff037c13e8259157207ba366c6cd0a1207a43548f650d9627fa366c2550d9a1b3c35781e6963b010c8a3811495f72ae40f64af785460d2c1a4818715f52bd62c78aeb897e40324ffc25504a6144400581de93a314ac02081ec84a30d2c1a491168207191428589d102062ed4595803d0502035c1288c0913fe2b642e68c1495b314a42c281ed04ae2ae636586a893ff142c4edcbb500c20ef61588bca84a32bf42858bb5077a2cac1a58349090611f460a825118190ef65958061069a2f2c15889da82072744322850b00c20104295810315ea2bac14080d7077a2bda4edc13311a10ef615881ed0d521ad436582570a1e07f40278ab882070d2c1a48103077a2c74243848b177a09445e143bd82060ef4243848508f22b645a243bd8206276c1de8481091627fc62585cd188127fe0c4911506960d241548332877b2cf488a89ff168a11fc59d8473166e14ac020806103da2d04354850d0a623dac5978493072e0e6c20c801b08ba12e425f8b3300ea0ef25a0c52b00820d8c03081dd0b0a0a0c23981ed166e1aa435385330a7a28c45994b19838e41d24edd0f506960d2458c848709162e9c5d582518312444a081d0f504a22c6487a8b991736035c140852b008207b4358868d020604bc56242518a56010412889db163a2f0c14c81ed0d622e3c563c3ad158d276e12889ff1682094403089db05622f925a0c52b008207b42c28b23a1da1aba517c4031f7927fe14182811689094612889ff163a01844ed82b1164527fe295804100c20d2c1a489ff16820a0406b89db05622f84308833902b606240828bdd0d16) (ReplayFast.packedGroup 6 0x261a24fc37106da127a3cbc7950f2e147a8c7c25f058140e625981cd01f240e480c518d811e229445880fd1135462e7aa84a28edf01fc108416b8bf61dbc0b5507ba0f6432a7ddc30b1f75462607c816ea30f13b4823518585b6083a8c1c021003603228c0c25b0e0d047e08f8490a2ff46048bf892aa30303dc07c8a26a2ff03ec4af408fa2fe023c484517f81ee03e44bd4859889210d442c4fc59f8a1412382c70500cd0e4618f8271055107ee1c881faa1731134248493d83a624f20a4c021029242e21dbc25b076d45f60d682c08cbf19c432f4151898a13040a88ffe8a27144c2d54aaf895a2aba8bdc04106f545e67b8812a8cdb19b409d4ef381da06fa6a7cef31aaa352c1ee8d4ea2ef17e42fa8f00a2eb04a4161517386521872333c0410ccd07ee29881faa2ab03b48aa46678cce445a351c0390d462e22000c0390d4600020b8c2db055105be0b7819702e11a6e34d90bea2e3066c0b5516f8532122c573516d85b60ce28b5ca69147e0b2447651699c6e0eb46435167a0a60c847bd5149a29239541f48d24a2cb155c2ac8a84a2c713a430b515fa2be45861d883ab1915457e64883ad1ca54576537842f14e9456e0ab82eea2b3013c8a6488f911e10bc446515780ba125c1cd515585ba09ba71cc66f00cd244e71b8e39190d1c0e1ee87268d6f010c48943918d6e1c0c1c851538746453271cc3a31c714546072826c9f7740b47dd83569227060c086809380420282047c0fb122500060498001011d453601a914ca29f10dc4de514d80ce452e37b8726933b452c18582f31339452e4c982ff135145261f383ef1a31451e03d80a4963b061458e51459372265c17c89a0a27b074c0c5513b820a002c048513781ae3f7a895c08104213e0600d82708fbf00cc3ef49ff8b1227fa0aec3d702b91cfe038873e807f00fc7c04ad985062b6208ec03902391d76290875c971700bc5c550d5851a43522ffc6490bfd42fe0e490bea123192c848510b88fe442a573c52b15cd447e01c913a964700ec5914ba7806e2e9a3a2c03b0e892d9e2918b66a1a7087c86951178a56445a103c221040d049609282c29573010455c44598b821162860c305218141260e39048a08713a4821476186c61d821aec1db06b90d5e32983569ea313f47a8511780820dda88ac335067a052c17751138a56121c573420780e214dc103510b8a4e0ebc1bc5107897e0f3283fc4cb20fd43f61e180c1084d22068718880a1ef05342614f15851a0a4464b4ce399c60eb41d38f1499c7338c1cf8cdca19b006c09190cca1db14fc28f50e3888a110c218888ea1c313ac23050c380b606fa481c445088610ec446441d883a2a4c25988ee883b12c425a8902816b02d42ba841ca173044c0c647df8fbe019283ac59504dd24f628080bd037d1e860e5813a8f3f1e7c3d0851e918324f44608a0901ee237a460c0fd01f2230249ec89d124a03ec49e5069889a134c6f6505d8aee147a573c04115cd414e03d8212a08b07541b04fc988d6120c2408fc9182d40260e4816a9fbf161412b4fdb85320a145a94fd9878e0fbc6244fc98e16301a4e6c03d13993efe0c1900e9f2715147c6433b85b60cea22ec4ff09fa11740098f5e9f1f0ca430d4f8d8c22159a350c03d0d413e1e06c846b226d3e0623a8b22870b1b2c0f086a704b214cc1c24f61830604427aec6710d112e4e0208b929eb301ec1084bb39eb209dc1438bb29eb32f2413e8bae8e0b19e43824cf9954a13645554cf187a630a2676c033009e430a674c4fd0a0201f41e74cb1808a3d7a656c4fd0a020ff47e64693859604ec3498358995330b425d8c3a99430084008810e8e7f08740b380908d371a6c39f4c93809e1dc2646c6ff0d0a2e2263ec6cb04a931de7b58b0a98eb123c5e7495b830e13f44ad46cf89fa1b3a636c5450425318e27e860f09e1312e2c882a121c130d60e8865304663eec81646d389fa1b4c30984f0985713fc25b4bf78da2301a5f9c61117e92fb62a2856697c32a9421b889097bb00e40f54bd58b220394150826e966714ac5994b738b222dca5e8d0eb210a1d42369cf89035606cc27e903d0da52f062008fcc977b015c298838e97572aa421a8ab48e2f011487b439d89fe13f422e801b07391c561ee85350e2a1c5c38486fb077600043a84b998cc61bea5c3c43515612dfe27e860f081613c25b1c40920792cde202903c96470f7c1bd4ae786f64144599496189fa1404041854f079d25761fc83c892b7184c27a43c989fa14041e480111ed1251e217843511e923c6478843f11f923e616d8334906713fc27e8462903b0b6c199476580822d8a3a2c3f306f51cde07281128e6702d4834471b89fe140447c843512091c6605a85751f911c4633f86728e1b19441ab46d189fe13f4368470b8b1e4022369c18b09e51b46073845c88c70dc423146cf8c2a061c27a46a1853207b21e3c4fd0a02150c1e3468f92c2133c4ae465d8bda055c17644538c9a175482e43b7864e400a1c5c95b2172251a1c3c1a320890e16167821283f7015c0fd415f8432329a02cc02d08960df41e88385070e325c02c8ced080a0fe467d8ce9044e14940f5815d80e614d488f4059870e325c1c280d906fa0f4401680130022016428485810b1232cc08e8cd502be057467483fb07f233ec67c81630d1e0edc33d82731eca)))) (q (q (ReplayFast.packedGroup 6 0x27841534eb188e61dea72fc475139938661e983e719cd35d66ba848b08ea3be26baceef08ee3b9a6b8ce83043639c24f7c4751cc91c5638a89ee8b5716142d54d6b87ce46da69ec6f51ed60eea68ec5830b5531de7288d8908ee395a543ca91086a2a1a3efc04f0fbd30f617b907c965f10ec2218830949f10bc544499598aa086c629415f98ca057c64a486b809e1b023a7c21b1a791c260278708809301243a747098a4a1b02382cd8d025e38f2360c0331f6207b232fce551d5a085c7844393842e3c321c6c38d1e463ca42348f1c871b0e34233847f1e710e3679f84731e65016629a903e80931b044ca85ef0c6a18b412085b52336186430b832709d2469c1e88273019612dc2468f55009243ec02c8c3d201a21ac2c0890d005a106432f838d23b2476c59791db1f3a089c81f86a90d621abc28687010d061d2c04685a5000a0e4c758438d9e5a0e34527839f1ca9197e32f91d90e0a16943af86b31cea1c22382cd6b18ce0e9c3824c3d8c760b5c2524b2f9c2e320c70a83a30e09293e6ba8ca71d5a014429591528e1334646298a4f1a320e8c68d465f98ca35a46b283a323b9016602c80ab0821012631d82730552012416b84a501e3166c07840498c7645d4065849300923d7c02c890d1f020e6202cc41f082101267a283d1001e004c024839904e20fe420c85811a3a016432f8b2f1c3237fc6c08e1b06ce01cc58581dd01b21c24330804f19052cbe11091db1712148433d8c771cbd197e2928f9d044e35d43578b2f221a3aca02cc65f00b233ba32fcd711cc6382c7208e211b220da406c81dd009e30f4038865e9ae335d46d28eb51d7635c423b90d89aeb01c410c90f89ae33a6c0978da49a3b3d146ba8d711ece347c68e8cfd1a1e314c688836901b201d41dc81dd009e420a6b8c5251cea1aa43578f6b0e9616946b88d430a6a01d41dc4d759aea342c6328d551a4a35fc06c8477025e433a7aac6430c82025c06780d10136464c8d082a903ca470c7aa90029ceb14940f64705949e1c148ed8e751c2a089c64947059a6e34bc8e48d18871b0e3464a8ca719be319429586a2871b477479680510e0a0e32796ceaf1cb63cb429486a2a3bb35a46928d7f1aca0144294914ca3b714dc110807120da02328ecc5231fa1472610d8c92a353326c10d8c869c0f3a5410d8e36949f148c01a8727236e1bfc028804f0d6607b47034935926a24ec4cf8301149d265612186c10c5a18d42da861709921864178863b0ba2129c8098a6e926b24d418682f7132924d648882f5126941f609f8b189ab72a7c26d89528d7f356c75382191c9515662ac86be926f477448a82f5126d416600a8023015140260ff87329ffb074c0694eab9bda11cc6ee4ca5828213448044a7d8a564562119c651046529d6295866694cb10d453e4a3d947e10d451e49e181ca043a360d1990d82074c19890588ea71d4c221843514c91d4e534843114e91b068cc82410d82090c8d0853f0c5a18ec2da85d11ffa41f429f820f0ade129c2a989e10c9e110c2bf893b14ce47243a949e193c229a44d3894114aa29e40ff830101f2136c8ec8ca51b460eb487d8eaa9ffb16d432186410c760c9c0a991a903ca3ff28ecc615080a471674f83ad193946a6193826302a529be5378443238941f6470844311b129be537843b14d11b06360833103a6466482cc09d09de41f2816c43f11c93f5620580d292c704c46da491f8ca215fa360c6c1094e1d3e316863b0de316d42e846c1848646e48cc8241234214fc2a986350c5a15bc31d91d90afa16d42e886f10c360bc4193872f20261b0481284d10c6a12dc41e8ab121da0efc8d446c1a1461ba43608937123e24540ff8fd50456258c0428735870e410a397c65120b11bc62a9856f0992185415381e521da098c329902d20261cbc39a874f0de215fc11991db23bb0c3417b899aa3b722841648930a3b30b0c8b891d505ad475e00a802703ca473a8eac09701363d4a351c2190d45400e0ac81be82a7406c0a9900285af06940da80d28337066c16b51d38eee03ba02bc05703f93fb62738feca3a336d475e82811c69473e08782a481e303c423051cd89ea10328e5c25b22fa0baa8e4c7312031017e1ca805ea38f17e418e48e78886239a83dc4e120f5471621f8a62a387190c32080e91de546861b691a09bbf0f7c6ef51c18b2209b28d0c36f234246fe05e8426a37b00cc7d881e6a377137c2668962a37307440e481cd11390976092825ca317058c0004a8f89a2136c547515d893e462a536d15d086a10fc53651b78a46453203bc07900ee06fa8dac045014146ce07682dd04d146c602d8398a35f152410851ad810206fa8d5c04301520084087413b81f2139c32584b3027542462eb8303212146a622b84c0a17f13440a08f829f8b13847e290bea34f152410748e7886a239a8d2c4b3096222b200ec01d0731468e32e84f29f7713647dd490d8a2a15f2179c2f312120bdc4b942f386120bcc486512b85d244ac175415382a608420b5c4e702d5468628b857ca33f04fc17e8fe6a33b14fc2b3517183ca0afa09dc1c30a0a1cb439586910d2e45c409d519b8c6a18b41988618a1334304182813f2131466629f8568a32f098c1755195922a0c444e54def9bde119c6ef51938c8619047b8810e921f0c5c48751918086043a4c3c99f0592) (q (ReplayFast.packedGroup 6 0xf447e68cf0870b2b845848661189a14a41c28c2901ea00e40f586b10d0625845d48b11078e1bcc6244b1192c22ea41e88725819a1a8a333d0870e4d0e163308c4d0a522c240398367070a00e407a81db03d6199c35486b1181e196c3418725167e033404683d1207919861c286608ccf03d429591fb2105198658486610cce0f64614466787a23f62330cb090c6e06cc3338c2912c22ea4038840d181e1c2c61b83690cc2035439280df16222cfa333cb0906ce01cc2068c0f0cc21c943334b11977e011c5ea85910542045417683290b6d198601c80f503b6198433f8fa08ccf43ec59f440d81ea14ac8fd866681eb03d47d68b0881eb2b845ef8385162247dc20680f4870b013c5c840f5a3ee303c5888c2917be31241ee8b491f6209cc570822517ea03d41c291b701961adc5648b3f05022dcc5df4bdf81ea42a41168b1118522b845a491f7181e14ac0208b91009e0f4c8fc87270dea1bfc35a867903f201a41638bde81eb2c446148ae1169247dc607852b00820d8c0ed8ba9042e086403a8bf516120f4c39386f50dfe19e45c8804f23f24534034865b04e6032c07a86b7167d2c461c289611752086c10c8bf318922c445844b49a3ee2d2460751fb89fe14041d191fc9f5b0e14113821904463eb462451f7a3ee31241138cb1161147de1c28717161208641118fad97523e4c5fa4385989a0e145d4821b042e08646248bf5161247dc139829905062cfc7d68bbea3ef2e445d484fd016230a429e8367189a47dc29481db15c200cc90051f987a63ec45a4c3ad15c10e166268961185247ec1c28b0900e60a6401e87250a52076c5a4896118520d9c32d8b91009e2b821c2cc4d23f60a6439291f912c230a41b391f70a5201ec9018bbf240a0e148ff8b90a40b0a6401e85291691480e03d8299007a2584614836723ee14a40ed82db042614cc5c89201a3fe1a9c5a451ff89fe140429891fd872e30728fdcc4d23f22cfc8fd85450ad2258429491fd1a3b43ec2074b038a522c0c68e51fd87a201ec0c1840921162e446078ae10196013c1d6914ca3f747e459f89611892089c584807b0086060c05490fb081947e631b862f17ea186c1128bed18912fce10d821717e63122392c0d901ae1c928fbc5850b061c965df8833186d1c7629583af0ccd188627081c9017112f6310861f089a124425e87250e3947d67af800f073116362c6858f21ed47ce1ff8564a3e31094213863b036a12928f7c425084e18d484451ed82ba3e72826c157209917962f285e90a3d47ae294846f0bee0a5468e442b817a10aa8f4c015004e043a8f3c0cd0d8117062e0851ea3cb09cc08851e38036043a210c4212361478629b9036955f010c55751df830a422a8eec585050609528bac22722e92abe0c18aae9a6f010c0c28d368b13162412b51d988da2b9a8e4c535077531f601780668d9b0ac40f386cd0d52144463e51c38b5e41728d0c34d0b7e191a5c7c083171d427e00a802301492c5658a81ec8b2f0b8484f45938b2e164c323406580ca03d4864458b8b1a162c323519b8bc60bba8c9c30f1e9d2f6e084810b20612f665ed8bd9037d463e2dd851ea30f1514829432b8cb20caa8bacb7d1efa2c2a858d0b104890cae1959044a2a7195430b513183a644f430a818ca15f126c02e839a894716f42514bd187ea2f427f0c51508c2006c1cc4f7f8a860f3a4f1c5710ae6278a5a8cf5f081d285e01e81ed1efe03fa3e1c2b908491b762c7845a8daf1b5c4bb899f061626ca36bc6d714060c3c50b46d7860e0c5453546c78f861f1401542b98736016c35c419d92e62d444c0419b8a82159a0ccc6eb0dce1b5c36d819b0571065e17a81ff0ca215cc08382090332067485741078d8e1b1436e86e705b2065c7f04101820e000c080511f87f63ef2432ca2710ca10e450e510d83b6013c332c66503cd442e1b6851e8ebb00dc3ae4921830a248287cc55323b143662e1918ea19b170486650cf806a442a850c525223d17162f0918688b317148ba412382461162839c32921413f3e1528611055135be30a860f0559357e6b783e707de0f5c6af4f17844e3842646cc8d06ed1afe68886be916322c425a89ae916712a425988b29a6f10047e74d179a2e089c1108e149a2f34dc10d8d18936b26d421a89b69a23344468b4d6f9ade0f641f48f169adf35941e98d6e9a2308a410f82251a21345e8398d17043634d2839c22720e54036221843b08622a72119c1cb04653d163b6902b0902119c6f84f3f9fea103a69dcf451a763cfc10e8d1f08e6349a69dc223042e34ec2398d429f6314ac02091309e8b3d1410b82231a6d27be7d889ef1b253ec6239848b1b152abe03e840301511d3e3a7900c84673ec41194905955e24042548904955f12cc557508387be199a4d6c9b1086a26b2257c9af116212bc4df507d9c82355410c8e9aa0e708841148e12932b41cc4ca474f8e9e38741108d20a0e708841138c82a01b3adc6bc82191cd1400e02791bc9f631d5448f437b890a0dea7c0c8e711d929965328a8296f701d45bd4f6788d611f479b4ded890611ec2348dec9eab24dc4d34f459c2a087468c4c55842e315279fce231c2a11cc70d4f3983ae3cb619690009e53087464147678ece079a77ccb330a5601048394e6588ce399275acdb71b8a11cc6de4eb39666414488b49e1855a) (ReplayFast.packedGroup 6 0x14e03982290a6a09f47ce903f0d521ac47b586830776024425c830521a227fc618403f801a2fc41a7834b1702309459d80d721ea0f741b1806103ba2c14114807302c2024433d865b009e2b6a006c34f06962e0461283dd0a5a311c291855306e60d8c03081dd069a43d4582803b00e61c5459d80d7001a1d6430984151882058c243891b125e2c8c0f88fb2801b14b4623834f06962e04612806121ea2c1438a8b3b001a0bc40db81bb067e06a40d8815b031a184c5ec82b1017200fc1138b6a807f09e415880d700e600ec1ee85350a460d8c0ee80910cf61a0434286cb1ed61a9c32d868b0db21d2412983bb161617642c3805500a603fc5b381450aea04b40a18f72801b0d3c1a58b810e2a2cec06b90f5160a0bc461283dd0a5a311c2a9837300c214c460c87610c2600340fb81f5017100361a7834b17023094039803b07ba14d4291836300c2077400686ff0e1e00fc1dd8b0b186212e420c8fe1041d02e6264834b069a0d3c1a489d713be27642eb81d101711d8659d8b0500c206a40d8834d069e10540c68c4102c6246c0f9892e8e2b30942968c470c7206c457b84c51882434461884bb08da1c52296c34b069e1d842398c3122022eec4858b6b0a5a2e945c090f512cf309412b8b048a5b2dac020876109162cec2428c4108e630c48808bbb12161614291836300c2077419f8537043607bc35486b10d5a1b2c35386830e8614b44b38fdf23ba037416a8921160a0fd487580090ac1259e03081b7037606a40d8894785622f62485c28316d51d86291836306960d341a78947174a2e0461290f5160a00ec3b080730dea1bfc37d874b12162cec4b38273050a0a5c5dd8bf104d614548c249678a6a01844b38bbb2202446c61849678d9607742c280d70d4e196c0fb8fde92171acc5b5834b069a3e7413982831215251e1f38b6b06960d3410d8ae704e6246614c82831676242e8498bba91e311cc2428c31097e310246dc2491d7922a627f906a914f165413848479ee2044a3dec529176d1cf64a388f08e7706b417547218c9a050426a8b188d6b179c8cb46a596263f6c5bc469d8cb24112335c66b0486211a335c449120119a6106807f235909562c282d104a9095e29282568ccb35d475a4589839641e206fc0df0b1117c646d8a35058e28122afd179037d14ce28c856a8a5f349410b8d408a1f42140454491881e3dfc20b43bd845234521a9c35313720be44cb4353861e0bd452d431d81e24344153431b88ce11fc6bb42cd9dd23bd423a8dbe84af00e411391ec83fb078c11e41cf869a048477982bc81b7345c7568e5504323592004c03903ce1aa47b28207045e14dc29286ad0e861b2c35a86b303ba1a8c55e81c50c92036c0fe800900aa2c4435240db8a1e14bc12b873d01b606820a1c64d0599022618e8089063617c40e78f72820f2d744548143020e0d4c89480390a662cac1de8bb5171a0a6457d43bd80c20d3414083bd092225c2299cb5d06a600e48948143020e22a4030834b069a424c5da83bd09222d244b8449183ba093c12481f10f7219921dec34d069e259c124896886a7050c08388a906960d2457e850b020643d45da8b9f05a243bc5f4414391522d7431c81b1069a0d3c59f8ad917d22bf4081818321ea0ef45cf821b03fe304448c8a8904a2303426284d113b9041e13988a916ba018419f834d069e0d244b58bb513b625a44c2810715fa040c87a80f3173e0b44169822f17d20a8c0c18c15121614a42c281c703d205a435486950d9619a406d8256820f09cc5ae803903ce44a41a4834d13b626141a7896912d62ed413988a916ba0d2c35486ad0d6a3dac3a18993000e050c06d80d701be2cac1a98b9f1fea43c41078c01182214cc5848525161640fc8e4855f0e660be42ea810686a730141a4834d13b626143de834f12d225ac5da88a916ba018419f82d105aa08c4117820317d20a8c5e58c150a5207f4335853117fa229c2538493131e1244390871f0d3a0d4c39d48a7959e2f2c1a68c09026a229a4c9cb5d007244a41a689db0f7a09cc4c9806093b7276c4b5c27311522d7403081dd06960d341a7834921fe142c602803906d227b4595829d22460a845f485810a2a3054107852903ce2e7c35486af0e962dc461c8b0f12d52dc6139834d069230e44c249ed869a0d2c87f8c0506d22d742858039225209cc4f6806095f70d341a590ff180a0da45ae80610a1600e489489ed81b2264e8868ace915327b41a583bd0692264c5e582c911510ef60308ad90a160ef45da49ed86960d344c18ad90a16040c4f68bb495b32d740428227227243c460849ed95f60d341a58983167e2fa45ae89ed0546305456c8033159d27b61a6834b16ba27b45a4c27717952bee1a6834b13062cfc5f48b49176a2bec5e54b4981aa0d2c1a690ff04d20a7460280d916552bee5ae800306960d3406b8277165627b41518c150a522bec8ee4b3f96ba089410b8c1121e22e7a588c5871ee52c261a58ff521ea30041f18afc95c30b2445a41f98d6a07e2544cafd155e040a330c6611bea3c8c23a8f328cc337bc240846b1e39103629b856081eb2dc41c28c1d01ea2b821c2c4ff0a020e5a07ac385081a303c6568c2908360e9c2808a89074e198407a844919262e42330c40d181e0e142928717189110361c28661081a2b82330c4fd0a02))) (q (q (ReplayFast.packedGroup 6 0xfc59d829316d500fe5b5834b001a0d348498bbb0012041c023803f207a0f4402a8c41166e3e241c18c43160a3094292803900a501560048107007e40f41a5800d069a424c5dd827d05e218e40d481b1099201542db80b90b1e17e461884c318862d8c1fd8b05032230940b384bb125101560048107069600341a69093177609f417886390c6206a40d8861d16c601540c88a52817313242db8a290b1e132c2618a2a807f0d2c006834d21262eec13e82f10c7218c41a48c47007e310430d85f700b3280450682f5130100fe004810700b230c40738c470a520d2c006834d21262eec2c2827d05e218e4318834f166e43946218619160a17d450080390f7a00fc3f489f913aa093c35486b3169a2e9202ccc47069600341a69093177609f41788009020e18e4318834900b2310459b8c430c3217d4112898080b314a417884c90bee47ac30d8a0d0ebe280435982f503d10036139800d177644046188059188202e45f880d516760a845b58c4723d614a43af86b300aa07a206acb6b001a2eec8808c3100b2310423880b917e2059406c8273007a041434586af00aa432205cc00d1776440402c8c41186209cc14f829d16d6311c59d8529007a11bc06c8b0309c2273202cc00d177644046188273036e06ec0d481b101ba311c02c8bf1053a2dac59d8bd90a5211dc06c89f1025e2b6a02cc0dd188e00345dd9101186209cc004810700b203fc62185f501722cec5b5858308ee035207fc05900121c5c083405981ba311c0068bbb220230c40048107160a01646218b37167600dc5d3868b0d5e1ef45b5405981ba311c0068bbb220230c41398009020e17d4290875d1676011c5b5903d07060f4402c8c2481bb00345dd82730012041c1a5834d1f121644582827116d6004c7b183831886095c61240d58a5200f458a400d801a2daa05cc40720790036139834b069e00345d290f1170243d44b38c42801b00345f8805500c206dc1a581bb035206c41a682d1128e260a02ac225042e0374621400d801a0a8c02a4089a1e22e94004810704321c5c582400d96d600240838089160a003462190f1174a086405c8367184a0fec2a1856b0f9218541f68c40817302245828b6b001a310c8788ba5043201c459d80d7007a09cc030910d15b500361a5834f01722e941068011001902e65b5827301122c1456d8f9d0d621a0c37940898012041c022800d80123d7c083400986e602240068009160a040c151812c80130024621800d0112184405c827321bd02e60048c43001a43c45d28b6b0432022430880410a5607bc358868301aa31041f9911321d62cec0ad80b881ab2dac0048c43001a43c45d282190a5601040f786b10dfa1a0c3548f6b011203541ef8b7b171210cc1bb40d58c2247cc612400d81122dac0068bbb008214ac0048c4317e2050c07f80dd04fa088c0f786a90d963d9403882d103be27fc7f585111862309412c858f097e0354230414396d600345dd8bf104fa0024621804100c206dc0dd81a903620d3c58290a9174a0b4410b86cd17b103fe6208b6b001a2eec13e8089008214ac31c81b104460fcc0f791d922261ac46188b3b0d06434439f84c517062e92044cb6b001a2eec020852b188e0a0c2c2814303ea2fc43de86af0e9602242f785a48113088c0068bbb050603fc0048c43011203768788ba4811314ac02087bd0d621bf40f88c410d5e1b8c34186a90d963d94111800d1776161414180091886018419f807105a209547f882051fd6096415a82b70a7214ec1178c2501ba02241ff88f109f107d60068bbb188e0a0c020852b0012310c1a5834921e22e9410c81ef0d621bf40f88c410c2a07d42459125167507d60048c43188e00345dd828321e22e9410c80fe83e312143a2414396d600345dd8283008214ac0048c4306e62c14081814317e209445578c41184a274424283db15d9050e0048c43069e42a45d2800d1776161414180410a56085c1a082d10d521abc4ff8f650e9630c47f58c250a8602c451888f122323102096c34b069243ba08ec61521bd03fe1f48ae6801b003402ac6310c7e1742006d10118620dcc285852b06960d342cf8bd50b222cec135912d08ea0a7c08e8bf080130dcc1a5834d0a5a311c0048bbb2202142c5ea859116d630c41fa8b3b04d6089c23a827315cd00265b580091eca1aa40068ba50a46010410d805503dd00265b58009010a00345d2852306e6010410d810300aa07bc35786e301fe056c0c1818517e2310416891c681ff00345d2821b0a46010402a81ef0d5a1d0c004808506e6040c2968c47157e086c2f780b917e20b442fc89ff1fd631046188af5184902e61a5834913d10156004808506e6040c0068ba5043601042968c470a460d2c1a4827304fa2fc40c18b27066e31042f781eb07e24782004c00d174a14dc291836300c22c141fa803b044201c45b5800902b643ac33d86831eca1ac45b78207017207ba004c00d174a2c145b5803f17e201c4110803b07ea14dc291836300c206dc0dd833f035206c402a8f6516de081c16982d5046202e47ce903f0d621a0c0488bd90562002205cc1dd049a092c35381f50cb501561a583490d521d040f7840d04e617bc19b403fa1a609f47b286a91f390036006803b21ea2c12006c00d17e20d3c1a58b81184a0f742968c470a4600fc87a8b0516d6) (ReplayFast.packedGroup 6 0x194c42188030fa214642b381e306721ecc35f84e10e7d1c3648f87550e191d6626884db10751c8617c87be8ca319443d988430e4220fa328c6510eb21ed4420814116311d662ab87a70e421f3a3a4c7490f4e0bdc3df474985ea0c343d647478f82205418187f68e8b1f4440882f510051d0600a8f5e83fb031c2bd81fc8e7f021461e473b8bc2186a1b5c4d506d51b7e0f2851903c60a9471a8e930dbe086c2b38ede8e2b07940a146dfa14a47a224fc649093d0dc60ab83708d871f6422187d4886715e411e422b8c6618ac18f843305d505160a285db05b208ac36186de814714ac1d6886a80fb061403e80a28a73112421f885689f340ac3b684f90a71169667183ab0b491c0e3d484d10fc516961d883a519ad130e23f84691e35119623d847908ca3c7a1b8c1e503c617b4177436f870e062a1b6c52706f103be71e8efb04363a5a00bc01706da130c077436d9052005e00b836d06de0dc425b91f10b491bc68d48cc28dc7136c8cf46d98c1e15aa366d0ab1f69057e4ca815e8d8f18d430d46a78cb20912349c32503a602747fb46818b7e0b0a335c64b0a0917e619090448bb3075c1b04575806a15d22eac6330c3516962188443106d146e19080748a2f0c1481043bb83460bb200bc3bb002d130e1b6836f086a46fc40d43bb8776146c28b84c3107212cc3cf44c3895212b43ce44bf84463be21ddc4a7077511362df85d08873390c74e82191aad0dae2ea864d0bf507160e2909886c7089c723425383ea358a0b2c2271aa1050e2df82be822b0e7c20d81e91f222c2a03ac14b05cd013629587648053059477440259d820a0c77e401f8c963f1200bc36b06da338c1b6836f009a09cc00f814300ea3ec400b83d31e55005e2958fb107a2009400b836f00a21b04065802880eb007c026836f00ea0f4c72e407586de39740a1811500e907ce12d82bf057a18cc39d4075804a145c1b88e611cce01d425d8213059e12fa08ac81906da396408a8e6900a207cc8db414384e6050c7d88c9082870dbc1e98ce4822b0db472c836f1cba102c690841b019a206c8df878c805302940a1401f86d6013477481150f360b243f780250052007c00b86c70a2e0dac2df853d105a159c41485571e4501363f0804d022a0dac2ec8ee8809b01343f08e3d0bb20456261824301df07cc3c6404d905201341b18241103610e43c6404d905211341b68371022a03bc41187e10f8a14ac3eb857303e61e3412184c30f360c1c32881cb02360b2c1aa86930dce03ec3629127009e013411a41f3889220a208ac51b0052005c136811502260dc47688db108ea208208ac51b005209b43f787e106de0dc413e8281049212fc08a82531bca373c6f584bb0b4a37ca08ac7ef0fc2092425f827d050600a400b836f06e204547878f2f1e6a12ec0f98f3c822b1fbc3f082490ff6146c014826d0a3600a400b85b720e60452226cc91197e0dc467587e10a3600a41b68277195e09b413780ef059e208c25f844d10411766165879a8b4b184c2db45878a461c0a2bad14b00d1158631986290ba114f632a86f08a7712ec89040578a62015a03ac36b06de0dc47308e531cba399c648900b1c3a12ec01a837500ea14f469e45399bee11d479a452d8c66186227cc4a71e89130e2618812833f0c0c0cf44c389f20db41b78435098513e62248788898746fc40544a5896e2ddc25244bf86de0dc43fd904d1049127e2ab90ca8867068c1b043cb98b2315462943bb8b7a127a1c1c0fd0b4205aa1b1c57b06da0dbc063842c86833cc479084731e790cfe19f8f6f1cd90cfe10b82251d710cde12d82bc85a7045c81e818c85a305c415642598c16181c32342558a7e150432342539bee36341418db084a345fc45080fd1195081e8a7885a8407080c10382c9058e282a126ce531cc211d46c6424b8b5e147a103c8cb058a2382102c6571681080e4fb88d3059628ea0fbcde108f637720fac31b1ae611cc6bd41f3830e04520f4c3e900760dda0efc03b210d06ee2de84a08353100c1e5416d80e602320b2c3e71df5050e1e983e91ad904b633588de823b14ac5c941059fca15fa07fc4bf01e1037609a90e881ab013c88240b98106153c1084089897e118202ac2f71fd1014e09f830502d900fe8e98706801b14542db400980a631040048c4316d600fc5f88055160a43d45d2821b0a4a02e4006834b06920ccc19a81830bde2cec01e81eb0d5a1d0c1f5856080a70154582803f17e2062402940558012310c5b580d50072089c02a8ba500e20224358868307de0242044cb6b0012428462140558012310c5b582270072149405c80d5007e2fc4006834b069e0d245c08c25066a01cc1f185ef20dd00265b5803f17e200347d38c4700aa037429490f1174a00340048107069e0d2404489790812091458280cb0d45037601f8bf1001a037408e8c4081bb311c02a852921e22e94006806103ba0d2c1a684c901ba02244b987b912e2133410181f312fa07a484b86a920ce2eea06ec00d09920f4431c81b1069e13344e98fbd0989035601f8bf1001a0d2c1a4874681730d2c1a785370a6a2e945c08c2480ab00341a5834d1231014e0068349069600fc1998bf0807f002408381a903620bc401f8b3b00aa014c0b08165160a3e246204055831e3e240c5405380a600341a583491246249417a8a5280a7)) (q (ReplayFast.packedGroup 6 0x75c80040b38f4e1f040fe90a30dce1b143778699019607240f281e300ea406c3df87d10ae608d4059844319321b0c8de416f83fa0d1c28e8519045e08043dd82430f82428c377816f034108060fe822f0486065e0f287070f9a07f41a3851d0a321f0485186ef0342046c3cb4137821a04da0b7c1190f2d043602a81fd03fe02860f281e300ea406c086405580aa028412181378f0211243e84055826e02840f281e300ea406c0fe816f01961f043d387d10e9215cc02a8e8f1c261b9c362820901663a4c2218c9d04ee46f20b7c1e503c601d480d81fd0f821e9c3c08749027e02b48518fdd0dcd05a60fe822d048904de05081e503c601d480d87be814307940f1807520360284086c80308861fe2050c0a10486043405081e3060204fc0658137010a41648468c9d02d220fc407864f0eb230f20b4c1e30392384c0f28e8f1ce601d400a84e91d4a136c40690a30dde1a640b4828101463d7c74f413783c60c0403a85190d7e15a409b881102de203c39a8435101105be0f181e51d1e04fc03a85db09a20b6475286e10c1e1a6475482ab194904de0f183010a321afc2b48d11039204fc03a81fd214642b437386db05b2189409b87350e5e20fa09bc1fd21461b9c36287330e5e20d2086c0a103ca078c03a901b021a0bd43b08f390f5d04360f18e1303ca3a3c01380151d2609dc8e787a88143008c00a80a1021a04dc3bf84490f6504de0f281e3060239cc7478d35010e1e1c15e87850562092436f8782821b07f41168351048901d60cb816f049e080409b81fd021a07fc03a410d89c21eb203ac197049e01d41008137021a14640f185671d4e155c39f41978a32159c0cb810d03fa08b40f1813700ea1afc04e8244832f07f409b82a503fe01d40f185330d7e3a9c0cb909e854b093c100816f09b21ffa0b7c24f040204dc15282b5026e05bc03a81e503c6005415b85330d7e392c7648e871e22061484f8dd30196334c14080a31ed23c2215bc10d049e0a943fb816f00ea080428c82b70ace3c4215bc4eb1002074422942a582de01d409b81fd0a32078c0ff8ea506aa078c03a81fd026e07fc70981e51d1e056c100851d004e34442ad81851b3e035c1408197213e101c8708e9f1cbe3a820cbc1e3026e08042ae8d110aae0274418416f849e080409b810d03fa05bc3d787ad0bae065a0b7c24f00ea080409b810d03fa0a941278075040204dc0fe81e320921bbc37386990db6419415b836b0442344410d816f20b2392420387ff1c8a1204809436b826e07f410090490dce1b6c83281c7040201d482f8625049e1cbc40142b780ea14640f182b706ab159c75342b7849e080409b82b58aae200a0cbc1970f650a963fb90650db61da424f8810849f07940f182e702960dc4100824f09c20ad2127c1e503c60b9c0a5824f010a0a94100864d027a0ba42e9837100ea2c64328905f03961e4a15ac4cf0f610a9608681e503c60b9c0a587af04020dc440784d50c661fb417485d300ea04dc12782a50a3601d41008137021a078c15a8ea70aae204215ac10d03fa01d41008137068e079411888110c92155c2fe8ec90e721da2152c1e503c60b9c0a59059010a04343d7820106e2203c26a86330fda04f417485d300ea07f41a3840b1d8e3a9474282b70462192c34d424f80ea04dc28c81e30ace1afa03ac201026e04340f281e3061e0c643a380750f5d080609b810d03ca078c40a820105ea0c3440280750f69080609b81fd021a20540f281e3049e07fc40282e70c66052c09e87f50f6a071c15287e7058a08043778354854b07940f181fd026e093c0ff880505ce052c3b2424f83ca078c7398e8f1d260ac438a87f4840307f41a381e503c60b1475e8e7b1d260ad411781a082d709243f84137821a07943e087d30c9a1c8409b87a7038e4124374875b04021edc15282a701e6167c1b587cf06e21efc2eb813f02d61f2a100c10d0f821f4c39081370f4e4124374875b03ca09fc2cf814306d61eec3e7878906e21efa09bc7550f7e04343e987210f82079409b87b70f12050c3dd41378eaa1efc08687d30e421f04326877d03fa07940f18273054a03cc3ca81cb02863d3c3dd86eb059204643488ebd1c6a39ec7498137049e0804019910c8f130b1446d475583ca078c03a47218f8207940f1872106220b9c0a587a68e730adc39c47218e421f02155c59f03ca03cc14282ab0fb9041632481048c6707940f182e905ce18cc8be451b9ce6381410d8e86821b090c0fe81e50a32078c15e8789021a1fcc3aa851b0fd6159c3dd8557060607fc75347558f12043415e87ab004614640f180150ace02843dd83190d7d04363b6810d0f1a1f92086c1e5004e008c28c81e3002a19648228361021a068c173856701421d5435f91d1058e1e523c6c4490f050af60f282bf057a18ac0d2c1a506c11e260f2802703c6005432c876d208a0d840a187a50fce1ed408681a30fea03dc17382c70eaa36d2082c10521350e0e09f83828edb0cac8eb4765a3d20a923b0c7610eca1efc18987ac8ecb0bec17e87a68ec31edc3ed83010f511d563aa87b70fb60c0c3f347558eaa0bfc18a87be8eab1f4c17d88048d871b8c3e541fd8d8609043aa81fd086e1e423afc027002a044a0fec1fd10690b5616a82b5056e3dca3aed19b06651d5636181fd089210d43c7473f9022) (ReplayFast.packedGroup 6 0x27c31786370a0206a430b8734813f0ed40f084c9036606ac20b818d0e16027c2388487184632b4603409f899206cc0d58417031a063c1e3809d013e18442dc409f899206cc0d58417031a063c38583b503c21cfc1e3809d013e0664280836507120fdc1ab84bb195233a41ce800c8977140410d839d001a29ec674916717410e76197839c87ef140c2e68b6c876b0ed41fb873f078e13240d981ab082e063404e850109761a9443244bb876a0fdc1d983c7099206cc0d58417031a027427e85010e422f821fbc1e108e211743858b68876b07841da873f078e13240d981ab082e063404e84fd09960fdc43380fb10910fde26581e10e7e13f42808437143e03ec47d43b5878e13240d981ab082e063404e838906ca078439f83c7099206cc0d58417031a02740c7850106ae0ed41978718876b14041ceca73086e21e21abc86505e20a3414083570dce1b6c7da839d086e22541948872873b2aa41948a5c86cb17bc39c41e1878e13240d981ab082e063404e819909fa140432081e116722c4c1b2850112c206a458d821b16850e2627e850117c10d9659a84bb17c10786320873f099206cc0d58417031a13fc27e850110661b7422d839d163e2d1c2c08515166207846748365166a0fdc5898a23144a287429484cf07120ed42894641878e13240d981ab082e063404f84ff09fa1d1459c86dd0c811d162368f5f16591cfe0c783310e730f1c26481b30356105c0c68735813a16e222ec4170c8212242388487187e117460b4641968e11bc2428b3908ba2cb220bc64109b2132c20b850109fa2aac21a8ab68c830d6426785011756063c0c1832f037a06ac39a896101a6190239ac3c709923472366c0110042044a320c641037a176e11e8244882f063c0c183c70992176c237846d21f6105c60b45db831e060c36883c7099243ec6038485187e105e30884168333066426584fd0a0226ec21a89c8833313f44e084cf138a063c178832f134a13fc4df833112f6194c19489990bb607440cc898d037218f416082470d99063e0c784c903660f1c86385b98a0216e426584cf0e332aa421b88948b7313f428085b9086e33e22dcc89109b2225a0c7c4c9035606cc1e381910c6e18bc30e861b0812140c0c782498b9a302a0c7c3c7099206ac0d9818f0c6e18bc30d81910c3a1b442018503049211b41ac85cd0e310d6627e8501170e2a92124c6d10b9a30ca0ccc5b9058a09240cc83588e432d9425d8b688e33309c25d8c328d4b13fc27e86d110661b7435243c7878e13f42808719086a2a6c2658a988e330f1c27e87079542132c54f46e38dc6255426789508dc713442708aa28dc30a645b243f787ee2d1c5898283163d0fde7ed8bc505022de21f9ca1b086a28621e4c5150ad10f1e1e383d507e50f1e1e383c887e70fcc1f28c0287e70fcc1f6871716010fce1f583d518590f2627e85011f9a0f241f98c1307ee2bfa1f9c3f107e62c32115c63b0c5a15dc34d85d0823f16e408f41a58456472c160862903491b7e6bf82191d751b0e2b183748d3716c4127465183023dea319c5730e5d189668a8d57050635122fec2991b5117962f091628ba716f42e845c19c1e08847184565844239ba2adc55b104e11143c8455b8892110c3c54533881a3d6c890451f83fe1c6226ac4eb029a1352257c8b3095d0bae02e90c282af055c2f68f9b08be0baa28dc147031913560e98f948987031401543838bae0e0a24fc04115862742125c0470d91005e00b824a88f7005c2f24475802e1702230c0171f95051e00b814686eb005c8c74371802e2f6a1b5c017209d0d5600b91c286a3005c8ea425d802e09721a3c01720b90b6600b90ec816f005c05b42d5802e3eda15ec0171fe50ade00b8fd6856b005c7e142ab802e3dd2152c0171ea500ae00b802a849f005c28f42358436089c69442319a1e08846ff422f9cee086469842099ae2380a100c03b06e902860e480a0803f072400f41f183921b8a0cbc47b09850456291811482d7149c0f8413787f61592086c07b0b2d02ce00b822d03fa40c2050c64b20f501d60e18fec80ab120c7b34015814204dc02a810d045e1c5400a80750f821eec85186e70db605ac863814d0f9e425405987b682d7080403ac10d00aa01d404e8055002a3b2c7fe810c80eb04dc00a81e303fa02840ff8ea51c2607947478e730e2a043406585190ad23a9c2928c9d009e2cbc1f5816b0d81005602a822f014204dc03a81fd0a3a009c28c81e3002a13bc27685691ed211840cb820903fe1afc7508e9f08ea06146cf420980ea015427782018fa210fc3e3419783fa20ec40690ad0f9505a6863809d070d04de02a81e503c601d480d810d0402065c04e813705ea05a209bc22f021a01540cb809d026d065e10481e300aa01d408681e5203608bc84081970e8908be121810c8413015403a820902190806086805504021f1c04e810d00aa01d410087c7041313bc1c390c6840310fc3e84197887e10d4417416f817a1ae20b4c803087e1ff209bc811087e201a086c07500aa42940b440b380ea07943b54055821a01540f281e300ea406c3b087490eda1f0202ac10d0f4e07240f281e300ea406c3df813f00aa07f41a380b31c0a389c118822f0fa2193c16a87bb057a065a059c10d0f4e07240f281e300ea406c3df813f00aa04dc0b780b30343))))) (q (q (q (ReplayFast.packedGroup 6 0xdc3468683227519d62188a468cd314a4350466782ba4282323c5250a5237f2320c545230905b601c816c8c7b162c218858b088628822cac5950c7a35a410c8eae8c7b086c1138d388c6f11ec262462f844a18861118d788b73345471f81631b0916ae140828d1d81165668d8e5b0442385a2c9ce1f1a460884736458b942a10d4508455f89c2133c4a5455d8ba216ec136449d893a0e6a2aacccf07463c2a29dc0b701a5069612d831f034914c6295917a8a270af4286c0b304790d6601a83e906b1117e22c845e8a030a1489b44ff82e606aa27ec3db0a7513ce5fc8283176113c627884f31be212146ec44f388da11bc6f044f19d5637ea26ec5e30646186a25fc081035512ee2eb83050c4112be25789b1135615544d944afa2ca2a0c2ae8a9685d70bac257813502623612257cc87026631a2175c7051921027e04f82ea84ab027c12a4259813e0962254c09f0abd123e04f884688c7027c7bc445d813e19a21dcc09f114d073e04f81ce8713027c83a4077813e01da1c2c09f0b250dfe04f858a86cb027c8d042d5813e165215bc09f05a903ae04f80ea8557027c15b4249813e0dfa0f0c09f0555077604f8f70837f027c3b941b3813e191a0d5c09f037d063e1ba85d0811b10a483b400b813e0bac1cc40038016000c04640f589ba1b8a06ec0b91fdd036628683b881af00e4873409f81ae30ac56e80d908c6077404f80f5031e2aec0d58ad11f6204741fb83d101b906ae06b846303ba027c07a81e10da61014572825707f22b5a0c7c0d7013e03d425f8ad7031e3e24568418f81ae30ac56e80d908c6077404f80f506e63ec408e83d107ba03761b28c6315c9036661580d709762b7206bc0d703c1001e0038a1681af118c0ee809f01ea13f406c80d721f617341c48c0b1f620f442798c63030a31141fb8b0681af036423181dd013e03d406e80d71f121b4c20283f90b9a31146138257160d037627f84b70711035e04f80f50e16063c23181dd035606cc27e80dd0a563ec41e884f109e6183c309815b031612fc22e812f01ae285a06ec24901b3123c25383b108c6063c09a809f01ea1c2c01981dd09fe18f427e80d90a7a13c41e88fb109523e241c28405095e140406a80dd15e6089c60f4501831e118c01981dd0cea19c434586ab1cea2d0c7c38c3a8953077460384a9165a19d43458f86891f129c1d88463031e04d401981dd013e03d431e84fd12b6036429e84f109ea0f440c28fb1091e2bfc2548beb04461d9a254c0d51709123e25380d9013e03d427e863d0a7a13d40858f5e88c7063c5608c2b16da04d423184a9070a2d84247871a83c330ac0f04463958200c46158b6d0762063c0ee846316d23e1c344867101aa2d2a25fc09f01ea13f42808bc087130e141c48c1a89770e141d28ad489532da43688b1286cb3f241b28c17168e119c3688c3e86cb3f2423f846917ee2cb20dec4a9096623aa0dcca8d095a23a20c7c1bd037206ac0d98acb031e30ac5ec83a9070a2f3a0c7c1ab03720d940de84ff036630ac5ec81e1031e1c2c4758bd7070a31d2231c62f0c7a1c2c2e8436596ae2b2c0de81b9035606cc592836517b22c943688bd7006607742e6838521f62f9c5e78bcd0b060e8c7584365813e03d43688bd716ae18bc31e84a70ba2256c5e48463179a119c1b281dd013e03d477c84bf044a2be45bf8be288c7077404f80f512ba2cdc7c48bd317c6095c57c41e18c5e18f42e840d983ba13fc46384a91191035e06b80d903c20f7461d445d965a2cd41ee8b4286cb0e141b28c1b070a2b541d78bfe882f00cc85d86f706d10fde11383f514e90da6019914083bb07741b48be707ee2f2414a8b5687ef07741b48be716ae0a641fb43b58042084a1b4c1dd06d22ebc20b859104e6027c07a85b70c260ed220bc1dd06d22ebc139809f01ea06f40dc84ff035606cc0728c4b21ca2f8c5ab8af9044e17342578bd886d307741b4827d16ad0da61b4828103ba2d5a1b4c1dd06d20fde592809f01ea061c8f2436997920776139809f01ea0fdc1b481dd16f20a2c81d8b5a83bb0fdc0ee828f172d0fde31e81b9058607741fb8b17051a2d2a0eec273013e03d40ee83b506d2184c22e828d04ee105c58f445d83ba0ed404f80f506d2184c1398b1304f22d4c20bc5910b6d0e761108bd086d30da45bc829116250da6146828f168d077631e81b905860774139809f01ea13f436883f7073a0e1487d8417051e0a1c61f8bc51842305c5fd836901ca424c298852b030e1b3c13682db09ea13cc6278581175a17bc1e8853704363e7a20bc3f7073a027c07a86d104e62da45bc8b5316be0a2c072909308e62d6c87282cf05b61b3c5778b4f0d762dd21fbc09f01ea3d344ad8bb316a609d45ad43c7843610321dac3b5078e2c941438b28878f0a341498bc8876b2d5c589828916b50e7613d827716f10d961b28add0746302a1c4c3a5074e2b721b2c3a907422b421acc0cd0ccd0d5e29482830b55078627f84fd1772118c611419993a214ac828917a831f04c40998aca813f027c0c781990996136c27e8431129506660cc84d309fa140426d8958833313f428084cb12b1063e0c784d106b1063e04f850112be10d44ab409f878e13240d581b30a02105c0c6809d0e7e027c22e8865076a027c0c78c2f0dc207820c7c3c7099206cc0d58417031a) (q (ReplayFast.packedGroup 6 0x3282070d1911942038c07086a1211516b63e78e40877b0ef442387c91c81169e476855711dd09c60748270877b211c3e383bc8a1316b428485a682033d7408041bf819e06fa445c5ab1b7d21ee03d8879847246ba439ce1d043e391a437c34702dd21962e585c710c9219e183901290cb0aac1bf85b690af33042f98cc28dbb1b7471a484981d209ba423cd491c6a089c76f47d983ae19641b0462f868e109223ec4db09b21f620fbc47d03ed188628a856686c718841b1862e908727bc63b436384520d8a297cd110a5d15c62b98571123921064208e5688d311a46b048419ca611a4728483f8902119c6e6480f886226f23c6c18102f206aa3c1c26f121a0e22217c42f137903a6074880e8bbb24dc2ee8f5489e3208c2b644878f1a13c424484868f031e043c183e307ea375a044d1070a2a02223edc0ed01d21f6c13543cd8a8e0f3207bc8e9142603dc4a4483b802e13d241cc7530c7a0b2c41a454b921a0dfa2a3c5470a9520de2218a7e906b3e04473843111f920ce1a3842a886f222c4468437153907a68068a6483bf077c0f44831885e2882417c2ab0ece0052416c30b10530c641868a0c904f0d342df82548feb1fd44cf48258caa186a3c9c34d0f25208e0248258901712d4405480d8d361e923f4c4db09b2253a3dbc14b042914e629c89b68ef318ec31a859d068d11b62368f34870701243b34359875a0d6217fc2ff07050bce3bc82f286171edc1854779860e1fa21e3c525078d0e7601d839c8bcf179c40641c983921de226ec65709b901f6200807c90433ba41e98ef08f4f35441ec8ef085270a4c14a8dc488fb11e43d341f7904211f40fb48219e423c942448dda903320846db846b1dcd204640c88108f4f11fc3d343eb9e460fac790482188ce12046de481b827e4272160c2c122e20a92243c471090e3c7a40cc3e507d63bb21b5d17106d5205615982c505962332409c0170ba1204677f83e71dd5203e07681aa901b098c174480b896223ca05bc015016d202665b83f51985201e13490cd04d50f7e1ef8c5d07ba31921efc3f507be339a10ac08104291e3680a878d203e13c23fdc9810ff625d20cec99d03390c2e185890f1351028618280a084cf099c0f282ee900b010c8974803812a0264015480187ae33623fbc7f711551ffe09384608ffb469445842f785ee28b23fdc3111211187631a861c8ff30424085802a8fef22dc188889a81a7074c04e80d28feb26cc188891086170c2c18489168ebb1d7419e47f386a20b0a1d2c3ab074a3b8a3f8c1790d411fbe10c8c9c8a1f3b6c71e82231aa1080601d850f040112a63db8925061e24b20a3c14709511fb618089248fd72f1c5cd821716a91fa617a830d12451f9e6a48e3504323a4a3f2c4e112911f8e04e81dd870e0632087c1dd021d1f862598a7e86a30d4416b47dd9d2a352c10c8e368fb70d2c0d547d18fa2325235fc1830d7e0cf22afc55f151e253a3ecc4cb12c91f463e88ca68faf3a4c71a821b1dbd08be1178e0a8fab1f54641821f19111f5610d822519391e6e0ee91908d7f0a743cd452f8d7e14bc10e82231c4118be690862f1ab11f4e1d68a7c8fa3085c66947bd875a1ef21c9c3931d6d1f3e74d82171dbd1ef60278d6a841f153410747b98f721ef449983031285188678686211cd11f361138d2a8f97315c643822719851f261118d548f8f08941138d488f8b089c77647bfa0fa1efc1108f168f7f345410d8d3282cb3bec0b28e3c8f7b0bd4187893886a70d4c528830314e11ee618683190602295a3dbc30706260c544a147b58b320a9a3d9c5bd02551ec609987af826a31aa3c3c5430d711e163c387848f5b0b6c135851520a5099e1278267016d1eae293852b21f239ba3d4c5eb05dd1e9e23e8dfa8c1b15145f68f9306ea18342e8453d8b7a14f23d2c63b0c5a17422f5c5e70bd51d663ac8cc28f3b09542b34461812a11822f6c54d0f3902a62f6915a80ef01dc054414f829e06ac07482ee8f3f14642b3479d85c2083a3cdc2ef067109468bf825112011e5e04f839a831b074c0c647938b8606ca3c8c33900920cca142ce431c4a0a146c2478f8caa0d92243c48709e11e36278848b20291e2e2a085e7049d1e26454824e8bd717ac127470b8e1631fc0998cf28f0f3424628813318c103ae0758ffe8f0b342462b47839bbe379a3c0cd051a160f74683477f8efe121c2448eee8eff3bac2458f008efb12146e0447d8902120c23e8f268b87170c127477384261454138476d91161db22a5c54b03651db6220888e8ed71a6c15441718a9e3fd434d81708ed3151412747678c1218340d947658eca33241cf8cc68ecb0e9c1d68f048ec30c644714759875a3bb2382c7050def04d437b4755996a3b5c1d18ed88e93315c6a583a31a991d1e024919c893b017424e4745845605ba39fc2550ace012438c45dd92820c0452a456b8ad617741274739821202da39ac86f060621f2390c86d059221ea38dc5e30da11c6636985668e1704d40978df48e0b31c40998cce8def04bc6e746e3996a258c76d46e1994604bc6d046d18b6a195430c466f8cde1b4449d466f861e0c344a745078cde141c57446dd9dc20a646da46d386ea0aaa368c31914d51b3e48682d88d4b0a4472646a181a2033c0d5468d856a185a345c33d22da0aa2344c049055519d62218674806f) (ReplayFast.packedGroup 6 0x1c4463e46bd881618542b6440d8c2a10142b6409180e21af433f874316de0244182840c8c571e241cd402b802a1954015452d8c5614b24a3c5e322e51ffe15e82448427084c1068549069e0aaa216c0150ffe3d2a129c1b5085907d60fa825291c70d7c0ec446b88d61204471446b9ca211ac6c44945828240723d9c3650f65250e2bd8244928330d4534480b901629fa3e2ce370f8a352a44ac54711291b762cb86dc879f146401183ce927f02e43df493b873e3aca49cccff1a16086c67e48138caa1b0c2b18812926f14a42958eee92672b844c84675906a1d4c1648675147924be1f48a74925b205c159881092530b2416589f290ab3ba47d88e3c8c3b18b430e40dd892e03723f7c4ef03250c6e4d8844910a901a623f811c806300c403441f5863607d46b347ed8aca0e621e5c3cb0fda088c3f74925934610d44d3491d813a038248ac54d042102de0e981910212042c05b412b825624744d54911922a2442491c44312a524562218914923f01ec83b491d887e26c2420c09d06dd20a6221881886df074c1b7412b8876110c4db40dd80ba04aa054c0dd015120668ca89a6892b12540754559887e23b229cd111135111b64bb89cf142a27f45018559141d02de0c380b702ed11a629c846d10810b3640c82cc83eb07d423445b78b6e180c12445398a7221021efc3df1051246e0278cb487230e4415647ab8f563f4248cc92712ee280c8138a128f1700543c549178afa20ba484c29312f62424812897485cf1d74173490f84821b3c38c490ba27e2f923b9c22919110a7e14f87a885c7005415a88248103020407482e30ee512a64a6843f12890c2e18584a891ef23dc4888309133d23f61cd85a491ef0c1c189893a8ff70fc402644a989521fea1d1c15f01b60e8c2ca45d585061752479c527173123c67e981e89063090405c42fb85f60a4a2f4c5290ee10fce1f9843f106113067cd8ff5042617a426048ef876a15b2217c9b5087e10ba475c0b90a5d23a610d8d4291cf086c74f48019002337a414ccdf19b20f8c62d44a9905212a2471c4671b15237e31a84c491b7133449f48d7808e2782390c721109507de25381f683d340340f44315862a2672105c64d232502fe05f820a840b0c8c102423b8a9208ea3b4c1e30ed105c60f1817084cf06bc133468f875a35aa23ec47d0d1d110643c844090b3418426e8bec8a131d2c28443019fde17841e28c6c828b0c040a2420790b2081a46ac6c7233909861318260843b355c770821d1d391fb67948c8885f70c4c17982fb12651b7643c81b2862b0c1c17d831514ad1a962a18566868303948a8834104d114e623f8e6482a715140a9906088830b940d942978a72110421f885a85270bcc4fd87ed12e908ee11d876e85170a4c46a828b0d4a361a145c28b0512364a149c6dd0526390c14b8d848f171e2c17648d5851a0a1c1478dd491a7331465b84731979233662d8c5f08e6319a43fd0b7234513ce43f84f31429232e06083470d7108564818214919337cc79e84771e6122de2de915c90ff110c222886889db13b4058484d890a06623c9c107073e0eb456940e381c6064a080c2d90f2501a60808068905b2134224892a842b20b421f8f48828f042c0a3411383223fdc10a40e38226038c0c8476d82ee15920f4c1e9087e293a21bc76d086d130e54b84351515030606084c2905b240c43f8a828d8f18b436345d5957214a40f790d706ad166607483b88a2718ac2ea44f38892218a236ce6108e639aa232c4f316b105fe1b68527206905de0bf817703550ed615a861a8683166485b4197832e11941a0848507690d06232846d1e49065e1a081971e4e119c79b426184c2144a02bcf6d00ad1f6e3ed826c876b11bc78c42e58a9a0b941da83b88c3320b4254402b856a1862005c09f0356002c060802a913b136c61a44bf80fe12fa413c1071f62191240acf470127004c04947f5817241323b0c761104e22723b0c30d0ec105160ff81448cdf19bc3fa477f8eb245a4113877f1a95032600d80c901d10ace159881511b20b1c51948b3861e42d2458ca71148a0b2447b48a393420b244c445f7a2ee3c0c2fb8efe90fb29ac47782c91481209e18788a28fab261c45647d180c6209a093c7d50fa1017e093805e8f6b1ed42aa487788b212da3bfc3ad18ad031663d848b19e9017e062805e8efb1dfc6db877d1b8920264048c568e6b036c1d6815e87d70fac1f283e71e7514061128a7485eb1cd4187887d05ea21da1a9c3532289037e28080df1b79211e01a8041190d1f5e7038eec8b5b16b442387d6904f209c471830311a922be662829918dd22ae455828f04f63212455ccb304ee325a454cebf1c6e0a0c7774555854e447415641bd8aaa3c1a0dcc1bd03710ae615c8396914f3ba453a8e3c893b3b5c53a8e34885b1274216486583c61f2434d886491373e445bd48979c36347c1108e62847b15848a9420b841608f244ac57d03651f3e45788b48b871f3c6db84831ddd0b0e2e182c2912311641cb488f8af6223a439c5bd07350e4e4398393044a086c751487390e639a2447c0c70479223687d8410904f0c3c17a88d68acb003c8f142bf8b860afa1ddcd270aca388a1b0c5450cb20d8441383bb0771211e10f82251c211f3e23f84811b891f262a4854d0491117e22f90fe8c1b078c30647c7830e))) (q (q (ReplayFast.packedGroup 6 0x8ea06ec54503c61854303860b01ba41840a982650201037625b90f10a8a084401080110c2a054c05c810f094e0d5c6508f6302260964411826d032a24348df80dd097e075c1458919069e19942218202869f110c51341138c1615140f1863b069d043e2a281e303a6044c878824121521edc10890610ede44c40d5801100323fec19490731fee1b34278825b0932043a089c24103a61514854838f022615b42a290331fa90e3e85481d30a8a078c2b686ed21e241843b7801100320c947ea848f0a350d5e7c9854503c6159c12785910482054a1a9c3c91f7a0b640b7419f8c92067a1a7c2b50f110d364758410862b110c4074293898610c42218aac84fb211422488ec83ef136453341a990c6021c49340d580aa2322028cd93052609f46fb81a91bfa01446f080d51902366c6e28679009e04d437f849f082e161c13b84f903ee37a407f8064852709f46fb80511bc20ebc64040d584fa37dc18a8c811b3603546e2427d968a01446f0827d035237f41498d9307ee343410d8da700f621e41128dd5021a118a18ac0511bc201046c94293835237f40288de107ce09f414941a980a2378413e8d93190237140d48315222e3ec437a8273051609dc7b58065069a34340ed8d9a869b01446f086bd1bf60d242018de9069a3fbc16d8da709fa03c46f8434d80a237848c387771b4e13f46f843498ada0f245648b3d014d0c560288de107a20fa41e983e50ada34346f48dfb056313b405341a99b2632040288de104fa032c0d48a7d1b3506a60288de104fa0f441f483d307ca15b46868de91bf6033c0d480b10c2a35bc1218241123e1974145846c80a332040288df7062a37f46e281351b2632040288df7076222b41138d0d1f120ac218ac0511bee0df420282b18a0637ea028cc8106fa0ac41fe8d0d019a0fe46fd83fb1bfa2d140288de323ea107c23183c307a2364c32382270d4600046d381670b2e3752158c0511bc647d420c837d07a232045a28de91962343401780cd1b260c546d382b103c647d42e485cf21b609542b3882f01b20b8a18acb7b1efa196a06cc4230852190404687790032189a028c37d07a2320402883a7062a37a406c8cb11a190c56640837d07fa343406683fb1bfa0e9c0288c7d0ce21aac8508d92856345d46fe40d980e600bc06680d91c710a4e53a8d9284fb0eb464041b784ee01920d8c0cd07621dc20a3c0cd22b1047650782cb11c903667b5870100a2106c06c838e820f173c1da88da80c30bd442e4009828e0614030800921f602143228107124240ec13989d10d621bf408e91ab0c860d341a483d1080214c40b78675121504760a381851942477a073c0e721c901860a3818521f6041c004811d00c211cc4908bef010a43ec3228009028e061403082950a160a9c0d84061810a1914285806517f209f403041b186960d24149406197f2019403082a717ca0ac43ab411d810a43ec322808521f6142c0838009036201945fc827d228604720d8c08521f6142c08381b117620a54563811c836343ec083828303320f4487d81070082051c0c28af10d5e1d2c8848356828f22f487d8107010a191428580610c72190c0d8834f0692032c18a8553036e0bc40c18aaf0b4e46e40b784c504e60d4c0a380a315bd0d4e1a98826836f002487d80850a1618e432186310c3606dc2b683d1013a100c413816f06a71fb43c94315a1ea032c04290fb0c8a142c083800900c218e431881b10692185c35f81b7062a028c5714315810a43ec3228107008214ac004850b036243d431c83490d7e06dc0f686b10dfa032c1a5831508ca02741f3835288cb1ee44148fe2862b01843de8acc836f0d2c1a4831508c900262e685f7001206dc31f80430d922e5425090fb11fa06e22fbc00921ea01840428273054643ec08386450082274435886770ffa1fac4a58ac5042e2b322d3d0f503620d240c1875c88d717dc7708edd0be63b7a181c4b901e106762d388ac80b30c5402c85ef033a0c0c18789fa849b11ac126491b88d60a3413b8dad08ce36ba11dc4250476109a46dc5cf0b921e7242cc2390af91f4e6498e7c8d6f246c73d467d998a0a0c655457183ae1d720a3d1bb09be15c439788da821f051c087467b8cf6089c1128d2c8cf73a1c1118d308cb700e410c8b88867709cc19d828a83e312cc81781f0833f15cc2ab819e8ad7093c15e80be889b19642264509856a1e3a048c525043200e414380910d5a07ba1b3c5410ad5045e7c582910a121bea03ec8590489019603e80cb00ca045c7198e791966076c6a383ad0a56013c03280a3229a09cc1e883e5163a3b4a0edc3e9019a1f4a08bd0fb1d9901f673c8cb3009e38cc0328bc3022e3b3429583ad00fa45347d880cd04e6351c35b827e822f43ec032407d87ca0f4c1f48ed31d9e01f46a340659b6639e471981db1d9e32cc02780651d9a0d9c08b8d47019a0f6401e822704323b545ce8e9086cf3b3c1b38cb11a8d0d9e1e88e79009e38cc5e180cd007a089c10c8ed51d22078c2a28bed0da60e0443c41db9966076c1e88db31c6601947668f4307f60fe46a38ed51da6033429282272315076e659806506fa3b32032ce79009e38cc6d9852b075a4354762403d86ce00f40ed807302da19ec33e86830cb619c4358806492970ebc06a4815837e205235bc183037e1ada388c0cd0de6) (ReplayFast.packedGroup 6 0x420405541fd802e18141244193802e18142d78193029609220c9c0170c0a092400b832f048a18ec00b81810c260ca419785af0b6a026404a809d019e3da431c82c10de62cbc496414b845a07f415e41498022052206ac239234d005e00b90710bc6035403d88790491035600b90730b6a41c42f180d51e9a1b3443c878e81ab005c0a5913d01aa19542da85af128e00542174017802a16bc2da90a5002e084c0c983cd085f1ffc2db43cd802e0dbc109c5c7002e429432a8fc1002a16d436682130a5e154430e8ecb079a034c2ed43cd8b6a1b3432a83cd0d7210ba2a8c017002a171c2da86cd042614bc32a84ef0c0606cc1aa842e802f1b4c85286551f82005436e8095013a005432a85c7079a005c2ef85510de70d540f446dd8b5e19542e38245002e0af42ef85470aa11b4e31490528d93178c7c746bf8caa1a3228dc51b088a0c6a35dc5630ae90d9e1b384628d6f1fa43f28a9286ff0dfc12746ad8ac6093a355cf8d0a320a7a350c18301c10c0605e8301210115362a684628d1f15b41e485b506621552344ccc307de315a2d5cd1507de3902166ccb714ea321a13bd0b304890936166824d123609dc2d58db08cef090433b42c58d12234416288c68d130b2c16489f48cef27ac22189e48bfb0bf440d446f8cf6343a0f5c525206e07aa02ac46f00aa37b40284221927208841138d80850b0a142fe8051050201922fec2830bf912662928498887310e414c8d9d0432340224cc5211c8511be02a88c900a211bc6f5400980121262129c00904a509c600482708ce3002449e466b8012236a083c009020d12fe00484be8c570024315465f80122472323c0090db910b6004842c837f00240df40b7801202da322c0090f35190e004890e81030024040449580121252320c009122d16de00485b688830024220463f80121db20bbc00902ed1666004859880170024005425d8012097231cc00910910d3e004834e8c630024432462980121f221e6c009079903a600480e88c2f00243ce430180120c02075c00901d517de004878c8bd3002434445478012151a2d9c0091045152e004854a8b4f00243b3438380120e0a2c4c0090f11161e00487f08af300243cb4077801201da2bac0090da515ae00487188a93002439f454580121a8204fc009013d0956004825484b3002412c448f8012123a231c00908c51176004845c877300241dc438980120e221c2c00907090dfe004837e85ab002416a42ab80120aaa124c0090491078600481e0836700240d941ab801206aa2a0c883135e021c4a44539801205cc3fc817b013d142e00481e30f92172c127837f04723d6223ec47d09a2136c2708ab289a70a3c02840c980121e0c01080c888f326c4043894c85ef1ee448882f70a7111c600485cf112911562bc880c88a316cc1274447918a0b144674417925217c21d4c3f115cd0e8623f848100a10a7e00485cb0b8e095400b879c84770a7c19c41bd837a08ec1d483a1198d08ee78283af199106c685980b90475000e20b8dc71962340c6388d870a16374c85086b10d06142c6e986f31b3e361c1138fa3000a149401c815d1b960fbc066800317161aa438984171b8e06c43b88dcf074e372480885812266105c6e3839b0c4e12346e6845108aa134c1be83f91ba1105e6388d870a8a373c1d7850b1ba6148c1b98db50dee15046cb804f088e105c2ba827708f211c41ee8dab1ba203fc6e54545875a15147d885cd0515151628583e71ba515062858dd307ce1c7228dc31b0886216a285c5411b8e146c1e8850a8a3731c41d6851b1b2d15062a085cd1b9e436c2818dd08a83361c028852918e2365c02787171a06150414591e68a8331c42a085cd0a8915062a08c710a8b0ec46e745418012005486d81068a37361c2958c71009e3ec42ba8db50516173437b450b87a63ef46e5428991ee25dc501830d124d0a1e14382891c9a089c7894289844608a473742879a4e35fc1128d5c821f00240874275850e09d41448d82889f113c35741038b121e82004c10319620022223c52519d902261fc808887eb14ac01d81eb07ee0fd43568743088e1a8a27fc20309e3110c15944ed809e032c34740098012040a223c3f5088e3e62262c493072d040e7e388bc801302140048102804f009c00d81090a3511c61268661044a20fa10fc21f0cbd062e66883f9199503560ea818a80ab035402a848908e23cd21b6c8f306d9087e10f822511cd087e70a821f1c89130e6a783df025e1e02250cc530ee6325224fca3f034a2962129c0b908ba083c8d382530365126604a8173054a1a82236c8bf117207fc452439d996a38d435b85e91dc1071635d839d038a2e22044cf690022004c044446580f63ea20a9c71502a5008e011856a88c3152442c441b806a252a1a5c4d31289053e1a5814e84bb18a412e42b780120ada1e1c9152095044e26c811284a718ec129438f8a8a40ca05fc579017d0d860bd800909fd0d5e0048814869f15041b0426183ca0982180c1d308c10b96274830084bb18d417240e180120382108c7610fed015e02b8bbc83af345453a8d4a83530efc0b741538b7e0972089c1cd096619aa087c4bf042104060d4897681b315142b38b9d01b2078c40940d98482036206ed1871e7d03662a2856720c2178c05c854521e203741ab81e3104a118c2e4891701b2)) (q (ReplayFast.packedGroup 6 0x185400a88130c0e03ec231894303b5068622184450e4103ee0468615002a183c26480d903420cc412c84a704a6158c20583750b6604441c3828b1ff203ec484425384b2181c12942598c16183c3d286150c0e03640d0808d002a204c1b285d10b7613fc43f8554843b04bc23640fb82220bec80988c1000503de088800101f603da0efc11111820002046c60f0c2a0234000801503b60874361840b09de09640ef823585160ab4279421d86a608520edc615002a07a444085630c85023630a801503b61b0c2b18259011a15ec3218880811b185400a81db0ac6093c2c086c304b213bc20584e90c1e436c0468ca102221bb41398049046a0c7418d821d0fce1f7469d877a83b7181c0ed8253a332118a0edc60b011a183c01485d3037102360ed860f0c2a436c8cc83ff081613bc046800108860ab412841df8ade154c06c81a100920e1c46082511ff20bcc386408d811a0124088408d9942159404687550e92146c1118912811b0e64211808d0a361f741d683ca83b7436c3038615002a096423185750b7a00a42a182b9074905968c68111000103be32b832304a503362ac88e4807b0fa40ef4029997e00f4658803d1c7a3ba429583ad02ca39fc0668efb005203ba066cee9075a00f4517882122b21c9c06586f51ed6033444041659dd20eb401e81651df628bc41088a682cb3ba41d683e7114d03be53e885501de089406582731db63efc090888a819b3bc420c842916f60aea01ece7f02ca38f46a881db1dd200f488f8efb0a4a0fbc3928e970172090428d403d9aa238f40ed8ee9019a013c0b28ef10f4e00f487d800082cb38f46a881650432143c3068e96857742a474b426fa21e19a211ac511157238da034c3af00d1088633e8c8682fb09cc1428fab04fd05d60ba817d035502a627580a8842f45fc088800283d7088449c8d910432369206bc0d72141071625f8440836f020c2608b8e82db0a3c0db40df8866091206ecda31b1e086c6fc408b9d023bfc71f8709198101f62f5846280df024c7bd850c80db08d4117400181ba36dc0008cb11a01000663780dd1b6e0334590807d1b860fbc0458dbb1b0a1494113846721421c940008d9507620e9c35486b11b3a1f7c6df8db90d961a0c0e18fa320221734037806d00a247d42e7866d083e0b5408c83851b520a1406f408b80fa370c6c2802f0a4a089c333407d80fa033406e8db7223e36ec1ec911f1b7601cc6c2802f1b2a013c63e86730cfe05b432d808b044636746da80d9173a2fb4172840d110a13446e0407d81ba36dc6c283b1074e36fc6dc90db1b8217341f691f500a214a43928d9d01b2447c214807c81bb31bc6c280dd1a02076c6ca40dd9b0a09bc6e18c6f06e6071406e8db5042e367403d887901b22e741c7840303d509be1f38c6f075a3614637837301ba14046da41eb8d7222020e2cd8518de0eb453a8c6f075a36141b983d107a60f946dd8dc10a861af451886d90cca0a2c77c410d80e214ac10c835881bb0c0c06e8d9d021a36dc01a826f1b8607ac10d86ff0d662ccc1f381c484df36dc13783d10ada3ef430a8dbb07b63702137cdb7006a14ac1bb86f501ba36740868a751f6209cc14284390d7a09bc2b6919907920d242d39155019e03442a282bb0fb509be6e08f6b1b6e100c6dd912109fa12e40788dbc81bb04346db8035060609bc6e18bed173a18541e880dd1f620b6c1424303875a36da137cdb703d60fdc37f8d010d660f9c137410d86063e4c08643039b3a36dc01a86ab1b86086c181410d9b2a36dc08681db1a0104366c28dc31b6e0104181821b1b3a01ec43c810d049109be6c28db714be3ec410d826f1b390c0e6c28a5f0d621bf41d681eb8a460ddc1e8837d07ce36da0e2cd85043601442948285038a19943be830301fe36ea0e2c0511b0a36dc10d8041050a091c29886ff0df21a143a183c70be6071468080511b0a36dc13781eb1b390c0e2d08665060614ca0f5c5370436010402685a103d509be145828504e6048616d905300f61eb428a80e304de455431c801302421514328454d864e1c6a1bfc5c70a8e0dfa288c03b006a010462940fd81fa0af445740fd990e3c5463440fb81f603f444f44d3862a26b2233c0cd0a4a2f743b886b1000a44d21e7c11b21710cc626983cf066216fc09287150d02119c16b4331879e0cc485284fe879f0f3c00b8655214a144401585d107921da42df90710d1e13fa288c0170caa172401582550ad1134e1e782148923281c46e82c7146d0f3e1e784910ab61b0c15590a70af62202248c3cf0ac6124482a8642892342940f2801502860cc410181e5028613c21e7c4ef002e19542f28491013a415426983cf0825134e27780170d7d12462ad86be88cf161c0908802885f248c25440fd81f203f446143cd879a401c66d848119d503ee07c80fb124d0f366398c7b08ce31e21c4c54d049d078605e80bb03c10dee6328c53044a3162160c6af0a22198a02cc30b216e016215ec28d09a508de293837a842703541c4802101c603a20fecf97078d052e6608d531dfe1d8c74c41498372110c48240e3846e0832055d0b11101005e00b86010492005c30880150c1e16bc2da814b06aa429c0e99199013a1fbc86380e3029205340238490802f005c2d781fd0296064c30990a703a602ac10990fb03b9084e20a88f08157) (ReplayFast.packedGroup 6 0x14c4db808f0662272c03a89c31222023c19889cb116a0b2c4bf82c9132202844cd82f90272271c255901281430c940f9408f80a626dc0e1828480eb138c4e140538272271c45a84ad0236040c32c81c71222014c4e5807513360c8c04784c909d2270c4e48141097a406439687290e3e1c8c071408f8bc6244445a8139138e186c2da85af1386023c088815708b641a44e4407580a6272c0e389110206196409c89c7116a12b408d813f014202b44bf832d0b6a01d44e184bd139213a439d40ad838e244409f8343020604e44e388b5039a046c17e8243047e216c4b789c3015a136c34f8fe68143071c48888b5014225fc0f889c28143071c488813f0686014c4e581030cb204e44e388b5095a073408d8f391e5a0cb42da885b034601d42828f830e5a1ca4057871f0e4626f48218315139101d626484d10c3617844e44053838e24440818139138e22d425681cd07a2192c0e484e10e521cac36d86970eb6047c09f85fd060a175c86084bb0142014c83180750eea16142d48a4d1f31047e09c89c7116a12b40e4872d0e3e192c32c899b05f625fc18f81a50bb2264442d8345023e112c11f8139138e22d4256811b12de02b485f89c90fea197217dc2fb1169071e081832b12fe22d40e382fb1395071e8528103866e269c45a810305e2071c142833105960b244e5897f13220be40f9899a838f040c1788337038e272417f8655002e40a2081c9a70ca622d40e68f4f0dde1cc408189c920fe270a081c9a70272271c45a84ad2026132419b86530236040c17fc2ff1395040e19890570206081c07987e2866f24440cb84db1385065e4d38139138e22d42569013032e0a1218ac0e313850c1e21e89b0827304e445a42ff89b2270a0e1c4d7138504e609c851b038626c20e3c4cb1385070e18a9055025504e648882ff139604e44d381c313220b24270828483870bfc4e589110272269c82486e90eb61b9c36d86ef0d3220644e181c723020cf410b41399386244417f89cb09c2070c08984b301f21cb439586910d2e145c4cd813912fe0bee17d89b08273244407c81c3034a0c7c4c8811902721f6442d806313610bfe48882ff12fe0c1c4d38309865a3ce40ed82f2860f25fc4e184b3113a408c164899b2302264217fc2ff058e11644c842ff84e605920e3c9111396139c4d3864d1032071c4cd83390bae145c17f90c10bf603cc85e897e850b30d44e184b31169065e4d3819712fe177440c8285076e24ca142c1ad116a0b2419b899082530d7c1224121850a0484147812880a301440978cfa81c70d2c31180e283733ec410f419382da064c1dd827b0b8106be2c981b90436089c69f419786120c1c4884055832e43ec02a402582da0092071c4ab079d009e009802680f7004403d407f80fe038a040c1af01010c062a5824e83671ecc0d942d38a7e0d3a08bc48b022d02de05b913c8103068c040427980fa1ed4231412984f60a446c1412180a2019413c828481d71ae431a9046813f08541ba81e90a0613241bd814d070203ac215809f165e20ac40f84e3102d027e0e9809f06020e6a075c4c90a060dd410a837b070205340e982d303d219c431a90f7208e42bc07590f308ae12dc1f58ce306ed03ae0e981e9017a19c4264849501d610b409481e9024242021c0c14d03d219c40e980bd1ea20cc4857842b0c5a0e0424a8028870314742c683c90d190dee1bd84df087612a21bdc42f1ab6136c41b4377950a136453f437586ea10ec221870686eb0dd454084cb14fd0dd621f84cd1529064e312816d0326349a1b2c8e5088623d2098c13100010d4e0af87bf025e07aa1a6c37b0942089c1118cd286930e042cb407b804201ec286430385220a3c6c8423d8be2105c22341b99afa086475c41b783b206aa0c9c27b1a2500b60c4802d1ebd06262888ab9191600bc68c41818caa1b0c0d9400d8222005c0064179916e06e2090c189030205e40c982d30241064e1218214824306240c08179030628bc11e8421013e15e41cc85f7093606dc0908193111e09145978300832712bc0c98661102229fa11ec189030628bc2d28121095e064c01485031dfd064e8b5870b205904860c9823c808b00a466182250de232d4090834918de011465b808d09020662022c0450606140c66043498de2330c1128cb5050301ec7df865f10090486139812119560a0418ecf610001023665b808d07ca3302046c3d1196e02341f38cc2863718c42e84303880e1192046c08d0ad90bee17d82430a350bee17d82cb0886269a17dc4b50886269c7dd89c285e716d4015404b8096200a172c44f0cd109de13b90ce857708fc1a6405ba2ae189c02d863e84ef1bfc33c841a84a7184413b81db8cae156c0d3829f0ab623bc36386ba838314642b441a780be03ec10a405f80be185400a84b71025017e22c805e828b1774221893480bf13bc202840b07fe13a42b180fb011a185400a86070c1e076c80081c10346069c409823f002a13242a984a708c612dc12786cf0ade017c213862704a608fc0a2825991da1114425414584b20b1c0a281ff952211144494145828a221c434885b10c21ad406a88751a7607fc8e24145828a24444a6892b00c61ad406a83ca828b146c04384f3088a1ad454a8a59028a279a12cc991147e24c4525886d00c6021c46642538c9e14147d2857e83b7)))) (q (q (ReplayFast.packedGroup 6 0x3e4c11d419b94ee292416488fe826f04dc4408215080a0fec2b190fb0ab6055c32a801b031e10a47af80650026091443b84dd065a09a209bc55b022e22042b684050c42066c8ce81370c5e1ae484782b9036a03c433581ba831b315c64d8219190d045e87d8065801a0aa403284f3001a0df41fd90db0e2e0aa403280d9070e077431e816f1fa615c446a4065a1f600ee0068120806b389401a80d91c1e3214006803b1c521c5c1c390db21f6090c1208d83055204840c682e7043900ee01a8c851c02003403280cb0a4e0eb41039158806b321401a866b1c5a389409a83b104f900d600680350a8601942f7855b145e447c7de8d131c520f4402f803b0a4e38bc11b84850df61d2c2d18581049d00d601a82a704fe13ca01ace2b00ca185471783d5022e0df45ce8437120638a46428e0f0832149c242889b0069045e30a8e2f00ca389408b84091a260cc487d8e251b063f3c0ff81631059045e71586151c5e0f547128e29081e0cc42f78e25022e03846c14207840e344c1f483d91c52447c715420787a21c5c714856d07ca0f4c7178e2b01f60ac20ffc12104ea184471341fb8a520b920fac843057a1992062c0c519c231cc2418cdc818b0e8406241ef80763232095cd5f0256298c1b287e103c3027c809412b85ae357c0f0877f02550786537836505921a042218a42806b00d41bc41c98b921902060c6550181071e38a8508836710742ab87fc834f12cc4a0419da2d6155c43e415f9cb607ec7054021801a1eaa00cc019004206ca098c38d03ea089c234406d845e01b411840d78486035a08dc52503dd040644791b0819b188413640ad881603ec2b640ab855a0aa418f90fe80d71f64035800d0469025e27c80d680d7025c19580e1001a025c15380e5015600ac0068097054e039405587d9065601ac056821500d60aea056c2071f0a0a5a055c7d903b60b4c2b340978d3a0442035d0fb001a1f6411a40639c5a09ec735400d8b8e172c0ab806b00c600342d882a3002a093c2a3886f03d2197c446400d80c6090403585c70b961d7c006811103c20c040e990810132123a031c063038e2202031c09700d603340ab85cd00c6146c0988100812f156c03581570d3618a404b832b02be146a04bc55b0d3601ac15182a10c523ddc055406b819a171c2e585cd00d6078c18d862908c2018c0a6869b033a090c056406b819a1734175815700d61c2c29285c70b96069c06582430392086c269805302560f443518785012e026c1b5811b09e208ac1bf816e83931ec437041a7819a17340ab806b0e160bac0d3851b09e6086c14687af1b41069e2e585c70ab61a6c2a385b5019a055c2e682151102146c0d3822b06a609141248cb1065611ec8e6415f85460384297413182621a741ab852e82633d843df813502bd04061c98f610e9d01ae2e6813080c7156c314824f0b22163c28585cd0b96171c18d880d047203340ab8245017221e406a80d7002201ac36685f91ebe0bac26187850cc209341e68101044e018a0cec5c70b96173418d84610a164202056c33d0616044405640cd8b8e07cc1218241106a03343d188ed11c2014c0a6843b120e0d941ad90550dde228439881c90962009a066c4430f32033445d88d9029a41542b981d1033a19bc39741f384b2110c13e41c7848a069e2e385cb0b9a223c2bd831a829b0d541554131808a04c4014404582ae173402287fd0051011664380450f9503ce70c880081af035c0138443110503ae2df88770ba1035e2248026818316d42f1832701ae1b4205ac4b70051009e0ff8a91004e10ec0cb40a9822209440004027848629e433b8053038e069c01383311ff6415c7dc8a610a3e2a9a013c1a703a602740e3814d09d6064426a867700a6240453c81cb107a2ad410586e70d8a02a453083352012009c0858aa701820efc07540a98dce1b1437786e50dd61b540e9809d029a13ac0c882f109aa03cc33b822d12021a4c05490171f363fbc5138247154e092c1d982cb05361ccc05a821915220e9c1cf8c5a834f014c4808a790396257c0f98ab504161bbc39881a7039107ce53c805312be0c340e3890103e62a9c2188a9083e713a40d490170f22012410b41a7834e24020e3c05314f2240455881f312be0c3426881c683e72ac40298a79120207cc548825514c23fec3498ab5144e12d4267886684ab42b433b41f380a629e448084c909de2ad418781c7834e404a0e1c3bf23dd069e25a8a9081af069c30d406380c6035a0dbcfef208e0cca0d2c75307160c441494017a14a005c32a8881042a13bc36490b0832f29fc2218a9e82af055c2e385cb0c2d055e3088015053d051e8cc836682830ff4212408789ce021c8c441398b42424208fc5bb0b39046e3e087bb05921e52081c3e9028d038e2228443109502be1dd822711d102b638286e2811f0664643401da3d20aa200dc0150769003e00e800f065e0ca4858400f8ab6007404786c310e616ec007801b1f7a232a047c55b0caa00742e885a722ae12dc21184930ef2238c0d5845923650076448801d0caa023c8fa84c50b92455c1cb839904aa190412791b1056a08b42ce8b95034e201c171848706460ca416e8677036d023e32a85d3072d01d628980fb0a59014e02989b700ea270c272815b011e065a03ac075134e023e02989b704860c1c42d40759222) (q (ReplayFast.packedGroup 6 0x9cc18e4067804e1d4c4f1870c8097022c065804b190e390c29391591c05012e4238071011600d40658fb1222e09cc37f8f6101a2033c33c812101fa019c0f280e9009603da038c08b010e00d401080d9002a3b5c71a80711f6209cc145827f008606fc1098340812300d40108091145e02dc8df80770cd6172412085630c81024604380350042154c0138a2f237e1d4c386824113c5022e0ab8020810f00d401082f100e2009c056855302ae28bc46a824102de1d4c41a89e3046501c600a80ad016e055c0834035804203641c3803505e2001403880b700ee19ac07d8ff9218e0512038c2f1070e0a2436b81d301f6064201ac241070e0b5c010855300e2009c01a86710ea620d44f1808a80e3036411587dd075a063201ad1b9048200842a98027006a267c319896c806b008406c808701961f740c6803514fa34ac01080d9031a1f740868e70806b03dc68a802101b21f7401a818d070e0c9c3cf81dd1c86149c08140358312008406c80cb06660ce413985ef0c2203ec7d88e431c7e3454708848500e208041b685b90b0a0a7401a40878fce1272010c0870196024406980211dda38dc65b87d70482003411290dd1cfa3b5c16d88a90e110086043809101a600841188113019e03e2089c6f109da082207cc00d0482078c43d90dd123e01f40f48029013a03842e18a8681a702dc07c83ad01a61bc207cc0b70fae034e12081e310f601f486e409180a6110c166809114ea39042768e028123032c71b80210fa5021e00687ab010e034c02984430121034e3e287cb09da1f3470140c199820eb477540bb83c229ba05bc0290756091a05ac3f30e7a0b2c53640a1986a077a04fc1490169024616681d708ce040a045c1cb0e5d021e3ac8236808301042f9848503f900e62ab80268007000c64440378b362baa001c037198e00e466983e7000632d201cc037198e32d401c800307a628bc6654003810e00dc663828f03323ec423f848508e6122c3b28ccf19a2333402d8002807300dc6638c5907d2003401c8cd5079645bc53a804d00060eac3b2848508e6333c668805b199900e665a800d173a2fb466a805f051e21346684037996200dc6698137196a001416b8681048613fa01bc00d19aa00dc658903d18b2089c0068cd500060d7414c808b0d6100de6588c59044e0fbc2928553007243ec001835d05321ac40ae80370315022e2a9800318b20fbc12b8ccb006e33441fc837c806f0d3462c8163006e1224043c00d19a901ce78182831d8500be1dd80af0dbd009e01788ed00e6021c054802706122a5a013c02f11da01cc04380a9129a009c325813b20720c1408c849e810f1964013832b214a17e450a80b7152d01ce017802711da12cc0148b7714d2069c44e84d90996253404f8a97152a022c00b85c50bc2034c05d8470805f009c47684b301422534017809114d100be050894d11da00bc54b807314b2021c1848a14810f04fc01384db03e217f417e861f0d2a08fc36d89b120b6279a039c94d11da0c8c0608a1500e6085a017c65911da009c050894d01f2136c0e681130e561a5c28b8a59005e285418f85d9110e26c418c8086805f25344768027062e00bc1218479110d0286476802706622a5c0508659065617e450a80b7936204e452c40a1804e0cc454b84d911da12cc534916b0596404c50a82f901422962048d02700a5022e013894109b2132c04f8a9720ae2a52039c31300a500f61df88df035100be2739188800b0b5c1c3800501b200343408747002a15ac3c585150aa90016139812b000a00bc16b8387016e059a017c34d004200f41d68073005e3952039c2250446359201ec34d019600f4435867a807b0d340659149005e051c705402f869a08a423784ed1a31001609582d7070e02dc06582730456022c0028167004200bc8a48c8b18a600f40f78073190620c4647402f805e31944978cde805f062408d86b10dfa3f8c2928c5b07de05740488cd9048202e464f40058456032c139802f0066079c8de86b1000a013c00686fd055a05842338fe321f634ba0b0ce8d1a6214a41ac90fb1d1100be11582d7070e02dc065802f1c16003411d80212292051e8ac8e54805f0b5c1c380b7005e343c00684ed04763462017c12b04560b5c1c380b7019600bc0a3804f09da019c38882410ce619fc881816102cf003411d414787de032c0068e0d0a4217d40a391db1c1220c46ff41619c9e02e470a408b825608ac16b8387016e244406582730492059c0b0808b00020954017824b0b56390400684991c8617d40a391db049909566438cc30d123acc12b8cb704a332ec1fc903c849b38444188e3a8497119c8018e828493315c68a8d2b0e123552095c2d7019604ac0298243001a110c1ce86810fa904ae29782430482003405c82ad111a43ec095423580a608d43e782c91249091e01483b1196d08ee46b82ac8207380c0818e36833b06743ea423784623bb211ac435131504b6162812d14720b1c50442318196330c8ac8e8283830f04437414796fa0f8c29a906c80ef07040a34009808600241528076845f16fc0928459096e23f202bc0570b2908ae2218052843b24fc2094219802a210439c80d2842700241ab420b86a21a020aacfef0786083c0aa41f9855e07e207fc19701fe10420fec1fd0ea1081e16d821283ff0d2423141dd8c22) (ReplayFast.packedGroup 6 0x16741af80e903560564008807916a1006e05b805900be0244859810300ea195c00d800f016e016404890b300ea040c0a3803f214a158c05a85a70136048c1348111027d003e007806300b1003e0318621001e116c00684b70146018c007832b01ae13d402a40a380ea024403186a50851018e25b80630122004c19683270139018e05b805f01ea0b8a007c063016e02b405183c5018217242e78647001e051403a400f816e018c05680c10cd6158c006823f065a072400781c2818302dc03180a3018218843528150815b003403188d500d602b405182e317da150c84480de812b04e40484063816e13a431083ff012a052202cc66b0027004c08b800d00b219642e9814b0092150c03187a501870ae42d24059801a052c0248543016e018c2b087a502322fb400980df00ea445402c8429018604b41cc81bc829700342b080b70f4a04643104063801a158405b87a50232188400687a50092150c03186590ba605263e1809080c700340248543016e15843d2811917da004c03a9115085209fc2c5402580520094031414780be1372066c88f00e9004e00680b70f4a03040568bed00261a0422681b501bd004e05b80c10c4203340ca915100263d7c04b4145911e0242010c449004104fe7e7813b824202ea09cc567233a1e1a00ec445003903d62d780f4826f11ac14585ad077a061404741358172055201ec449007900260048454800b00140f9412d800a04da04bc005012d005e002801681c70014071412b800a1502094c00908a104760028128801f0014007411b801209e208cc0090301044e0048178821f00148c1410d8012063a083c005034101f6004807c80df001403740df800a037a081c00504a503ee00281da81f300241c440f580121ab2078c0090d7d0366002851a8193001406440d3801214e2030c00500c1034600291b4819f00242f540cb801218aa060c009102502f600482be8177001427940b7800a085205ac00908e9024e00280928017002400540b180121622056c0090ad502a600282f4814f00148a340a5800a1a9a051c00908f5028600291de813f00241b8409d800a42c204dc009068d026600290e2812b002416c4091800a2202047c005201d022e00482b4810f00140524077800a029a03ac005048901c600281d880cf00144294065800a2142029c00510e10126004824e807b00144414035800a2222019c00511090086002885e803b00144274015800a2262004c55b000b002421f80048013001421d8026800b0084121801509fe00541218009004219d482a800503ca003400e40058486005401086750012001431d85bb006605ba002c241000a090c00a80210cea00d414e800920aa02f42f48065067200f43d481a30c8a0e1a01ec0b9123e223201ac00920aa090c00285e9067200d428a82630ed500d643780338782093a00ac0090b7e1c543f9400984860d9400282f1017612cc4054005800a00540198197000a005401980210012090c1b288a3066222c44598a6e802b002401080050662090c11e820302d241542758435099208d4248812d0336074418785571166114c47d4009802a082c004800503a6090c00a8021016a16fc05e9081024a073c4014009800a0054019800906de026404a81528013074c08581090a76025400440338432042c4204005806600141218021006a20e42df80150556053436380fb005500d60028049038e00ce00280210486005427f85b505e6195403a8548800b090c0108033000600d401e806509fe019c0ce83ad0886014c00280bd048232c448f821e80cf001413980030196392c7438cb101463c2201ec03d006a00cc0018243002a00840338365026a02ea033c35121b2070416140658d4a46740b7403d8042090c2df8015007a1fcc08e8a6e807b00f41be822e807b16fc00a87f2806b00d400a85bf0fe607a201ac2430cea0082019c243034a090c17b80150bd6090c18582f7007a0084019803502de084400a88310cba0ba4176825b070e02c412783c1114613dc07a833e807b14541318241225500d600a8635083e15dc2bd912b04c621ba019c24305ee0c2c00a80330362179c419403384860692010c021006600d401e837c80970a640fd403d8482012c01e840507f2019426987bf0bda118423140658992129c04f8741070e090c840816f237e028431a85770f22442c24990fb098e20ec16882630f5100f63a083870486019488f80b9043a134c840803d0782059434d86bf067211f4167814a80cb1d041c382d705e2090c5a88413008e3d5c2a9863700ca03c425291f502de15bc3a381df0e1a02a2025c741013e0e1c16b82f1048206ec025840d223e18dc87d80f100c9012e01487fd013e0b5c0dd84a30e820e1c121821d0f961efc1fc83b1009603dc0e9867109d63f84087404b804e00a404f853d03661d14033403599620082019c021196200841be8243070e001401983bd01b210143f390c70c323fe40a2403389a642040b24021848601c40108033016e19ac304803500ee026c2b180d90b920e0c04e833304ce02b451781b70bde02448ab80c1011603442a28357029e0b74000877d02fa1c0c885858100960eb4047404b9c6e3bbc49b826e806701c40458087006a008406c8553009638dc65b8e951dde24dc0198241145e3b94033841916f61c3c35981ed0cd2))) (q (q (ReplayFast.packedGroup 6 0x5c01c800d0036003c00880bb009a0c94010805b000e31fc025845f19dd001e294800f00463664097800721a9008e013844910d5008602d800f002232547058e411b2239bc027812f006211dc22f8e628037003400b801900ea08b401a8039001e008464a8e0b1c8239bc011810b013e3d7c72a82771cd212dc246815f22ae05dc0ba801a8047003c01c8e410dae0acc72581430d020cd447c81b501be017a010c00d002e006401a8039001e008405d86d7004600bc09b828f1e2500be05d800f030623e43df828f005d008e0b680728043003400c8075001e042c0848f5f0042061c1928183004614347fa802d882a02da011c075001e08e42bd8063150d00860858f5f04e6006403a80270066006403a810b001a0a9c011800f005a00841de402382a6097c0114021801a0a9c00c8075005a0082019c00f047210fc0dc402d82163d7c0848273001a005c00c80750072003c286811b00f6029c06983d102263ec47914021801e19ec006800f069a14bc143804f04720974862846306c5006e0078e4b1cda0c3c0fb40198cb217e419580bb0d3a08fc0ea80170072003c00680110306006c01091a7041e083400c845c80371a74007832b0176005c01c86590bf200340088183047e0754849820701920abc22c85bf024a01b41cd841900ad00260078033001a002411f865900d6047400d80391e5a081405d8037005a011c049812101d609a201bc11d01de0242016c0bb004e155c00780210f7e02bc3bb8291051e00b40f5889721f6160c68b847302fd006e08e800f00363cb405d903b002100860c987be80370bc42648027006a008432485730afe1d343ad85ff006e0c7c00d80ba806f00d4013819f00a5006e2d080d680130034013800f001200ac02680390cde43ec76f8e4b1e263c24147843f1f61002603a800d0066009c0078037001243ec02280390caa006c2e885d3021a16ec05f9005014204c401e4045801243ec03a800d001e015432a801b0ba2174c08685bb017e4014050838d0256011202ad0fb01220334140805909f5002603a800d00121a2c0a24009801a016c03a800f0caa006c2a68009038e0b540388271018e024201bc03702860acc07b403780aa01d2008c0371c8200447814055903a0512019c00f001a03c401c803300d619bc35b8f10806700e401382f100aa08fc0108573006604d435b800f1cda33dc7458eff1e8206bc0278529008e435406e4033806a00e4013855f020a11240194055804e00e40078339067a09cc02a855f1cda33dc7458f41009e14a422486c080ab01547f740538892014a02dc2a90275015605b83bf0121011e0238f610d3a0d5a023c32b01c100fe24380d68077016c1908323063e024c05d86591e8e00fc067803b00aa0bbc02391c10ab90156285805480770c7c05d82dd007500fe43b805b063e0c8404980bb1e8e173401f8cb1032a01860fa80d680b71a74070800d009b0a2c15680ba808f003422640459aaa35fc6928d791aca319414780688083050487e90b30c5a03448228074807300e401ac0350892009a00ac445002900fe2e68120802b110c00a4037857a0c0c737402980c202a403282f900cd004614c80008007321c022804118ae00fc0018cb7025a00dc6628857198200a4661800101fa12240084041800632c465b403f800643ec65b4037808a000c65b8f89006e000c65b8047007e321c0968cc318ae095c128403f84e61cdc00e4037806e000c7c48cb6806f315c0008cc50052000c65b812d1986321c07e825719760fe40448cbd08ee065a014c003196e04b466183d70d123d0c65d40038006003c661400386e600dc01f8c57005233042918553190e1f2c03c8857090a05ac2ea83a90df232ac14a874300060f8416d8ff5197500de0148cc1190e00dc00182250ff60dcc0514037811a321c0148cc10502326c0208078805302342a98029006e32ec1ee805b008a321c4238cc50a621bfc3598faf00060a04378804c80b700a41b9808a806f00a404683731a6e022a014c0a506e6154c01b8809008a00a407f80950efe321c00e8ae6806f02342a981851a6e039c6438cbb04e60f740148ae7011e1bc2014c373008a026c0228cc508fe00a40468c57006e32ec08a805b197102961b9804511a500de1b985531012023464387cb00f2167c23f88d30052016c01b8cb9003a24ea04ac5530f960dcc2a98809059902361b98553012a1f2c643808d196e011407e809b033102560008c87196e011404a8cc48147011404dccb7198a234c245848500022484660409587ce45ba045c553101232dc64387cb009901e60228cc4807f315c64d8cb7007e321a031c02f035e121406d405f8092099405e401b80560cb402f801b00e9017e045846280570034007802a80830fc40204059801e3e1202ac33b024100fe10d83f4803b22ac11040118a4a3e741609040801f0044335800e8027110c00e400f801e06d4009400f801e128c008800f0b7a00342e88bed0ace0294080843280270254008c011001e02dc2b184590252004c30485e30f69004e32a80b7002601d42b1800f0162006e2bd80908027004419680fa802302dc02c801100ea0244045857b0231004605b80590ac601242d780b7001e016404885630036022c1ca86570196004c249805f083e2e8c21190a50092125c05a81470c36) (ReplayFast.packedGroup 4 0x2c0da915704e2166406a823f0746243403b8427080200fa005c23f000e016c00480ab012e172432c835f038a0cac000800f00160e4404987348017001c1af800b0356025c02d86590a2a0b542be84230949002e003805b001e0024195831f06be3cb432c82f1000204f40d680ed0d020ee404087a5094e1cd40428013003e0052004c0070176048400481ad0d0246ca004c00706be196405d8121040e000404c888f0012166c0304009800e0d7c32c80bb0242081c000800f00121f6c31c81ab089a00ec8ab83a2801301240da8681032a09b41358097021e15dc03e400780160064000800d00d6013400487a500ea010c072807b00de021c059850d000e16940208098801700640008cb100d6006c0068765009a00248ab804301c205ec0b980e500150066000800f0a5e0d341d8801906c5006e0158001001e01d40068019009a002409380430e6e09843e880288033003403585cf00ea002411c82d501f10046007873480130a9c13f80ba800f05ec1b0805d056d00060048017003201d4116803902b6003c006801b0022016c02680bb064a008400380031d060004781804f009619a477b86a903f243fa003c00902b6005c01c800d0036003c00880bb009a0c94010801900ea08b40038cfb1d1a01440278ced0a0e0da2003c00902b6)) (q (ReplayFast.packedGroup 3 0x3140cc8c730266001200ac009000e23e400b881c8027002403a8001111e0262008c00900ea001c0488429111e15ec04e868705c20044005c3250015004605d800d08c60092005c007001201d4048888f013a0b7c17084290a9e1a1c06390b300e206ac00690af023e0122004c0130016002402380110001004e006800b0012011c0038659001e004c2e4864701061f1c01640138cb2174c3d2800b000208fc05c80c2801743ec004c009000e0d7c32c800b001a016c16d807f01aa16640ff844c801700240008cb1001e0d4c0714009801a002422c84b708990026003805b00120cac18f835f0cb2000400780ab012e) (ReplayFast.packedGroup 2 0x364009801100020ec400680030176005400e4003801201d40038001000600142148098800b43ec0b84003800e000c0058ff4800700340078009002e09cc0018011000e00041ef9161000a0a740a18106802f000c00884a7001a001c000800f0d4203f402d8687196203cc8af8005894e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24763 : (runProg 6 (evenMask 217) (s24763,get4 s24763 0) p24763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h104 h106 h112 h116 h120 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,Z5531,Z1037,Z1037⟩,⟨Z1959,Z6538,Z1959,Z1959⟩,⟨Z3208,(R (R Z7175 u82 82) u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z237 65),(R Z4860 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,(R Z5756 u100 100),Z1296,Z1296⟩,⟨Z2151,(R Z6747 u68 68),Z2151,Z2151⟩,⟨Z3376,(R (R Z7339 u83 83) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z482,(R (R (R Z5039 u76 76) u106 106) u120 120),Z482,Z482⟩,⟨Z1508,Z6072,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6889 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3642,(R Z7684 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z711,(R Z5339 u86 86),Z711,Z711⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6250 u83 83),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2912,(R Z7038 u82 82),Z2912,Z2912⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4564 u100 100) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R Z5563 u120 120),Z1086,Z1086⟩,⟨Z2016,Z6600,Z2016,Z2016⟩,⟨(R u63 Z3233 63),(R Z7200 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4918 u76 76) u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1324,(R Z5808 u120 120),Z1324,Z1324⟩,⟨Z2238,(R Z6785 u68 68),Z2238,Z2238⟩,⟨Z3463,Z7438,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),Z5102,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,(R Z6121 u92 92),Z1529,Z1529⟩,⟨(R u49 Z2546 49),(R Z6912 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3724,Z7759,Z3724,Z3724⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5364 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1820,Z6320,Z1820,Z1820⟩,⟨Z2984,Z7077,Z2984,Z2984⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4706,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5616 u100 100),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6674,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3260 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4968 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u92 92),(R (R Z5964 u68 68) u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,(R (R Z6825 u68 68) u92 92),Z2342,Z2342⟩,⟨Z3528,(R Z7573 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z622 15),(R Z5145 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6162,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),Z6944,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3810,Z7851,Z3810,Z3810⟩⟩,⟨⟨Z758,(R (R Z5398 u86 86) u106 106),Z758,Z758⟩,⟨Z1900,Z6442,Z1900,Z1900⟩,⟨(R u127 Z3056 127),(R Z7114 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨Z150,(R Z4810 u120 120),Z150,Z150⟩,⟨Z1267,(R (R Z5690 u106 106) u120 120),Z1267,Z1267⟩,⟨(R Z2134 u106 106),(R Z6726 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3321,(R Z7278 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5009 u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,(R Z6016 u68 68),Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6847 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3595,(R Z7642 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z688,(R Z5177 u106 106),Z688,Z688⟩,⟨(R Z1655 u92 92),(R Z6200 u82 82),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2778,Z6995,Z2778,Z2778⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5461 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R Z6486 u92 92),Z1932,Z1932⟩,⟨(R u127 Z3153 127),Z7136,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4384 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1048,(R Z5535 u106 106),Z1048,Z1048⟩,⟨Z1969,Z6550,Z1969,Z1969⟩,⟨Z3212,(R (R Z7180 u82 82) u83 83),Z3212,Z3212⟩⟩,⟨⟨Z268,(R Z4867 u100 100),Z268,Z268⟩,⟨Z1300,(R (R Z5765 u100 100) u120 120),Z1300,Z1300⟩,⟨Z2155,(R (R Z6753 u68 68) u82 82),Z2155,Z2155⟩,⟨Z3413,(R Z7360 u83 83),Z3413,Z3413⟩⟩,⟨⟨Z491,(R Z5074 u86 86),Z491,Z491⟩,⟨Z1512,Z6088,Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z6896,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3665,Z7695,Z3665,Z3665⟩⟩,⟨⟨Z717,(R Z5343 u86 86),Z717,Z717⟩,⟨Z1782,(R Z6262 u83 83),Z1782,Z1782⟩,⟨(R u49 Z2932 49),(R Z7043 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4580 u100 100) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,(R Z5571 u106 106),Z1096,Z1096⟩,⟨(R Z2027 u104 104),Z6616,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3248 127),(R Z7217 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4940 u76 76) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5822 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u48 Z2243 48),(R Z6792 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3488,Z7443,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),Z5110,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z6128,Z1536,Z1536⟩,⟨(R u49 Z2550 49),(R Z6917 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3758,Z7768,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z745 79),(R Z5372 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,Z6336,Z1827,Z1827⟩,⟨(R Z2989 u60 60),(R Z7095 u92 92),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4746 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1236,Z5631,Z1236,Z1236⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6696,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3266 63),(R Z7244 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z349,(R Z4973 u76 76),Z349,Z349⟩,⟨Z1400,(R (R Z5982 u68 68) u92 92),Z1400,Z1400⟩,⟨Z2348,(R Z6830 u68 68),Z2348,Z2348⟩,⟨Z3540,Z7586,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5150 u100 100) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6170 u82 82) u83 83),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6971 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3817⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5409 u86 86) u120 120),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1919,(R Z6452 u92 92),Z1919,Z1919⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7119,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4279 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4823 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1282,(R (R Z5714 u100 100) u120 120),Z1282,Z1282⟩,⟨Z2139,(R (R Z6731 u68 68) u82 82),Z2139,Z2139⟩,⟨Z3327,(R Z7285 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R Z6026 u68 68),Z1495,Z1495⟩,⟨Z2382,(R Z6862 u68 68),Z2382,Z2382⟩,⟨Z3615,(R Z7647 u92 92),Z3615,Z3615⟩⟩,⟨⟨Z692,(R Z5314 u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2802 u86 86) u114 114) u120 120),Z7007,(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R (R Z2802 u86 86) u114 114) u120 120)⟩,Z3873⟩,⟨⟨(R Z886 u20 20),(R Z5489 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z1937 40),Z6494,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3164 127),Z7151,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4542 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z5543 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1973 u104 104),Z6562,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3221,(R (R Z7190 u82 82) u92 92),Z3221,Z3221⟩⟩,⟨⟨Z272,(R Z4884 u106 106),Z272,Z272⟩,⟨Z1304,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1304,Z1304⟩,⟨(R Z2212 u47 47),(R (R Z6759 u68 68) u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3434,Z7422,Z3434,Z3434⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5078 u86 86) u100 100),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1516,(R Z6102 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6902 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3686,Z7728,Z3686,Z3686⟩⟩,⟨⟨Z721,(R (R Z5349 u86 86) u120 120),Z721,Z721⟩,⟨Z1789,(R Z6280 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2947 113),(R Z7051 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4610 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z5597,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6654,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3252 127),(R Z7225 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1343,(R (R Z5844 u106 106) u120 120),Z1343,Z1343⟩,⟨(R u48 Z2253 48),(R Z6814 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3495,Z7460,Z3495,Z3495⟩⟩,⟨⟨Z580,(R Z5124 u120 120),Z580,Z580⟩,⟨Z1545,Z6136,Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R Z6930 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3762,Z7833,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5379 u86 86) u100 100) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1836 40),Z6406,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u124 Z2995 124),Z7102,(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4787 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1248,Z5654,Z1248,Z1248⟩,⟨Z2107,(R Z6713 u68 68),Z2107,Z2107⟩,⟨(R u63 Z3273 63),(R Z7251 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4984 u76 76) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1452,(R Z5992 u68 68),Z1452,Z1452⟩,⟨(R u48 Z2352 48),(R Z6835 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3560,Z7618,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z657 79),Z5160,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R Z6182 u82 82),Z1606,Z1606⟩,⟨Z2750,(R Z6977 u92 92),Z2750,Z2750⟩,Z3830⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5424 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1924,(R Z6462 u92 92),Z1924,Z1924⟩,⟨(R u124 (R Z3120 u92 92) 124),Z7124,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩,(R (R Z4302 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4839 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z5724,Z1287,Z1287⟩,⟨Z2143,(R Z6737 u68 68),Z2143,Z2143⟩,⟨Z3352,(R (R Z7295 u83 83) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z5021 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z6038 u83 83),Z1500,Z1500⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6873 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3619,(R Z7662 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z697,(R Z5327 u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6220 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z7015,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3880⟩,⟨⟨Z934,(R Z5511 u100 100),Z934,Z934⟩,⟨Z1941,Z6514,Z1941,Z1941⟩,⟨Z3190,Z7162,Z3190,Z3190⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4556 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5551,Z1082,Z1082⟩,⟨Z1977,Z6582,Z1977,Z1977⟩,⟨Z3225,(R Z7194 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z284,(R Z4902 u120 120),Z284,Z284⟩,⟨Z1308,(R Z5789 u106 106),Z1308,Z1308⟩,⟨Z2225,(R (R Z6768 u68 68) u83 83),Z2225,Z2225⟩,⟨Z3456,(R Z7430 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z518 15),Z5089,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,Z6110,Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R Z6907 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3704,Z7754,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5356 u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6298,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u113 Z2956 113),(R Z7066 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4652 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),(R Z5601 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),Z6666,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3256 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4952 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5954 u68 68),Z1364,Z1364⟩,⟨Z2295,(R (R Z6820 u68 68) u92 92),Z2295,Z2295⟩,⟨Z3506,Z7484,Z3506,Z3506⟩⟩,⟨⟨Z587,Z5137,Z587,Z587⟩,⟨(R Z1550 u86 86),Z6148,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2713 49),Z6937,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3769,Z7842,Z3769,Z3769⟩⟩,⟨⟨(R u79 Z753 79),(R Z5389 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z6420,Z1894,Z1894⟩,⟨(R u63 Z3037 63),(R Z7109 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4259 u86 86)⟩⟩,⟨⟨⟨Z113,(R Z4791 u86 86),Z113,Z113⟩,⟨Z1260,(R (R Z5669 u100 100) u120 120),Z1260,Z1260⟩,⟨Z2125,(R Z6720 u68 68),Z2125,Z2125⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7260 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5002 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R Z6006 u68 68),Z1471,Z1471⟩,⟨(R u48 Z2360 48),(R Z6840 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3585,(R Z7634 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z669,Z5167,Z669,Z669⟩,⟨Z1629,(R Z6190 u82 82),Z1629,Z1629⟩,⟨Z2769,Z6987,Z2769,Z2769⟩,Z3845⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5432,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1928 40),(R Z6474 u92 92),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z3136 63),Z7131,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4852 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R (R Z5735 u106 106) u120 120),Z1291,Z1291⟩,⟨Z2147,(R Z6742 u68 68),Z2147,Z2147⟩,⟨Z3359,(R Z7331 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z472,(R Z5030 u76 76),Z472,Z472⟩,⟨Z1504,(R Z6056 u92 92),Z1504,Z1504⟩,⟨(R Z2399 u106 106),(R Z6880 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3635,(R Z7677 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z705,(R Z5331 u86 86),Z705,Z705⟩,⟨Z1736,(R Z6232 u82 82),Z1736,Z1736⟩,⟨(R u127 Z2847 127),Z7029,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨(R Z938 u20 20),Z5520,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,Z6530,Z1955,Z1955⟩,⟨Z3197,Z7168,Z3197,Z3197⟩,(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4502 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5532 u100 100),Z1038,Z1038⟩,⟨Z1960,Z6540,Z1960,Z1960⟩,⟨Z3209,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4861 u100 100) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R (R Z5758 u100 100) u120 120),Z1297,Z1297⟩,⟨Z2152,(R (R Z6749 u68 68) u82 82),Z2152,Z2152⟩,⟨Z3378,(R (R Z7341 u83 83) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z483,(R (R Z5041 u76 76) u106 106),Z483,Z483⟩,⟨Z1509,Z6078,Z1509,Z1509⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6890,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3649,(R Z7687 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z714,(R Z5340 u86 86),Z714,Z714⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6254 u83 83),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u49 Z2920 49),(R Z7040 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4568 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R Z5566 u106 106),Z1093,Z1093⟩,⟨Z2022,Z6608,Z2022,Z2022⟩,⟨(R u63 Z3237 63),(R Z7201 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z295,(R Z4920 u76 76),Z295,Z295⟩,⟨Z1333,Z5810,Z1333,Z1333⟩,⟨Z2240,(R Z6788 u68 68),Z2240,Z2240⟩,⟨Z3464,Z7439,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z551 79),Z5103,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R Z6122 u92 92),Z1530,Z1530⟩,⟨(R u49 Z2547 49),(R Z6913 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3733,Z7761,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z742 79),(R Z5365 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z6326,Z1822,Z1822⟩,⟨(R Z2986 u60 60),Z7078,(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4726 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5622 u120 120),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6682,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3261 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4969 u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5966 u68 68) u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2344,(R (R Z6827 u68 68) u92 92),Z2344,Z2344⟩,⟨Z3531,(R Z7576 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z630 15),Z5147,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6164,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),Z6945,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3813⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,Z6446,Z1901,Z1901⟩,⟨(R u127 Z3057 127),(R Z7116 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4274 u86 86) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4816 u100 100),Z159,Z159⟩,⟨Z1268,(R Z5708 u100 100),Z1268,Z1268⟩,⟨Z2135,(R Z6727 u68 68),Z2135,Z2135⟩,⟨Z3324,(R Z7281 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z437 65),(R Z5011 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R Z6022 u68 68),Z1490,Z1490⟩,⟨Z2365,(R Z6851 u68 68),Z2365,Z2365⟩,⟨Z3602,(R Z7643 u92 92),Z3602,Z3602⟩⟩,⟨⟨Z689,(R Z5184 u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6202 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,Z6996,Z2787,Z2787⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5465 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R Z6488 u92 92),Z1934,Z1934⟩,⟨(R u127 Z3154 127),Z7144,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R Z5539 u120 120),Z1065,Z1065⟩,⟨Z1970,Z6552,Z1970,Z1970⟩,⟨Z3217,(R (R Z7186 u82 82) u83 83),Z3217,Z3217⟩⟩,⟨⟨Z269,Z4868,Z269,Z269⟩,⟨Z1301,(R Z5767 u100 100),Z1301,Z1301⟩,⟨Z2156,(R (R Z6754 u68 68) u82 82),Z2156,Z2156⟩,⟨Z3417,(R Z7393 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z502,(R Z5075 u86 86),Z502,Z502⟩,⟨Z1513,Z6094,Z1513,Z1513⟩,⟨(R u49 Z2512 49),Z6899,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3666,Z7700,Z3666,Z3666⟩⟩,⟨⟨Z718,(R Z5344 u86 86),Z718,Z718⟩,⟨Z1785,(R Z6270 u83 83),Z1785,Z1785⟩,⟨(R u113 Z2940 113),(R Z7047 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4586 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u24 24),Z5580,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2028 u104 104),Z6622,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7219 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4941 u76 76) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1339 u82 82),Z5831,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2246,(R (R Z6806 u68 68) u92 92),Z2246,Z2246⟩,⟨Z3489,Z7449,Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),(R Z5112 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1538,Z6130,Z1538,Z1538⟩,⟨(R u49 Z2551 49),(R (R Z6920 u83 83) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3759,Z7771,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5373 u86 86) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1829 40),Z6346,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2990,Z7096,Z2990,Z2990⟩,Z4138⟩⟩,⟨⟨⟨Z88,(R (R Z4748 u76 76) u120 120),Z88,Z88⟩,⟨Z1241,(R (R Z5635 u106 106) u120 120),Z1241,Z1241⟩,⟨Z2083,Z6698,Z2083,Z2083⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7246 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z353,(R (R Z4976 u76 76) u120 120),Z353,Z353⟩,⟨Z1406,(R (R Z5984 u68 68) u92 92),Z1406,Z1406⟩,⟨(R u48 Z2349 48),(R Z6831 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3553,Z7587,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z647 79),(R Z5152 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6172 u82 82) u83 83),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6972 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R (R Z5416 u86 86) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1920,(R Z6454 u92 92),Z1920,Z1920⟩,⟨(R u124 (R u116 Z3108 116) 124),Z7120,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4831 u106 106),Z194,Z194⟩,⟨Z1283,(R Z5716 u100 100),Z1283,Z1283⟩,⟨Z2140,(R Z6733 u68 68),Z2140,Z2140⟩,⟨Z3328,(R Z7286 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5015 u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z6030,Z1496,Z1496⟩,⟨Z2383,(R Z6869 u68 68),Z2383,Z2383⟩,⟨Z3616,(R Z7648 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z694,(R Z5316 u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6214 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2804 u86 86) u114 114),Z7008,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,Z3874⟩,⟨⟨(R Z887 u20 20),(R (R Z5491 u106 106) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1938 40),Z6496,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z3165 127),Z7158,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4544 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R (R Z5544 u100 100) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1974 u104 104),Z6564,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3222,(R Z7191 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z273,(R (R Z4886 u106 106) u120 120),Z273,Z273⟩,⟨Z1305,(R (R Z5773 u100 100) u106 106),Z1305,Z1305⟩,⟨Z2217,(R (R Z6760 u68 68) u82 82),Z2217,Z2217⟩,⟨Z3437,(R Z7423 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5081 u86 86) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1517,(R Z6104 u82 82),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z6904 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3697,Z7732,Z3697,Z3697⟩⟩,⟨⟨Z722,(R Z5352 u86 86),Z722,Z722⟩,⟨Z1791,(R Z6286 u83 83),Z1791,Z1791⟩,⟨(R u113 Z2952 113),(R Z7052 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4621 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),(R Z5598 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2037 40),Z6656,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3253 127),(R Z7226 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4946 u76 76) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1345,(R Z5846 u106 106),Z1345,Z1345⟩,⟨(R u48 Z2255 48),(R Z6817 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3496,Z7467,Z3496,Z3496⟩⟩,⟨⟨Z581,Z5127,Z581,Z581⟩,⟨(R Z1547 u86 86),Z6138,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2700,(R Z6934 u92 92),Z2700,Z2700⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5381 u86 86) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨Z2998,Z7106,Z2998,Z2998⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4788 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1256,(R Z5656 u106 106),Z1256,Z1256⟩,⟨Z2108,(R (R Z6714 u68 68) u82 82),Z2108,Z2108⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7252 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4988 u76 76) u120 120),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1464,(R Z5994 u68 68),Z1464,Z1464⟩,⟨Z2355,(R Z6837 u68 68),Z2355,Z2355⟩,⟨Z3561,Z7629,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z658 79),(R Z5162 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1625,(R Z6184 u82 82),Z1625,Z1625⟩,⟨Z2753,(R Z6978 u92 92),Z2753,Z2753⟩,Z3831⟩,⟨⟨(R u79 Z786 79),Z5426,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1925 40),(R Z6464 u92 92),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3124,Z7126,Z3124,Z3124⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4842 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R Z5725 u106 106),Z1288,Z1288⟩,⟨Z2144,(R Z6738 u68 68),Z2144,Z2144⟩,⟨Z3353,(R Z7296 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z5022 u76 76) u106 106),Z459,Z459⟩,⟨Z1501,(R Z6040 u83 83),Z1501,Z1501⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6876 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3620,(R Z7665 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z702,(R Z5328 u86 86),Z702,Z702⟩,⟨Z1712,(R Z6226 u82 82),Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z7022,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3881⟩,⟨⟨Z935,Z5512,Z935,Z935⟩,⟨Z1942,Z6518,Z1942,Z1942⟩,⟨Z3194,Z7163,Z3194,Z3194⟩,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4560 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,(R Z5556 u120 120),Z1083,Z1083⟩,⟨(R u40 Z1978 40),Z6584,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3226,(R Z7196 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z286,(R (R Z4905 u76 76) u86 86),Z286,Z286⟩,⟨Z1309,Z5791,Z1309,Z1309⟩,⟨Z2230,(R (R Z6781 u68 68) u92 92),Z2230,Z2230⟩,⟨Z3458,(R Z7432 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z519 15),Z5093,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1521,Z6112,Z1521,Z1521⟩,⟨(R u113 Z2537 113),(R Z6908 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3706,Z7755,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5360 u86 86) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6302 u92 92),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u113 Z2958 113),(R Z7067 u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4654 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z5605 u120 120),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6668,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3257 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4956 u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1383,(R Z5956 u68 68),Z1383,Z1383⟩,⟨Z2300,(R (R Z6821 u68 68) u92 92),Z2300,Z2300⟩,⟨Z3517,Z7488,Z3517,Z3517⟩⟩,⟨⟨Z588,(R Z5138 u100 100),Z588,Z588⟩,⟨(R Z1551 u86 86),Z6150,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2718 49),Z6940,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3771,Z7844,Z3771,Z3771⟩⟩,⟨⟨(R u79 Z754 79),(R Z5392 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z6430,Z1896,Z1896⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7110 u92 92),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4796 u86 86) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1262,Z5679,Z1262,Z1262⟩,⟨(R Z2130 u106 106),(R Z6721 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3317,(R Z7263 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z420 1),(R Z5003 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1478,(R Z6010 u68 68),Z1478,Z1478⟩,⟨(R u48 Z2361 48),(R Z6842 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3589,(R Z7638 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z671,(R Z5169 u120 120),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z6192 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2771,Z6990,Z2771,Z2771⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R Z6476 u92 92),Z1929,Z1929⟩,⟨(R u63 Z3140 63),Z7132,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4856 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5737 u106 106),Z1292,Z1292⟩,⟨Z2148,(R Z6743 u68 68),Z2148,Z2148⟩,⟨Z3372,(R (R Z7332 u83 83) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z475,(R Z5031 u76 76),Z475,Z475⟩,⟨Z1505,Z6058,Z1505,Z1505⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6883 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3637,(R Z7680 u92 92),Z3637,Z3637⟩⟩,⟨⟨Z708,(R (R Z5333 u86 86) u106 106),Z708,Z708⟩,⟨Z1737,(R Z6234 u83 83),Z1737,Z1737⟩,⟨(R u127 Z2852 127),Z7030,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3886⟩,⟨⟨(R Z940 u20 20),Z5521,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨Z3200,Z7169,Z3200,Z3200⟩,(R Z4476 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4510,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1044,Z5533,Z1044,Z1044⟩,⟨Z1967,Z6546,Z1967,Z1967⟩,⟨Z3210,(R (R Z7177 u82 82) u83 83),Z3210,Z3210⟩⟩,⟨⟨Z247,(R Z4863 u100 100),Z247,Z247⟩,⟨Z1298,(R Z5760 u100 100),Z1298,Z1298⟩,⟨Z2153,(R (R Z6751 u68 68) u82 82),Z2153,Z2153⟩,⟨Z3380,(R Z7349 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z484,(R (R Z5044 u76 76) u120 120),Z484,Z484⟩,⟨Z1510,Z6082,Z1510,Z1510⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6891,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3651,Z7688,Z3651,Z3651⟩⟩,⟨⟨Z715,(R Z5341 u86 86),Z715,Z715⟩,⟨Z1773,(R Z6256 u83 83),Z1773,Z1773⟩,⟨(R u49 Z2921 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4572 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1094,(R Z5567 u106 106),Z1094,Z1094⟩,⟨(R Z2024 u104 104),Z6610,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3238 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4938 u76 76) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5818 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2241,(R Z6789 u68 68),Z2241,Z2241⟩,⟨Z3465,Z7440,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),Z5104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1532,(R Z6124 u92 92),Z1532,Z1532⟩,⟨(R u49 Z2548 49),(R Z6915 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3735,Z7762,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5366 u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),Z6330,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2987 u60 60),Z7080,(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4741 u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z5624,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6684,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3262 127),(R Z7238 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4970 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,(R Z5970 u68 68),Z1395,Z1395⟩,⟨Z2345,(R (R Z6828 u68 68) u92 92),Z2345,Z2345⟩,⟨Z3536,(R Z7577 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z634 15),(R Z5148 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6959 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3814⟩,⟨⟨(R u15 Z760 15),(R (R Z5402 u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,Z6448,Z1906,Z1906⟩,⟨(R u127 Z3063 127),(R Z7117 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4276 u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4819 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1274,(R Z5709 u100 100),Z1274,Z1274⟩,⟨Z2137,(R Z6729 u68 68),Z2137,Z2137⟩,⟨Z3325,(R Z7282 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5012 u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R Z6024 u68 68),Z1491,Z1491⟩,⟨Z2366,(R Z6858 u68 68),Z2366,Z2366⟩,⟨Z3613,(R Z7644 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z690,Z5186,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2800 u114 114) u120 120),Z6999,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5466 u100 100) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1935 40),(R Z6490 u92 92),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z3162 127),Z7147,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4410 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4526 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z5541,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1971 u104 104),Z6554,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3218,(R (R Z7187 u82 82) u83 83),Z3218,Z3218⟩⟩,⟨⟨Z270,(R Z4873 u120 120),Z270,Z270⟩,⟨Z1302,(R (R Z5768 u100 100) u106 106),Z1302,Z1302⟩,⟨Z2189,(R (R Z6755 u68 68) u82 82),Z2189,Z2189⟩,⟨Z3418,(R Z7397 u83 83),Z3418,Z3418⟩⟩,⟨⟨(R Z506 u76 76),(R Z5076 u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1514,Z6096,Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6900,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3668,Z7725,Z3668,Z3668⟩⟩,⟨⟨Z719,(R (R Z5345 u86 86) u106 106),Z719,Z719⟩,⟨Z1787,(R Z6274 u83 83),Z1787,Z1787⟩,⟨(R u113 Z2943 113),(R Z7048 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4588 u100 100),Z35,Z35⟩,⟨Z1129,Z5587,Z1129,Z1129⟩,⟨Z2029,Z6624,Z2029,Z2029⟩,⟨(R u127 Z3250 127),(R Z7222 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4942 u76 76) u86 86) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5836 u120 120),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u48 Z2249 48),(R Z6810 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3491,Z7451,Z3491,Z3491⟩⟩,⟨⟨Z577,Z5114,Z577,Z577⟩,⟨Z1539,Z6132,Z1539,Z1539⟩,⟨(R u49 Z2607 49),(R Z6921 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3760,Z7796,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5374 u86 86) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1831 40),Z6348,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2991 u60 60),Z7097,(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1242,(R Z5637 u106 106),Z1242,Z1242⟩,⟨Z2084,Z6700,Z2084,Z2084⟩,⟨(R u63 Z3268 63),(R Z7247 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4981 u76 76) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1416 u20 20) u60 60),(R Z5986 u68 68),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u48 Z2350 48),(R Z6833 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3557,Z7596,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5154 u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6973 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3827⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5420,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1922,(R Z6456 u92 92),Z1922,Z1922⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7122,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4835 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1285,Z5717,Z1285,Z1285⟩,⟨Z2141,(R Z6735 u68 68),Z2141,Z2141⟩,⟨Z3345,(R Z7288 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R Z6034 u82 82),Z1497,Z1497⟩,⟨Z2384,(R Z6870 u68 68),Z2384,Z2384⟩,⟨Z3617,(R Z7650 u92 92),Z3617,Z3617⟩⟩,⟨⟨Z695,(R (R Z5317 u86 86) u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6216 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u120 120),Z7011,(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R (R Z2805 u86 86) u114 114) u120 120)⟩,Z3875⟩,⟨⟨(R Z888 u20 20),Z5509,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1939 40),Z6502,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R (R Z5548 u100 100) u120 120),Z1075,Z1075⟩,⟨Z1975,Z6566,Z1975,Z1975⟩,⟨Z3223,(R Z7192 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z275,(R Z4888 u106 106),Z275,Z275⟩,⟨Z1306,(R (R Z5780 u100 100) u120 120),Z1306,Z1306⟩,⟨Z2219,(R (R Z6762 u68 68) u82 82),Z2219,Z2219⟩,⟨Z3451,(R Z7424 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5085 u86 86) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1518,(R Z6106 u83 83),Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3701,Z7736,Z3701,Z3701⟩⟩,⟨⟨Z723,(R (R Z5353 u86 86) u100 100),Z723,Z723⟩,⟨Z1809,(R Z6290 u83 83),Z1809,Z1809⟩,⟨(R u113 Z2953 113),(R (R Z7056 u83 83) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4638 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z5599,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6658,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3254 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4949 u76 76) u86 86) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R (R Z5851 u106 106) u120 120),Z1355,Z1355⟩,⟨(R u48 Z2260 48),(R (R Z6818 u68 68) u92 92),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3498,Z7477,Z3498,Z3498⟩⟩,⟨⟨Z585,(R Z5128 u100 100),Z585,Z585⟩,⟨(R Z1548 u86 86),Z6140,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2706 49),Z6935,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3764,Z7836,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z751 79),(R Z5382 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z6410,Z1885,Z1885⟩,⟨(R u124 Z3004 124),(R Z7107 u92 92),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4789 u86 86) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1257,(R Z5660 u120 120),Z1257,Z1257⟩,⟨Z2109,(R Z6716 u68 68),Z2109,Z2109⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7255 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z406,(R Z4991 u76 76),Z406,Z406⟩,⟨Z1465,(R Z5996 u68 68),Z1465,Z1465⟩,⟨Z2358,(R Z6838 u68 68),Z2358,Z2358⟩,⟨Z3566,Z7632,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z659 79),Z5164,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R (R Z6186 u82 82) u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2767,(R Z6980 u92 92),Z2767,Z2767⟩,Z3832⟩,⟨⟨(R u79 Z787 79),Z5430,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1926 40),(R Z6470 u92 92),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4846 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R Z5729 u120 120),Z1289,Z1289⟩,⟨Z2145,(R Z6739 u68 68),Z2145,Z2145⟩,⟨Z3355,(R Z7297 u83 83),Z3355,Z3355⟩⟩,⟨⟨Z462,(R (R Z5026 u76 76) u120 120),Z462,Z462⟩,⟨Z1502,Z6050,Z1502,Z1502⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6877 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3632,(R Z7673 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z703,(R Z5329 u86 86),Z703,Z703⟩,⟨Z1734,(R Z6228 u82 82),Z1734,Z1734⟩,⟨(R u63 Z2826 63),Z7025,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3883⟩,⟨⟨Z936,(R Z5514 u106 106),Z936,Z936⟩,⟨Z1943,Z6520,Z1943,Z1943⟩,⟨Z3195,Z7165,Z3195,Z3195⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4561 u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,(R Z5559 u106 106),Z1084,Z1084⟩,⟨(R Z2003 u47 47),Z6588,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3227,(R Z7197 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z288,(R Z4910 u76 76),Z288,Z288⟩,⟨Z1320,(R Z5793 u120 120),Z1320,Z1320⟩,⟨Z2235,(R Z6782 u68 68),Z2235,Z2235⟩,⟨Z3460,(R Z7433 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z530 15),Z5094,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1525,Z6118,Z1525,Z1525⟩,⟨(R u113 Z2538 113),(R Z6909 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3718,Z7757,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z732 15),(R Z5362 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u115 115),Z6306,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2961,(R Z7070 u92 92),Z2961,Z2961⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4662 u106 106) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1181 u83 83),(R Z5609 u100 100),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u40 Z2043 40),Z6670,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z3258 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4966 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5958 u68 68),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2318 u47 47),(R (R Z6823 u68 68) u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3521,(R Z7567 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z618,(R Z5141 u106 106),Z618,Z618⟩,⟨(R Z1552 u86 86),Z6154,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2719 49),Z6941,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3773,Z7845,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5394 u86 86) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z6434,Z1897,Z1897⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7112 u92 92),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4263 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4798 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R Z5680 u106 106),Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z6723 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3318,(R Z7267 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z423 1),(R Z5004 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1479,(R Z6012 u68 68),Z1479,Z1479⟩,⟨(R u48 Z2362 48),(R Z6843 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3591,(R Z7639 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z676,(R Z5173 u106 106),Z676,Z676⟩,⟨(R Z1631 u24 24),(R Z6194 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2773,Z6991,Z2773,Z2773⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5438,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R Z6478 u92 92),Z1930,Z1930⟩,⟨(R u127 Z3151 127),Z7133,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5753 u100 100),Z1293,Z1293⟩,⟨Z2149,(R Z6744 u68 68),Z2149,Z2149⟩,⟨Z3373,(R (R Z7333 u83 83) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z478,(R (R Z5033 u76 76) u120 120),Z478,Z478⟩,⟨Z1506,Z6062,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3639,(R Z7681 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z709,(R Z5335 u86 86),Z709,Z709⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z6242 u83 83),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2855 u115 115) u120 120),Z7032,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,(R Z3911 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z5522 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z6534,Z1957,Z1957⟩,⟨Z3201,Z7172,Z3201,Z3201⟩,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4518,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,Z5534,Z1046,Z1046⟩,⟨Z1968,Z6548,Z1968,Z1968⟩,⟨Z3211,(R (R Z7179 u82 82) u83 83),Z3211,Z3211⟩⟩,⟨⟨Z261,(R (R Z4865 u100 100) u120 120),Z261,Z261⟩,⟨Z1299,(R (R Z5761 u100 100) u106 106),Z1299,Z1299⟩,⟨Z2154,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2154,Z2154⟩,⟨Z3412,(R Z7351 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z485,(R (R Z5055 u76 76) u120 120),Z485,Z485⟩,⟨Z1511,Z6084,Z1511,Z1511⟩,⟨(R u49 Z2509 49),Z6893,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3661,Z7692,Z3661,Z3661⟩⟩,⟨⟨Z716,(R (R Z5342 u86 86) u100 100),Z716,Z716⟩,⟨Z1775,(R Z6258 u83 83),Z1775,Z1775⟩,⟨(R u49 Z2927 49),(R Z7042 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4578 u100 100) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5569 u106 106) u120 120),Z1095,Z1095⟩,⟨(R Z2025 u104 104),Z6612,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7216 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4939 u76 76) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5820 u106 106) u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2242,(R Z6791 u68 68),Z2242,Z2242⟩,⟨Z3467,Z7442,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R Z5105 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1533,Z6126,Z1533,Z1533⟩,⟨(R u49 Z2549 49),(R Z6916 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3756,Z7765,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5370 u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1825 40),Z6334,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2988 u60 60),Z7081,(R Z2988 u60 60),(R Z2988 u60 60)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5629 u120 120),Z1235,Z1235⟩,⟨(R u40 Z2049 40),Z6686,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3263 127),(R Z7243 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4972 u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,(R Z5978 u68 68),Z1397,Z1397⟩,⟨Z2347,(R Z6829 u68 68),Z2347,Z2347⟩,⟨Z3538,Z7584,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z645 79),(R Z5149 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6970,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3816⟩,⟨⟨(R u15 Z761 15),(R (R Z5405 u86 86) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z6450 u92 92),Z1918,Z1918⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7118,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R Z4278 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1280,(R (R Z5710 u100 100) u106 106),Z1280,Z1280⟩,⟨Z2138,(R Z6730 u68 68),Z2138,Z2138⟩,⟨Z3326,(R Z7283 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5013 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,(R Z6025 u68 68),Z1494,Z1494⟩,⟨Z2367,(R Z6861 u68 68),Z2367,Z2367⟩,⟨Z3614,(R Z7646 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z691,(R Z5313 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z7000,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3868⟩,⟨⟨(R Z885 u20 20),(R (R Z5470 u100 100) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1936 40),(R Z6492 u92 92),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z3163 127),Z7150,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z5542 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1972 u104 104),Z6556,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3220,(R Z7189 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z271,(R Z4880 u120 120),Z271,Z271⟩,⟨Z1303,(R (R Z5769 u100 100) u106 106),Z1303,Z1303⟩,⟨Z2191,(R (R Z6756 u68 68) u82 82),Z2191,Z2191⟩,⟨Z3420,Z7412,Z3420,Z3420⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5077 u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1515,Z6098,Z1515,Z1515⟩,⟨(R u49 Z2515 49),(R (R Z6901 u82 82) u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3670,Z7726,Z3670,Z3670⟩⟩,⟨⟨Z720,(R Z5346 u86 86),Z720,Z720⟩,⟨Z1788,(R Z6278 u83 83),Z1788,Z1788⟩,⟨(R u113 Z2946 113),(R Z7049 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4590,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R Z5591 u106 106),Z1141,Z1141⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6628,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3251 127),(R Z7223 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4944 u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5840 u106 106) u120 120),Z1341,Z1341⟩,⟨Z2251,(R Z6813 u68 68),Z2251,Z2251⟩,⟨Z3493,Z7459,Z3493,Z3493⟩⟩,⟨⟨Z579,Z5118,Z579,Z579⟩,⟨Z1542,Z6134,Z1542,Z1542⟩,⟨(R u49 Z2609 49),(R Z6922 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3761,Z7811,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5375 u86 86) u100 100) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1833,(R Z6404 u92 92),Z1833,Z1833⟩,⟨(R u124 Z2992 124),Z7101,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4765 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1247,(R Z5653 u100 100),Z1247,Z1247⟩,⟨Z2104,Z6712,Z2104,Z2104⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7249 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4982 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1447,(R Z5990 u68 68),Z1447,Z1447⟩,⟨(R u48 Z2351 48),(R Z6834 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3559,Z7611,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z656 79),(R Z5156 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6974 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3829⟩,⟨⟨(R u15 Z766 15),(R Z5421 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6460 u92 92),Z1923,Z1923⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7123,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4838,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,(R Z5722 u120 120),Z1286,Z1286⟩,⟨Z2142,(R (R Z6736 u68 68) u92 92),Z2142,Z2142⟩,⟨Z3351,(R Z7292 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5020 u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z6036 u82 82),Z1499,Z1499⟩,⟨Z2394,(R Z6872 u68 68),Z2394,Z2394⟩,⟨Z3618,(R Z7651 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z696,(R (R Z5324 u86 86) u120 120),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6218 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z7014,Z2806,Z2806⟩,Z3879⟩,⟨⟨Z889,Z5510,Z889,Z889⟩,⟨(R u40 Z1940 40),Z6510,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3177,Z7161,Z3177,Z3177⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4554 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,(R Z5550 u100 100),Z1081,Z1081⟩,⟨(R Z1976 u104 104),Z6568,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3224,(R Z7193 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z277,Z4897,Z277,Z277⟩,⟨Z1307,(R (R Z5787 u100 100) u120 120),Z1307,Z1307⟩,⟨Z2224,(R (R Z6763 u68 68) u82 82),Z2224,Z2224⟩,⟨Z3452,(R Z7429 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5087 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1519,(R Z6108 u83 83),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R Z6906 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3703,Z7746,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z726 15),(R Z5354 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z6292 u83 83),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u113 Z2955 113),(R Z7057 u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4640 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),Z5600,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6660,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3255 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4951 u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5867 u120 120),Z1356,Z1356⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R Z6819 u68 68) u92 92),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3505,Z7481,Z3505,Z3505⟩⟩,⟨⟨Z586,(R Z5135 u120 120),Z586,Z586⟩,⟨Z1549,Z6146,Z1549,Z1549⟩,⟨(R u49 Z2707 49),Z6936,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3765,Z7839,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5387 u86 86) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,Z6418,Z1893,Z1893⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z7108 u92 92),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4790 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,Z5662,Z1259,Z1259⟩,⟨Z2121,(R (R Z6719 u68 68) u92 92),Z2121,Z2121⟩,⟨(R u127 Z3294 127),(R Z7256 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5001 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R Z6000 u68 68),Z1470,Z1470⟩,⟨(R u48 Z2359 48),(R Z6839 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3575,(R Z7633 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z660 79),(R Z5165 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R (R Z6188 u82 82) u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2768,(R Z6981 u92 92),Z2768,Z2768⟩,Z3842⟩,⟨⟨(R u79 Z792 79),Z5431,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1927 40),(R Z6472 u92 92),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z3128 63),Z7129,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z5731,Z1290,Z1290⟩,⟨Z2146,(R Z6740 u68 68),Z2146,Z2146⟩,⟨Z3357,(R Z7305 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z471,(R Z5028 u76 76),Z471,Z471⟩,⟨Z1503,(R Z6054 u92 92),Z1503,Z1503⟩,⟨(R Z2398 u112 112),(R Z6879 u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3633,(R Z7676 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z704,(R (R Z5330 u86 86) u100 100),Z704,Z704⟩,⟨Z1735,(R Z6230 u82 82),Z1735,Z1735⟩,⟨(R u127 Z2846 127),Z7026,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3884⟩,⟨⟨Z937,(R Z5518 u120 120),Z937,Z937⟩,⟨Z1944,Z6526,Z1944,Z1944⟩,⟨Z3196,Z7166,Z3196,Z3196⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4562 u100 100) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1085,Z5561,Z1085,Z1085⟩,⟨Z2015,Z6596,Z2015,Z2015⟩,⟨(R u63 Z3232 63),(R Z7198 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z291,(R (R Z4911 u76 76) u100 100),Z291,Z291⟩,⟨Z1321,(R (R Z5799 u106 106) u120 120),Z1321,Z1321⟩,⟨Z2236,(R Z6783 u68 68),Z2236,Z2236⟩,⟨Z3462,Z7434,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),(R Z5099 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1527,Z6120,Z1527,Z1527⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6911 u82 82),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3719,Z7758,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5363 u86 86) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1819 40),Z6310,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2965,Z7071,Z2965,Z2965⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4698 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5614 u100 100) u120 120),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6672,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3259 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4967 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5962 u68 68) u82 82),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2326,(R (R Z6824 u68 68) u92 92),Z2326,Z2326⟩,⟨Z3527,(R Z7568 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z621 15),Z5143,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z6156,Z1553,Z1553⟩,⟨(R u113 Z2727 113),Z6942,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3774,Z7848,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5397 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,Z6436,Z1899,Z1899⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7113 u92 92),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4803 u100 100),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1265,(R Z5688 u106 106),Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z6725 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3319,(R Z7271 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5005 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,(R Z6014 u68 68),Z1481,Z1481⟩,⟨(R u48 Z2363 48),(R Z6846 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3594,(R Z7641 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z682,(R (R Z5175 u106 106) u120 120),Z682,Z682⟩,⟨(R u88 Z1646 88),(R Z6196 u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2776,Z6993,Z2776,Z2776⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5442,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R Z6480 u92 92),Z1931,Z1931⟩,⟨(R u127 Z3152 127),Z7135,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4859 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,(R (R Z5754 u100 100) u106 106),Z1295,Z1295⟩,⟨Z2150,(R Z6746 u68 68),Z2150,Z2150⟩,⟨Z3375,(R (R Z7338 u83 83) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z480,(R Z5035 u76 76),Z480,Z480⟩,⟨Z1507,Z6064,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6886,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3641,(R Z7683 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z710,(R (R Z5337 u86 86) u120 120),Z710,Z710⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z6246 u83 83) u92 92),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7036,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3978⟩,⟨⟨Z1025,(R Z5525 u106 106),Z1025,Z1025⟩,⟨Z1958,Z6536,Z1958,Z1958⟩,⟨Z3203,(R (R Z7173 u82 82) u83 83),Z3203,Z3203⟩,(R Z4486 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24763 ok24763)
