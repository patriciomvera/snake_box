import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958079) (lf 882808892198191142) (lf 57349)) (node (lf 121506840682645) (lf 107212853313564) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 138550679928886) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1062972120223285308) (lf 1925351) (lf 1925351))) (node (node (lf 10268778631) (lf 3473693) (lf 882808893406150712) (lf 10268778631)) (node (lf 1400995) (lf 107214598209590) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 864791189114060854) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 6567671468958578475016) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3293511) (lf 129755526365292) (lf 9346855575561)) (node (lf 96218744414351) (lf 9664299024) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 1117024657037197396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974509) (lf 8707601870102859120652) (lf 1974509) (lf 1974509))) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 107764958658596) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058409375531192) (lf 107762072584212) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1204359) (lf 17249050817) (lf 1062968270456193062) (lf 1204359)) (node (lf 270351) (lf 12482797626) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 131954281152576) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 127556503011423) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3211559) (lf 8707773031077955321912) (lf 9597722763)) (node (lf 10847144912192639614982) (lf 13086916684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 9298276005921082507318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 882796795556839432) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1812111379) (lf 3539279) (lf 1062968273408983122) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 8265006115321614434320) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415315) (lf 107764958429192) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 882808890453360652) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119309428007061) (lf 3416479) (lf 119309428007061) (lf 119309428007061)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 122608701194278) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 747687705881919524) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 118760410529834) (lf 9463472261)) (node (lf 1826967) (lf 14362894422) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 14630469716) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1004418179181199434) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3162419) (lf 972892980850081852) (lf 42333143932933)) (node (lf 1515657) (lf 119859854393428) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339913230) (lf 1116998268757901376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573168868) (lf 8560136001704948105224) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 15944596496403) (lf 3473755) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416491669) (lf 95667712540696) (lf 12416491669) (lf 12416491669)) (node (lf 16711885015) (lf 1004403881369075724) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 990910674673303564) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 878297594512916496) (lf 10537361547) (lf 10537361547)) (node (lf 33539064422427) (lf 1134992876326453276) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1062954526829281322) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 882808892063973412) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 118760410595378) (lf 11208302727)) (node (lf 10805813393) (lf 16913031292) (lf 10805813393) (lf 10805813393)) (node (lf 14430036103) (lf 136355548954736) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803303) (lf 127557845188703) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973575) (lf 3522875) (lf 1044946177378549834) (lf 1140973575)) (node (lf 1053944578863022218) (lf 5756068777307456864272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16175079569) (lf 1008926169741606988) (lf 16175079569) (lf 16175079569)) (node (lf 16040714415) (lf 1062968268442927112) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910023) (lf 3178857) (lf 1677910023) (lf 1677910023)) (node (lf 65424633258023) (lf 819738700165857304) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1004400583371014164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 8707610881700160389140) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569877) (lf 837759151089598488) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 11677630510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272225) (lf 107764488331320) (lf 15101272225) (lf 15101272225)) (node (lf 1007727) (lf 990910676283916324) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 548869) (lf 8658067569) (lf 945863685028069414) (lf 548869)) (node (lf 103914386137229) (lf 981891931620196380) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 117660227125306) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 122608835657798) (lf 1990891) (lf 1990891))) (node (node (lf 10268844169) (lf 3408159) (lf 846777892800528440) (lf 10268844169)) (node (lf 160535408844834) (lf 1080971125167358006) (lf 160535408844834) (lf 160535408844834)) (node (lf 50032947060747) (lf 963870381587398710) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040960235) (lf 8559919828922833928200) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224996691971784716) (lf 3244363) (lf 1044953874094161990) (lf 1224996691971784716)) (node (lf 1433745) (lf 119856431841296) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 9150666047623862812768) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 8560036924712169029644) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143619751945) (lf 3309941) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 10469605404) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1004413778584485924) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 972892978165727252) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 8707908129171172032550) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 13087801408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 688204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 13154902132) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3326247) (lf 1062968271664152632) (lf 11476787339)) (node (lf 12282290311) (lf 123158389325900) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 9150566947541339553850) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408036) (lf 882798994580127752) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570256915) (lf 3342675) (lf 1062964968565866578) (lf 5570256915)) (node (lf 12550824083) (lf 1134986279256686608) (lf 12550824083) (lf 12550824083)) (node (lf 135804116164807) (lf 1004411577682149384) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 945863683283238924) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7969822186296669536392) (lf 3359103) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581241) (lf 9297996768450533867548) (lf 1581241) (lf 1581241)) (node (lf 139103053766813) (lf 118760074952742) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 6936777502612443775012) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8560235099588448108586) (lf 11074117765)) (node (lf 1318945) (lf 15033720928) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 16912449620) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1062960575552520266) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474236461066) (lf 3326259) (lf 118759873216572) (lf 9887797112474236461066)) (node (lf 1400875) (lf 981902379597906006) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8855446067257749012544) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 118760410251272) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046451145187346) (lf 3375457) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 103366442500244) (lf 10201169944) (lf 103366442500244) (lf 103366442500244)) (node (lf 15101272217) (lf 1004413776973873164) (lf 15101272217) (lf 15101272217)) (node (lf 16712130775) (lf 8707854071681992327180) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 927848735286345744) (lf 14698111123) (lf 14698111123)) (node (lf 67623924883483) (lf 1116978477548601372) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 107764085678130) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 891820489365307428) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 107764085850162) (lf 11208417415)) (node (lf 12953329817) (lf 107214061338670) (lf 12953329817) (lf 12953329817)) (node (lf 13356277897) (lf 8264961095818015064110) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803301) (lf 129756868477023) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154239495) (lf 3326269) (lf 990907379896516690) (lf 3154239495)) (node (lf 61026049810471) (lf 684626313834856464) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757764691) (lf 1117024657037197388) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186217) (lf 990866692597579784) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838659603) (lf 3178861) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 122608701046804) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 972875385979420692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 107212584943640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 1004418177973239864) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8560280132286187012132) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 286739) (lf 8658034785) (lf 1062957275339915302) (lf 286739)) (node (lf 6936696433977169445004) (lf 11678277678) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 122609640964178) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3522847) (lf 118760410644536) (lf 1138699)) (node (lf 1351813) (lf 963872585778118714) (lf 1351813) (lf 1351813)) (node (lf 99740291233316286277107722) (lf 1135007169977614390) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 972858892499451912) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187983) (lf 3440973) (lf 990900777458040902) (lf 1187983)) (node (lf 1974417) (lf 138548129792016) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 13154902111) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 972875385442549772) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330320810210796666888) (lf 3424633) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1405189058262908952) (lf 119857237147676) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555767885) (lf 122610043355172) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599027) (lf 1062968269248233492) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 6936804527508742930474) (lf 7158066364012550996100)) (node (lf 1564833) (lf 1597516) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 16643981388) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449944167) (lf 1004418178912763974) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3260715) (lf 1062950674914705464) (lf 13624500363)) (node (lf 1368229) (lf 138551552344140) (lf 1368229) (lf 1368229)) (node (lf 1495254455082893324) (lf 105558754033728) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13429788193594314358860) (lf 882803392626704392) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12013707411) (lf 3408215) (lf 1062977069904658536) (lf 12013707411)) (node (lf 12685090995) (lf 1116971880478834704) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061571270) (lf 1044940126038065160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250566740) (lf 1062957273595084812) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1946378259) (lf 3473791) (lf 1946378259) (lf 1946378259)) (node (lf 2039993) (lf 8043645193033766928412) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 122606687518758) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 8117369123332002562084) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 1062942978333311018) (lf 13221798021)) (node (lf 6509830173) (lf 16107724912) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 138552827412566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 122610043732050) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3522871) (lf 118760544960582) (lf 86321394720901)) (node (lf 10994736881380117200906) (lf 1008926176385433690) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1974479) (lf 9298276011418640646208) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 107761267277832) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 3490145) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 119856968712216) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1062972117002059788) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 6272631656766815633428) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 1008913528579162128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 9150593952646429409308) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 945860937054306354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910140) (lf 990899681167638564) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1122313) (lf 3375385) (lf 972888582132416562) (lf 1122313)) (node (lf 15101075617) (lf 1080959575597105187) (lf 15101075617) (lf 15101075617)) (node (lf 15638143175) (lf 7600923345159537033262) (lf 15638143175) (lf 15638143175)) (node (lf 16712081641) (lf 1062972122370768988) (lf 16712081641) (lf 16712081641))) (node (node (lf 13892722831) (lf 3440961) (lf 127557845942376) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 6862891436130552741904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 1117005965339295822) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200706664) (lf 6051198665889813790732) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12282175639) (lf 3342701) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 1116976278525280280) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 118760074805268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 972880883537641492) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86322065875085) (lf 1080971123154092056) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 105565330604086) (lf 68723839311901) (lf 68723839311901)) (node (lf 942147) (lf 122610043519032) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 1044925281288912932) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 8707755006783841157158) (lf 1204357)) (node (lf 8117414155484147122316) (lf 12214362166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 12885590080) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 120959433957468) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3260709) (lf 107764488503352) (lf 5033287691)) (node (lf 56628540203047) (lf 105564055633984) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 8265105215404137693238) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 972867688592605192) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187977) (lf 3408207) (lf 1044953874362597450) (lf 1187977)) (node (lf 32439284424723) (lf 7896026197850478526480) (lf 32439284424723) (lf 32439284424723)) (node (lf 12617996332616565440534) (lf 1004392885984198664) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315699) (lf 972878683977482252) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 138548935098396) (lf 12416639129) (lf 12416639129)) (node (lf 53332555702301) (lf 90167738884132) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 882796797435887652) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 972878685990748202) (lf 2483101701)) (node (lf 1564827) (lf 688163) (lf 1564827) (lf 1564827)) (node (lf 17248559293) (lf 131955220676686) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 1062972120894373958) (lf 7449927751) (lf 7449927751))) (node (node (lf 42332338626571) (lf 3408175) (lf 990899682778251324) (lf 42332338626571)) (node (lf 1515685) (lf 1008919579315667022) (lf 1515685) (lf 1515685)) (node (lf 61028197556295) (lf 1135012667535753280) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 882806691161636872) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013756563) (lf 3539287) (lf 1044956067614490716) (lf 12013756563)) (node (lf 12685041813) (lf 702645110390882328) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 105012488208392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 972888579582279692) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 878287698908119056) (lf 3959644171) (lf 3959644171)) (node (lf 136902151184537) (lf 85767544733724) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1004411579963850794) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 8117396144929766834212) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 8560136024794692288562) (lf 1543577607)) (node (lf 4362346513) (lf 16644595832) (lf 4362346513) (lf 4362346513)) (node (lf 14430101703) (lf 138553095848026) (lf 14430101703) (lf 14430101703)) (node (lf 1621357445551800420) (lf 120960776134748) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 85771571798154) (lf 3359035) (lf 108864805437510) (lf 85771571798154)) (node (lf 129205167022219) (lf 1117015865977405536) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174932113) (lf 131948912214092) (lf 16174932113) (lf 16174932113)) (node (lf 16040943823) (lf 8560199052099731406856) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 3195235) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 138548666662936) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072629275) (lf 1004393986301149204) (lf 67626072629275) (lf 67626072629275)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 10939990040) (lf 33537319477261) (lf 33537319477261)) (node (lf 102816351084699) (lf 102266258800686) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 1062954527366152242) (lf 123709890961569) (lf 123709890961569)) (node (lf 1153060608667254972) (lf 972886382169604132) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1188959098322862084) (lf 3244315) (lf 1044953872751984690) (lf 1188959098322862084)) (node (lf 352291) (lf 837769597188259894) (lf 352291) (lf 352291)) (node (lf 15638143173) (lf 9150512897748741242926) (lf 15638143173) (lf 15638143173)) (node (lf 1925227) (lf 129755190820972) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3547567) (lf 1062970471492714588) (lf 13892706439)) (node (lf 16040452267) (lf 95667175669776) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974511) (lf 6789140486433576091660) (lf 1974511) (lf 1974511))) (node (node (lf 12282159239) (lf 3441009) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8265105198911463276568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1062972117538930708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 118760410349588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230797) (lf 10469531676) (lf 121506572230797) (lf 121506572230797)) (node (lf 1423205656265465884) (lf 117659958689846) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925349) (lf 107764958855228) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 882803394639970342) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 90117) (lf 9445859000902036996286) (lf 972880884745601062) (lf 90117)) (node (lf 103914654638221) (lf 927848736091652124) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 105565599039546) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 122608163913788) (lf 1990887) (lf 1990887))) (node (node (lf 1122439) (lf 3490077) (lf 972880885953560632) (lf 1122439)) (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 864791189650931766) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960523) (lf 882782501905465352) (lf 7449960523) (lf 7449960523))) (node (node (lf 18143082815497) (lf 3342663) (lf 972888583474593862) (lf 18143082815497)) (node (lf 131403384971431) (lf 113259361976336) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1135043453861691476) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974505) (lf 6936723446222775697420) (lf 1974505) (lf 1974505))) (node (node (lf 13745439023113) (lf 3178869) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 107763146154020) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 972886381095862292) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 17249018097) (lf 118758396821542) (lf 1335431)) (node (lf 221207) (lf 13087752250) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 127558315704424) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3227943) (lf 972892980581646392) (lf 10403029131)) (node (lf 12282355879) (lf 117660831105100) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 864793388674187322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 7305658325498614562824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422724115) (lf 3162451) (lf 118761349611602) (lf 3422724115)) (node (lf 12550856883) (lf 9150449830861283524624) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 107761267105800) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867109) (lf 972880883000770572) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 819740899725983772) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 1004411579695415334) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 882798996459175972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 990899681570291754) (lf 10000343173)) (node (lf 1564815) (lf 14631067738) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 15033172052) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 118760813355082) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 3195187) (lf 990910677894529084) (lf 9887580933094851559428)) (node (lf 1908921) (lf 123158389325908) (lf 1908921) (lf 1908921)) (node (lf 13893198023) (lf 8265105220901695832128) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 891820487486259208) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 3490139) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684927125) (lf 100065759117336) (lf 12684927125) (lf 12684927125)) (node (lf 14564384921) (lf 107764958461964) (lf 14564384921) (lf 14564384921)) (node (lf 7986667575) (lf 1044953870201847820) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 878301992559493136) (lf 12550643867) (lf 12550643867)) (node (lf 67624059232299) (lf 981870486714220572) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 105014769909802) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 972880884611383332) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 990899682107162674) (lf 13355786375)) (node (lf 12953329821) (lf 878301994572759086) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 127558315868264) (lf 16712016103) (lf 16712016103))) (node (node (lf 3154255887) (lf 3178813) (lf 1062960575888064586) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 83572547584016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406352) (lf 1135026961187029068) (lf 131956429406352) (lf 131956429406352)) (node (lf 8855513644349823500462) (lf 118756383555592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3211625) (lf 3691192343) (lf 3691192343)) (node (lf 65424633258007) (lf 8264961083723387158552) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1004403881905946644) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122617) (lf 882798995385434132) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51131384569869) (lf 89620398833688) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 117659421818926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 122608701341752) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 974959) (lf 1044953871812460580) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067553) (lf 118760410497062) (lf 90119)) (node (lf 121506572181645) (lf 1008913529384468508) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 119859250413626) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 111063829307466) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 3440927) (lf 891820490707484728) (lf 10268844169)) (node (lf 1315106069256880132) (lf 1135014320695902262) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829979639883) (lf 981884780365316150) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224996691971784712) (lf 3260747) (lf 1062968272603676742) (lf 1224996691971784712)) (node (lf 1974447) (lf 123154966773776) (lf 1974447) (lf 1974447)) (node (lf 1531287651155091538) (lf 9298240000213807661152) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852679219) (lf 972870987395973132) (lf 7852679219) (lf 7852679219))) (node (node (lf 31338296188949) (lf 3342709) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524816023577) (lf 113260167282716) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605901) (lf 118758262169636) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332411) (lf 8117513229723985657876) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 1062940779310055462) (lf 1597579)) (node (lf 1319067) (lf 622627) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 14362001484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 13154287711) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3162411) (lf 118759604781112) (lf 13624270987)) (node (lf 15503646887) (lf 131952334995532) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468941) (lf 9298140900131284402234) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 972870987127537672) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570453523) (lf 3391829) (lf 1044956074325377116) (lf 5570453523)) (node (lf 16308986035) (lf 927820693713305616) (lf 16308986035) (lf 16308986035)) (node (lf 118211661586583) (lf 118760074706952) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681428) (lf 118760410284044) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7969822190145161576584) (lf 3383707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526425) (lf 864776895462899740) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 122610043371558) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019261) (lf 882803394505752612) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1044953872215113770) (lf 13221601413)) (node (lf 2214830105) (lf 15033172035) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 123159664394326) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 1062972121162809418) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 3359031) (lf 8560280145480326545468) (lf 9887797112474035109892)) (node (lf 32438747488267) (lf 1008923977362178134) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165199) (lf 9150593972437638709312) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 990899679288590344) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981044251920580612) (lf 3408225) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101167016476820) (lf 113259898847256) (lf 101167016476820) (lf 101167016476820)) (node (lf 136904298930329) (lf 1004418175020449804) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130743) (lf 8707908114877520871436) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 107212048072720) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1134992876326518812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 122608701292594) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 909834887874822180) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 7453376416366379712562) (lf 13355901063)) (node (lf 15100813465) (lf 963877534318641198) (lf 15100813465) (lf 15100813465)) (node (lf 1777863) (lf 7600896323561772761134) (lf 1777863) (lf 1777863)) (node (lf 16712016101) (lf 129757339123820) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301985295) (lf 3350935) (lf 1044950575425060946) (lf 5301985295)) (node (lf 61026049810447) (lf 8264825971336519286800) (lf 61026049810447) (lf 61026049810447)) (node (lf 47834460741651) (lf 1135039055815114828) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657386792662171752) (lf 8707908112678497615880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5838921751) (lf 3195245) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1004411578487455764) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259417144) (lf 882806691966943252) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280076) (lf 963859940656201752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 136351119769646) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 118759604346936) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 8707854084876131860516) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 107763280543782) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 11677491246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 138550948364346) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 14497120447) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3178789) (lf 990899682509815864) (lf 1812045835)) (node (lf 1876133) (lf 1008913531397734458) (lf 1876133) (lf 1876133)) (node (lf 99740291233317385788735498) (lf 8265069186607118663734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 8559955857719852957704) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 3457357) (lf 8707908146763358076998) (lf 9731940489)) (node (lf 16174817425) (lf 7084369458605781860368) (lf 16174817425) (lf 16174817425)) (node (lf 65426781003847) (lf 14497079391) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 8560090967907697573900) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1405189058732695576) (lf 123155772080156) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725987057749) (lf 1004423674189283364) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 118757188861972) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3187075) (lf 882806693443338282) (lf 1089541)) (node (lf 1826977) (lf 13825761358) (lf 1826977) (lf 1826977)) (node (lf 12953559225) (lf 16912449612) (lf 12953559225) (lf 12953559225)) (node (lf 7986815079) (lf 118760544919622) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 909834889485434940) (lf 7453250302387237781643)) (node (lf 1515687) (lf 113262784577614) (lf 1515687) (lf 1515687)) (node (lf 12249124504285601153036) (lf 1008911876090331200) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 972875385174114312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3424599) (lf 127557845287016) (lf 14161191059)) (node (lf 12416606373) (lf 85772107743256) (lf 12416606373) (lf 12416606373)) (node (lf 8191327264458147414166) (lf 1044909887320743944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 107761535713292) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 3506559) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 8265006121918684200988) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 860285396771553322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 6936804524210208047140) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 6936804531906789441586) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 16643981347) (lf 2214797329) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 123159932829786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 1062972121699680338) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 702640716170477700) (lf 3178809) (lf 990900782826750022) (lf 702640716170477700)) (node (lf 102816082649227) (lf 1080983770423492698) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695889) (lf 117653516222540) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 972886380290555912) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312403) (lf 3514795) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 105012756643852) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 882795696850501652) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1080971122617221136) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 9298167905236374257692) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 118760075051058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606779068) (lf 1044942876696182820) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13745036271623) (lf 3424537) (lf 8560199075189475590194) (lf 13745036271623)) (node (lf 8265006124671490523280) (lf 1080959575597277230) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1777861) (lf 864786791604420654) (lf 1777861) (lf 1777861)) (node (lf 16712081641) (lf 122610311397468) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222795) (lf 3473729) (lf 129756869197932) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 7084252365015470014480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 1135020364117213262) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 882786900220477452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 927825091759816728) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 122610043224084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956054201) (lf 891820488291565588) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914386186389) (lf 1135014318682636312) (lf 103914386186389) (lf 103914386186389)) (node (lf 1423172670715281436) (lf 12214435894) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942115) (lf 1004423675531460664) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 1062939679798427684) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 972888581327110182) (lf 1335429)) (node (lf 8117414157133615890572) (lf 13087719478) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 122610312052828) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885902347) (lf 3309861) (lf 972886383511781432) (lf 2885902347)) (node (lf 56628540137479) (lf 107215269232704) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 8265123229802647207990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 8117306057544056471560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1319057) (lf 3440975) (lf 118760812740682) (lf 1319057)) (node (lf 63225878470707) (lf 9150404794865009737744) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 1004393985495842824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 8117396131735627300876) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622839) (lf 7084333436405832597532) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 1004400584578973734) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 7453232293481722200100) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 8560118005998136262698) (lf 1409392645)) (node (lf 1826971) (lf 688195) (lf 1826971) (lf 1826971)) (node (lf 9445602264933595545760) (lf 136353267253326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 108864469893190) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559941) (lf 3457327) (lf 1044942878306795580) (lf 15944059559941)) (node (lf 1351817) (lf 1080977173353726030) (lf 1351817) (lf 1351817)) (node (lf 43435743043599) (lf 927847081992372288) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957302051044) (lf 972878683709046792) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161240211) (lf 3359067) (lf 1062977063193772136) (lf 14161240211)) (node (lf 12013838485) (lf 8264843990133075312664) (lf 12013838485) (lf 12013838485)) (node (lf 15101272279) (lf 74774576095240) (lf 15101272279) (lf 15101272279)) (node (lf 7986896983) (lf 8117477196528920117260) (lf 7986896983) (lf 7986896983))) (node (node (lf 6107389979) (lf 10939924496) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 981870486714155036) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 909832139498405930) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 8560118002699601379364) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 891820490304831538) (lf 2617319431)) (node (lf 6509830161) (lf 16912449571) (lf 6509830161) (lf 6509830161)) (node (lf 15503843527) (lf 131956428636256) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598311524) (lf 122610312216668) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 85771370446980) (lf 3391803) (lf 945866985576218698) (lf 85771370446980)) (node (lf 837765199679471754) (lf 1135030264486920288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974497) (lf 136347495596108) (lf 1974497) (lf 1974497)) (node (lf 16040943791) (lf 972892977360420872) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 3228003) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508519) (lf 6715398552731947221016) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961290) (lf 860280997248581652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440393833) (lf 8560027921910960783380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129505521677) (lf 10201096216) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001260109995) (lf 105564793733166) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 1062972119552196658) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 891802893958037540) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1188963496369373188) (lf 3375389) (lf 1062968271261499442) (lf 1188963496369373188)) (node (lf 417827) (lf 878304194132918326) (lf 417827) (lf 417827)) (node (lf 1908953) (lf 9150593962542034059310) (lf 1908953) (lf 1908953)) (node (lf 7449976939) (lf 129757338304620) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892968591) (lf 3162439) (lf 120959433343068) (lf 13892968591)) (node (lf 11745419407) (lf 100065222246416) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1080987063388209236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 882795696313630732) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642887) (lf 3457393) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 8265123213309972791320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 122605479559188) (lf 1810525) (lf 1810525)) (node (lf 1153058410315055288) (lf 990899680093896724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121508719730843) (lf 13087506460) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 123157516910646) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 1004413780195098684) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 972875387187380262) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 8117414160427787976742) (lf 155653)) (node (lf 121506840682637) (lf 107212853379100) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 12482871354) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 108864806051910) (lf 1892547) (lf 1892547))) (node (node (lf 10268778629) (lf 3522845) (lf 8117414170323392626744) (lf 10268778629)) (node (lf 1351717) (lf 981891933365026870) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 8265006136212335362102) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266891) (lf 972854494452875272) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035172900632860393480) (lf 3162443) (lf 972892981521170502) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 9664364560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 9298167939321234718810) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105585) (lf 882796795825274892) (lf 2105585) (lf 2105585))) (node (node (lf 31337759301653) (lf 3195253) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 102265050841116) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 122608701177892) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615731) (lf 8707754996888236507156) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597575) (lf 17249018081) (lf 8707854085975643488294) (lf 1597575)) (node (lf 221199) (lf 12886237248) (lf 221199) (lf 221199)) (node (lf 35738222010401) (lf 138551351017536) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638241477) (lf 129755526979692) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3260711) (lf 990910677626093624) (lf 11476770955)) (node (lf 11745419399) (lf 119859854393420) (lf 11745419399) (lf 11745419399)) (node (lf 59929625469003) (lf 8265006138411358617658) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722662989) (lf 972868788104249352) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5570207763) (lf 3195219) (lf 8707854110164899299410) (lf 5570207763)) (node (lf 12282388627) (lf 79170474967056) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 122608700948488) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 891820487754694668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969714099905612644488) (lf 3506557) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622839) (lf 8264961085922410414108) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004413778718703654) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 972870989006585892) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 1044942877098836010) (lf 13221568645)) (node (lf 1826959) (lf 14631329882) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 16107044948) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 118760812568650) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3227955) (lf 1044953873423073340) (lf 81000833945388945089052676)) (node (lf 1908873) (lf 131954482479188) (lf 1908873) (lf 1908873)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 7584211051) (lf 909834885995773960) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944596496389) (lf 3539291) (lf 15944596496389) (lf 15944596496389)) (node (lf 846777896962130068) (lf 102264782405656) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136903762043033) (lf 122608700981260) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130803) (lf 1062968268711362572) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 837759150552727568) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 1008892084881096732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 107764085415986) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 8117414159328276348964) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 1044942877635706930) (lf 11208351879)) (node (lf 15100813469) (lf 107214061273134) (lf 15100813469) (lf 15100813469)) (node (lf 1630405) (lf 138555109113976) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 129756868476991) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301739535) (lf 3244349) (lf 111063828693066) (lf 5301739535)) (node (lf 1433647) (lf 6715299469142098378768) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117015860944044108) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8560280116893024223240) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3309929) (lf 5838675991) (lf 5838675991)) (node (lf 65424633159703) (lf 8264979098121896673304) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 972870987932844052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85835946946058649289785356) (lf 107212584878104) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 119858445107246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 1062968270321975332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155655) (lf 8658067521) (lf 990899681301856294) (lf 155655)) (node (lf 121508719730837) (lf 1135014318951071772) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 123157785346106) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 122609104093258) (lf 1925283) (lf 1925283))) (node (node (lf 1187977) (lf 3473695) (lf 909834889216999480) (lf 1187977)) (node (lf 1315106069256880132) (lf 864793393975787578) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 1008906378532192310) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 6051198663690790535176) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691971768328) (lf 3293515) (lf 118760544305222) (lf 1224996691971768328)) (node (lf 1581201) (lf 131951059927056) (lf 1581201) (lf 1581201)) (node (lf 1531274456545771540) (lf 9298276029010826690656) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 7986896947) (lf 6936777489418304241676) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 3252619) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331224) (lf 10469670940) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 51133398229021) (lf 118760074936356) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255266907) (lf 990910675210174484) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 882803394908405802) (lf 1335443)) (node (lf 1319063) (lf 1335372) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 15033172044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1062977070777794724) (lf 14966882420) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11476885643) (lf 3195179) (lf 8707854095871248138296) (lf 11476885643)) (node (lf 127005875364007) (lf 131954482479180) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254456089550922) (lf 9298167921729048674362) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 13429788193594314408012) (lf 8560054936911655288840) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10134659219) (lf 3424597) (lf 1062970472834891868) (lf 10134659219)) (node (lf 133603213631667) (lf 963849490866536464) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 118756383383560) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724918087124272316500) (lf 990899679557025804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822190145161560200) (lf 3408255) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711688377) (lf 7600923335263932383260) (lf 16711688377) (lf 16711688377)) (node (lf 138553499295962) (lf 1004423674323501094) (lf 138553499295962) (lf 138553499295962)) (node (lf 70926889558109) (lf 7453286336677250744356) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 118758665257002) (lf 11074183301)) (node (lf 2214830097) (lf 15033983072) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 122609103437898) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474236461060) (lf 3424567) (lf 909835989533933638) (lf 9887797112474236461060)) (node (lf 58827831894059) (lf 1080981571400237142) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 9298167925027583557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1044942874817134600) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366039732372) (lf 10201235480) (lf 103366039732372) (lf 103366039732372)) (node (lf 16711884953) (lf 118760074739724) (lf 16711884953) (lf 16711884953)) (node (lf 16577880279) (lf 1044912087149379596) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 963877532305375248) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8265123215508996046876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922204) (lf 891817741525762098) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104127525053) (lf 945863684893851684) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 972886383109128242) (lf 13356032135)) (node (lf 12953329809) (lf 981891932828155950) (lf 12953329809) (lf 12953329809)) (node (lf 1908935) (lf 8855274920576303972398) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 14497079412) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731956875) (lf 3375425) (lf 115461875204178) (lf 9731956875)) (node (lf 11142112669538808283150) (lf 9150269686876188377104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 1135043453861691468) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723052) (lf 1044909888126124040) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10268893331) (lf 3244397) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 83568521478168) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1004413777510744084) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456473) (lf 972878684514353172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 963877532842246168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 118760075100216) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 990882085760368676) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 972886382303821862) (lf 1106053)) (node (lf 8117414157133615939732) (lf 13087653934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 12885524544) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 14497120351) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3195173) (lf 1044942878038360120) (lf 2885787659)) (node (lf 1368103) (lf 1116994973108994106) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1008906378532257846) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 6272631650169745866760) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 3490125) (lf 972892981789605962) (lf 10805715085)) (node (lf 131954281660560) (lf 819734302119346192) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 860268901815189512) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 882806691430072332) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598984) (lf 3506553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526455) (lf 131951865233436) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1062972118612672548) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 8707908119275567382548) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 872488965) (lf 3195139) (lf 7305739408983605051434) (lf 872488965)) (node (lf 1269911) (lf 13825065027) (lf 1269911) (lf 1269911)) (node (lf 141300197728441) (lf 13825114190) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 118760544133190) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3326251) (lf 945863686504464444) (lf 1155085)) (node (lf 1368201) (lf 963883583041880142) (lf 1368201) (lf 1368201)) (node (lf 1495254456089550860) (lf 1080969471202000960) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 139104396091621) (lf 8560090965708674318344) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3473751) (lf 129756868542572) (lf 12013723795)) (node (lf 12416606357) (lf 6715317487938654404632) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 1062954524547579912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147507) (lf 972886380558991372) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107144219) (lf 3539327) (lf 6107144219) (lf 6107144219)) (node (lf 12953526425) (lf 9150449837458353291292) (lf 12953526425) (lf 12953526425)) (node (lf 138553297944732) (lf 107764958707754) (lf 138553297944732) (lf 138553297944732)) (node (lf 68726792364093) (lf 882806693040685092) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3326217) (lf 882806693980209202) (lf 1105927)) (node (lf 4362346521) (lf 16644333688) (lf 4362346521) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 115461539659858) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 702640716170477700) (lf 3211577) (lf 1044943978355294278) (lf 702640716170477700)) (node (lf 129205167055019) (lf 1135026965952036954) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079631) (lf 119852807913548) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 8117459179931387346952) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537345173) (lf 3539297) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796951) (lf 131951596797976) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 122604942688268) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577650871) (lf 7305649324896429572116) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1135014318145765392) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 9298275991627431346204) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922144) (lf 1004423675128807474) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513899808129212) (lf 1062957275205697572) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13745036271621) (lf 3490073) (lf 972892980178993202) (lf 13745036271621)) (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 1908933) (lf 7896134300734210031662) (lf 1908933) (lf 1908933)) (node (lf 1974505) (lf 127556167565416) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 3506497) (lf 14497120372) (lf 13892706443)) (node (lf 11745452199) (lf 702640712344371216) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 8265123242996786741326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 972858892767887372) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 3375473) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418967) (lf 1008889885857841176) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 909834886801080340) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230805) (lf 10469269532) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900736126696767516) (lf 113261912113206) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 106994141370981130044981282) (lf 1062972119954849848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 882798996593393702) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597573) (lf 17249050865) (lf 990910676418134054) (lf 1597573)) (node (lf 270363) (lf 12482723875) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 127556503011391) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033385995) (lf 3326245) (lf 972888582535069752) (lf 5033385995)) (node (lf 10846928735012479320070) (lf 1135012667535679552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 9298140897932261146678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3457359) (lf 990910679370924114) (lf 1204243)) (node (lf 63225878437907) (lf 837748701165731856) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248573974) (lf 860280996443275272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1126035163082014898) (lf 8560117989505461846028) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 101715631349909) (lf 3375485) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526455) (lf 783712102706954268) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 1004403883113906214) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250203) (lf 972868789983297572) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 891820489767960618) (lf 2483134469)) (node (lf 1237135) (lf 1597524) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 108859436556358) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626565) (lf 3506479) (lf 1062957276816310332) (lf 42332338626565)) (node (lf 1908901) (lf 1135020368882270286) (lf 1908901) (lf 1908901)) (node (lf 12322848423038629232654) (lf 981890277923520576) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 138554573168874) (lf 882808890184925192) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14161436819) (lf 3391835) (lf 14161436819) (lf 14161436819)) (node (lf 12685090981) (lf 9150287705672744402968) (lf 12685090981) (lf 12685090981)) (node (lf 136904298930391) (lf 1004384090159480844) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986896951) (lf 972892977628856332) (lf 7986896951) (lf 7986896951))) (node (node (lf 85232590957988797898440714) (lf 9664225296) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 1008892084881031196) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 118760074985514) (lf 778331) (lf 778331)) (node (lf 114852565098911132447113276) (lf 8707691955289546227748) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 909834888814346290) (lf 4764803079)) (node (lf 6510092321) (lf 16912769148) (lf 6510092321) (lf 6510092321)) (node (lf 13893165191) (lf 136354475212896) (lf 13893165191) (lf 13893165191)) (node (lf 1621361844068098150) (lf 127557845188671) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 85771571798148) (lf 3473723) (lf 118760813396042) (lf 85771571798148)) (node (lf 1053944579064422562) (lf 1117024662070427760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843345) (lf 138546787287116) (lf 1843345) (lf 1843345)) (node (lf 16040911055) (lf 990910674404868104) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 8264925054926368129048) (lf 65424767508503) (lf 65424767508503)) (node (lf 104575551798932480008470554) (lf 1004396185324437524) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393785) (lf 882796796362145812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537050976269) (lf 13087473688) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 11677564974) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 105015306780722) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 972888581192892452) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1188963496839159814) (lf 3391773) (lf 118759202127922) (lf 1188963496839159814)) (node (lf 1351843) (lf 107214598144054) (lf 1351843) (lf 1351843)) (node (lf 1777801) (lf 7084387493895012302902) (lf 1777801) (lf 1777801)) (node (lf 8255283307) (lf 5460866824533992112136) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842263877932630150) (lf 3211591) (lf 1062977068562481256) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1117015860944044116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 972867688861040652) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429905047) (lf 3482023) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1004393987374891044) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531562716496056) (lf 1044942875622440980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88521223348365) (lf 878297595318222876) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 131953610063926) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 118760075132988) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 882806693174902822) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 286725) (lf 8658067577) (lf 909834888009039910) (lf 286725)) (node (lf 121508719763613) (lf 963877533110681628) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559197) (lf 12482936890) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 108864805265478) (lf 1892515) (lf 1892515))) (node (node (lf 1122437) (lf 3359007) (lf 8707709980683172020280) (lf 1122437)) (node (lf 160531180961796) (lf 1008913531129298998) (lf 160531180961796) (lf 160531180961796)) (node (lf 43435877294091) (lf 9298023804341949300790) (lf 43435877294091) (lf 43435877294091)) (node (lf 7181262891) (lf 8117197971152999383048) (lf 7181262891) (lf 7181262891))) (node (node (lf 1224988445433233416) (lf 3195211) (lf 990910678565617734) (lf 1224988445433233416)) (node (lf 1581231) (lf 117657408552976) (lf 1581231) (lf 1581231)) (node (lf 64327135158293) (lf 9298276025712291807322) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 972868788372684812) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 3277173) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 105563585773596) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 1004411579561197604) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 972888580119150612) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204363) (lf 17249018049) (lf 990883185271996454) (lf 1204363)) (node (lf 188431) (lf 12885450816) (lf 188431) (lf 188431)) (node (lf 70922862534689) (lf 13825065036) (lf 70922862534689) (lf 70922862534689)) (node (lf 15906676933) (lf 129757338959980) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3309863) (lf 1044953873154637880) (lf 13624254603)) (node (lf 15503581351) (lf 123156241842252) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 927843783457488954) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422740499) (lf 3277139) (lf 8707908153360427843666) (lf 3422740499)) (node (lf 16308953267) (lf 1116971880478769168) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 891817738707189768) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187077582389332) (lf 909834886264209420) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7969822190145161576596) (lf 3539325) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297241) (lf 9150404801462079504412) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890977949) (lf 1004418176765280294) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084829) (lf 765702104391434276) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 107763548979242) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 15033172003) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 16643981396) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 122610043666506) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797105876965343236) (lf 3277107) (lf 1062968271932588092) (lf 9887797105876965343236)) (node (lf 1044936279761125512) (lf 138551552344148) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893197967) (lf 9298140903429819285568) (lf 13893197967) (lf 13893197967)) (node (lf 7584211047) (lf 945863683014803464) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366442500260) (lf 105563317338136) (lf 103366442500260) (lf 103366442500260)) (node (lf 16711950553) (lf 1004411577950584844) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 118756651991052) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 107212048007184) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 1080949679992766492) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 107764958773298) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 8560136017098110894116) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 1062957276145221682) (lf 13355835527)) (node (lf 10805780625) (lf 927848737299611694) (lf 10805780625) (lf 10805780625)) (node (lf 14564253893) (lf 7600878309163263246382) (lf 14564253893) (lf 14564253893)) (node (lf 1908967) (lf 129756869156972) (lf 1908967) (lf 1908967))) (node (node (lf 3154239499) (lf 3277117) (lf 118761350266962) (lf 3154239499)) (node (lf 25841409253391) (lf 7084234350616960499728) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 1135030259721961548) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 8707854069482969071624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 3342697) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 864774696439644184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 107764958527508) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515496) (lf 882803393432010772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127537679366701088780) (lf 927848735823216664) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 123156980039726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1004413779926663224) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 118758262603812) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155659) (lf 8658034801) (lf 1044942876830400550) (lf 155659)) (node (lf 121508719730829) (lf 11677319203) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 131953878499386) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 115461875818578) (lf 1990851) (lf 1990851))) (node (node (lf 1253513) (lf 3490079) (lf 945863686236028984) (lf 1253513)) (node (lf 1315106069256880132) (lf 102265520816186) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 1116992771199696950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 882786899952041992) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956877) (lf 3391821) (lf 8707854103567829532742) (lf 9731956877)) (node (lf 1974465) (lf 136349106503696) (lf 1974465) (lf 1974465)) (node (lf 1531287651155091476) (lf 14966882367) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 8255332435) (lf 882803392895139852) (lf 8255332435) (lf 8255332435))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1405189058732695606) (lf 117658213859356) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718605853) (lf 118758262431780) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 1044953870738718740) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597587) (lf 9482761497348356702400) (lf 972875387455815722) (lf 1597587)) (node (lf 1319055) (lf 622659) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 16107044940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3244331) (lf 990893080876646456) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 136347495530563) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495245658989871116) (lf 927847081589702720) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 13429788191944845590604) (lf 6936777487219280986120) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403094675) (lf 3359063) (lf 120960775520348) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 1008885487811330064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 122610043125768) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 1044942875085570060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 864776895999770652) (lf 1515673) (lf 1515673)) (node (lf 123160135155868) (lf 1062972118746890278) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727329366109) (lf 972875387053162532) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 8707908131370195288106) (lf 13221666949)) (node (lf 4362346525) (lf 16107462768) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883271) (lf 136353804124246) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 118761350226002) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3506487) (lf 945864786552963142) (lf 86321394720907)) (node (lf 10994736874783047434250) (lf 1135024766928781398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843407) (lf 9150666030031676768320) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 1062957273326649352) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187332) (lf 3473761) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103366442385556) (lf 117657945423896) (lf 103366442385556) (lf 103366442385556)) (node (lf 1117015867454570648) (lf 122610043158540) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577880247) (lf 1062926485658894348) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 981891930814890000) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348640) (lf 1004411580500721714) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1153060609606910172) (lf 118760410480676) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 8117459203021131530290) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 1008913530592428078) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 864786791067549742) (lf 1630345) (lf 1630345)) (node (lf 1908965) (lf 14967046260) (lf 1908965) (lf 1908965))) (node (node (lf 9731956871) (lf 3408193) (lf 120960776175708) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 85771570872336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 1008919572671791182) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657395039200723048) (lf 1062924286635638792) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268893319) (lf 3309933) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 1008889885857775640) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 945860935041040404) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775325369) (lf 882808890990231572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736230924) (lf 1008913529116033048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 118759604609080) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 8707908128071660404772) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 8657969217) (lf 8117459196424061763622) (lf 1138821)) (node (lf 8117414157133615939724) (lf 12215148598) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 113262583201856) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 14967046340) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3227941) (lf 1062957276547874872) (lf 5033271307)) (node (lf 30239724199943) (lf 1135014320964337722) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 1116992771199762486) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 882795696045195272) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187981) (lf 3359055) (lf 8117513259410799607882) (lf 1187981)) (node (lf 1466419) (lf 819734302656217104) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 860277697908342792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315731) (lf 7453313345080875483148) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462613) (lf 3539321) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515703) (lf 136349911810076) (lf 1515703) (lf 1515703)) (node (lf 68725987057741) (lf 105014367256612) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598971) (lf 6936723459416915230756) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7453313361573549899818) (lf 1409359877)) (node (lf 1269903) (lf 13826023502) (lf 1269903) (lf 1269903)) (node (lf 12953559201) (lf 123159127523406) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 122610043633734) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3359023) (lf 118760410677308) (lf 15944059559947)) (node (lf 1908903) (lf 981897981551394894) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 1116998268757835840) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 8707664918298619166728) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161207443) (lf 3490135) (lf 8707908158857985982556) (lf 14161207443)) (node (lf 12685041829) (lf 7084252369413516525592) (lf 12685041829) (lf 12685041829)) (node (lf 9076798002144061472918) (lf 1062972116733624328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 891789699818504204) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959644179) (lf 107214597963811) (lf 3959644179) (lf 3959644179)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 138553499295900) (lf 122608701227050) (lf 138553499295900) (lf 138553499295900)) (node (lf 114852675792889672658419804) (lf 972878685588095012) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 882808893003497522) (lf 1006706695)) (node (lf 6509830169) (lf 16643981379) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 122609640308818) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 79174300680324) (lf 3277113) (lf 1062958376864809030) (lf 79174300680324)) (node (lf 129204361715851) (lf 1080987068958376032) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190289) (lf 123151745450060) (lf 15101190289) (lf 15101190289)) (node (lf 16175194287) (lf 972888579313844232) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876933) (lf 3162467) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508531) (lf 136349643374616) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398212635) (lf 860277698713649172) (lf 51133398212635) (lf 51133398212635)) (node (lf 9150697582724241866934) (lf 972867689397911572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 10200834072) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393259) (lf 100067235512366) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305049) (lf 1044940128856637490) (lf 15101305049) (lf 15101305049)) (node (lf 1139548160517701820) (lf 107763146326052) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9739988966106397196292) (lf 3162395) (lf 990910677223440434) (lf 9739988966106397196292)) (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 8043708253324154880046) (lf 1613961) (lf 1613961)) (node (lf 2040041) (lf 127551134302303) (lf 2040041) (lf 2040041))) (node (node (lf 11745222791) (lf 3522881) (lf 1044956072983199836) (lf 11745222791)) (node (lf 11745452175) (lf 8264843985735028801552) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1008926169741606996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 8559955859918876213260) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 3408241) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 1116976278525345816) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1044940126843371540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186392) (lf 945863683820109844) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103914386186381) (lf 10940022812) (lf 103914386186381) (lf 103914386186381)) (node (lf 1423205656064114716) (lf 12214501430) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 122607895478328) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 972870989140803622) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 1044953871946678310) (lf 1138823)) (node (lf 270359) (lf 12483584058) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 123158187999296) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 127556503724136) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3162407) (lf 8117477220718175928376) (lf 5033517067)) (node (lf 10847144907794593103878) (lf 113262784528460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 9150593966940080570422) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 8707601867903835865096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3490127) (lf 1044953874899468370) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 864770298930003984) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748167) (lf 860285394489851912) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 8707691942095406694412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 119307817394325) (lf 3391869) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288719513) (lf 9297942725255005323292) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995575837) (lf 107764958674982) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250171) (lf 8117315080136474017828) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 909834888277475370) (lf 2483200005)) (node (lf 1564823) (lf 14362632278) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 14362001492) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 122608835002438) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3522863) (lf 107764756938812) (lf 42333143965709)) (node (lf 15637717129) (lf 117660831105108) (lf 15637717129) (lf 15637717129)) (node (lf 12322920488879339945998) (lf 1008911876090396736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554371817700) (lf 972880882732335112) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 9297861658262689251352) (lf 12685090965) (lf 12685090965)) (node (lf 123709622509721) (lf 1004393985764278284) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 8117513225325939146764) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 13087408144) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 1116978477548535836) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 118758665084970) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 828752499174735908) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 945863685833375794) (lf 4765048839)) (node (lf 10805813401) (lf 16912449603) (lf 10805813401) (lf 10805813401)) (node (lf 15503909063) (lf 138553498501216) (lf 15503909063) (lf 15503909063)) (node (lf 1621361844068098148) (lf 127557845901416) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1171471) (lf 3506491) (lf 990902981850005578) (lf 1171471)) (node (lf 1053937981793255562) (lf 1135039060579942512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1974417) (lf 1008923970718318668) (lf 1974417) (lf 1974417)) (node (lf 16040911023) (lf 1044953869933412360) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910035) (lf 3342691) (lf 1677910035) (lf 1677910035)) (node (lf 30239992635415) (lf 9297942723055982067736) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 860285395295158292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 972868788909555732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129237020685) (lf 878297595049787416) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821465) (lf 107764958822456) (lf 17248821465) (lf 17248821465)) (node (lf 1007735) (lf 8560199067492894195748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1188963496839159812) (lf 3440925) (lf 8560280139982768406578) (lf 1188963496839159812)) (node (lf 1368227) (lf 927848737836482614) (lf 1368227) (lf 1368227)) (node (lf 1044953874094915720) (lf 8264979114614571089974) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3227975) (lf 127556503109736) (lf 1187857)) (node (lf 16040452239) (lf 105562780467216) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 1135030259721961556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952557) (lf 8560027917512914272268) (lf 17248952557) (lf 17248952557))) (node (node (lf 7896026202252887867526) (lf 3506545) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 9150593950447406153752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 860285396368900132) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302006923448) (lf 1062957274131955732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914654638229) (lf 878301993364799516) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 136351656640566) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 1004423675799896124) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 972878685722312742) (lf 1958111) (lf 1958111)))))))
set_option maxRecDepth 524288 in
private def p38062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac7db849f0516224c41988fb1f4d469614591a18bce46667ef889690e324bc4d588709f3f42448b28ebb014e3c6401a80b1207209e401390ab0c2a18ac3138fb721521a041458893112e20cc41d895712da46448528f9f2146110438485f50c6a119484d4f9f8bfa17ec7cf51918f5e12ac357518f8e0246363e686bca2cb46348b290a8a31b458c34e8651050a11dc316518992d226644ab51878f5e1424397428984ea0a228bdc275007a0a3a7e4c0411f9145e634086aaa2eb1ec42f351658c4e42428b1cfb70c5642427efc98d12d93f2608980d69f8f1ec43974fc591360a2a7d3c4b70986426c31a805d08a920fe41f89870e5d3e8e3aa817d06f93e86449828a9f3f158c27f4f9b920a26644494f638c1e17ec2254f558a0e04940a64f518c420a3a7a6c75502fa14d278ec2510452174444389ab12913c4e44c886d92e621b2784c9051332215a6c9c1650e6e06543b5890d90ea254c4ca48ad8f2a15d23b8c0a501a51ac63b6877110051ab622388ac8bcf1ac42f386ac91fb19fc25286ae915b1a64058849e91531e7c1f048378bd619623ecc0a505ea0b7a004c12f025a091a003c0df01fe039403a80e300121f640038837088600cc22580390c4e22862398fe4800f1f6441b8039006e00cc6c28d811ea63f5438080dd01ae1af40f881fd0412082c013802b014a029c3d182471fa23e8c7e5868711423f4c45687010d76182401c8fa31fa21af43d18fd71152186400348ad807217ec30a8fd7115a3e64003c8fd000e0acc7da48fd8a063f347e7852309f9001e3b28007000645ec41988ab059d22b601c91a51f9211ac7e748a180720adc2368f99234a3f2241bd183106e00cc06b80a501ba00dc4508d671efe18a438086bd0d760ae4158840d0d120c1418a882104c610ea450c03301ae029406e820b04120ae4450833b056222a4880909720ce40443b2916291531c0435e86bb0d161a243e987ef10420c1418a48a1857218543149101212e1d9448686371e26227e32d88439e3a227a41bc037234245948bc47d9807200d4784918e8013038c07280ff01be464442188a91142002401c80370066035c0528f5108ca3d548c388ad11f9002642188a9114200e401980dd01ae082c10480a5014e11cc7b184650fb220dc00449078b921b8426640099fba00247a684a51b2520de483883711fa461c7ec4f4d8d3a1f5c7d38fdd094a3f143d88c3d1e9a2fb23ecc69d0fae3e847cf8f970fb23e6a7b1c473234a11947ec48a9908600e401b88a91ec611d47ad4f639152210c01c80330886037406b820b0412029c7b1862508953d8e34e87d71fe23fa47e38fdf0fb31ec42528c328faf1f5c3f387d89e9b0bf426648a99086228601c80371ea600cc06e80d7041602940538fd11f463f2c252918d22ea0022421c8a92306210a004c00900063d32421c843006e00cc06b80a51ec622848c4503f82e20e640d148a19e262284456c837115a4632421c34106860ac430b803301ba035c8cc820b014a029c81f91a71fea40048d48842a33300cc06e80d70416082405280a721f642fc81f9047233243928d4d00d094a401a8d3c6170c6e3c4c44f88a1106620dc4b088ad0cb61d948c69032915322a48c19179857a43fa454d18322f1211e42388a8a34b002400380010c7a0a7c22a91a3914e24064a38900a2f300dc8d0916586764594003800500020af4158906522f2403a8d0c2bd1ef946662528842a32346440719198a2e345c4455519f8fca1bbc4d4919d935625d28cdc9991209466603a8f08a2fb20cc47d4f13800e000431b829e9e1300cc78491811e253f6e47d8f1d93322582789c0351e3a45f2784cf131e11244e4be89129f4f3e9c8c688ad106e23f48c384651fb5465e4cc88aaa32b189c2255193a2de241a8c8c0350072463e77d84731df9463600380030d020b3a8c5c173048d46261588f5c921b0ac480848438012001c00182cf115622cc419884312d22434357848f0f62439281fc6810cfe40fa8bdc961130645ea493c83f124d461e0048001230b18d422a5183806646063159176a2ff196c4b1c83712c545f61588f04a2f7196c2f687269e1300d478448c7907e231a784c2b1057a3c228b7c83711f93d3633f848e9e3b00d401b82b91e2a45bc8b187651e653c4e01a8037000e00140008f13057a0ae478e8f4d22f30d4c385829d063e22844cd88c2a2ef110c2255175a2d222ca8b9c90522e326644b4516f9de60cec787516d90121bba8b5c99b11413c4e15e8f1306763bda8b4c8431219459e450899b1159459615e82b92129458e003800106a60e44469829ca2c3266444f48d3913e266446948c5918a457e4c688aea2bb18dc32d515b929e45664be88628d8305dc0bd80308d7b1b042fc86bca2af05e40ba8030a2ab05bc0b68030a2a71e540e285749097038c085442f882610ba424c6cb102a16f4071825b0ba625244a7884b109224ec431897b0ac2042425486ec860309fc18082daa2a308b411a8216a29f424c253908ca29b097c0b881aaa29707040e284a0a29342342549096a28f18643b28726a28b1fbc3f6914383ea08041235141845e08dc10b428b84ea0a2a89fc7ef0fce070c1f14ef180ca01a41234e7f8096112a73ece7f1cfa00d401c8ef09cfb39fc746803d1cf939fe01b803b007e39fa89ec25d0859) (ReplayFast.packedGroup 6 0x22b62e288aca3f7106c8fd52138b86484a73fc4431cfd112e221844aa3fb10748fe520d889248328cec3ab2339498612d85d2a2cb20648b251e18d0e47828e1c4472385471622391c4a3931c6c8e451a9888e46a292fc61f22f546be22391ae91cb10f44724f6380963d8a454c41d1151454e2d49152860b108418244cd8b92133216dc28105b50b7e14082de85bb0a0416e45718b8a15c2251c44709451276223849c8937111c24d437b883e0dea1bfc41f06fd0e0620f838089f3112427c43e7883a0f9a1f0c41d07c10f7e20e83de855f09fc15742e185020b82180c0a906011406224850089f7112427d45398b8e14e229bc5c70a6d14d62e3853486f3107c1bc437d883e0df2197c283065d0b8e14082e288c71114231449f888e127a250c447094113fe22484fe8a63171c29845338b8e14ca21dc41b0875178e2e185e28af317142bc45758b8a15d22b9c5c50ae515de2e28576a297111c8a5524b888a492a923c3a7248d487e2a1921ea40f112490351ed850247b27a6c5c71e993e8e20f8fa2a4bb260c396525b832649664a68873932621ca444c8890451495e2c9922c926f254c49b48cd9326233292ac065048d40268049012a4a721bc4c446438c96190c3bc52518d661ad4309524f839a22b2926c06100da11fa925c06d0c9a118a924c2830f2e1e4419740f781ee03cc0185247883e1d2c0b8837ca48b16ec40c85d0a48720642ca81471d8246ec91d523d87d648f2920d0e70a0e3de291fc7950b521f4a27ec44909f9402680485071eb948f62ca922ca43f05cc90f523b849e0fac91cc1b303d148de28390e8a46b141c8755233839a03b4123421f902216fc91584e7127624f44d589a1129224c42e8821f0a3548c640885951d8248be128895503d2221647c8884a45b097490d522b83761e3c273855e8117022c13381a29ebf1e5c1f045d58b761752369cf5f2006077478346d18da61b443095229883e05c41bc52278b7620442e88767244b25344c8c99313213b062dd82510b2a1742749cec11d120774749522385ea0b72910c7e90fe21f3a27ec71b09f9486690c8b96a43f171c3a8845f0a6d13f609e84fca43b48745e88591177d48762ca859f19c9486e2dd88190ba24624217455d836a139c2ae521998460fac6084771808e1dc290bc5c30a9209ac40f85e287c710741f15215845608d40d152138a9209ac2f148b58d0202542fa82cf12be23ac45a5211846609040d1444b80a2112a907d20304be08d410a520d826613fa905c5c70b86153a904c32f00620b4c0e583e4a40f17142e384f8a40b192c3238802863f09ec18f520384be068a900cc4f09ce315a8ffc449026613f28fec79707c5241640e8904a3f7208421d51f9889213f28fbc63500ba196c03d91f592ca214e4a38852a2871ff43fd9142a33b106c1348409087522de8ce88b6a3e7038c179470d8c761c341b085f50542211c4af43e5883a0f928f8c41d0f2e0f928f7c1c3042d47b634c80b105c11b7e36f86db0c2547ae13c809505a147a623f84c908c53cc678c818d1de93c9e7968f31094a3c9a8f3c7f10fce1dfa8f2c8090f71478e25390f8a3c309e404f82d0a3bf08ac11a81aaa3bb049401f85071ea23c4c0a5486f928e21ba457c41b105a09c421d486390421f5239ec25b102a16ec365841901c60ef44a4894f135625f444388b71352218c4bd91db05e6042408586ed0dde0b2431b805b012a00d4340861705a222cc4578947131a21044ad88a3002617d415081670e7a08a43f281af0f060f928edc6cb0832038c178497790121e1c353858b0f761bb44cf89a112ed4766406842c8ba716ec40a85d2a3af187401c828aa3ab18743d886aea3a7187c3408279012a45ec1679197112547468d8881b1005473e22285c90b8e118a8e6c09f059d23064cc88c0a39730b43538c5e835b06b4310861f220106b67ea861d1fad06a60d4822d0359472609e850086d3105c1b45165882645928e3c44500ce03ec23151c5814e12728e1c1c5038212728e0c5c70d8200c40df8246a37f26ac45b51bd8b76174c0f391bb929621f64d0887ca37309a48dbc173035546d637791b3a33a245a8d8c7930f22184a06ec6910dc5036606c801701b946be053849ea35b089408451ab8f2a16a43ea51a9814e12828d3c6230d1a1aea8c4c8f512a3254c4a8516584ba10c27cfc047001200c24b6c17104d20e7c0d549058da2200a10dc5c5083a1e844014219843208ac10d48fb8bea4624357428d8c360a32472c63d00be115a455c28b109f01e441dc8951067266c42747818f02429c31290908f0319448b28293058e459475d82931f6e3e7c30a90910c4e42a41458897107625b4472885b112620cc48288ab11f6427433f8275087e42ac3c09039013e0b3c17291a70f461ebc3d890a5210646a478c84a90922032c2a881d30b6946a6025820f0b6e137406e51a78cfe1aa435788fd0dca12a48528f19022e012c06e831503a6083c21183f92105458e08b80d68f03459475d82931f6e3e7c30a90910c4e42a41458897107625b442d88931066241447d909d0cfe10fc85585ff0bf21f6478c80970952464406584910d5e42940e985510f4616d23bec7810fd21df27cfc03922c523ee7cf85fd0bf223ec21e909b0986127a7d3c81d0f9d23ee7cf91651d7618542fe85f92122)) (q (ReplayFast.packedGroup 6 0x5cc29b5267a4c6499c3dc5269901649a29adc449088e15ca9acc74306d14d5e4438920a6ab05c40d1807102154d4e44281eaa6a3220c46f534f852a266a4d3c1b30f12269c0f5534d90e621e28f9c05b0c6e47ca8e6c17323994d2e1e6856111d6237a9a4c96312ad4be626084bf0c6a4be42485347836e0f2a9a2c2d100b64d0e42088b2a683012c8ca533fa4ce498a99ec0eb05924bfa99dc873267323c4218533786120b7a99ac171034d4cce0e285a7042d4cc60e783e2a65f24cc4a6532d828e079a995c2b908754ca649e894aa64f4a648b25325885e07ac991c88311e94c860728108a63f1a9c978531d929217528e0c0d1238120f60b0815f063e231c41e52eb83664baa98dc1bf038200c2975c3ef25d54c660b18194a62f071410b5315a2b2222a989c93d12314c464ba86eca61f0ed4457530d838647c2985c25b0ba921260dd878f10914c263f487f10fa94c1e40683ed25894c163a68802a607120c980c6cf097d1c5638a8802a5ff1b3c17852fd8cb64bee4b18894a5f345a444652f78f3e0f9297ac7950b4a1f52979c8311f414bc607186cb23b94ace1f892b28d9b09348c883ef0d994bbe0718108a5db202c931521b87e2486a975c78907994ba634782dca317171c8c552e7901a10bc3dd92e5930e23ba971c95b12661472970c53f236d21664b18858a5034a0437652c38d964b0a4b5c96312d54b0e40b92c2a5bf089496252dda2b6175296dd1bf10bd4b6611e81a2a5af1e3c2418560a5ab09ac2f152d3885a49fc0ca52d181d6130290dc24f0b36486a967c7a10af14b360a381928e831d0c0b5851c8d9b1e240d984150b36202c12885bb1292252c46c887d130e0f341e581e903d61eec3dc913d012a1a043858123017e1aac4b4919711822244167831f0e821b344ac52cb82e20df2945c6c925154b2607192c4a58f011c06a52c5885e4a6408452c3a53e4b064c086eca57f24ec43d488990fa22224d3c7bb110b22144d3527183d649c408452bd8376158295dc17106fd4ae616f83e6a56f46b40f552b582ca0652959c80d085d4ac60e28576a55f1b2425f52ad836a163c955c7870ac14aa647589a4a54f187c952d25f2547466435752a1839e1e842bb46f1828e07a2375c6f10fba1baa94fc24f253b205c217529b8f761f84376529990ca23d294bc25d252b2064217929391ea4a464a885d4a51f2064217528d92a222f2945c0e5097d4a264bd86eea50f029c06d528583d64a0e8dd9262930323dc4c05281a4f2175293fc87511e949f60da878709ce157a93dd26324f325444bf527790ce251293ac91710bd49ce36782f2a4e34564440525d92464972937c7870abd49b6499851aa4d708f40d55269a4c61eec933c987129548ce930915b021548ae0b28192a44725644a4520990ee25228f9c8411119478e114895ca3bb042437691d990ce26028e6c4590a6d46f6072810aa323202c2cd9262a30f23844aa518585920f3289ec7b90c3a1eea39ec41d0e793d461419208916b09e445a4f1d8b763c72424c57f1091087e39b821e8e1b09dc38649b584a246f2455c039115515762de855c8ba320442e849b38c3a461a4d8c6211f8d26be30e9190935b171491949ab8b7a48aa4d0c4a923c524163c98904933f09fc911499b883247ca4ccc41323b1264e13a91dc931b1a1c8e6497d887a46124a9c03f1ea1251e310828a851b09d414647d985021f62143c275050d10c6209843085e3106417842d184f20b42167c279059d124e21f8492928709644254451887a114222bc43d08ad0dae20b836a854309dc150429f84ee0a7a14ec27705390bce20c82f285db1064176448f887e123a1b3c41706cd0bbe20c82ee864309ec19048f9882644f2216c413085910ae209842a8853104c21444f5888213d2229c43d08a5115621e845489e7110427945618b7a158225fc5c1097d156e2de855a910f23e444348f791f223da470c8f911c1234647c88d0917f23e445f486791f2219a114c9530451220e4a98882922b254c48a491f92a6247a475c953128521964a9886490eb254c43a401391d6004a474c8eb11d12276475889c90ab23ac42a48c991d62322420c947108121764a3885c92f725f44bd491d92fa247245dc97d117524b64c9892c9267264c49949879342267a49ec9a1127924ae4d0892a921f268448748db9342236a4acc9ab12b121de4d58876927726ac49d492f935624ba48bc9ab122d23664d588d8919726ac465497392e6261a473c97311cd235e4b988d6908b26344224909931a242242dc98d10b523564cd88d49123266444841bd933206f2418c9991061248e4cc89228fcb26c43f249a9936a1f924afc9ad0fc925764d987e492b726bc3f2495993521f922fac95b0be9255e4ac85f49123255c2fa488f92be17d2446c95d0be908a64478228911722341144887912208a243cc88b045121de4438228837b21dc0de484590f206f2009c845002521064208012907b20f400948399072004a41ac835002520c64188012851f09d430e828ea4cb013c8bb43cb882a0f2a1e6c4150799157e2de855e8a2f16fc28b451b8b7e146a28cc5bf0a3114762df851c897b170425e44c18b821302248c43f092113de22084f6a4c716ec2e845cd8b7617322e7c5bb0b9d46562219194a49f1714927524584ba49127afc41d1ebd) (q (ReplayFast.packedGroup 6 0x348401c94571bf238a4210841b062a1b9437e94251c49515e022805b22c2107420f80ff00ee515ca2d838507162fbc1f68728a8b7011413b841d083e106c5f88c0328b30a641668890a8af0114210841b053a0e145ed54258f621a04354498ba84a262a5adc38707162d6a68ec41d08423472a2ac6a723b9514e02d807aa8a31d94396544f852a01c4163544d8032009ca25c11701a939e6a138e78a88f511c14454498c6e1962a23cd43288e509c7125447808a18dc44a8963113225cc6a194470cae1b9408b93dea88f38a4a048e0f0eca1c246ef8331066a37e46b385071361511634089aea887154c2485199a3321aaa4b8d42512e147d603c91f50cb1510631a8658a327464c247543f916621749f9543d870a2bea6cfcb41070a2f5a022cd9f056e0112a1dc095012e36d44be8e0a808b367c1588044a8732404446543787120e2c5f854338cf21aeaa15c41d083e108469cc2dd28560b6a022c0451a724f6670f861b1b0139d646688789cab0ec43bc4e498c021ada49ac91d126938ee1a78dd7068d34e66cf80451a71377609588309bb317dc30086ba9baf107420f8dd182620cba6e6c1652736370e48681929b831a348d74dbb8fde1ff43bc4db38ac613e26cbc05d00f535fe01f818d278d34e671494331c0a387c6c08635056a348401c828b112a258c32d87650566377a69ac6a1112134c602e818d00f5347605282e29a2f0254063406180c2223a68ac03911260a324bec41d0842185634c80b105c5018644e828c808b367ca19841d083e108402285f70c2a17e42fd862b0c4a189c1578055003e008403082e3065e345c4be8e3b1cea37746cb8e791b8610f431a827b00721a04145889322fa224422b87110a2247e472a497d883a107c197842105c625f46e68d7f1bae36cc6ec843d0c6a09d401c86810516224c8be889108ae1c246e8497d9a2a25f42398e5e92fb10f4385827b083a108417186351a6245f44488d1d12fa370425b867f093e36ea698c893286e349e01c828c9a3b18d421e8d1c9a3f4f644d94d1da2fa22444be86870d0212dc24f8e489a2f34e469a8d271a62345c68e8d1f0d0210f431a82750e1622444498288a79b4d2432d52fd8d0222425b8cb711adf35bc6475291803245da6bbd291119d35be1c28389196d357e157801522ed01160228d9e9ab7186c97e828c9aaf20fc44c483b907601ea572cae5070e2b9a68ac4731c65112e8be897c808b50cc20e841f0842112c8bb8015002e0064019804f008a012c15786010c0618bc33382e308e635343fe823f0a6e47e420e841f065e38cc21e93cd1aee34546ab8d5b1abe35bc30d805d04ea025409592f2a79b36f421e80951a564f34a1bc4731b194f3602e841d083e0cbc13a93cd22fa20c422b81250246374628891f91ba14f3644993cca86b210444d5433883e1084a18c64d00da0abaa17cded1cda1d9472f53e9807e06349f4542d8ce21ddaa15c601003e0abaa14c68d2351509e210841b0e02045c18a5425913a0a2aa11c971113a0a22a10d32303d1507e3129264a83b025ca0dc89b10ba032a6d4c4c30d59114631a84509b3f367c2398da8a833025c06554178bae153aa0ac5d70b6d50160e99404a8270fbc6015411919e503e43a8192a81b22644b98728a81710345c35409883a107ca03c13d0e360cbaa02c7a3081d500e7ef86aea8033f7c35453ff850e4fb406353fd8842106c9fdc70306294fe60c68b56a7d7107421093eaa7ef308c1c28bfea7eb107421092e8a7e7025406553f1877e4fbe34091eaa7db216c44b53eb814a0b6a9f4c14b1e260a329f3c63500ba115a9f2c23f0462023c23c81aaa7c700fc0a593e19e260a2a9efc42108360c529eec2c50efd4f6e39693d992e622629ebc6cb0dd94f5620a878912b14f4e46588eca58b205c12c92c4a7a323dc4d447158e321c529e7c7890f754f3601f8286a79720c4434814aa60303ac980536384b603949b185d4a79300e431093c780f64f1641d828aa787095c0c98873129a17529e0c1cf0f4215d2933c80b24cd4efe412877aa77b03b40778030a77720949da5299a53210c29dcc1b3276f1e241e553b584ca178a98ec819122e4c729d9c81926154ec612d9320a75f166c0f553ad82ca1cdc28d49a78b46269a9d5c3170699269e1f789a691a323444aa53a9a2ae00c4192837ca74f1b243764f9f814a0a047cf53a5a396316a9d1c38902c60dae39c836aa74307840f18ef4a73f05f429c539d84ae06529cdc7370ed14e660b1816517f14e5e0df8210a72b3c9c4d090de826f04ec09b8246a7271a9c632539196b21a9c5aa538f8b2e16642c88bca9913058c0b28c88a71b0eac0d1538b8386100410853898f0e161c8f2538783860f929c2c263075247ea9c1c2a306094d660b59358a70307fc004537f91b623ba9bec0a526f71a3c16f530d880a4c32947c25d251d4de63c792bca6ef070c8fe537584b2476c40b91bf11da10c298fc24d101202fc98f531192b24c4295bc24d10ca220c95b5191817e46429b9c0e5232309348c89371a2b604229b7c16b0e8608a44678368a62b4c54084536d84b64b7408552098b76059490485d4a6d7016c15053698d2e0b829b3c25123214d469a881e8977f2efc5e885a319c92efe2cd8597177d4d960ba8378a6c712fc9b0c91d129d4d7e0be8536a6bb) (ReplayFast.packedGroup 6 0x249c3d694e12972388c7068e1103b636146e5843f0e2218a413d888f0e0250ca493d4b9007a388c30d82750f5a53847068e1103b6372c21f809702561c44a788893118220c44488321063e19e434383bd1b6e267c6d0835300b6378c1608d24924b1a1c448490b9afa492c6c347ada9c21eb419d8d848f5b5384711861b007a0a2c44c897329a61fb43fd83350ef2186c2e385c51c5a38446f187090eca480439647a784ba20642189189248913c641884f111210046008875ba9ea35a2393c5c70b9218dc31a8d59249635aa008ce5b0022144ca5c84731cde1fd4728850329391a0e73787651be116e63b28de71c8e155e0d0920a8a2711cc72340119cb6004470b44f3a6ae12fa062c0e526d90046a5c8e231c1a38b470886190e12140c2ab87651bc611f40ed8011018a0d046c240118aa610fca21890b22d2249c446801109ed076e2e385c90c6e18d4094cda124963822062c5b91a1e1a0c711875b0ec21a143f2897b0cfe17ac01e85030e12186469280c5124a258c3768658818b1a0c2dc868512ba24dc4a88553094e025c2e185c50b9213cc27b800d02d204a428e80c50baa144c67a40c583b6040ca7480c48aaf38b4a5c8e110a061c2471186191a1e16e42ab8d8504ea1c9c2f5872d22fe2612393c5030aa61c2430c843f2886242c8b48973124e223439384f309ee18c431986350f4e1eb40b492e28aaf18642ab833b1b95155e281870924ba51a22aac5570aaa478a6d5c5c70b9236ac9258e369b63171c2e48db1249638faa7ec0ff0dca138a72dce5b08e6386a6eac33b1ba953ce2e185c50b1253caa7dc68f0d7153e640a9280a9ef49e437654f588e635caa79c59519c153c630d917aa8d3154ca3454ef8b8a17248e254ed8ece53ae4c8895aa9d3531c03c54e780be18f422a52538e12494c7aa54d780964654a6b54e58b8e171427d92070042180c8e754e384ae204493192250ed5535e3fa87ed0b8617142d694d70b5d53863139264a9bf10cc2074e638b8a172405886990945388e71184731cc553762e185c50b5d14563d185b08a27145428984bb0972478aa6dc5c30b8a16b2a6cc40d0fa1535e10787d0a9ab17142e4849d0936005c2fc9176a9a7171c2e294b4a4a7494c39754d186fa0dfc19382ab0c254bfe07592fea99f1fd43f69265041a189c3e854cd84a2532ea609262a993082c06c54c790b62142a62c8170d9209649448430a987205493094c1a4f21bbaa5fc85b10714a2694488f2a5cb4b943dc54bda78a01faa5dc5c70b8a1c1c3848d4b02661402a5cc5c70b8a52de09984faa96b11248e44d479a8e492c69f54b38b8a1724a58c68d093552be40587bea64b207c2d593b4a5bf168c05f824d10120fc496f932497972f2c2c08bc2a95b1e840e783e4a95716ec2c987250ba248943b454a9880647f2a53c8230efd52961d1837ea947017c14f5443812e129ca214fc590ba3f128d2c7af23495276272857b293952860ee8f54a93f1e542b8549d8ae2154c2538cd4a9371a3c35d54998e021aeaa4bc68d093d525634c84a0a9274bec1455491812e12a4063548f888204a40498830a91b16b40e285b6a91707142bc54898c6e016c14f448f812e19fc24754878c6a017422a49899f8e07744c4886f1ea952163cb87d0a90718dc9b554818c6a196aa3bd477051551fe8b58834891f12a4247547d8fe21fa43e8547b815e02c41f2539f8eaa4e7aa3cc03d00723a0aa35c12b064251ac1455477a2d62252a32c563241950166c0811328ca371c6b3803f0246501471494758c421c2c145831f28d7230444954059b0250146a181131b8e51ac714804506a6377c2848e19041e10845c08147075e2d02a35c1131b8e01146a193eb1b6a048c6c0803f07d209dc20e841b052e38a4310870b0a120a2c70c8893112e083c4608fdf081e0c843d187cd078a0b2c1668e2510621aa44fc946b144d50160898dc7024650143858e28a80b38a401f8621280a0a2aa39d2b310ee23b2951d2a3051551c6107946ca8df093c992546d822e0362a35c24f102e4c92a02c41d0836226c44c886f12e60534a02872ea7c34f840a6546982561c4427b5467808a09dc20e842105320a5c44788310cf20244171546582260d32656c00f064132ae47b8996975332ac65685831751518e19088c9111d5186409945f8ed2265c47b8430a8af204c21853f987e2304a983c259260d354e00c802722c5044e0898d811c520cdc6a9833b28ae502402282771a86383c6b38df927d611043848fc71b6a260c34088910c6e0af470f4e79870e30026a9d3f91cf2354aa2ed161053d516e3bc876524314fe611f87ef04621ff419d83331ace377c15e82bb1c3e1de469081a30eca4fe2a2bc1131c52186470f82bd1b01044e08986211c51511e00f80d6a7fb006401380d49b27009c00c80d69a3b0e241c58c8282273474a2394091c3e34447078d67007e4ff4714811305161c2428381250882011413b84111126226c44c892310de25cc27a84f71eaa052c396872f0e6e05943c3858f036a092c403876b1b26265402d88eb045220c404c8560822703fc01f8d43008a0a2c44d8853284a044c690542580b6063403b4fc78a0e1c247e34d1da88e50246eb87070c120cd419c8e1f1a86383c7148ddf1bf234742208db50512224c44d8899112e214c4b98fdf058a)))) (q (q (ReplayFast.packedGroup 6 0xfbc9dc4da5880e4e126d1c24f2565368613293329b3b09ac970498d84f226324a9c27512a523e640c88f88aa704fc2a94d9b904246726cac5c522a52f562838bd49b13025434082ce9b0f158c2504d7d8afa49126bdc75526bd35e631f864110050da639c83689aeb07142ba4d6d846a08b41094d6b8d12188c3094d6580ce091a6b1c2a906fd12f607284bc9ac3098407782469abb18dc14f4d59866a0cc410a4077a78a01da6aac2550325352e13f84450c9a46c24f6c58324c527ae4f589ed0c25351e127825904aa2b826a0c4e70b123e2a69fc699016216a425046d98db2184a69ec0e326e2498269bc0e50d921302698c271105a178a694c0af0ad6128268dc0a505c1343e3f587f30f9d343640d8776998f1e5c191840307c608d41bc4ca184c610ea64ec9ab2652173a627c25103d52dfe1c3838516fd2f5601f925297971c2c18f4bbf807e4f825becbcb1789242e480889a88cf00dc698412980a24602030c7ed0b86171c3fd921117a900460948da300220ac4030412988d636aa030c5c70b92242a008c4670eb60044a5c8ca080231944233801116fa327462780390c3609d40ed84411b621c240308da30252128e4488fa0825319e42518d0d1c5d0186233875b0b8e1724925806129c204a2030cdb10e121104328846700222df464e8c4f0072186c13a81db1b5e018433c867f09463692094c5c70b9204a2233cc9d189e00e42338bbf1942141c6d84bbf9a1e171c2e28449239213ec9038cc71b620064010860328ea473c1a88e091b463d8c157919516fa0b9417a8e3923a636e2233cd0f1b56327462793e908ce0acc5df4d0f824a048c6878ca10e36331a233cda308ce368268cc61b27d200346bf4c9d88de3272687c5c70b8a047409285011941343634387d91b71341e01f828a998f171c2e48cc69a0700fc0a541db8c6a18dc0ed8daa99eb023c0d54cc79b9e492c6cd4ca18b8e17246d3924b1c61327615a8da2989f171c2e48d292496346a0edc47303b52f563bc854e977f171c2e48de5249636725bec5c70b92351a529d1611099261605282de930700e402d93c692df170c2e487011249128e2e285c9014e128a492c11709c5154e2a98925124f082ca6e4925802234f415c8d411c460ac469f863704ee24946a886172972352c2208d550eca52ec6a2865b29aa25846a4867f11212496a708d448e4f09e430b92fc8aa71fd43f687270f9e249439385530686249c73d8e730f6a380a493c9270f5e1ecc1a18e00924f39c43d883431bfd154e49280111c461fb43fd82b90ef2154c7398df30eca0ac46f982410ff60dfc6d68ca106a637522a9c3430fda1fec15c87791c46170c4b78983297226142a989271a1a15f468145538aa6388c52994ef1c99294e3b285031a0526166f494ef0aa6379a4c1c23305721fb421d85c51a0e331ca5c8927130637dc2818cf8930709043fd85c507160e1c5be8c9d056252924b7c5c3046608ec2e28d551a82085c3b28d0d1a0e160c5ea49259aea1c9c6bc8d7b0f5e1fd43f687cf1c461fec492896f0afa0ae46b187790eca340a4b7c2b91af6388c3f687fb0b8a358c3bc87651a0d249615c8d7b1c461fb42e187fb1ac61de43b28d0c8e4f004462785c51a7a50a46b6843f009235d471187270c521fb43fd8d7b0c3225bc19b833d1ac2358c3bc827b0e161d94492840d0d7a294c35f49258eca186421f87270b86036c90e8bbf014a451c6ae8925130525be0088c4f1af634f40248d750fea08cc11d82151aca036c0528d5d07ca26144b78d60989f1fb41a187f50fa62ea638086bc94a71b9433c93490cad26166bd8e230fea1fb4119823b0ff60cdc19982151aca0f946b1843b28b525be3fa87ed0b8608cc11d85c507d21ecc1df82150fa62ea22dcc12b0e22518a008c011296616e400894d51ad116e6711896f002253544c294b90c2e398c2e185c50b9236dc0ed8e171c2209e404a8681088216e442b896908fa16b42d78d250f46074c01a86a929fa030a4c2d4d51c46185c73194b91b6e38440ed8e1b1c5a09e4340844109561ebc38488fa92df0044a6a8e268f5b016c45545b98d0222443848e2c89db0c541598304802300442e2875b0b861eb467a84ed0b7212a468780970cfe388c30b89850f461abc4b7885d0196074c2d74985a9b600422dccd0f19ea36247118e4d0b7226146fd45b9a972390438486170f620a3c44c89730e521d642dc4985a97239047118617067e39343848e230fda171c3fd85c51bce1de43b2828b24024f6a276c75b1a3213b44c2451583a61452276c0110eb61eb468c8d0f19ea52e4706843f012e19fc7088e2303b6185c3f685c70ff6171471687090572378c3bc8765189e315c52984ed0562223c009805b1b41346602691809a1f00f401a8d0f1b0a11dc68c4d0fa306261267ace4b012e10fca5c8e531c4633d41a083351b2a376c13a803d29e204ac449883105820acc69b805b1b5d33d66fa94b91ca6388c3f685c30ff6171473d87790c321c243b28d0f1b2a53c444c89730e521e8c67a4d0f8fea1fb42e185c506861f4467ac5b102aa482c735499f8e7225623d6c75b29c2388c3d686191c59261615d8d248f5b1eb43ad49279cae1d946f448c98d1e0b823d6c9270f5a5384a5c8985119238446c28dcb02561c4415c82b11bc60c7c1a98da0930b) (ReplayFast.packedGroup 6 0x2b965768ae507160e245894aed96462bb41c28b1a96331cdc58c55a58cfe23eaad1c45d00dd5686116837e9bf7092c20b8dfa966b2cdc1c38b34989f06cc6274ccd900e333299fc59b267d3e2e0e18f8b07c5567e01f8f78ab3b181c30686e2826704cc0ad559b8c8a118aaccc6a724d1332640888131991565e077806ea5af204c96b558180d25602acac0792b27017402d9014ab2309741288257166d4ea66b193a8ab1717dcac5558f8046007c00a82a922ae01baac6cb6904962eca8f4d1e90c8a11faac5c5f90dc5326639c8c98995306d40d98ca8ab13168c2c78ce0aa971814aa5558190021fcc3ff87eb2b0137ee0d98dfaab0f028c05082468d271a4c16f5585815a091aac1d27928514d762a1935cab034814157555da2aa5574018557f866e0f9aabec737133955ee0b59282aaf34d8493154a9864652a4abbc23506f955d600a801f01b555ce3b28edeaae3011c06d956f804e056aab0c3892ac155b63b2912eaad7201c2cb9262aad30e2c4cc438182ba0e02ab3c1b5045145fe2dd917f13d94a0e2c181b51e39379e2cd92831bcd559634982dcaac724dc47a5561900e092c0a395558e4a5552966c24b259939ee200832b1cf5232e0a3923086d30da446788cb12a221d44c785d1032614243b4555f923e23d2aaec1510345556ea5685aeaab3038c5ef55578c061824371553f8b8236dc3c7953e885b092c97e842c9333051c12a83f10b42266497ec8f111ea21cc44192fcaaab058c39c8dc2a6630cac998555398320fb4603555183960b7a971d2e310f1553e46f83caaa9b11ac29c554b8c161b8aaa4c2571be5551e34486b8aa8b070c200832307c5550e13f828306f54bf697e8192a9b31fcc3f594d8933b4f543c483ef133a1ee2aa0c5bf1b5e1e1ca9fc93d12bd42be85585d7215d1b7634486ba8db31b7436c553d86560f8aa9dcb9507e2318aa9cc8070e4a1da2a9bc595028e173c92c8190aa6b007401580daaa670e1460053bf87624efa193c39705460c9a520c449088a29049cf8a1aaa630a8c1d2936eaa5f011c0ad552d87761fac3fc86770a9a1dfa193c32706f539563f587f91ca954ae22484450a614fdea1b93f6aa5319dc3bf405780ae01e24eec9d913ba184a52cca5514b2184a526ca49149a184aa93c32706f903361c380ccaa4b16ac3e9525b84ae051c92d8ec0aa471e3c0dd855eaa431664931551f8d4e44d2a8ec1c509fd544e4059512aa370fb43c495198e4a1ee2a8bc0fd048d54561288af2aa27165c2e655118b22164c6194c4f989e173aa87c4050fa154362558f2a82ef14dc0bb8530aa1702a416f5509a3f215e2989cdb7262636e2a78c25702c653c2a83c88503d14b4e0b292d2a67f4cfc9e7519d87164672a82c17d1359540e0928bbeaa030fc45c941ed828e07b2908c3b1242153fe1cb94eea9fb16a495854bfa97e032a6e1cdc30ed153d640885d4a9e7009c01080fca9e3496c2e754ef86463e8aa75c17d070152be99f94aea9d305ac28d47778fd61fe43bb54dd98ba0e245fd522fa45e498a1d0c3a10ef1313e8dd8c4ea9b71cdc62554bd8fd61fe4a5dc3b70ef152e64729348a957202c2c992628eef151c3bb54a5870e3182a51c59b07e223e2a50c397069d527623e9324a8eb14ec6bd417782ee13faa35c323295151a619194a9046a0e02a2ec16306d120d64198834a8b715dc2b881c923f135de4088d76a8a31cdc28e4d7784ae35daa21c8150ba950ce0b18192a85320542e6540b8b4a15da6bbcd77274550060bd82aea7d318d46ad53e1801205fa9edc73907121daa9e9cc490b2e30a29e2c03929794d369a68192a293452478a53b98f6a1ec485753af8f4a25629c6ceeb1db212a4744538597b60e2c5a0484f8072349c02e884e921b06544868768a6df05f41bf536da8ba224a9afc38517f94d5ea008896820b456c08253498c7a528a999ca5329114c7649e88ee9f8b00f47e280029f373e6c24841ef879e0d2a0f6c1ed043a07ba981c7f30fd61f4297ec22303d14b8e4668368a5a7095496952e1839e0f9a064c0c91fa9210e31b948910861962929c81304aa494a96bc255085a32ac3b548458e7237ca41cc84510714b2639c816323c54ace408927d84ae1752472c8a71202239292ec4a9097d494e9d193d30859488e623838b183148761c38b42a4231fac3fc866d0ef1482601b8e96a33b09548ce52078d4e30928e7c25d2339472610780d891f349148c488f8a33b206494988f8a3071d9489a517f8f1e488a8a9c2a306fd451e1518daa9f43216c45140cd8e721daa064cfd1094a3f2a001c0cd000603227c5c335042139ee0e183e29ce753ac3b54e719f9612a477d4e63814a035a72bcc33180a394e1f68c149c9b016ca448a5300f1391e02080d69c8309841084e3f898a46ba71cc2e5291138c63858123064138be0918bca9c37263c3b44e0395de2bf41f78b1080ef00e403b45b9888216e2700c50724a537fe388946a9bf716fc9b74df784ae48226fac61928a132762be8c9c9be7201ca5549898c3a26226f4c2552639379e12893ae9bcb09649644d6b8c7e35aa4f6c25113d934f612d8d3c9bb700eca504dd58812502a6e7c269271936e607593029b6f06ec96b4db184b24bba6d7c58924f915762c4855c8ba316ec2e84d6382f2358a6d6c59f29e536ae0b894a49b4f)) (q (ReplayFast.packedGroup 6 0x96421748b78d961bb445b82f2ac931b3c980814f05e5591e0e18401042959160b881a2ac870b1416181a2ac831b24b07563f8d920522b1ec0e5258939262fb8e48ac77161cb1cc72521f558de34a849a8d731a2c35c5635880e0eac6505633881258c61d488aea5970ad40d1529387464b2a334c25d2525198633486612361087645c91bf11b623b41e6821d25394b0697f9301029f247c45e4149902e4b042154005829e00140a4543584ea016ca1a8286a99b2054a66562f844a12fab16c1250246417ab15d48d1c8216da5d8c5950afa2ec25eac62117a9509601b94249f8f18747e349898076262210fc57d043d580637a9600abe7082caf94ccd9022333259ec79716792bce1298af29993203c664540b8f2a502aa93c74f2a4d0c9e3a78326aa631d2ca98545d87125172998c7a126614b4636792d09cf71e6c73d54fd8f2a53f29b7c75526dd38fe3488e3ea6ef10149bb45558b7a1552278c44109e113ce2e084f2a8c709eca31483d82c620f28f4d5c323d1552eaa59442ac531f341a753ff807a4ffab13c56703a158965668ad309ce2b12b11c6910935588660a95e51711587e22c8d7a832b065493f8428ac3b16342cc8cf68adb02bc2b681d0ac37141c79454f7902a53dca14527b902a49ec376561981d63c724c0c9812bb5585e1918f5eac2b205cb0950378cfe1a0481b5613828e10b2b08c64509921b8aae7d5cf183d583e4c0929cac1b562c36e560b98321e9c621498193025722b04d5c71841581e60c8b8d07d6301a927d24f292d58161369603881247eab00c6270db957fe1a795d5068d57f630d913aabf7186c30f90fcabf34264283908eabef3a3c76885071d8d57d6385872eabe7011c09955f18e121cbaaf7cfcd1ea6141c7eb55ed8c361eb2ae2c3eb2b8957ae30f86171fc50c0e1818692abcf187c45555d19eae06347db55a79ef20634848559da2aa06aa80cc05d00b64062ac6c71b2b4d4ffe04a93feaaa300fc74755078c3e0a2a2dcc279077e16e2a6cc3870f4d4c8e149862c97a3541cac64ba5a7ee2d1a06ed5d129b20c4418695d10fe61fac36187f901ba0ec472a877b0f9e19442bd8bd10a962e945c38c1f04a24c8aaa5c8152981532e6018c4f84a2313a5e8c7eb0fe61f3c3618bd1174a15eca654ba58fd61fcc3e7857b0fa20fa4361922d17262e9462d54cbab1a307c991cc2125132054a654bd18fe61fac3e787f90bae1dea5d2c81725124a7a06ed5d10fe61fac06e87ce919711ec16340dd86120c4426988cb09ba045c18695d10d8615ecaf380dd174a2e1c60f82511842173c40a89492502245c5ed8c151806305c98084a9189d2e963f987eb07d21f4231fd3612601037618883092a96567404483af04ce559406e84730b5e15ecaf495570fe61b0caa8922d0c7e08d40b691f90af212045c9824f18b64a7447a891f2bd518fe2bd8089075e48b40888267062220043ff87f90346091c4d6813f02ae06bc2b593a90c7e093c62d81e926464a7231fcb8917a22e941c3914881bb57a4ace958b2a9606ac0d4816f02ae49948f495b70c7e0372af5cc3717ce03ac25f555186220c24aa5959d0b5e15ecac5830d243257b40b895eb2aa20facaf787a6abd72e4caf587a6abdb02241d7811104ce20043ff87f90346091c4d6815724ca15ac9d495ed2bca0fac8a495ef870e2fbaaf6cb89229257ae1c38b82abd3150c8db55e78fe61fac20187d0abc7160c66a55c5836651ba90ec27d052200c264fd3f7243a2d5a59ec40307c92cd659a8b3c91970c4418684dd2bce0fa4201840d193e307c20183e91195327e3fc9507193e23d44a895c52bc620642ea55e3985a2e4c2cf8c4291972d1c6ea8c191846300c0d988caab8b1fe464f88f52a0e578c9168b9316a6310c0a395c4abcf5744981559184aa0e2caed558dab225632af2c3eb1809578e90c95e1a45a3172aefc8010ffe572e09b84faab8f572c5ca4b3587162cd264fd5072b8e204c2174b7f96fe327c1c58b62abbb0a4c35d55db902e10c264cc73719312d861c3838b16c1576639c8366abaf50a493cd2790dd5064612a8190abab04c40ad55d384964cb2ae8c31106121a2435d84d32b154a4e9499164ab9f55445c955cd8c6e356aae5c3eb181d55461f58c0ca8bf204c3ac873916fe517aa68c3972a8653428fecf5f2aa247f2ae2c8132b8a0e2c21655c7aa0e571c1c195cb29524864947929d1a11572e9fb8b56ab93205c37655c78862205c63055c592a2220c9318b6524762ceaae1c445088611faa83d59104aa093c59d4ba78f1206cca8387ba967b2e9c1c28b3cab830cbc1a655bf8966243c4a55187a6ce461c9754c9f96fe327aadec917260156ee2bd91eeab731fac2f185a5272956de11a823d016645529cac691098a126a88dc25b2b6d438e392859324cd3c9e7a384a9223526867939395134212ac87152a9901a0fb46db92a9279d56de05f8599250956d602f82a08de3168437855b3845a178aad8c5a7256133364098ccc99f3168c2c6859f19f156be2c2953e95e30fb41f88af0995732ac9cd55ad8a7e069a579c25504962bcaad5c25d0ba956064c387b6a4ab20043ff958124aa0aba4b5c96b0d5104160829262ab53080c13951cd8a864732ad3c13d09fd55de2d287ce964705c4ac04b1b82aa480a589c13f06952bb6191957707c5) (q (ReplayFast.packedGroup 6 0x327c5d24d11807a0a2c9f680c297f34e4c6304a578c1617f435b497787d225da4c9cc1518620e2c5a4497d8502594a49cc74b06f91aae1928378884f4c6c108429f8a92087604781a883cb175c4d04127a8fe0a7a089d1971126497a006cdff1c3e360468880450822107c210841b0226371c4be8bd717e200346a1940527d604fc6da83bf078a0b9c6fc82091c522e0c310870b049e0a240f2889310f6230443b8127063d003670f8d81007a0a1ca1d841b083e25f45f8842117ae044c6e38dff1c3e360420e8893112e45848cd8fdf132600340db8127024604ac6b384271b6a47b49fa82dd1c16389433c96c30c3e123c95296490d564bfc1f687870439109e707841b083e25f45f88a1908422f5c0898dc71bfe387c6c08d11008a10441df83c705d20b9c1668df9067e377c714862105421c3431e8e051c26147c5fc851b127224cc443842712b5264e4498e1f1b0200f4a1d841f12fa28640228277286a20c4690805f08de38124bec1131b8e37fc70f8d811a220114208842106320d4c6ef89931bf20cfc6b394051c5200fca1d895311262d0c70c843f1426382c4be8db5075e0ec41e283c705d20b9c4ed8a5704aa204c9644e199c3e36040229435058234825a1c04504ee108420d8a2717b60a5c41849939bfe0c6c18c8e1f1b021074210841b077e36d48f693f527d60b747058e251a8619e421f96c30c3e497c01e92a5112622741f6946717b5044e6ff8e1f1b02011413b841d083e108420d94070226383c01e84411326359c19a83391bae377c6fc87070c1238a416e8621050e36d4449889912e62d0c70c945917b538661f683870e512d0e20f841b17e20fac1f68b830e520554a1b8b429327107c20e94071c1e110470f8d81022600f4a1d804508360494a1a8d210582377c70c93f7132638a270cc41f083a501c70784411c3e36040228113007a50ec09294351a420b041628dba9bff387c6c0804504ee107420f8421279637fc6b39405007e50ec5ec8a21052e0a1c4498831024604946e394071c1d37fe70f8d811bfe00f4a1d80452796108420e8bd9052e106c6018a2104ee1fbc20f87fd050e224c4188e1907060d4c1c283871b8e2d1460894070ef6383c603854509d6302270cd3cb008a108420e8bd9052e37fca1d82771c3e360401e8a21050e224c41881670836300c09f8ddf075e0ec45a28c1104aa204cb334dff883a4f2c0228e1f1b021fdc3f78d430226371c1a98ddf05860b049ec8d2100720cfc6fc8dff1c1e0ebcaf98e291c321f4c3d98c12a797107420f8bee9c3f011415e8e1f2796371c15c8ddf06a61fbc20f87fd1c521de43b28bfea7974f2c15c8ddea797011420e841f280e044c19d8e0f287638a46b38441024a141c01d93cb057634829e5c27700b606349e551998c3e466492f56c3883a47b49f58e0b0952350ab60c38516a95afe5f98c15070e30c264fc423193d5af612a825915d559b6408966cad771a0435756b9977233742cd8cd6ad6f029c7e456b58c6e0d4c32d896122c22304150800d063d57c613c80951061262e310898b2be152be40594aea1571e0485590a30a0e42449328f6c89ef0494283870909ed5ace30d8d2725f652029b6d36d0515499e2cd825124cd462641c91892bb55ac60e282650b4e0852b57c58713555ab60719314926324f4498568f875a5a3a942c25125095aae2d288ac839307340e456a982e65a9e12f81a4a6a74d4c3dc56a5932254e2b51c395115d5a7e0e792cf09fa5a7ab50c1cf2d3f1e841f1569d877209a421d569b83ea056ab4cc3a924fd07260e48030ad2f0ecc0d4569590360ecc3bd407f80fe184ab49c409075210eab48c7950af14b3e0e792cead1f102421d47998f321e74309568d8c42140c3d995f0ad17006c016815aaadf005cab7568986220362249c5c10b7a027c3438492ad0f00840ad5685814e011c06b5683814e035ab40c20b258d11462e085bf08a159fe8be93e6acfb0e2432d567ba32e026c16881b7106159e6388831eac9319fc2485425806a01e246ac903113a349a03ec54500f91476a21932f0a391aa63d8861d0d51195e07596488727235441989630c6e18643b2818d284a195c1c980ff0dca108c18a52e38242047c09192e2acef107c3a58802a92b02c4a4a5675881a1f5ab39c7490ef159c600d802901ad3bc677882ae9aaf355c145536987ae4da29a8c1b326a24baab37c7170e26200a3a6c74d10061c5c29c4fcd8a063f32655c259102632ac218527382a6056407b4df181d649ca6f6cdf11bda091a334c8190cd159b647a8951261521c60a3819310e2146ab35c8170cd159a63a387450c25599e99d8192accb209c1d6927ea4a3208c92887450ef14a6612c9298acc71cdc3b552bb874e4aeaa48c671294d3c26a488f09091d4a6694c810aacc3059439b8813086223c44398933132235549d685070ed151460b29450a4ff101c650466ba4fe576a331c6630cd5597e3f885411a1952ee41094ba907320549854093812620e2b2ec497099919ae33591b0acb7206c3e74767901e4c2c4a6894f132225ec3b396598fc61bba8b2c38b22c914de1308e410f9a084a03fc029094101f63a48536800301fc000807cacaf10049c356558c92200ab29c27f060959468f68304ac9f103410c52cb85664b2ab26c6cf27a945361d1914cac97) (ReplayFast.packedGroup 6 0x2f525ffc2e517fd2f2e02e844122fa20c427793e6911b017431a8441006a185c13c80950d02255c446916f108213ac9f340138c4a004c75888cf88fa4182009c6250952417408d84ab20c617745e584e30986416c02e843d096e00d41248dc51b9234ac13b863d29ce240c8be884710aa25846a690650c2e520c03d94250cb6058c05c8101071251741c98013119e0484a074d4d88f64182695c6250952417408d84ab20c617745e584e30986416c46ac6251ff20adc158906511aa3eaa5e5c6251796345682d846b20c1344e32682b31f460aba5e5c6250952417426886ad205a1a0404a82790e06419430b86e5006a09246e2843d0c6a01745e588430cb20b9c174896122fa20c4b3d93e7290e05a42794bcb8c4a1c0c8328ff911aa0ac47d548d591aa3454a439197179533d6312906097ff521c8d1948897ab34a41234bcb8952189482e84b70cae1ab46c4902c968702c434c82de943359bc27f49b38156131c24e49898ad258da461c56b03ea16ba312c4a908e641c423986251ed211cc255907708e611d493285f90bf618aca32907908e611dc23a88c3087a12a431a907520fa3ebc75989b30e1202c468a8727205d230e232847320d918964c4801922ee18942fc8027118604a425489b388e626cc83c49899432230c25484ab168611cc461812900763ebc83a8275088204944c484651a4e41b402e884f112602e44184b43825247e45e5851f16862f544a3847920e52f5623c907e979741c44a39076968747e42888b43128e2f2c7d84b439f5a2d0c8354bcba0de2d0e46a93e69433230c09486090bf645dc00b8a18946b2354a434a19895226244d9c46508e641b47d79071093e235425b9486931311d42399078918711dc46149478ac613fa461c4731d6521b62a6821c88d3039412784130b82576ca6288f52ace11a2434c26b02e20e8c67a478d8e964aea234c8f312f623d448f8865102e09649d386c901ca185c25f81090cfe02dc35791732c9110462ca87a68727058c73a945c867b093405f92f085370e144c041eb83660fbc0f54243904e5a720ebc3852631026e053916280bf017c6e994091c9e08fc1218231047239b4384809b1bfa0cdc19c83311b1a35c46f68621007e141c092828b27c622640c689731a5637d41628e5e813739b402f8dd32812393c006823f04861fbc1188239083e1ff420d809b1cce1ec40eb8d7105363634199945485371c24283829a8137509c04d83e91cda017c6e994091c9e003411f82430fde08c411c841f0ffa106c6a6833d1cce53846b88211024a00ec0ee8ddb10d221b444c89471b1a0ccc9fa8ded0ef6069c6de8b35012a2d0a19ece6d00be374ca048e4f001a26246b881d79bae17ec932409b83ae1e8c1f4800d047e1fdc12187ef046208e420f87fd08361f44a708d71067a353410881dd1742026c6f6877b034e2cd219ec00d0fee0fa43f793410fa10a6e310803f1aad075e0eb841f08362fc420e841f07da2fba0ebc41f1801026e02f8dd32812393c19983351cda36345ea8d7080bf003404d8d8d0c56499404d8d8d00be0c5c0dec2b90691026e02f8dfd083a108404d8dbd27ea185416e93eb1cce390c33c8d4d0c3e12a495287b11cd9026e02f8dfd008a09dc689823f083a090c20882310472107c210841b077e28846018bd917de0b9c174835f06c20d4c14b8ded05820ebc16183b11a562d1472f8c11007209541468813112610c447888f511da21cc11489590326026cb3d81d702421e340de405f808a08c411c823f0486017c19f8ded06a600343fe87ef0ef6107c20d8bff174a4f94a17405f801a017c21e84651c65017e4618d4d067a363414d8e6727ea36f404a800d1ae2048c01f804504ee50d46958e6d12a6224c418805f08d238ca14dc8c31a9a0cf46c68d71007e011420e842124be187c44983931b7a185416e82db1c8619e4048843f053639b21c9c33d1b1a230c6a689b31a560b041c949b3a4be224c8cb93ef078a01148e982e905ce02546b88123007e08fc2088231083e106c0389435034a10f421f8a19144e276c7198e4306be095426184f31469230e0068d71067a363401f8e6d12a61884449889912e6516438593eb1b7a0034025804513661a0472c820f250e036c7218091087e0a6a1c9c23f04861fbc1188239083e1ff420d9454867b011411f8243046208e41a1833d1cda35c46f6812306a62f2c1c988c2a8b34d047334393808a108415d82bd1a560e4c72f54559bda069c3bd8ba48227044c9f8429b918209dc3858123112220c414d8bcaa60b171c982543b8e2a0cba9ecc80928a914be2fd86b68443120c3c781bb1b6e4f644a08221123a12fa1e8c52f08c504361e8832e820f041c110810ca86f203c47888f3132225ecb2c876aa80b105c0b188868e471c8c35187b6a7db08d41f1492ba4c6143c495894aa7c315fc24193d9a4c64ca42b053cb88d6133299dc227021149e6408957a9c531e6ca9e4e25a4f2498270fd1b31b7138660e294fd0b520854b4282169c270b6c05495849c1f0e549b74e0b8d96381640a94c110712a6eafc8f6a953356349cf49e595362a6401849e393ca278c0184dff89ce4eb26fcc2552675377e2218a5703c9371e09596789b6b186c1444d818d1a12826b3c6650cda184a6a1d3e1048d348661983ed1809327eac68346974b))))) (q (q (q (ReplayFast.packedGroup 6 0x29642228449273a4f845508aa9155a50fc552821f04ba15f43c78aa30ba2267e9cf8949133e29f29f0d39d09a63f6c56c93e104432914ad7857f044156be20a8a5928ca56bc56153e18fc21b2456b8ad304ba06ec9f04fdb95b2105452c8ab315722aec55b85bb043e15f43c796db0b9a1ce44a8895d0d96299ca6c939c94b3183c2fe860b0c0a2962278c447089215e4a468570891b3f6ca40448b84ba15f4aed95c92762039469b93632986042c31a848b091a185c01a805d0cb647dc4b0818d09e21432b75c47d0bfa00ac3058443088e1aec7e4967cadd3110c22389a1155103c6222844701e15b9e40889eca4b349642e85685a2c62682ac2c44508921cdcac2562f89520422ab5c2572ad520ae415927ea8cb111422487370e725192955c91f11d6120cb1792aa959316fc2de8ac89bbf110c2238ddf2d095b3607280e32d995b960f2967cadc717f43058443088e1afcb70d53503ca5212b6fc32306915b761f79238adb711142248a7f273e2ad24e6c4450892273250ac25124c625542dd8a150832038c78e940502ca2902b6cd48728a1561639c9584adaf11142248a63273e29aab6acac9273e2a12ac0d58112955b4e2c0859715491c4640c880d15b504ae388812a81e303c4266486d877621b2b68c8170ddd5b3e36486cb2d9b2ae482e8a6e94cb03940718a64a8ff023ca3f56cb8c1e17f4305860514995086a10964aad9302fc69e56c78d962aeab62c23b10055b0e22184492d8640bc28290e6ad87110c7bc56b58e960deaa42d3e305765212095c12b118b0efc19088c523c15a760e183dea5e709d401e809725e5128e13a861f0cfe128ab48c44321e95a1652b967da1e659e686e84a91e55599e87790dd094e3caab2cc80b250552162218fcf27c6110ca42861b058a43c2a42c44327c65214b29c2b520155216221844521a218f49f1860f0bfa182c3028289058a0b040478893112a43c484889dd22c2258cb3e95b4a7db0c8c1bd83790fe24fb2a1fc6cb0d922996532905d153d4f8e222844308fe19443818a510c1e17f430584430c0a1aec51893e320ba4e7451b88170d921bbc4bf895110ca247cad58a4d09ba26fc879825901ca042425492aea7c728c42fe860b0d76294430784430c0a111c50a86cb287e137408b8a4d134220542bd93e2a87f285451885fd0c161aec528860f0056110c302801d088e035c4df89a121e6382ca428a4d14c2133c2d5943f13f556d631e95b4abf717f430586baabf3110c22495f3a48243d2ae1c15503515616545939f159d2b762bd859b0b022b72abdc4170832298aab3c30f145154f61868a28aa5700ac305951785be4c32a7ac44708925a42a75c25b02114dc63398778a6b7096c9b89262a653055410847bb8af61eea6d7c59b04a2202c6d7932924c54a96952935b141953062d292f0a90b1a9c518547f8cee570aa33c447089206d40d98a45265b4b3c5114889849a2ae454989ef1586170407284150366519c444932ca8cf1114224816302ca5196543939f15955166551940528ab4e7c53e543f8b4a17f43058443088e1aec51b8a451462120c05f81e51e7150be2eb8f44a84f120c55949cd93864e7c4e65409845610ea9f5c8110b994f962a38d30a7c753042e64add937240b44e74ad9a7c62b6440a8adca7c7203c4088ad6a79f098c20591faa73b0c1c514535b95b6160c56a5319875a22ba978c4470892527a6edc7891bb54aee36494f8a54b4a942c7859b15a14a96505858114114a1e94385a10b362b0a943ca050b26282a934c5410e9254aa8c1c323068d45ce2d3902ca0ff20c483ac16909d6146a839c445089205cc2a18532a0e3096c085906fa2b2253c41c506b8e9214f4a95505f87de4f3a82ec6e1088a111c07d84cca0b708d41168214a0af111422386d5099940be22190ee9f631384015801d01ae3ec2816c1c526b53ec641493b50886111c518870103c93eb62ce858515a93eae3f984cc9ed339d47b387011be93d9e221844713422a826fac5fd0c16110c2238df5154139d608b802b003a035a733c445088e038c0728e669ce315fc5504abf888a11240b18165157d241e07d89069cdb097c0aa821492730c8c49c4abf95024e7c55f4e679566241c5344e5f837e054c10a47178e2e13e272cc6a724f507be0f7834e9c9f39c47ea4e4387da438a719c39b29dd37f63e387c1100516ce2d989a09beb1aec4d04bc38afe16642c88bc29bb7166c12892689baf1a2434588029ba7058c1c4939c9b93561ca8b4dc58fce1c726ded5fb1faa185c7e94d8d9fc61d947f34d71a30644c26abc42101e602bc1234d4d90425212695c6490e92118a076c0f101da127a68ac17d08c532b61df8cad05a133d60b987490a8a14d249ac25b29e923a639b81650d92039425f89350a35235638596b4919f1d54a75488f8ac65632423d43f27dd189613496448027211c31288cf1d6200d4009800d1b9612ac83184a920ba240c4b38cf508f611ac2eb906520b6185c21e863500ba521ca2084b70dca1a8446a86ad09c609dc81680ff0222223c04a807917aa21345e5905e908f18944238d4d20c9211e3128d150c4a227492f8fab11d2215442388cf1d6200d431a805d1b2e01e446a82b9017e56d482a8467070a3d9c1a1905707f21ec483448cf8c4a233a5eac1370ac6572c4a385230c12) (ReplayFast.packedGroup 6 0x17f4015860b0886007422386bf01ae26824f8c1e520ae08dc82e802b0c1627c40128a2293e30b7c59e49e9911228da489c739070e1da2444c4831489079652880250886111c2248a411cea57ecb3e81e511124cb42d7488991120094489905d139f00ac30595171445244eafd8447088639d4b3e81e511120094015860b09c6288c99b930c911328f452c844314ae222439286a7220122265208a3d004a111c2248a97259e16b444485b48627244c2ce83131419268e3f887d2911b16442c28ad089c343dc79784a721c1087e9ce952a81b7138406a4025947a28c410f8a5908861c942ce90fb14b2087c518859d01b6273c4468a29004a16b42db84f10fce5a62446c88d28ca201c446951b150e268c1c396a493c7440487284a91e65273e10f8a590e4a5a4452c821f1462167439285d7139d036e4f189e9205a036a4f4c21f14b21c944f485d72d2127a64f1844508924e7c518821f0b3a29643928807004a16dc27896910a9e05c44f48a29111a546c56589a313224e6c1c1808f163527a63f3963493c728c410f859d14b21c940128443139e16b42eb90f4939f110c87d49cb870649fa06dc0db13f5271e1c49548927f5bb4b638a66911b1e2412e8e429113377c10585d72bf10c4e2bd902d1f59088620a880f0441087e0128a6081b7074c0128a5908860c4c2da888901b62a94b1d8aa081b7222401281d3062616d44898a59005600744468ac1043e24fc06d84471bbe3cec26a9426927f02d405f8ddf09c2272a10fc88907de2964403878903662b0c128933f1bce1a7405a821e911b110cb1c4889804a074c18985b51226105452c802b003a56145588ad50f1e222456d88112dce45fc4a486c3127636dc55e80f1111a0354380821e91132b1c8178ad503a600bc00e84491112056c4f981471a8214ec56748898a9240ba189c8890625244e48985a30b3e2b1a489cab10b422a82444ca3103a60094b7148358b7e55f2189c02509e21e0c01281d30bfa00ac305801d0626035435f821f804a074c2db8a590886111cb74821f1ecd0c4e01281d30b6e17f4305883506261afca9a8a292dd248f47b34835804a074c2db8a590886111c52b95352dd237d410fc9a104a22ac41f790e2804b20d4012821f25e215eca60860f0bfa182c302830d14520fac9168a4c906b087c2248d9513f5009610f84491b2a00944fd44b3906a01ea012c02b043e0074a7a81af2982105452c802f004a12cc4448aa9138e20441288ec114ca255448989e31b364f82489c5bb088a11246fb94589113087c978857b29ea08dca6083bd14b224fc489881115b2415c4444913843e53d4115891314522084b49488993a202fc444493f843e530452c893f1026559c56c493f9b3628a4489c3eb043e53d40d794c1137e183c2fe860b0c0a446c52644b3843e4bc42bd94f5046e08d40d794c1082a29645618aa11396399c4088251223602fc78e810507d626d455f8071145204fc6e789e8843f087c52284b309ba244c0dd878f0b7a105452c844508922a844e38589049a299426d8aad139e23ac11489ab02ba2a8c29d8532922712cc522878f043e105440f8a59154228042d593251f6216f401780250056007455689cf242614ec49b89e31bfe2a8a259ca45043e24fc4f884b309ba133c48949eb901e0cf2489c02b003a074c06a858d08922acc4e496eb017e4f8c2eb89eb09ce3cfa259c9f1148a24fc2c681d3043e110c22384831b6e25044898a0309661a74b704a038bfa182c2218447016a521435d81e493e3136c10f493f948a24fc2bd85851ed124fe522821f140624fc9ce8a6b13fa4c4c4f84a6b8b56136c520c5fd0056182c221801d088e1aecb424a03940a16ac7b4493f948a06ec3c7821f140616ac9928a4111ee485c52c860f0bfa182c302893e9483087c9928a45128a36dc4d589eb899e14ec55a493f899e136c29d893f09ce5894ac889ea93cf0954aed493f888e11242af9117127e120c4998ab5275a279a501ca45043e280c2eb9484940727bc24189f1899e280a4f7c443088e437a4efc8130716584a4e7c80f088a1124a1f895d0e6e1ce4a2a8aa284431b24a9f421f948a5b2c1109567139e28f452c821f0f4e0e1c52049cf8afa39c24e6c1632599267e27394e892bf1b2436589c920ba2702110cad9082a29642228449044222345508aa9155a50fc55289c7043e16ec2be878f24c2267c551488d94b2111422495af1fb641744468ac515ae2b4c53a89d3043e16ec0dd80e304b62b3449a939f12aa2a24a02907313e12236ad78fdb20ba2b6420a8a59111a16f43c789cd28ca2b0c53796cf13a21f944af858501c645644bd893d0dda4af44d584a915965214084854304a627ba4e6c1bb0f1e16f482e8ad9082a296422284470afe17344aa8951139a257436186cb099a29a44e096eb01be087c12d93e32dae29aca02854313bd273639b87392dae21244e6488d882a29642218445088e11245608ad114da5b544e785910b7617340718e0b0d96096c69e8949129e49ec8df895922b212a4178878b0216433444690daab5f12dc27153e1a47a28a2110c4d31fb656bc9f082212ddb1b243678a7484432b6411056d5888a112439b87392da956be2e08ad9082a2964222844915422aa4556943f154a087c2be878f1546267ca1453e189a63f6c2e08ad9082a)) (q (ReplayFast.packedGroup 6 0x90c1348339259513c63a1899e888f097c99444458d96387cae440f181be1332015c02500561534a3f402b8056183c2fe860b0c0a2772015c0f109ba00aa189c82326e100ae189802b01e22a1c1c2953c80570c4c22280f1088e0c340158a29070a29ec5408a8b07da495a223c25701e200ac1c184492c0a28a41c28a7b15062a0464e9243150a36544ff4313804a19dc012874b01e2137c269802b07060d9c528953d0ef21f9c27885ad088e2a4c56d8ab915862aa456883130d4e4aa2223c0f109be09542fe860b0d6e00ac2218447022e4a544d08d2081e303c423e9484888b49a401240f1805606041c180250c1e00bc00e8445065e03c440d855924fe10240ad83488ab311142ac8a2881e34f8c1c18025088a156c2a3871114520094078927f2d962984405928713f626fca338a148e2300ac1c2825514f62a1c54583ed2529156e222939d0ab30e1450d4445804a19dc1c1874b088a28a44138778888b00949f186770a8e1504015838304aa288c222802515864a541b383ed158d1366365893e888b0954012844515960d9c94a83ed159d111612a8413004a111c22485bf02ca11144e896cd06ce1c4456d83ed2c9623d447582292d5e06bc568857909171f9c3bc4445a52a0fb4530802506cf206c3bc42ef92864b6c4cd41e58fe61f4a078c82710460c52015c383088e11249678367070a0bbc0158a8501e2270c2228a630916079454344d7a2b6250a0f2c449088e4b3c54283bd004a2a046be857d129a25244a78933237e24ec8ac84d70a822a0c0b284e70a3614643ef87e30ab6266c0f282f089af4f8c0388942891700ac1c18367070a0bbc2248447259e2a1407884450846136c18a4445a0ba29fc222830b151111164e189b7004a1d6440b86c9088a2a1c985894d1292253c4aa892d122e45644bd88f709162a02222c9c30d92205c2de8255082600948358a8302ca1114085885f122e21dc4a084bf0e6615644ac4445804a01c42a393e281e30d9c1c2802b0892111c9678a85077a0c2453180f106222a22078c0f114fe095422284dd150d1116a218949237e245c6f892ff25a24c040f2d5b522ce4782078c4d901e2135c54486c301ba29f45438a8b0afe1a9ca7b402b804a0e0c1b382ef0e96250401283232d6a0a8c49c82350e9652a42248447259e079456a8ad100564a9450483f124590796012874b29520c8cb5a82a3127208d40ae8449088e4b3c222939f159209544a28adb00562224505402b8056182c0f24945804a1d2ca5487112b56009419196b5054624e411a895511ee00ac30582df07be0fa49474941904a151ca94493f852a0bca444c413036a51ca177c36704aa0e141c1802505de417449f80e5111229fa49fc367070a0954177893f0612270a49fc367070a09541778383004a222619182a32d690bbe1c1802511121d2c49f94a905dd24fe06f80250056182c222844701c60394533893906462502177c88901be0e0c4e382ef20ae0c444e080eb13910bbe44480df07060094015860b088a111c4dc893f1382274c4af893906460bbc4a0c235099a1fcc95c493f911225dc49f82ef09ba29ba177c80d004a08942248447259e03ac55b96db12720c8c11a96b515660a542c384e724de25044a288bb11ee0bbc21782c907d20f7a4bbc0250e96112422392cf01e2135c36187f315522b4456b897715d9271e012802b14ee2754075893906462af411a89cf2d6926e64448383004a00ac4e389b914ea24e419180eb046a5ad455d89cf81e21fcc18183e6938f00943a580df088a111c4e08add245a03ac1f489c91f562bb24dcc889044a112422392cf070626e453696d70b0249144a4893b24de139c53449b981d61b2c012874b0892111c96796d31cb248b454f83e901e21fcc576488994c6038c07589c314fe136407884d715121b0c06e8a7d0e222a1c94086a715150d9e2248447259e0e0c012939d1452209c444888d06ce26e4457843b254a09b450289cf138e26fc11288af01c65b3453b880b1429273e0128827087608b449c49c787064e745148889004a209c4468367137222bc502860f0bfa182c302957b1502058c5268449088e4b3c4e38ad525060c3c40a8ade938f596452249b987f628a2446c3fd19410d9e1c188891452112422392cf030200bc221801d02b60fec45783670b6222340a38f7a911b00bc0c0801d02b622242248447259e28a41fd88af0b625b0c0128827087609b4124939d141a27f45048a0b137252ac2a0894d1292281c49991bf09ce059428d87e30e86266c4ff829527d922260128a29104e4e74015860b0f2e0ffc444436984ae204439c816306d1222621d822b05be0f921b3c3670afa1654504436794161624568421f87fe0c52012c0251461079620082df07bd036e39c89c6804b28f44f8888d13e2036c51e802514b2110c223844903ca27bc2d692cf152e1c9487241e593e2036c0f28a3d004a296430785fd0c161814223844913de293451193eb259e1e5c4a689490b5e291449988cd122e273c9bb821f2a8a134426f82e5062e286c51b89bf0e72267c1c384bd29720d9a06dc1e5005600744f48889298245cc06d85fd0c161afc4f9488993d222240f284d5146d27ce22184472dc927c626d81e4911b15ec44692f1062527a64f480250892111c99649e983ca27a426c89f10b5a) (q (ReplayFast.packedGroup 6 0x9748c449c584ae271249cc39b127128a640c95aa87a319241e848698a9221a2086c139021918961cf86249447209cb4746ab84ba5af20bac1750d55286e201961681ef0074172897d01ed285620b92c8940b0fbc5d349f184a248ba4f0c24b2a6d20f613d883c93b3108c59a46f184961bc24e9c4011f1527461c592d6938b16442e7499f901a546a4c2c59f2c39191e3239254916f03e4ad145618e8a4efa173c38524a5033640980cc80ef28b430685ff0ac21b9435d82830502274c7af8a1f00ee0b9c4be87d70af616a4521931309a628ca431d06700263c3a2b0ca4f06220b9a1c0c5ff0c1a5262173c863137622dc2b085bd037609644be80e308320a0c13f82e70702276452a8813071610c447a822902c6059450b88cf147d15864e98561103a01dc91f8a42916f22dc512495ba37e266a3eec25910be45648df88f313361f74218486385060a044e98f5f10c60e0454a486385060a044e98f5f10c60b9c4f048b7861e1582431c56105060a044e98f5f10c6204c1878a8c90c7256c141828113a63d7c4e2856110c622dc53c495b80ee0a0c14089d31ebe0e0c1c593cf151922de141828113a63d7c13f88cf1522094c40e807712ee2a34b308a8e90c70a0c14089d31ebe2714129856104fa0e241878a8d13fe10c22b0c9d300ee3694508439d871619a21c0c28304fa0ec41a342e9a5660e244a2894c85cf01dc141827d133d030623d932480ef27dc17489bb05ce0ba403b82830502274c7af8a2513a2093c141828113a63d7c50f81b3145a25f42ff860d06221aec52782eb102e4a7452188f50f1e1634475856128de36dc0608f0925850ba603b963105d2136c03b42eb903e4bd2174c97d01fe2832173d63100ed034e365960e80ef218c52480770b7627dc12882830502274c7af8a1f036625f420c827d13a20efc1e18a251b3627c44ec8a551022034c1c18395142e1ce44a2839305d6256a069c9d3050609f44c2834480ef29242dd89f704a20a0c14089d31ebe287c0d9886312fa106413e827f00ee3e5c7d482e905ce034c527881513d2285c1ce88b681a70a0c14089d31ebe287c13e8fa9078e25f413f8f9705ce0ba40698a17143616ec4be8419050609fc40c928f11ea23b4114838112b1034e4be82e705d216ec20c8a2280ef29244fb825105060a044e98f5f143e06cc43180d300ee17fc13f801b22ee40024eec2510ba501de07f85bb05060a044e98f5f143e25f420c86110bfe183430382e905ce281450b8297061a289440c928f13d223d4114816306b22774829808905863abc82c861b00ed28164be82e7061a22de141827f119e28fc2dd897d083218442ff860d0c0e289494788f5045205740b2837907462772069ca4913ee0944141828113a63d7c50f81b310c600a400d89bb01a622dc50a8a0513da3c32502c97d05d226ec07185bb08320f1c5028a17144727a440c8a1b861e2892502c5bb12fa1064141827f119e28fc1878a2510324a3c50488ed140a295250ac01b0052034c4dd89f704fe3c0c4f6c0bf145922de4be89bb01c629242dd825105060a044e98f5f143e06cc16687a305ca293c18a8815073a446c50b89ed142a4a9c45b4a15873a285c4e98821102a25f436580e30b760a0c1408f5f143e106430885ff0c1a181c4f48a1502c60d644ee83b520a5285640a85bb10ee08a44a4897511be498437683cb0af61a743c187d493db25f40718419050609fc7818f0d06be4c52431ca1513a625f4186830f137627dc5248a4f23b61b2c40a88bd237e25444ba926113da1bb42bd8a430d3a1e544314a1594920a0c14089d31ebe28944fb89d1136e28b2508c97d141b0b9418a4a0186222aaa4ffc94511e11c3647a842886cb23b48df88f50832038c12c899b06ca08a21e6c3cb0e1a0f324e9ca0114ba274c512880d04fa27fc1c1842b11e20e5c1d783b1142e276452a82551289282e01c943493a72894141828113a60fc41ef81c313ed2826141827f074a5ad24e9c9d31449281e2528eca87031ccc1c04a058e6e2562501c8f5123e4c02500c3a913ff09f41418346873b0a0c13f839d13fb0dec1bc87e913f708b421d49f384c64c5a386c2cd0e1925f6508830912f927c6b32828304fa0eb4121968b068901f60b9807c938f25ec8ac827d04fe1b248de86ef00e21944163497d942225f44e389ef8616138a4f4c3c706be0d848f149d581ca4a624e9c3ed143d27464fb83eb143d273e12c95da938f2844516830b138d272612c9640938f0c244be860d0bfe1aecb388029093e17fc00d91772dc9270e1f6964a92fb03ec370897c938324c44d549bf86221aea4dcc7950fa526de2cc922c933f05541d78344930b4f3c6cd968a805f073c01747db85060a042018f5e8f7f1b6c18247bd8f7e1f6c3de4977872a49fa4afc7f10fd20feca0483e289af135c9d9494582c621cc466819328ba04fc9d5493f87c60f7c388c69713091ade31b861b0cb518163a3864e88932034972842a888716242d085951a090416128824f049a2c82017c28305021e841f3402b84a2166405f8104804b15e42b987950b6d0076012801d0c0a28a2012d485004a151cb65401d947a5214012854d005600bc221801d08920eb4b32815b153519ae12a866b1aa9183e1dc93ce8c1720549e14605805619a22fec5910f4d156e411942c8ab3) (ReplayFast.packedGroup 6 0x2a9eae88e9894d3187c144401180222aca322c0110c8929960088d56948700446e44a258022375a50cc011143125be0088dfc924f00446a146b180221ac2482c0111c2520ee008943a900700445ea47ff8022572a3a6c0110e991fee00895868eb70044b37471580223bc2341c0112ced18f60088d608b9300446bc45c780221c522e2c0112701170e0088a68826f004409b4557802224122a9c0112409137e0088a648013004400444798022200a123c011048d09064039518847706cc3c4935284670ed49e741db903a19cc1b387f10e8e2a143e8401183b611dc00841db9c2e11f400840618c7a2242008c7fb0b9200441c184df1cb6170c2e285ad0b5e076c23c94cf00c1076e2e285c309be396c2d687a30b9200440ed80390b8e38b43ff86210516226c44c885312e61ca43ac87650a9e388c0c084711b2e38220edc5531b22154c0ed40118aa61a0c00881db88e63612008c7fb00721a0c12080110466388c3ad81db034220ec90542338eea11e42ab8d688023004409f84df1cb6170c119823b0b8a16b42d7840d04211fee34184731a49004600884df1cb6535c69240118aa61a0c23d8e2303b6137c72d94d70b86171c00887fb144a36142a7883b8eb2356a3fdc4df124e396a008ce2300221a0c1208553030206845128d851076349a341cd2f0b93154c6c886830b86172470b8a4308ea388c2718d270c361b943f6c89512c65102341cd2f0aa6364407f8e17148611d44278e22848b00e46ad424184660904122823b1bda11cc6f14553857209042e185c704661fb42a981a30a9e35cc4b78e6f1a5e00dc15e8e230c321a0c8fb8b771c6e141ca728e508aa70af42a947ed8ff60ae43f686770ef12976714861294a31c24393405180a24652527c43f2b49293601382e094930d4cada4a259ad200dc692496f848a0904119823b12dd287e204831494231884afa496f9bda34bc0c68d728b0331242c08c408feb164c2be8c5889bf137c3fa896e93f70e1464644df89be170c2e289fb142233823fac57b0fea1fb420687d29423339c2c38cd693f727ec2c9857d19c527ee66e858119a9160e2c1859b19c525be26f85c513f6249649285952bc524965dd857d1771144e30485fb0d75137e26f89250a25137e25284a709be389c4b78d4489bf137c4928513094e11cc4b78d4e89bf137c492d4b31421144e2898e0c89bf137c2e185c9124a287a26fc5c50b92137c24d8a490e02392c2898a248023016c02e801094931c042528e2708e639aa521ce3708ca385a26fc70109bd28b600a94468fff1c243858e1129a6372a26fc7ff0fea284434d8a1f09be389c512c4a51c19137e02584df1cc5287e50f8d51094e392a50fc4ab094a3522508c5c50b924714a6a8e27095635124fdc5c30b8a27ec5e28bbd0b0a2f324fdc5c30b8a36b44c28cd693cb165c3d349bb8e8653a24afcdb712762524a8947db872a257c576837d0fce27ea308c3ad2c09123624693e689ab2584a40402f865e0cc4a56401b937601dc508840d13ee006c50889e50fb6287c0d98077081225f401782e5062a01dc1f486110bfe183430384d5149a206488d8a2c9423006c52e49e580ee2944512402d875e008e04795c2803700bc03b83e9005a008c014801b1376284426a830f1486279494b8aa69487289403b83e9142e2922508ca11149d28ce4068de4942301dc51989f7080e2842519c97d263e28b250bc5972459283640486a727ad27b642b93f28ef71d243bd49c7a3721d249ee48dd902a1bba444c0e31529197621983148b7b1a9c4c043638b325b22017c363005e01dc20389f686c725f41b286e5141900be4dd85bd06ca00bc5198a5d1012170450f8789036609344be80e303a61b2c20c8077050609fca6f89c711ba222c3f28da702ba0d8c1bc8a168b7b0d942de8a25081201da2dec97d01c601dc1f489ed2589087e0b181650cb900be4be8365005e1b9403b82e5043e2972017c9bb0f46074c03b83fb005d0d961b2830f149d0d9655a8a4900ee0fa494b8a24805f01dc207802f12fa038c20c85ff0c1a290c4fb8a5d146628942de8787036a09346d186cf101a2224476815d12b21ccc1b28a7b142d2ad626d8a4e956701ac6b24ab1817e4ada556c1cf0f424f0427e83e295571534a484aa984be48541084aa59042102c91f40f981f200c2551c39926692a8620681c50b5239b254fc25b21c52a5e20096de952b096c9194a93814e012c06b86270d1a26fa548d43908a92a3e3ca87d08b17162c36492aa91cb1fe43f587788cbf165c72c465d91ca56d22f2c65f0bca1972322c6452ca92a368d1934895170adc18249c1938213c200ec01d1acd01fe00e807e8f3300743cc41c9803a0722213c01d084d2a2600e91c0950f007498d4663803a198a330c01d0cc12a1600e925095070074b344a81803a49ca53fc01d2b3929f600e95b694f70074a684a79803a487253bc01d2b1d29d600e93a894df0074aae46d9803a1b62536c01d1ad529ae00e93bc94d300747cf46df803a1b7a368c01d0da1299e00e8f5094cb00748e84a63803a46c2530c01d22ad296600e91548d8300743604031803a00c2309c01d0c25295e2d38d3094ab1d242a2877a94a3102452e4a458b36530a0cac2550329290611c96c4947f096421849c3901a270a51ec6cb2da128de0368d129463)))) (q (q (ReplayFast.packedGroup 6 0x325259acb35048d04e609c8246a6a701dc535509f8952427a0d3c151034d33fe2cf85a319fd0f7e19483dea67f3bf42548fdca66f1f5c82eca8f0b5d3f868958fe1220e213c76e46d18da24172330c661222d0b8e05682e2a46f43ec91b8ab8a66b172c9c79334978316445e04137826e286299ad6b91783164c2ca8bc0a65f19a45dbc5970b322eda996c80b2b02498a994cab518054c6e5a98c5d0716307a98bd2f122a13c067808478a51f4a3c5a34ddb87de376a3eac81d0fa94a1e9438c1ea62b0d2c201832ea617599c6188c151712579470f530593424bd6057849ca5e3033c0688030a5cb48bc62152e1984a165c60a526fa4de2d1a96dcc2d182a30cca518b88951305ec5444e0980ee38241a752d9864647f296bcb9707e23192965c3eb27f14b260aa9696a5871e5c88b52bd8f2a11e295cc66918b94ade3348b52a5571fcc3ea52a9a732064a952cb590b2e2d2294aca851bcd4a3e5ac83ed16894a1ea808c5ea5070fb4606528182a60564018527390262034632526f96b20fc459950b58a0e42d2215c813085549a60ab81510061499e61692971829495eaf08c22a4ab201c619517f950e45fa929d35705152a16542874706cd49469e084fd1f51154e0228552894710fc2515233986630546169257185148bea8893d2a43b161c629520b8c323512704c1591c11481611a80b314c147de5438926a3eb13f4af943dd87ba04e419747a18f42542259ac1c9166947860139496a3a30d349c5832e832b058c0ca51c18012056a670ccb1252e335a5e1c32325252ef64928ce119ae16245de4925978624928d8c59b295d1d463a8864ea347184c778c7511de146562be8bcea31301ac0b98462a3031804231517f9772103a8b9c69705b916ceb1b85b2a2cf459c79048cf85b6359448243338eaa05f41bf8333119d459e25490b2a2bb3b848988fe5109e442a8abc1730ead19063208756a2ab01bc5435117903a1f426b7c719068d2dc63a4817e96c309f41d7829114dd2b7e5b88adf16c22d9a56fcadf1add436e1298af6a19f058ca0893a2a0e70ebc1a5506baafe103a833c507219d417634d8612a0b308c411f81a29ceb188c35d4d0b901e1daa3cdc811100e342a1f3c3e70f3639d282bc0eb09e5414e4a893eaa05f055c537479f8f361e7c00e502d86f63eae3f88faa87ab0f5448250018d1a29f27edd32f13753ec67a887ce9f5b190c3bc874b055d2a260678a8887af1a5c1eb4fab8d361d3a7d4c7a125c1390e1018e429f3f0cdc1f381cb038e29e27cdc8272ce5359600f8d649f2f07dc3fd8a43002a035a1ebc3d705b93e2e3ad91f89eef103406c4f698bee1c527b3cf430eca3d1a1d0c82707413d9613082129ea31f143ca96371341396e3e28e5a9e97516c27c4f3f8e9e11e279dc7f107a60df278fc39b0ef13c6e2a196a89e2f1d2c1cd83669e1f206c3414f0d82de01ba784c3af15a13c0e345879b0c253c0698287510c25235687a909120c243c446a900a990f321c6684ef188be193a529ca5300f53abe0248e629c4732147118cca9d57095c573495f8b2e257a246c765091939d63cf86129baf375c7704e719e623a12737cf1f1e2e129478d4e6b8eb6399e09b91f89cb71f2c23c4adf95be0e2464045d9840e17641394e599ed6424c28490988e9f1d4c3a786129ca31e640e485769c970b84304832e9c87364c06b817f0ff538de34a84789c5b1d5c23c4d65804e05fa2e2c5c503fe07cc6b243d587aa091a713c7c30f9211e23b7c76f0ee611e2711c38916d12b46117823d15a2068a6e5cdcb1d7d387e84190c50eca432270bc765217d384e00682468d7f1afc3c886129c232a0c3bc4e0d8332067c1234e0982a629aa46ac7650c3223526ffc64f14c537f61e8852708fd37d63ab896e9bdb0f943cf8a5c9bcf36143f88366927f029449f82da95bb02bca4b48a99ebe22a456e4c87990e0e245b54de58c5253ea6f1c54d0ef9377ea0383489baf06347c84dcb831a3dc26e4ceab031a3d926d6c295008a171c1b98a250c25147e28f8d91804a16ba6c2c81b0fa135f616a8a5d80ee0a4c52e4d79846e08bc10a448b8fe2122a6b9c20503f2091a6b5c5270c960ddc0bf8d698a9a1d5a641ccbf169a0ba46414d678096398a6b2c17f048d3586283898a9aaf2a0c26f4d51899a138a6a7c6270d7535262fb82ae9a8b016c31b91f48a331fec06b4517950e091a08ac1310061043e08a810f048d088e4a68949126624ec28b85190fbe088c2af4d439a863c0430b8efe9a87186c30f8f4a9a831b3c9b14d2f95fe2bec1c38b0e8aeb07242ba4d25816600c2690d41b050d345e33f8f9a9a27345caf8885694830fb45c2456f8ade29022f3c7b50bcd2f563cc85769777072c0184bb983962e9e0e38030966b02bc2504adf870a0e2c647463d8c7a55d256ec2930d7d2b6e31f936695b30ffc5a194ac95af08bc96c4ad5883e05c41234ad3a95a5632568c15102ae03da567c39916351f6e19183fb0fb52b3640f85a50bc52b2e2d082408f7b1c942d087bc959309ac0b995ac958f0fec9874ac581ee0c12561c2f516852b06261924a957f01a40328246957b01248c04abb8c324572280c5510a012ae67bd8f770a063e0255bc0ad048d0e863a583a0956b1e241f792669567098c0e183fd042129d61cb8a74893f127c24e86950ae9) (q (ReplayFast.packedGroup 6 0x2e4a56dc067061e12661f49266877f3e7c207406798f219d426887050df24bbc18783bf09322e9464380668ea3305c5ed8db91839019e5d293ed26de107c98d847f2cfa42dc3a8922f21de16b42b4864508f252cc035806706f2450c8fa95531891126633a83bf061e4bbc38284d118f22e949b793ed0932153c3a8d67d222e2a3cb1b4499a636153c24c474d970e02fc57f4499a1e242dc90c926f073a1d945c3932918490efe18792ef1f561be438284d118f219d4848914908d60c2c56d83bf235658dc88b43bfa2922b6c99791c3058e420424c82110676426478a90970f62004c60983bf20651266163908122922b6c9978291052600348488311003608b4117806f2aaa08640a9854f213200c43a8874d0c26126462c87b3277242b2aaad1490af608042d685632a932a6cb05532fa70e52b4b1b4adba2921204840831115b64cbcae792190cd2204460b8aff1a822f6a997d1f1295a4bd256dd14909024204943932f15b516cea5685b307c9550e79090bd095642e27d5c4d118f21ab418792ef1f564522977c30f27c13eaeb3e8c87174939461a4813514f1321e9b7854e95b7420494387a7170e305c6128adb17b531e633a8311016a0c2c18782c7009231e426886f901b23abc06b80a7190e006c149840d066e40b45ad8ade990f0b1c024831101ae029c06c8209239256a41f49091211a00343fd854f0a462ae46704c798cea0c3c1858e510df202d416380490622036475780d7014e134463c801f05263eac2a7847f296619245d2837b06fe0cec82d4b5b95ca2dbc9778b5b0b2e4564643953f929e28a27d5c0b5003615ec10592ef1f560dec2a791f52447488c5a6553da9d64ec4aac52ef95ca2dbc12d8b5b19a3456c2e74c7986224dbc7788adf15ca2dbca9a8b5b22b2253c5149513126a33425adc25b25de4ec46388b5b18f13946728854f212142368469096aa6f1fc43274e518cea0b1c024830f06160c4400d936f09a21be406c8eaf01ae3bc40518ded2a6e4204a9a80a7014637b400f80490526377c72890972772316662c8c4917da317c61e8c130afa4c4a6efc20b0b5a377c3cc948aaa6f0b1c72995358622006c1498a63222d54be757804915892bae1268aea95c3096c1288ae0a62b4c541a7552b846e01ba846d093094a423206ac7fb01a954a684b909309563c5250cd17700322862a8dc75b09f137461a38dd1069d5466023834ea34b187c8d2551781fa0022a88d5731dc553ee26e94faaa03463c45754fb89b6036499286bca31f463c69854f5a8e234c2a74d1e9292211fa8c4d18908fd5396118823f0355537e3f887450da110e621c83d708f149ae117926aa9af17dc93242d785ae0c12a6ac6e1120e03ecb28456f8ade091aa69d49b0dba0c12a68c6e1299f03ec18254c1ab1a0d2aa59c47f09a2118aa57d1fb04562cf2a48c4790c8a1d5aa42c01f0042589c008547f802a5a1aa39c74f06f551be08b8d66a8cf54bcab7812f025a043c9634301887210dc1eb8d392aca0c0423c837707a91cc609a832e8e57045c73145e98e6217a439551b3a74e46cc69b5465a49611fa349c2f90d255166365939ca8ab1b2ca7c5447904e32825d3c3e107c60b4c5d3543fabb610c48caccc91a11110e2218593232950ee86894e7201537fe3348c20998b1b7c1824bc59a1e37fa4c2c9851789330e0e492f4994b32146628cc313823292919cb9303663032729cc051866394c91954398c4244ea03fc69100fe116c8ec4a67826a299aa1ad06121ce43740959040a85b312460c83f11719509e370959a9ad708d46b55421839215e2973c20303ee091a95ed657065d48de3fc8faa82732a642a74135826a04e27f6c31128221af2711c7b51fd92ae691b8ab90a12388a8ecc6910935361e6c38609128d15be2b78136a29f47649d34cdb99b63df271bc82125791a463488e3689bf137c7138076975b343435e4b9b975a4c045cd5007a29e3c5279fd007201a129c7824e118fc24b9a5e3c81b1c212ebe40d87d29747107c79f4b9dad42525259ccba3175e2ce45e3829b1739506e7a081dd1f19504606e896ea81347e4af953f98b5208629f1c03d007e3bca171c1c305c54ade95b8b468c2b5254b508614a7c330c4969cb49182a0e7461651a18f62468266dd0ff0a1243da669c24b028e16845024b6d9962336c5b68cd310264b4a297c6090a5d4f7606e8e269f973f2c7e884a71df535ae116821080d301a46b541db8762076a969c38b25a54f4e1d98a5486d30e241b44bcb900e2f2a14dc2550535109e03b8426a77f0954b304871849621c267fc59919fd4ef630f96ba8b0716642c149139026244a545c6e115152b3e331965e8f37203c3cd471982e22b3a1eec8111d810f4638c83dc80d701ac1e844a18ac617e425080270bf613fa9d9c0870106023400d80308aa70a542a953ab849a5082093c277024d4bce21f92f297970e24aaa4393882e0e4a2f9c5f317950a6e365829aa75309e4b3d52e3882e4b8a438c16510e11c8e4078722a4f3105c93c539d8b3253329a8c3ef26a14e3e616866918294e0699a8cff17894b5e96b8c22a6e303f412350ed8e1622d2793d0ef21ea14247bc46d18622006c368410d869604341a74bab9972166c5d5437d86fa550c5304e238a0a43b25bfcf2722692dbe5bf8e2293f727ec5b75357870a) (ReplayFast.packedGroup 6 0x5ab262cc4f92aae546a3fec7f10ff21ff47804b358a06439a569cad3280d2a8634684c7166929661298bca949b28a4521d28d1be10f861918bc30fe20f8234ac695235d1e6606c815903fa146234bc20503f2290a2d9cecf09563a0a1ebd0ff246a3df2033c06707ae16cc6f143db8d2e0f6c526883a8e331e642bc45b9992e0d222d9c67307ad15a6a2086590c6e3a8a1ebc3d7103a16cc0338311081a2c6c38c8155241e2aa411f816d0ad21f041a492052cae1bdc41d456980ce16cc0aa83d7081a483c58d85ab155202d42bd831102da1c649e7870309a24c0c2b482c72a5e34bc66894ca8ad3019c2d9815507ae10349078b1b02e616ac381823f04be20745508311155213448e29303047a1ffc0b68719058e42049618eaf1a8220ec3179097206e425482a908f2066185c2dc43d78e0216cc033815507ae15a403385b32406097c90a920f02da416456b918b2c8a101c38286f91f162ae4963456980ce0c4400d85b32406097c1eb9215042631640248e5914b2029c8468c2887af1c042d9806702aa019c2d981a920b2097c90a8ad723163e9c55492032c8a1c0c37c87051f620b1c185830f27160a441f485d70af60c4400d84d10b5a0f5c53e856908f21ccc92b94cb199a4fac2dd929712922f6c6018c172c9a309296dd2db1de50f5e1eb905ca5b7586c7994fb1861e15ec03385b304be1c1437c8fb1041a07ec0d48ad720b2480c2eb918b02da3e2caa44fb180ce3e9c7d585b29f4f0c4400d80670b66082c9018703058e012452c80a702da416412f81f915ae462cb2281a90bae1c1437c85ad1f1611aca4587f10c9e35026cfc343058d16ce38085b295e352b499886ad1b3d16ce033830f15e216ccb44870309a20b1c7d392db103a0cdc9148fb12d7d4b6e7d38703058e019ca8984db1f4e15ec1f4830b09a20c3c57883112d7e3514a658d2f24ae54f48ad93eaa0bb0b745a182db0c12009ca844fa78b661f5c2d9881d09b641726a2cd45142d367e0e796a106521e82578d68906220c3c78a84db0e022bc4a94857b0e9a285c2fe960a95e316cc18784db0e022bc42bd8bbd0f2a3e9a578cc150f4e30b22d9c7010b65285e58580bf172516ce26d8d9f061e0c2ca998703058e019c18885b307d20cdc91494cb1a5e4a5c268874d26e516cea998703058e5a2403383110036285c2db89a109a211ac2408b4325b616ccaa1928715e2486449a8949129e245c8ac953d017e2e2c9808b80942f1c0cb4483110b6e285c943922f21dd285ea998f211c3e1d3462e8a1718c954ce6198b89185a546690d8c14aa270cdc91452db846a08dc90a812f015e01bc026803095e30fa46978aff16224fb45784cd184b63344a9e4d9f89b65a246cf9529061e4b6a6cfcd9f0b6d537e8ad8934a6e7309460b9373170d532e60f8c5d070e2fea24ac4950b5d50f653187d0a5df19a45c94fa9881e0ce47d452c797ee311c1c38c189f5705545544f9f94b2480a55bc0a9156d2b4656883049c8706646ddc7fb258d36ce00c8f8a9b3f175c848406789b6019a64bc4fd15352ed660a838b1861126664b83851981019e5da8067104612646b7c74b0ef1126624c8bb51b76019a24cc7011b3e1264187806706222ed424583e91ade596c20684030af63eac7cf9267252e37543a694ca9adf019c5da8d9f09320c3c18582c70526208c3bc83e91f563e7c9339297184a544c4a484d11add12663808bb500ce208c6cf830f2ce60c4416382910686390c0338bb510461de43a2967309324524a948db30af65522721c0d901ae007c7214d9f8e024bbc1878bb500ce0c4400d92951b3e4cf6612953316b1367e5da80670622006c41184d10ef21ccc2459673252a4ee418582c7052650f46cf89492a2646aa6cfd1bf1ade0fb41f894b31b3e537c1c28bef267a2fd2a6fd28f16964cf699e9386a9672ccc1c28b829bbf377c5714d6f922e46fc60b8bdb25fe4c0416484811add50f61888fab1f3e4e646ef9513252e25344a4894f182e2f6c60d8933122e4564072851b26021d44a7584e50902522c3a653b996924cbe60a838517e527ee4fd8cb2a5df2ed4033831100360c3c94a92ef265330943348c5ea1634ee485887b321594bbe84090990f62425a902ceaf2a32398a8d5cf9f16a540b68de955902153eae5a99297168d3e7e60f838517f5377ea1e8afe9adf1d1ca6f4bb58ce6019a5d0cd6f1ba12a3654694e693b327645d08b3707122ed26a0c29300920c4406b80a301b23abc00d91c92a6a37b46ef4c7995fe19a45854c598e060b1a033c70100cd2d6e1bd83790e9e08f4346920495b708f4902467595fe2c3c1c58ae280cf19d463c806715b60c3c7d58c591a82134418582c716b62e9419b83431ada0de25adc3e906224c6c5ad8d45a52e1d325adc9a106222d6c7a88fa696b70cdc2078b5b1f520de4b1b81791f3d350618586f909a215ec62c8fab061e019c1f486750622006c1638ba52636495c1498337252e20448168bdb15fe305c2408d4098b33eac1878adb00ce31e433a830b2a521b94848846b212a0fa42bd8c59041a3ae484b8ffd1bc2422c8198f151ed600dc30b827700b6351421e9441012a495c080810312c220c48b092e32b693166188857b22921204268909507d22f4484c92570ec231645ed8aff182e350460f4c5988524a5c47a8b0b1562))) (q (ReplayFast.packedGroup 6 0x19a45fd44b1862a0acca6a441d88fa0f6c6e882c7062a0bd498643db872e55521e8d39723a10cce19982b90d7a0f6c40f83d106660e5c6ec8513069a12c431386bb29362b4c8bb8b1d083a2cf45128235162e1d5a258c33307520f441ed86bd069a26e4ac695f3264a0e0c34e84cf08c3311461a8c190d923e9a1fac4b116090f6e19982b907b60ccc1cb834d0c4e1aec346949b0dba144c35e9381046e2cf494843db86660ae4271834d07a20ccc1d483970706376435e87a30a260c5416182c105660b9421094d10dc2335c23f868f098611648fa875707b625bc40287e728b613e467e8b2528da346c73181d3077a591c01982491ac2238c1fa43d186660e5c6ec85130d7a118440f853b0eae0f44313812922ee1aec58e841d14490f6e1ed847887a30ccc1cb846107520e0c18a82b908420d3418b853b0d7a26e428984f9103e1a7426785e10bae07943e98ab90f2e0f447e6821501be2ba4258cc3518323114b0389c888c30ccc160833305720ccc230862729361b741d483970d7a144c18a82b3060a08dc59e8b2c88c311849fa833307520e5c1c186bd0d3a12c21fac3f50cd210c45ba89ff192912c618a82f705f20d3400d90e7090247b4058949507b212c406c827300a6091c360854e89634fe491f85a9016a201410a82491906340465b8b6716d232cc6428945122212c25b3c5d5199e25345b38945190132de65b8ccf19953406334843111e231745a9894517f5320e67e8c830cd2310a67eccc10cd233f2471c8e311ce458444c828b1f323a5ca448fd288c30ccc1d4831505663332199cdd90d7a0d3c314949b0dba0d2434e8291066650d499289b922ee5634af982bd052245dc15d88af08fe133c6fd84611a0237b419481cb14f1340668096071c3d34066608d01166233c490c89c8a86b0d3c0948333069e0a446ec801b0d7a18a4531949b0692144ca1a841b279e20848fd80d9057a0aec1159563064a3492a1ac34f0c52526c36e84e322ab0c5415894ce86670d3c31486bb0d1a1af436e8333115e47ec11790e686670d3c3148dd900361af453183490666455440f9434a2ab0a4431486bb0d1a1b7413984e322aa539409a80fb0629539621083149bf737ec18a5155803603e487343339bb2006c35e834f0c52298c8aa86bd069e18a4a4d930d0d761a3436e83490a260ccc1978d9321be439a199c54f05620ccaa3dc54928f63674a728a6d1c5955f653691a72a6955ee5ee8c2d185e1b2c57094f8aae7188c15b94d2aacf1b7434690e6aac711fc27184c908b25242aaec9b5044a4d6a570c25715c1556e6218bf71aee311aaacc2a306f208f4a695555858e554e15183149373207c2d289b899cb0bfc18a4ccf8b2256fc2ea4cb7999e33945938a31196d5496151936ea2ab207ca924d0984ca175c235914122a2455410b4abb8eca2aea667cd090cd2333aaa4d1df1a4954d627188b788da133236cc083055205e445b46678e9e184c36c86670556116c327551584b65452a99cbbd28f20a1c44d885300f654be5bc8eca9a4b006c692847e96df0adc572d24d055d27665b78adf13b22b942cc8f2c94f71d3c53d55138fd256caa5bc47f099e118a572cae5017e2762a45c2b726dd51ee2a4826b099e46268c481aaa8cb11d416354378cce0aac16354358bae1f4a8eecef51e8e141c79e458dab1216328e3c0bf23b937ee8e3924b06092cb68bb8b1d8032013cae04b1788ca14ca574cb1d15ea2cb45748dfb162d35867b890c1219235847e15291a5220cbaa06d3872ab532fe55888f4994b329465f53eb88ca11cc6bd4ce38b12338a7c6cf8d225e141c88e50558036119482a84e297ab52dc0e28bd4a70311946a84fd78bbe20ba66bccd71fae18647e9456f8a4614842b75373812e049a7fad19722c2263481e93491fe9341686893492015243639c8163121931de0e4871898eb09941084c6b8e1650341444435886a20ba633cc6718d631dc4e08c7499cf08bc2f1458d99ce1634682533182b21b0478052579502437a927c7e124f54816131842685d3095c17451f7a046520c77151e182b247da874c80f0dd92f364088768976f2cd45924925924a26165e6898497572edc5d54bd5a3fe52dc3018bd4a1cf4f2c2714fa19f424fca86fc237045e0842859d03708fd088639c8220a0c7133ca32505581f21332505c1250882282a821c6cb12b91b8e371847881f303d407c5037944a584423c41e58fd607927e6c1351075268e3f489a29f631ce4a304fa79a8e2602794d24f29613c8627c91f923c2516a3fed47b1b0114d63fe85349e0308040fa8246997b57dc1eb94832011328e80483d72bee57b4af746e38aa61b8a505c095141531ce65e8c7319464c4c65d444987da1122763d435216d349627184cb88ba132c2618d24964b599c5924ea394c61f4a38bc7950e2d3506a1b89e699b33c84799968d1e51335e310861b21fd2ef65de8fd096cb2d9485c4cd18eb647fa5e9d56328a12f3e831904321d204ac86f4b35966a43ba5decfcd1fad2dee875850321fd16162ce859f0b0a2f3a5bccec70a063b425b2c4a721652cd659a90f4930b24944c28bbc96c72d8c5bd8b6513822de25e6cbbd0b0a167c5e64573838a15ca2c3cbd30b0e2f32666d4d109c52c965928cd699634e04b5c4b2599b232c45188b248adb04ec2b64c978832) (q (ReplayFast.packedGroup 6 0x551c724852e9a9b1b9c9d746ab8d563532590c6ab1c2e094c5904b198e722c62575c24b15d515e62bc952b2841385e3558d4d16d137fe40585d49bfb2fc43d38bfa9bf7094c64b4deda39e4b826d6c7d12a6e50f26c0cb9318be0fbc606486ba2de21aa503cecf140e3b126bececf1d8a12a47414d6181b2081428c4461858211826afcf211e5133be7648fcf1306402a258cdd90a261b743ab8e2688c32ea41d7870107620304206833f0f9a100c3e183a90d3a0e0c25884cf19de3c9c2304cef8a26133c34e853b1e422ae41fa44b18e020ec40608ba908061f0c3e4839707520b0c18a842119de0ea423584b109c5270660d8bf1183a27046014d4d84b63aaa6a3d22f0b3a317a692d55b1699348626d86bc9a371b842714d09969230b46198bf31862036c6144d0181c603ac5814c0b814203f25f7cc0b24f22fba67ec7cd018133c60aa85b699df144cab14cd99832473c6214ccfac42499a65bcd47166d02ce8ef926b01652b966af8ae4940b08f4a9347b78b4628122a9c553055d193640387b68b07193423f44438b06110a64ac19d008e065c0aa80d48fbb1f746d8412b82563c8a642cc770b61320e86490c10a0e3dc25bdcb7b21ed320641285470efd04ae7888f0b1e7a04ac79c48adaade04cc4568d8097ab19dc3be4bcfaade545c0ad4bb7809e57fa31ec63d1459163603b92568b07160c2c64ba7825e5a6a0edc07703b50b5e1c593be81e703cc16b4b9d87fe3532545c0fb1515045614181149403280400d4b7d8efa4c2a1e6c7df079927a620a89e8928b0e244a2451f8a76147a5bcc24d24e12a4621e8a9096e71f0c7a84b678e963c7a5b2cd7d1bd905ee0bd8dfc965b0a0c6d64b2588064b623d0c1cf0f4106561c281948d7301dc94a458786223dda297c52f0d7220bc716444396fa110c2c34b1d8d8a1b1c4484b1796e633bc1ce8cf095af2f542fd91fe950f3c0c9c34a638b36310a4f5d45525762f7a4ecce0f0a9d26e601e8d2092b737fc62d491597b619a45f348cb950e085a3fed153047a4e0a270c47d1195132615994d106291076349847887b73e8c2a740c18182107435e8dd90a26006c1d7808f0352538426483af011e06a40aa80d929c205440ab926b23be0f6c31495dd0dba526c34695351a491326047881f242e21a43e0947a87b70ebc04781a929c249ac35e8d9b1bb2144c00d957d075e023c0d4815501b205440ab954907b60b1c17a8b6e883b030404785490d7a366c00d846b08f6138c264815702a2067c07c841d0ff9132604783af0a920d3c56b841d8c52559caee433398622d244ef8c2884932e1c5c98b9514622bba060c0c12c62006c35e8dd90666030441094e10836144c1d491fb045a08bc12486290676577415e82bb05621b7453183790d1a439cab1424981821af41d4830706661074ab7937b295e47ec117824909c6036441094e10836144c34e83472bfe374402184e109920b1c14a8373122a587c85991ff0f822cd4b338c28922b439c36181e50af655ec48a8c5d1616316c5c989eb17cd24562e794f712922fa44ad8b0c89c3106c35e91a7098a360416383731c6d132600d8a6d2a6912b670b90ba883b1af46d280c1883a0af435e8333083a006c2898a6d234e03046ec862314c611b423a847b0992138c40f87d30af6188ca4d86510d7a1a7418a82c3056e138417295ff046e00cc59e84ad2c4242da256d0b72c123f3c375828712fe224c48a8ff50959232605f8b0489c355cc18a44c988da11a648383148183006c060815902a6138c07c9534883b0ccc6ec86bd0036132440f84cf29c21074314833b05220d0453187d30b56175c2ee947f2ade056c097812d21222e9420f955926e1107620e86bd099226e426794b106665384289831509c22c5c1c18335072e0b04159947f2ade48344ec86bd166a1f0406c87a311922fcc60a8b89185e2c045a48c2702c611a2464ccd7216e3f3c58e88c91d8d2c7600d83bd174e00cc145889911ce0fdc7958ec9201602fc3d649d98d3a276258bcb17008657fa58bc3db15d32e9484849d9974a1182270c31505ca036435e881f29c2335c4dc84cf29621e8c289869d0a7611f42eb956f241a0f6c3e987971ba223241c18335056611845de94790516224c44c916112e603642708c15171230bc5808b49191211a461344e193b22d942708bcf1e7e52245bc49d9977a3364796441d8d7a0ccc264881f0a2652742d5932507b61f4c20e87f70a760564132801b062a0acc5408d09145a4782264c33309c6538426486290dba526c8aa44c986662c5c4ec84c893ff1a3c8fe92e893b3010c16095fe89932ba458b89ff09c60ccc23f84c308b213242898dd90eae036435e8315084225bc4ec82c7070647fc5db49d985660bd41a38dd1295a52d459a89d916492ba6271833300361b641cb83db068e010c237813115d200c258bc9ff09c60ccc2898153162e2c7423f8ae927652c7600d815309c6056407c84c308b211748fc817f00be1e647808b352cce2b7c5924b178036054c0ac86d907b600c42378ae9862a0ad448386e10162533a4ffc47d08d6138c19989ff04e61ff61ed85130d7a0c5421089070dc203ec00487fd058e533c19a8b9d09611ff615982f5068e374492494ad0ff927fe23584e30666144c35e841d066a4ddc258491191c6433c95b48e397e2) (ReplayFast.packedGroup 6 0x308a537cb950b3e31122c2c58519f22e324d6d53b184123562cc898491532ae42eb95f290ab00dc90547138a46399a337d4131849192e5a388f916a5191e3e792211789160e31b82a087ab3a040098eb6847f25bc2d785210049086e29486490e261d5a044d3031b590156000831116aa316c630919d1841000610d80890002015411f83af24050156000815500aa0b0c044847b035101560448054877f08349a98f0080ab00040aa80550a9a5a5a133c5131bb237d202ac00102aa015210dc155000101561d78309061a044408b84d309ba099caf480010622087490a903f15523d94239805509c20efc323864b1cb63f5c2d6821b07a90156000811715520c441f48267034605b4184830d0222060407f82b1081a0cdc7eb805510a9069e0b681a6835747d41a540018356000402f41ab8232045c00083af0352160ca0f81aa89631e5c40f87d08357160c1d784dd0cde19dc00082bd056e099c0d481ab0622055c25880771d8e22a2258c001061a099c0d58171236e0c442588001115306040d68cee8b070ebc0008267061206a40ab81ab02e2477c26988a90b060ac419d88d49153099c0948f3f22ed1fde6a392e48fdf01dc316943c8f971f2c21a46e3a44a342a000c0890001173654c8fa28af34b1c66c452f978214ba000c117000101b60368471058d14be62f85a117250f56b2281a3069605b47e69557065d014e7738feb221e213c89b400188f6152402983af06220f542128de300011096314949a80030c4413383af0222014c186830907aa0ac42a1846b09a604a45a180010b6e3f5c4d08c290a5e06640269597001a1092297c1a320b22ae40b6805480030f54158830900a60444133800103320134acb84250fde1fdc1a187d080030f5409482b100a60c245a1830d02220ebc90a8001066e13f46c887d68003416490a8b4304ce060407f852f069245cc82e83e90ffe0002297c79704ce068c0b69059242a060418880ff07c60fa400087ff00aa1f2c9504001804a00042d78e12884b066414080091c1a2eec48243d98c2e187487f43d5875e04440298309058e099ca1584250332383448283d507b20d1a212d6451a71014e2a48052877f0a540229645242a1c521c0d6071761022e3e487c31c4e0bf437140559cce555c7c5405386120c341d7831108d6150c02985130d7a0e041df808b033247fc0ab80550f8216bca068425056257743468578884b13841a38e3b1ba20dcca084055875e0444186830900a60e041df83110a261af4045854323fe376434e84d308e6268c79485cd124a424c85c805505620cec4548dab2b9e581cb0489c1084a27aa02ac4730a86022c8ff85cd124a42e484989a302ae066406e854d08d611ec133818101fe138471d8055143629d466795cf2c0e43dc7e5952f135a14ba02ac2af258e0154a9945cd8f2a516a045c2670116591490a834902da47c419743bf86221af428985430a9a11ac23d84d308e603fc1f4918d0f86357ca2d8f21124a0efc1a1909317623aac5de952f16f61d94297c84f22210efe13383110116591429740538a861534235847b08e60c3408883af062203fc0298077077e06640ab85cd0af633c42d78795151e52b43f78ccf1c1a230c2b381c91f323fc44f1857900aa4864ae796090eca0ac4aeb938d2bce393a2e6c157033201dc23584d308e60c3408883af04ce1f5c2e682b12b2e40bc537800d216529be66192668b9b1f5c03b85430a9a11cc133818109c20d1c14a84fd008a1734859928714de4cd402a82a92a664b1c84945cd9762499c6a390b8877f01dc269830d04ce060407f808b2c8a48541a4834f09fa0ac4149829114fa12041df857b2c5603748f88dad100a2aec90c95cf2c0e17342dc83d7201257dc4a48e49122e4c045fa8cb1870e305a55dcbb11d5612b42dc43bf8fae2ae465892c72c15014e1d78111061a153423d84d308e60fa4029813f06860ce4270862d04fe0a540228e0d035e0efc4618f5124ce40dc8a443bf835e0ce409f83e9077e499c7d49304877f0fa420192212526333c81b952880a70ebc088830d0612150c2a6847b09a611cc133808b2c8a05bc029827d05620a4453e8abb081e0efc2db92512c6d2aee19b905904ce0fa40c080ff0806336c4018855976200068048a9b2bee0f5c000884d10aa45844b38cbd15760d4c8344cdb84ce59146678bb11d5654a466d94cb0eca164487d405382de05b42a1847309c2014c839827f055e29f427e86010c06126c98a8e4b065d2ec66219297183126b61888247135a072c05792192c1213343b289eb2bae10945d850b384ce091c4d681cb015e16c44d09620a06f4b1ca659297184648c45c34e4b8b6e4f0209ac0ad026a0f647254e1393423382661c0771f32330c7095001a00243fc30e90fca003185c30c91009feb19a45c34ff1a292333a297d0591fe218a4148852f14fa100c9744ff180a60b1c53e8d3983de34e22c1d1890b060b1a2b5c56b25e93e9e294903685b70b6c16e801f23013e668b390bc9eef3cbc87e84ab21ed3da6037917e9ea348dc9494f3f9ed20b1a78fc62111553c0e7818fef0c3a3fc2781c61b0c32185c7f9479da78247b4170879d0ae13a8e35e8dd91d453b1e35d949b20013aae6118b97186226dc62e44b1896214ba724d333000138de14595072871385e3fb87d08a5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e4239912c897f219c57784bf1711219e59984dd054112fe59982a1099e2e2c6d58b9514821b0c07f825301ca03646e28b87097e25fc874869d1c264a2c48c8921127a219c08484ab1c762e446db8b8507fe58c271dc2a11baa0baa709c2710952120c2528b910b4a2b342398f2c897f2ccc15086c3099e2e2c5208dab172a37145c3827101ca1fcc49b891f097e12042418b910b4a2b342b8853b09ca4eb45c74dc581ca094c1c59591130223d4432891f24ba04226d5cb3309b60a82520cb330542136c3bbcb970cee2e545cb87eb0ff21ddc000854d15de1dfc1c183b9170e205c12c89cf11ea23cc432891f12f609240008aef0d86133c5c58b8901ca12fcb1793a68eef2e5c5998777054121660b393d685432e4c1508e3b172d0a865c982a11c262e52150ca4115de20e44a782a122b213049d846d5896e1b542678b9310b20a84577800114822cca42ccb9710b22bbc0008e3b166521665cb8b9510b254b4599431985ae3922150cdab04a62e2c3708b8101c61b545ca86c313f227d42dd839d25662e1ca7c8e0b1292253c32991bf22b2476c4cd94eb0216240404a8681006a016c065884710ae458441893a905420c641c94dab97161b845c080e3099e2e4c6d594df29d536ae5998b8b0dc22e0407186d5172a1b0c3fc825b239a2e3c49a8e0b129a25244a78653126646fc8ac899b02160a5402d803500f636ac4268b8322fa11543a044c184b6537c8de803501ca20442dd86c313f227d449a93631292025c8df89170982113402e8dc516660e745c389010196215c8b0883102be396c1c492e32785396e36195b5060e393e4cd8b809b8b24d44a68933012e00d43fc89f913ea4d745c78b8d0e6e3714065907f10ad371649a8949237e096c36187f90b2212a46e2927b170e2e5433483870dae2e0c5c0934f1b5538ee7278e3b1729393e3ac885915de29061888b9504ae060440a85cb0fe61b0c3fc944329f2253c34e897b0dde19447278b97061a2e1c0ea866907d20e0ca598de715da29045cc4e4f873a39261868b8690b3095c40a86c313f227d441c94f91292253c4aa91bf122e45644bd86ef0c2e059c5c086e1171603149b18d37276201d425480972902216406541678c2e095c2dd841901c6266c8ed94eb0216016c31b8681006a025432d896122c220c49d4936b02ce221a71dc7f90ce60c4ca5e83831fe9384e1ce830f170d37d6b3691649b8b37146f64901920237b61878b94920324045998dc58002351c5cc8dc50b222e32480c3a910224acc4a688cd1202058c1c4945d27860c5c186813f1a8e0d242048b9892030ea41838b8112020c345774901a566253c8ac825701c6042c03994eb170625ec4a48917237e2534499881127ae1b2c70584a9097e0bcc329829505424dbc4538b8f12025b626e2c8110b7627e40c0800104d22bbc12d92631292253c8df897b061e0ed45ca830723f62e041ff841901c634f48ed93d70d962e1454a80bd05e6530c038863700b657a403d8b8f109a1cdc393878b12b136b61fd8b849a8f2bbc2cb880b04b6498c4a7897b141a0c1c5c04d398d962e02685c8111016319267cc25724b2064a20ed369083933c63318d8485a31a041684cef9842000418896c117f9336e5fa930117ad3366a6e8b52999f0e2c6124cc3998643ba664c7eb2555330ea8690f2997b456c0834ca38b4e4ed25e2c08123bd2f0601c93c697770ac40334adda64a3482234c469157711cc23044698e020ea42308abb09c6353c346846508d12aee55d83ad231e030255dc4611a9e1af440f868f2c022b748c68abb0bc52b761d880c0957708bc2764985a9123b220f3c24d017e079a4add54d0a9d238e720948d0431053e968814f25fd1f2e1d880528c971fa46e240559022192a029c4dd00a60cfc1a083a900a90efe130821702a605641df47518ea24e84a0d47519ee23c8c0ef90c28c97205463040538586014a120c4a521b905260a48c3082f709043ef95388293000496940538572014c26e83a90291014e1cb805306221af43e187c91bb2144c08d8111061a0c248c683e909ba0ae41c183b1081a100c9ee875709a61d440bd824715ba1f2c7d3949f0c951f2e23f8521157233623a8c47308ca00049f087510702167c0ea464b80022f441888eab27c23324325475181fe3f82029c4dd00a60c3415c8149876201561c1839700a9014e029846508d61374184830d0706052400083e90706103495b8f7903aa051c66c41d597264a5c5c3414987d20c4448a926712b61b2c99486a7130a0522029c3b100a60ae41868383072e137402ac0010622238c53e92b705d2015412a8c1e80ab29f41748945183e23c4a1f4053872e0ae408b811b06120444159830d076207541f484dd00aa0e0c000831101fe4f8423f89150d96014c2bd87cb02921a9c99480dd0a9e2ec42b78ca28c97192c94b85d526c21d420a4d4f70292307a029c3e900aa1b2c23f800127c203fc4d08053081a100c2a78bb11946148c2b6824680a74ca43538053130b05246f68c1e83ab045c26e847309a60fa41c1800127c2075402a464b97ce30dc6298985262630320eac3e9000203fc8ae891511c657ac35384190d964ca4206840317a22a6425584a90c96058c55d929729e2305c5c381d520ad2aee20c8c372466415a54ccf071d0a1eb477e4a7da572) (ReplayFast.packedGroup 6 0x393a3c1c319172e1cdc1e58b8317320c645cb816716660004577825b2886252c4c38949102a172c2dd8b8d0a5e13045c381d5133e2e141f4876982ce2ccc1cc800115de27e44fa873d27da0a8c5c044c18fb60c1c5c28d3927a90f2e0b38b3317320c645cb800115de096ca21894d13220f2c5c683e902ce2ccc0008aef04b61c9487189130f1236b45c343cb8e722e644a4894d132220542dd84c1170a4f5436583ca8983059c5998b99129a26440008aef13f227d439e83cb97022e343928913060e2e1a18cc16716660004577825b2886255447b894f22b2252449d891711b2253449985cb06322e0c1b48b8707962e644e18b8509822e3c3a4807d089a34dc8e68b8a89832e344dd84f109ca392c5c843cb82ce2ccc0008aef04b6510c4aa88f7102a0da45c3964b07d2252446c893b129e456418c8b830dca172c1248b8d07062534499881b14aa2e3c2788b910f2a2a3c5d7869d0af638943288de286d3059c5998d9b02ce2ccc0008b991a8e2e2218cc16716660004577825b053e05c41d392470e960c5c18c82a104d2090c41383e90d061e0c79d8b8507960ce411293548633059c5999247053e3c3c3cb8795171a2e145c8958d0afa26ac67a8b8e85432e1c0b38b3300022bbc5cc89c317862e120b3c3191726095c0b38b9910160da45ca880115de13045cb82a1074a510c3b48955060e0a8c47b8b872c96270c1f4879e85430c645c98167030221645c394b305421e9a42cc3070ed30c645c9825706d22e544008aef2886253c4bd9159129246fc4aa84c102ce2e6440589f913ea2e0436588591c15130618c8b9306d22e540b38b99101616ec959894d1292253c4aa899112f623dcac88b8709822e0c20b83890e724f6c3b483071a9a4f5c5c044c186322e4c1b48b9510022bbc959895511ee56445c38901129e45644a491bf04ae0d441838b8109821b2c8ed899b01c6382c03a94831f420422400c369172a059c5cc83191726095c5c4865f0d960c245c0479fa7da2e121b4c31917260da41878ff486d30c645c981671732202c12b85d512aa23dc1b48b9710460c445778167173206041878b870f3e52ca1b4c30f170e0e2c18c92ee82cf0c645c98181053e27dc4008167170e28a44aa88f706d22e54124959129662e5c4908f0e86d3200418c8b9302ce2e1c514895511ee20645778369172e19cc51f81d507060fa435c436986322e4c0b3839d170d059e187880115de0c645c987a304ae27e44fa8b95102a20e44a4894f12aa46fc8ac897b06d20c1c5c084c10d964f5c4cd8e0b23b6185ca4181670d02228c480940286d30c645c9880115de2e3441c894f12f645644a491bf12aa205421182570b7627e44fa841702c637541838b810d964f5c39e80e31c16476c5c2887702ce0f141b44801861a0c645c98311172a205493e895511ee060414f89f7170e20045cb881b2cd652cc34189218f221e4c00e8f1690032e1c18c916517251e7e14f868313ee270c5c285718f3e2d9a25fc2550e6e0e2ca304319897e2e3c4338b970e6e2e344008b810b7e0b5c5c3831907060c3c4578b9507f63754365880f170a2e649ea8975141a2e2218cc4bf171e2e344338b9705ae2e1c18c8aef04a61cdc0b28921275a13942738b910ae22e6440387251b8614141d490ae8ae320b42d287950f9e15c42678f28924312fc5c78b8d10ce2e5c16b8b870e6e24bc4c7953917323754b18431990ce2e5c5c684bf0631219e1d88776900312fc5c78307170e200416b8b8c90032e5c1d88b970eef151c5ea44d586162e5225fc4d5060e136c5ca89f7097e2e5c14f88250e9213542108479159e2e6426e8aef099e2e2c1298181170e54c4a5986d58b7a2e2226ac4db172a12fc5cb84dd15de133c5c586c901ca1704129874913f22e0420c86d5170e205c4a08383074a28fc9ba89d5298a26045c188f500e601d430b868102c6247c1148d372752135236ac29f099e2e2c26e8aef0a7a1d2441289f708364f9423c8b89159e2e643538809141a46cc4bf844d0b1614c42b28b90897f12fc2adc4db172912fe2ad8b87099e2e2c5c486c91b8a12fa2dec6c90b79156e29d829f083620b46988b8909ba133c06c83a92a02156c5c187551e9a4fac23c85652c6e5b922adc3a9115e0c1c5c08419099e2e2c36485c11712108c40787391baa0fec5cc8b850d4e1e24988450f87163502260c84b17010bfe14a8e0e854314bc5c6429f8ff20a8414f8b9505fe2e5c2a6855a85ff0a8436a8001053e2e5426d8b9309822e2a14fcb8d054200042878b9301b22e2413585490dca1ddc40786d517162bbc3fc829f05fe56e49ae844d08ca59e48d9429f85422e243728777101e1b545c5800115de1fe45cc829f0d4e4d7422691b28a1f1b943bb82a10daa2e2c00084c195de039412d94df0982042217fcb8f05421b545c588010fd6484c2a4826b0b4a56e45c48b910906139c88a8c5905fe577a14fc6e50eee0a843f586c317321c94287829f12f243a43538b888a1f15ec909852e853f0a843728777171e203c4c8939b070624b44338b93053e04fc28748678dca1ddc40782a10daa2e2c0008aef01ca13049ad44bf89ba2bba18cc319171d0a864338b33054236ac5ca8b8d148212fc5cc87251a42175c48cd51f1711219e59982a1097e2e645c68dab172a34845c4859d0d4e)) (q (ReplayFast.packedGroup 6 0x53da2e6d5050b99260630986df01e525e66b28ab68447139c2be82232489250e2968de68eff205c20983870e724f444e7466180ee19822a8c3b106cd007600e848a8a2b1dfca334491a4be226c42e8893233600f433f809709224a9c06585510a2924f61a78347008e532410580012ba91a5e516869701b11afe6d991768d171a2c35f492f804e005c1698ac492432b6c91b837e9233077404948e9a9025104a4393e711d2365a480c31508660b1a464d06908e641f21d1c70128da1af40258a931b2658041d190548017002c9b648ad8082398a42dc05d28491dfe0cf877e90b324dc114948f0a351fb630d87ed1a4d200630d805d17811e7e3a583668f070824a36477f8002390a3b4c2bb05722eea3a9c2b905761d4615886fb8252019a36ac4090d79198e78980048b7702548af885b1fbe4fbc06583ef2d7516ae45888e707ed15de84a8eb9211628d47da4575a51a476a2b6c7d71e02451470b455b821253ac590452d80ee33c2275c61f24a513567bf8f7b094a3dd2260c4dd06291176152831487eb0c541f0c2fb058d0f2e3e7866306310efe13e8315056233121d1c47326490e662a380c086df48343c887ce86d30acc302412d825a043a18cc48b0f9d0a862d5840d0fae10342d582a109ba0c6426d80c086332ebc245879303a90a8626e82a085db01dc5449150854316ac2349674846300f4a0e917a83e70c541db93ce83931b246e24083919230a2022c04508d2020a045c3b50629020e0418d210c461df4022870119fa133c0f980d90c4e0724045847f010e189c311877d2a02207c90980c107d2178c11685f9093611fc03882310c5204cca604231966a14ccb338b6c8117020c26785f91a42207c311877d008a1c0467e85e304620304a8081f30c4e18a434e846f058e418c0458529166a100c1fa41c98106348440f86230efa01143808cfd0bc608c411580c1099e18a42fc85f72d56502ca4b801f039211bc23182c70a52022a0e4c0831a42207c311877d008a1c0467e85e3045603040f986290bf6133c690940b292e009c00b96ab0f86207c9098f21115a51d498a40838c461df402281f30e02189c31485fb054210845d48cfd09c603043e187c905da11fc18c808f0106021c0e4843704e50c664839495056a5342176c4e3084211bc22e845905da0b1a150c7010d7a188c3be80450e02287c06041c98f8617fc2fd81c90aea15dc26384c51542399c2968e2684cf167c2cc8c42808b07cc38086270c52188c2fc85f702320c3413381170222046c18482c7052a0114269847f16de1af4ac5924b164a05f43aa8f4d048e25bc9ee856d16f90436a3f810c84cf046402f87ca83e71c040f986bc847304643e541f38632099cb278267054218a431185ff0bf60da411c81c1038604640f989a31a1a014c0ac8a751ba10da618c82670542098420682168633045c15042678542045c38086bd05420c6429b81530bfe0564535862300be463431485f702321af406e85370f821f1c1309411077e0da4a3589d30efa099c1849401058d0da61b487cb068d0da61ba8fcc86331c0435e918d0542098431485fb047207d4a089629069a0dbc1e842a188d21c0415093cf0d790a86311877d0e02189c31485fb17524c9427180c10f861f2415082c708fe4f7c18a82a508b20bb615194e885432ea4311877d0e024c94060840509c611bc15a829fa9aa0c52124c2190ea2024a0edc44114a1075637d8e7482cf1a0c5b8409381262e4c2ad86e501262e4c0b38b33011e21a40ed8b9902ce2ccc5c68093172615241248d9d171e21a45c181d517aa2e5a0eac1671666024c5c98549172a1c940ea9501123107560b38b3300022bbc0ea8b8684932e645ca80931726059c599800115de0e0c1da8b8704b2133c36a8b8a83b72e340b38b3317060a7c1dd83b5172e2e1c12481db171d0a7e0498b9302ce2ccc6ce8b8f053e0a8433b8b9685432e0c5c6816716660924150429f971a059c599829f0543366c5c3429f81262e4c0b38b331b3a2e3c5c18249172e152c3be424982ce2ccc0008aef01262e4c40f8387139e23c449984f1242616945c841db82ce2ccc0498b93075e36720eac3871955024e0b38b3300022bbc12d85bb13f227d41248b9503b62e644058dff129a25244a789551266456447b81d517060a7c5c080e3061e2e1c4a18a3f1b62270c1c18387172e208c3398b8d01262e3c3a485450efd024e01a841702d626ec3a084f110ee13ac02e8092853f092426a41d5853e2e1c0b38b3300022bbc12d81db173237fc4aa88f7129246fc1248b950b960e8c0ea830b1702038c4e18b8507c24fb4164829505d907561f481d4853f09246f641db84922e542e5830f03aa0fa414f81db172d0a7e0b38b3304922e541878b870cd2172c0ea83e9103a27dc1c38b8302e24cdc35986b514f509261508319172e059c599800115de096ca21894f12f6252437285cb06d22e1c12481d507060e1c1f48b830ed205c414f8a3d0dd62e0434e947d22a50a7e5c28b87070e2e0c1f48383082646fc40a86e50b76059c599800115de0a7c4fb86510ebe023c1cc8b810d96476c1e18958873305c4151915315a20b1c3f4875305261094a1e42a187962e0c5cc816716660004577825b2886255447b8949237e20542dd83990f062e3c3aa936f05420a5426091470fc6) (q (ReplayFast.packedGroup 6 0x448a1e7c24f28ad01be0378a7883131a34a4c412fa92a5a848f6412da32e23043858cac80c310f4030409daaca106a04cc6cb05e501061d8877c806f11942399108806712848bb80170032361a017c98109520014007cf2f001b11cc7a14005822e001401980370c3e2604252800f008e3df414588971fbe22644b98893118245f487f80411d9a005433f800d21763f1c35490eb0dca43c42eb84e308d612dc86a890700ba539c2298455201e144431784fd055e41941a88e2e801b47242524005801e43fc4c0800f094a00dc33f802f1efa017c766800d28da074c10790bb23ae1ec444d8899112e21bc4b988e71fbe00142f483f90a1e1aa2006d46d040a083c85d811721e248d40068e630e26411438d88c520c9017e23e90f0805f003c006812f0949003e2528473009600dc02f9133001e3e3c105847708ca04b476f910902b601740c093c8801f00dc23991330096187c13a8981087e00fc4a98893113622648be886f12e6113c88f917708ee3d8c2fc84651dbe442402e800f005e20c404f84872096539c3ec901e805f3b7c884805d1afe429c08e8143024647e427f898320f235ec80f87d9005d003e01b861f221201746bf90a7223e45f401f8e5d1cc209d44c0843f001e20c408e812323f213fc83c85111af60cbc22b802f079e17b44d890c4801f01740078099090e0274681845308aa06240c1873f24da21e2227c037130224a428384890e12049401f8275087e254c2518893124620c427a844f08ca4422252c981094a43dc1ecc473225500de4c084a5006e43dc0948fe8806f2604254862b1fa63cbc01b8f7d0683045c1a04037930212a47979471217627a415c8eaf208a012487f83d90f622314832803705763b3201bc0d9040a074c84a813f001a01c401b818d1c0243ac38d89ff16b21c4c0d449ff8b525632462c1230e1623124f4c4a9022e3cba315c98113d218ac2398fe293d312a473f81291dfd267e15d81a893032604870412f8416267c0ad812d825e04b49fe499f8416000406c498188e64462389c0d71ac20284389492989ee24a444e8952915b00041889390883f282420f478f8f1e22b24bcc077133d00a601489808ea311043a847998c3e2cca2e6ca510f31170e33b85cc8a3f29442e143df903e147a16fc59305bd03d607a965c838f071c1ef46ab9642172c35546db84a22baa079c6db01e5014e1888052926309742e58bd100025452465ce51069d10e60aa91e08843108453343c5878a27a220dc41b08711f9603b88ca8f431884635468f8712433a339ca511b7517361dd8de28abf01dca1e45378abe24c49d6451f8f2a55da20fc74b14e90cb6112911a85c719cc72a42df84ae4bb2140c417100e1ce43f2426f87761df211fc24b049a093c573405380a607be022949a80a70c2402993f50471014e34782df00a64ba46f28281000255bc0f74053823208fc02992e90f2e100c5d7405384de1a3c16f801f27ea11eca4d8dd90c520abc02982c684df4ba434782df015a51aa11fc23f083e02343e5868f047e0b7c3e689ff015a175c974832d004e2d0c20f828104de046c2e687a10b5d09be3e085af0a3e542211fc7cd0502000434793f505be4ba45a189ff047e25e413784fd259e16ba11fd3f50d1e0b7c5a18281282202b43fc8527156e09bc11f428180021a3c14082610d7a4fd4184937d05c60b7c974950b0a6e091c00b801f080a4ddc8f78fed0646149c4fb4a8b861a0522260c47b0981298e40f853b1c59130633b86fd098220843e4881f01820c2454544c194c61bf426086770c461b748d3846d15160c3427184cd045e580a545c14906291306a8084c094c70adc37e86770c461b74a4d830915160c1411784e319fa178a297c0930a5e298c6244b6d84b64b742ad4b6796ce205c4068cea96cf32d44048cb889af30545ee84d718592b3e5678f80966712a404b925f1a2e19fc25482310b1e4a9a592c31114592bbe02e803917820a2c45596b30fda094c449880f1b9a59fa56dc0a70092458a567c4731f250e8e08b83a308c20b1a55ec4a91f0d2a8683290ff1c623df21f5c74d017e0fac57e475184f63772325d24b06f50d0606c833b06820d0c00d8a51008e07c40fe81550ea22a841498acf127e0af415882bb157a019c18a8ca113fa1f9c3f580d7014e1fec6b2869b08fe14ac32591a2959f0c2c158875103fa082c56787eb0dc2178c2714acf80362a04757830495434d043a8834106860af415d82b10efa019c0604751808e1d4406b4a8f82f20de23a8c2bb06820d0c05080a70ea22a3c4578ca10fd6439a547c341151e0aec3a88314951f011c54780d6952742648498503211d2a3e00d8a81014a2a3c3f98a92951f029400d8a81151e2a4e1588304951f029400f81fd14a207c400d8a81048e055419d83410ff21fac17e86d724fe0dec8f082930a461c741df4a8984161f5a414c829276929ee105946c94a3017c239800c94834d042304a3da162422484287af210d22b60dd934a8feb1fd490e8c5e913f0c44677478b913e520a18ec78b063a4d1a15fc8ad02aa153420092c907660afc1a748ad84be05542a683bb0352479cb2b938b000222b250fc2f5058d27e6410826c895b12b4840426d84da10ea4fbd1e1238127d63468d4e93a7092c1278b469357105c2098bf0933f2ee48f8498f8b22) (ReplayFast.packedGroup 6 0x35c18880d9249607f43fd852b06160d3253ac4db08d611946958a751ae52b5e12093e094eb0c44230861d03fa082c1c1801b172a29d405387fb15ae2cd41878d7fa7c21fdcb054ad78a562b5a6b9c311172a55c2695cb2508da11ac2688d2b1ae535e634884a09ae70ec4a5341e183c22bea6b6c87711d935865878afb03c22c2a41fc8990bde20fa6abc0392aa1353e1a584011075262e01f8953113621bc4498923131613dc2c78f549a9b33fc0494d479d0a3b5c74c8ee10f323b7256ac26b15a92eb65128e75175935061b8836d058d3456046847f0236044426980111a2a091a69dcb49017e2b8a699c6f908f1340e23e8aa296db038c5b6497d800208cc18a46df85ca25f436f4879a41e416c681445188a221e2140c4510501141622885048eff11443bf485988a22162696c4511bf5348e2288d4c992f114464b43c588a20f1268ec45123c533d62289310957711449a6439388a20e4a544c451233d285e2289404942b1144a7649e988a228524cec451133926fe22893d491171144445422988a208a243bc45110ed221e2288886935311444d4495d88a225724acc45112b1240e206834e86fb04541be421384be084c6b6823719e90f2e40d83ca91ff1e5ca87451782e2145a47cc3b11bcd18761048a888afb0c1c7d441e190222b8c12b81630712078447c894d0ba21874588857d0126496c582457d8816098c70c8b090afa2c1230ec7390c3923e622881e10e720e240b1881104ae21cc466819328ba04fc18b81bd0812101c1fd830f060e2c440498afd161a2be49b3878912a221e20f0c38902c6095c57f88ff162223e44df88731206064c04981e1233926fe57f88f122c9240e1c4816310e623340c9813f081a27a247cc38902c623e49228cf907d2253409f88cd13d123fe39c838904ae18766f98b048483090487745c78b8e03646c983b10bb71de4245874b2579170634689bf2d0516fe50b8c2c8a6711bc6ce45318a62544c29944939e9a11ac9cf448d8b4e0714132821288a726242ed847888a3114c68e85bf092611cc23d846b08fa381c8008e211a46114424689031bc2227469382b91b05124e2298e690926385423a8e608927347430e85bf1c2a119423b8e351a5a114424689031bde227415c8d271b1d114e55d84730c4e114c0c48e4488a711d42328e3508ee17042df849308a2114c02e8d32892723fc48484931b7e2e3638081ee9577385468e85bf08f611ac23e8e211c0e348c30c848d1bc21f2c55d45658eb62e3490685210aca11e237fc6ff0f8e1af237ac6f50db91dee29e88250ef534e631481889a3b34746cc81291c5534767158d1d08ea39da68ecd1d0b82349c449917d290e119471e4d1d9a7611dc7154241848243ca04ec2dd013a2414300860902e2455a68dc6bd0a2610346e84d1786ce1af2686c54d17a9340e6bc8cd099eb334490a4cf18fe638fcad84cef8a9200b2675c9cf2abe34da668c001003602140408516998b406403d4cb9876e511a65bc30917c132d65fb838516992b9e4728ae696eb4d5c5ba4cad88f21e5459949a79012269a655c61f2545325600d83150dbe13b2635c2fd062931661468e36979f0d0c19f82c6978745c4b5d4bbb862a0e5c3fe4a638126093c1268afe8837106c7c68acf0a063e22528ca5114c51cc6528873093ef29444fb4b9994a2470228aca510a291afe52886be8d2f294434b4b9794a23e5a180ca5106011076528841c85db29441764a1994a228625caca51192904d65288134972729446b048cf94a2233a5c8ca51179d15be528856e971f29449984b8d94a2334221cca5108712e2e5288f00971329447e64b8794a2546a5c2ca511ae514665288518919729444654b8394a252425c0ca511f152df6528948480ff294403f4b7794a2399a5b8ca5125cd1a46528869089bf294426f4b6f94a25042599ca5123b104de5288136964329447134af394a24f722e2ca510b892bae5288e0c8edf29443b74ae794a2355a55fca51157d18f6528863c821f2944087401194a20042322ca510c8928965288a2492df29444b7492794a2249a358ca510d61241652889049077294441d480394a2200a3ffca510ffd1fee52887fa8eb729443ad471594a21c5255bca512315172652885c88b8f29442e3455794a2155a004ca51001111e65288478848f29441234aab94a239aa53aca5103e24a040fe801094db045c7574a67862e04fc0de4a238b3609449b391bb03d528261a1932a8f1b09c4511455987760d9a1d3c1710f1a491c2ac874b074e2aac3c680012aa5075e12a81d6940f52b41758da10cdf024c965866e93ff092ca1949e9a8ba0c5c0de423994a208e24f1c6772ce5145e528825f0a2d0dbe3e7879506dd0d36a188f4d249506f60de834c93633dbc2398f70930319dc06047cb94a21f2a494c0810345231653688e48107020c04948798832410a3eccd8d1f6d1e2e31b878a81ab294402580d48e7f02040428bb88933126468e8b4c893312645bb46d78dae346a389c5e512ce22746938a068d5300bc87e462f8eca2b3a315cdf91aa917a609482c6847f08fc5798cb68a1f1d94a404505882e1ce473944f587525882252c4ab1e65128e6d489e28943130c8d74489a19644e43d89136889f113c7914487a16a42fa22bc2630421113e7a387b11e89106e7c685090a0a)))) (q (q (ReplayFast.packedGroup 6 0x2a1c5ea807f0612044409b90ab088b00049f08cb718e61e9c58b8cfb088a33da230c239043707bc27186bd0c96011437f86bb175a1d2437a868d17aa118410d938101f607ca10dc6bb0d1a1bd437f846127021afc11b8d9083df136c24c81ef09ba14c44578315056a1ad410d4531858207ba24cc1ef058212643e68d2089331374a8081ef09b60c5415a821b89b6011469094d3103e339a0f7c4dd0c46011438081ef1a422b74a7d86f50312376428986bb103e289435987cd1a62485c2f18315045608bca058c9527061df43ab821b08ca14c210dc77d08fe086c59a849901063c52359cd21103e1374022870100361acc35a8ea28a63286429846b589ba188c3be864a8d6713742344661811e477a311c6fd0c46198426e949b1cea1acc69885e3045e0c5415b87be8d67137437e86770c95198637e881f0d79192e67e86bc8c932e1c3ad91a28b031fd42c08c428c7b04cc27e81bc8b8f105c209841518f915b6071810b24ea4c02118c61f0461116e22d8f6a8a97464ca43451f814e118e025916288bf150c6b4445b88e63db21bac14701250b6633781cb1c52184c16c92f6840f30ec5a5838b182d07ee12c8253168d05e67d184630c92192a067c1790e060e0c03f817906ea0c4400d877d0f3e0d9c5428747019e0c2c0fd82070e2a11f42504377881a0dd635c86fd0cc105e603f8383279e05e43cf836709161d1c3a281e503e610346c283291ba218a414882b1064a00a406b858c865310340e1930d26ee0ca45b282d30b8d0c963148425077d0796184807f070605e4245881b2ce61e7c9e782a1081a361491f8baf0d3a014c2bd930d09a6227c0f294f713f632945ba8b63070a324c6348c9b262631fa0f2c6cb0d92319c5f041798cee01fa067c01b079501fe206807e811311dca32407f819e152c0bc807f01120e0c9e78315064e554c00d82a128fa4c0c6b187fd22a634fc17b822d09c64e0426688b72646116c01492811195022606780c100ff05e4067801b0a9620740f2807f0f821acc35a8ba280ff05e438185a9019e152c1c1807f05620d1c64f8371064901fe185881d11fe445c8b9879128fa1c0c2d4801b09420aec23b834f127a18b40ac808900fe2482192d47d02f20a841c185a90a9615ec9e780cf0d560dfc4ad82b11e9a0d3c49e813f0ada4c6c9f092231366173c5bf894d125a14349008d710eca00ba0bcc383279e152c0678179062a1c04b3a41e58dee4c0a0bcc9a31ac607948a987fd045a08f48a8851f20b503461588c86819f152c1c1840d01a2033c0bc8b6f06ee18f20bcc40d00ee098472f89a31ac64bc410c81590fc9033e206854b070605d406789a302f20dfa067c0d10a960e0c9b78175279e014c206807704c20a845b780cf064a0dd422f8e09228658a222fc54f0622144c03b8291067604a4535834988be488a192c07706920d1c0ac862916b50346206854b07060c943f7947d06f5033e0fc80d1019e298408747ef870610341588346864b0e0c2a59675081a0c941b8863d856252847048b8a864b152c2068077070659d4192863d0fee0a843f781d306fe35ac0ac837d067602441c1936f0a9e04646a08475035a03fc54c8d111f9d1fde206947c8fdf0e0ca3e8d628c7b07e406880cf25e2298431e417980ee05e498b476985522a3a2a5c383279e2e92250c70309410eee1dd854b17a91c4e20496a28e230fec45746fb903e4b522e3d3b3143d14aeac188dc88bf2ddcaf943698fd61fe45128e74869b316c94b8c20862732f449a400588be15341888d2b08be11cc23e88230e021c0c6c980d9164a0c2c3ac86e5016a134426d854118161be418787690a521a5438883130412083c5b8817f06a20e941b48dbd09aa03248468d071132225446b896307221794002431386220364411870306161da429487f106260d342e3969c86d330545808c2d17ba20645b643138ed21c0c380882306260da43f7434d90461c0c380830b0ed214a434a87f10a820c446c9830f0eb21b941a6869706260e940bf434d9ca603243fb834c800b06340028eea8a531a0c3b78553058d128637d82c688bf1c0c020434d8e26001489b42e988ea11cc3be40a3a2b637fa035c31101b21194382806b0ed2028a035c311145a134425080a7238635e4300806b08c614a424f830b0d2d028e185846506220d34230846d1b7a28b453a84db09a211ac2378d2b014603f418782e923922dc40fb8b952d5214ac6ac42e99a5611bc232846b09a2136c53a834d061e0c441c1845f2d522b5c2bd86970a5605f41744ad7ad520c442308ad688bf0c3c1888461172a5a9c34b8ad681470d34232831108c229d426d846b08de34ac18780a308be2e145cac39717292e1600b96a717092e561888d93145a0ebc0bf40a3861e028c1a68465062211842368dbd145a0e0c53a84db09a211ac2378d2b08c65aa41cb8b950a5635642bd91c905d31aacb058a7d256e37f492082e928be307a6acc22d03a6356459a93e109aa03245dfd62d177d2e5600b8311170b2e4c56b434d94ea136c268846b08ca11bc695831100ce06a49258b85002e029c187830b069a14ac5c9870115ad2e1618880d909a211942378067249611b4235924d14ea06a426d8d2b06220c3c380870506160d3407e85290a562e146bc8ad694eb1344235846508de0c440238a7500ce) (q (ReplayFast.packedGroup 6 0x11cc04b432986122f6a192cc2106222bfa14dcc2f06222c02102cbfb239e2fc20fccbfb0d1e31720eec52d11f10766409880f1841045640486a70f6d00c603b8771014a07c40fe8115006224fc17b800882cf1d949f44137911622ec17840ef8c1a17fc35d408b861a0acc20488af09c501fe000808a80df02fc04940538cee1e7a028c31100fe0234000804d03ca1f3402987c70f82175c235847b281a01443cf96730622376428985af000201dc6e886290d761a34148863d18ee364400f802101de08d403740ed8d921b2c5ef4051800201343e689f90a9e2e943aa8b6e809b025c076804d0f9a045c02840ed81da4f3c026870108961f343e387c101820c5447283670a9a01445168d9303f208140b387fb048e2e4c7e4829107c103b609b804d1e2a1c0428980d9289a03b48fc84ff0ace148c08740ed8f9a1c046ec85d72aea01dc2d7893d0c5201240938c76809b1f3438087c708960764b3981dd0182144c02684d301da0b9465b8473153614845b740ed83ba1f3438087c708960764b3980c10a26013402987c10a765034b06896f0a421d54293829b1b221a34076811b048d0a6e1158237171206f2026c0530f821f3429d940d0b5e000403b87c728fe55bc06e8b6f09a615943aa94971ba20134a1041dd8f8e112c0ec9673016a1c0428987cd0af61a7415093cf0b520774029930d06120a6c08884d317165834293896e8537390423984d302762a6c22241dd8e0233f20ecc1d9089613cc3cf87011bb20774029842503e60ca468d41dd88961e7c9e780b50e021f349868d1b0536144c0f9858d0649076627987cd03ba5384840844b09e6077409f879f0af60a6c2a3854d012616fc0ec85cf129a21cc9548d3a83bb112c3cf87010f9a1a7422d834f037a04a427e8a9b2102020c65b81dd000227e41728b3889e71c043e680c10002505a028c4f31df2014478a44f3850a0d3ca708f1488971bf422544ef926204145d9444b88f601fa14dc4ef0f9a01dc1888513118a25bc3a4881b0f821a0c26e83090af61f344fc8dfd0f82014ca0683110d3a13cc2d4844b122a582c4e086690536316a279c3110a2600042bd8dd100a20a44aee863d0d1a3644b058ba7153513be3e680770622144c462881b0f821a0c4fc80010d3a0794049830913a6137444f8001235612ee26989ea8897000495b411d8e7a20e204bc0791d7611dc848407980f21ae48534079812e427422590a90c2e01e47ff8deb05622b0c7db903904ea00e43408d271126226c44a917d10a6258c25d909b087a017431a884f2d6620043f6948727ce23a49d4889104a61ba437380e50e6e05943878d1c812f112c854867f087e194435a80710c2e01e47ff82b11f6e09d401c84bb213611fc31a84ef1e32349c25480971126047444844ef80ba3edc01c8275089642a433f843f016a359c81c8d27013e213c400889304a6465c8be8831275226349f38169192d12ee2329090897301ac23f40eb8e0208ba03cc07901d642a4225c701045e4242093c0490b8101e684e878100f206248544079a13a0a54328807100f23c6456d82c680f301e40808103089501e601a805b024e01e425c884c81d719fc075444b806a185c02d8deb213a112c25c884d12c201ec84884652136087c37b944120721b9c21e80350c2e18dc02d8277012a1a048f985f51522457c27981b727dd12e631b917d22c252248488465213610f4a4387272581112e848861700b6119484d84b90dce512442189610d9e112a25cc465213637ac25c88930d6512e62f885ef006a016c8be9161290e4f9c2c19489258205ac9d484f2824f00d402d8079109a42448be916108ca522484d948725824c0404a891b126612e2075d09108ca1afc84d8f190c2e09dc6f58035012e12a4093854b01d61b3c25d811d12c225a4a4084ef0d5d0476383805d087a45f48cd88310be64f9cb24811d2146144428044ef8e6a1e1438f880712b2386a25dc4a9012e00d430b82770c6a017421e80610bea47cc4ab93cd11f6213442b890922d6201c6cb9425283259242c1825303621e1c4f444b980ba45f48b085f327ce26ec2c14127812e12a42a584b9097600d413b863500ba10f430b8843291252e409386e9114e228c8b0916b02d2214c42e91691fbe25844ab8d97284a5064b2486af29021cec277825303621e1c2aa85368def1ab45a184b717fd1afe3c08e7e8d7311d484846b5822e3c6484890a7011a3aec01a80ff08ca426c02e807910662254359cd2702523eda229c4cf08a51916409876b132e23dc51f4211a3860994b5891c50421188e01f92088b934e145f5453199de024a260cd1f12a510d63b98434827704eca8e449981621e74a4a44618f960b1a037c2b100dd09b635d84e30d1a241a124c24908da1df41178117008a1aec346807f2cce07bc5454249811a08bc23f80450d761a3435e822f00fe130408b9666845f04a411784770f9611a2117c4771bb21af4b0089f508ea01fc0f78249270208bcb0183f4849311d423b934128ca5804022830929c20d2c57282490f922cb210dc5c90c8a11fa03fc21b011a1f2c10d8053231a01fc0f785af295a1bfc35e84d3026e00041368bd10d3a0c2485b95cf13d6582209bd4e1025258a203fc21b09a6014c000857b03de1a741308461008a463437f86bd1bb21bd403b826d247e) (ReplayFast.packedGroup 6 0x1c94a30873929fe2ff216fc1dd0542318c622817b07da303c73d880d04aa1d24412853d1c6630bc6518bfd18aa05dc1c2844d086223d448f84cf09ba30e45868483097905ee0ee82a118c6203412a842f11e223bc4c8898705be05ec26b8c6082f70e2c0bd42df83ba0a84631859d185d077604981dd18c60b7c610839517fa0e144cc8c44872b0e5463081dd18c6024c16f8c211b4623b446c88f511063114719824e872b0774631809305be3084ab48c4485bf0b7c0ee8c6301260e5445783e907f6303c0d983ad17fa0c0c46f88830de231121d6c2df072a0eb43bd8c608d7f266c5f443ad83ba318c35f8092872b07746318093072a0eb45fe8c610d7f558462242df98b60b7c62246b9861a2c32181c6b91f450b7e04981dd18c6166c12582df028e25344a5887310fa5b746078093028e0774631824b0fb62ff44ff8bcb0706318441389e283bb024c35f83030d823084a5d84090c2226040ee46c189ae316c622841124860e0c1c28c0f07bb53bc5fe4303988a0f7462d8c610126051c1818bfd07121b0443988f1079e1b52181c3dd18b6207c63086bf01260c0c3898c210de616243618c548de7571c4ef43038f2e51aca348a1b08f2072c18146c382fa318404983dd18b6207c35f879508f21b0c06e8b0d072e54941bf8be9052a266c8df88ed2c6630841c583ce8dab58cc61043dd98c2024c6228595028e0f744a6894b12aa21cc43e88f722ca30843608bfd072a1f6cb028c0f161a06cc0f38c2e8d830e244ff46bf81261d543a48bfd18c2058c1c486bf18420f3c4788873259a311235fc75517fa1d2404984090d7e58c462d46bf98c20e240b1805524b63112127c09318c61684610824f181e103cb6e8a671b4d1ae618b83231b4e303a35acbfd15da303a349d35911a21742111c7d1009a1f4a0e7cc212c1226b41c181cf28d62ff41c2838716aa343463041cf87060d9411a8237039e072c62a869316aa1cfc8ef92150a9a49a46308c45070e088c5fe844d14ed1a4e1c5838518c224e45fe4673870653bc5fe838718c2206c52a41a3834601c439f810b01be091a22bcc631016172c2bd85b7291a59946308725080e1a4c22b80b50ce64d6a349c25b027e24aa339c0e3060e2fa232cc06f185d187621b83148bc72fe461845b3988a15ce62486a71851158e1838be08ab71524291c271105a28244cf8271105a28242914525881222ba291c12905760af423f84cf061a09c441685e3115e53d4a80840708120fec19b877d0b6a148caf98b7d0ac605e4292967d16911496b3e8093186630c4ab08bf28a472d340418e70842b093405f854a838b22bc13181c513e6004410a432da3be49ac56a42f79b464c74956421393364d1417841fd90160cb48c8419d93c2089c54a4197800206740cb867283e313946ca410f82aa084a06bc5b31d9500461598047022e043c10581fd002234c42f188290fd60c5400b80d680230ea41d8811702aa02d41c18011061600c63558c7914fa2454071855b22b2253c479893528ae307a008c117041207c40fe8315199a011cb4180a500620bdc34980111aa1043e08781550762148c02380d70b9a0e5c6b24523821e055426e854e821f082403b8047021e1b0405385250a46241c10580270a7627ba291c04704160824087802700ee1b0429180a70ae611cc0aa82c10a4a14ec15c8541148218741d48383062a4fec15986e51afe06b45de952f16f600e462c889512c616043598658821f07c408785cc8d6718d431b9016844b037c112918506091a4638a8bc5055d190630486410d211abe6b880968d0711cc0d4463d88e63e42306c70b00c1181e5ec8bed07da2f6a1d2c30f0da909261888248846312a41184053874a014a281c5031315143e0aa886c860305bc49442778c32143a030c27700c101b617a8300804f08b40364017802e009a2ffc40525850ab630382ac86d31bcc1b44135846e04d22b2c343159d11c6a3e93030fae15942a7853908e21f443168d4a8beb151c52843eb83a60faa2f9c203172d124625484908be351fc5c843198dd2348a176c81b063101b611e82ec80c7018c036456f8ade2aaa09ac22b02690f4e20783d3069517060378b0e8b1f1a9c2ce85839c22583a28bc5972b311446049851119c6337226bc3b10ef50ba62a381ee81430ba418780a108ca11cc04b8adf1af61552050c12906161b9450083110b06012c23980d901ae28b40508517011e0874a328d4924c90a6e26b829a8b0711cc0c0830b011e087433084a124ca13442fb858f0e060ba4185830f09b630c43ec92650bf6128414a846501d617c42e091ff1af6160a2f8c481184e195c5ee45c1804a36444928d47220e44bc02e93c88b1f097c8a687148b075afc04b40eb88e603aa2aacc31185630a42aa8c148acf14ec0f7455585ae2d22013c027014a2b122a5c6a7134d14de07184d99c1620e43288949237e1364163452d8d96217c43291bf12fe026414a82c70ca21bba11dc8070e4a08ea293c42f253a4652288c5a10b1e3352280c5a126a10ab62fb8601055a51ca27fd4791d2e00d477d44f38cd6307a1d1d3e31df600ec7a94019803200541d7839702fd049e38081271b821a34b5b91a70d7a144c35d8045022e51b41d18e3f098e364c5b880691641049e314812688971c04271847d03dd08be239822e888b))) (q (ReplayFast.packedGroup 6 0x167c06d8b55028e092c03c8c4d02ca318416b8c2101e2316c02a85d124b6252c1c1838910fa2ff43ed8c0f03665b740f38c632c0a2c32078cc6101b62d546228079189a0b5c6108737019a051c125816501e221c40c984e710ea31544ca953918c6102445782eb061a11a2078c0db16aa311403c8c4d05ae308461780cd0b3e092c0e9838301e222bc58683e908120fec32c8c630476303a078c0db16aa0e2c25e40cd81260334630817b012630bc06d80f1019e318c0d280db012603c40678c6306ca0334630838316aa0e145fe8139181e0fb43a5922d1282316a09cc4010646551489f857081e3036c5aa8255012630bc03c8c4d02ca06ec631880d027203c42188c5b11e224b4622859d0c5604fc0e28c0f08025ac462a84e70a1507163c484488377024c61782a118b6075c3d340f181b62d5412a80cd18c2024c03c8c4d02ca203421888f111ea24cc475813918b603c4622857b0b4e18ac62a813f0a0e548c2788c0f17fa0e6c54b413993ca30ba078c0cd18c2024c2a393ba819b01e462680db16aa04e404980cd01e106962ce8c44819b033462d882d139503c604980cd18b603c42d38407038903c604980cd18b60a846318c5501e21c9462240f18126033462d882d12ee2ff41508c63100e01e4626939b132a24dc2788c44819b03c463180cd17fa0694610882112ed069606d80f118c6033c6178b5500f231348b287a711e215fc4998c5503e24eb2066c0db16aa06946108df522ca23c443988cd132203320d2c0db01e2318c0678b5504ae30bc03c8c4d02ca2a942058c550afe0692078c0db16aa095c03c8c4d185e0594ab5859712aa23dc8b28c21080e03c45fe8389034b1a4c5338cf881e3036c5aa8c2f2ad6255447b9165184201e4626894d1266514422689491276165c12b81650fb625dc60787eb082a069462a895f26f206ec61c848101e221da0d2c079189a036c5aa8c2f2ad625344aa88f722ca30844bb87e712664eb427287a31aea311422b86b88347308403c8c4d245a073c3d3413998420b5c62240db988a00045868079189a0d9406d809319de055412f8c5b04b604e4610834d145219a41f4894d129e0e0c4999159034a318c43c85a918aa32742788c0f17fa05c40d141a581b6024c6778c5b188a04e4610834d04be05540008b0d0b260fb460782bf2716318405a94d906262ff4038903e8273036c049840701b6024c03c8c4d0486318439b8001161a33bc62d825b02aa31146cd8c6308ae37cc82d8e6d04320e0c90181c11c8d036e6228001161a01e462681d3185e196406d8c5b0272069463184571b5e07f45118c5507d22ab460740db83a630bc5378001161a077411980db00022c3461781d314de07741198659099e30e40728b7903662b1c607423398c6074c61089ad197e368a0eec1d300022c3432c8c2f049a311403c8c4d03ba31542678c3901ca120c08492770ab907761358549159906966228d9b027301e46268c5b03a630841a681cf0821036e1f4930e80fb168c5584079988a036c62d807916aa14fc03e8d310af620b40008b0d19de024c1268d9b07562b1c9878c631592303c1f493d3027e1e24b6e8c61110a2b2a03ec07916aa04e4630807d076614ca09ccc2103b204e403c8b5519de024c6318da311ea220c47688d9049e06941c1838707b9069603c8b551842076409c8cef0126318c6d188ef130e0004586824d0b4226b439287b90fbe518209cc07916aa33bc049853f04d600045868173159a1bec62a8c2f0cb215ec0da95c5181e19cc1e788f5110621940f38107027e01c40d240db81b6311409c80930b2a07741198c210f4e0e0c16f8c6129b248f45fe94a9181d0b7e03c8b550a8a5a52119c0db00f2366c5aa41dd8b2a036c03c8b550eaa1d245fe8c6129b2366c610413981b601e45aa81390af6366c61081dd0f4e1d543a494a517f904e606d807916aa04e411981dd80f22d5406d897d04be05540b98c212c86451c2ac8bfd18c20e1c33441398b96036c4d183e908160d3206dcc6301b6164c62240db98c6036c09c809300f22d542a1838326ce255447b8da31842023c8dc41398126318c03c8b552946308462283ab101601e45aa8001161a096c2ea80971292151446c8c61108a0c0c5fe40db80f22d540008b0d04b6036c1c187a718420ee41cf8c6117fa211462240db80f22d540aa8001161a096c0b99203188a01c4a55894f22b2042c06f8cd080f301e462d82df18c20e7461083a900f2316c16f8c61256625248df839d18420eb4586825703ba4f3c6318139188a036c6f98bfd0e661f8c0be837f2a4a0a5435f413980f2316c16f8c61073a30840ee93cf2566253c8ac8949237e0eb4586818107122ff42038fa32a4a2fa407182ff29d630e405a84592c3e04e4622845713e50bfe17f8df0875b0eb425ec30d1841075e2c88c44819b0e2c0b180cd1226075c9d188551aa90eb603c8c5b05be0e7463043958586522a16fc6770e9201e462d82df0fce206c4138c6318420d3433483e907da0e0c1c286b485bf01e462d81dd2ce60e0c334817bacca308203cc17b00f21d2416f83b719010b7e33b807982f6077429d882d09ba2c3462282a118c631841ca8725100e094c16f8389075201e21cac97717f90b7e1c4890c82f7308412a81dd0542318c622817b07da303c16f8c610716) (q (ReplayFast.packedGroup 6 0x37608b8261003a13748f785ad09a61504578405189ba0c4429e401d803a03c4308800109ba0374086801d0222046c13f8bd11e2e206c3b78479034a1d141f484030e620a0c1a58309052603b434e80510312045c29f84dd00020c4406681c5200e46ac94b945517b503b600e80dd0ede3c5c40d8479034a100c08d81110e8a1cc4086800104fe0a0c1a5827d0c220a4c5e396730612233c1f4873305da1a6c2bd88030902000426e853f09a603b45d891ab1535115e18880cc81db0c44066800109ba2f442e78949252e171c076881512b2300c40a8bd1252e155c2e78949122e2e6c0d98c4f0a96004c1e38bdb2582305a141c1191b3d09fe40d80cf081a03c43b7822281e31fc42a8401d90361dd406e86b10eda000415e86650cda007426f855f050603c41a5410d821a1dd413f80dd003a1ac2086c0091e2e09fc40d80dd0232000408d82390612154400e82b10c86115c29487150e8a043222bc40d1bcd064626986a7061a137422b91cb03aa309461e942904ae0c241c286c9129a2524303954b10e646fc6f8878b0321155ea2a92bb18e114fe23a8473025214fc2ab82390fb1155e23a811908e6119407f85571dbe44cc884805d1e3d155e08c84730a7e15642ab8ee28ab311cc232853f01fe213c88685578eca155a29fc47308ea134c094853f0aaf08e404b454b9692024c6448cb318de5864657453f89ba04641c1877d08c20c2414a830d18462fac62e8a4d187514f6066845724cd14ce2e48657040d076640b81d9184513ce30584f28a2b082400888ae8a23055406744eb8c2e20dc2754243861a090a285c72527d1135e17d82ae897b082428a4133826651fc642412d8d0204b2215c42b11e2264448944b98eba1d8c3b28a88846702541198846890702549a18d8888d31c0c25c4457a3961a9c94b8c248897025c224d0f10eca43d20eac001115a2d22045d529200e34e40c4804509c254a48038189008a11ac69c868d03aa112438086bd0896022c25b8576889754a48038189008a1c046ec851308961af4aa98c6b08ae12dca5884e30f2a17d222bd529200e0624022846b1a721a340ea84490aed112e004952888930464a9490070d1a112c23e84d1008a1aea21fc43f26e5091630d82450bda1cb2213c705105d0fb627e834687bb0edc23d8bd4879f1b2c5464235846a08dc7b443b3974a025a1d6cd93145a05fc2e643ab845222f404c41fd8b921b2c98d939d176a07f21cfc5850a210e6e558870c8733096412e8b0a870f25d48b643658d9246d495743138c463d4a181c3950a9d0c069848556857f1b2c40786ee84870afc621830300f2090c180809305ae158c40a8b4d0832038c61f8a3b147220e46fb81b3180e0fec39e43038ac60c0457a82bf165e01e41818c2886032c14121831306010d368a791bc862701e465c83fd081620545a682530eb20c1c16b8be108321b2c07194551c1620e430b8c49180e30fc4a4894f0f1246fc4ac915913361d0c3c5810a8603310c15fc78d189201e440482bf0f1a30a42b98547099e295c61a8c410b1625fc9d342bf80f2090c5a6809326320fec3c68c490496301c61480830a95090e180853100f2090c1f48313057e183c5828c49180e310c3c4825b0a2e30a2189c09306030c046cd8c4886070d8c582430180f20c1c5f08b05263e30a217fc5a318510bae39c838917990b7e1cb936e85af19dc1db8f9a84cf484436f424f801211a2124c39903dd07860f08b0e84771b6c57090da803b1e4c3c8801c810b055412f83011552021421342338d4e16ac16840b182aa3c6a054c0a901621332117cb4715c627245a541fd96922d4ca2c8b4083e31d7c3198d5a83cf09545e9945683bb042c8ac888a83af32d460c41d197ea32c461d41cf8d9220549b141c5861a499a0ddc1b30f12347209dc47d2269023630f95fc80ab372c84140278a821df2004c23904920c4435e823900a2137428981bb004e206c3bc88e52ce6122c4d183e900121a347a5830d0276071402a81cf1761015618886bd103606ec046800128fe01520e7c23900a20c441178ab8838b0c4435e81bb0472009c028881b0ef210344d1413b86221af42898009061a06ec11c80270916014440d96730d1a3d2c3bc89a307d213741a1812901df2ae45d84055861214a2004c3111bb206ec35e823901de009c57386270c52014440d877913460fa43cf848b2ce6239426e85130002134c6af8f2128b60154201811102362e241a5947f2ade00240e8892680ab00040f293cf022e401c5498ce0804f0c4435e830d0a2613742698149038a08e40d28309061a014426e80010a9e015413080270222091c09d895a80ab0c441178055000208e434e809301da099c849931b131e488a0e2c23906221af4186805109ba00042a783e915e61d542908ba50af208bc54941bb858611ec12441a593460144a3e41a380022e92078c40d2d15036e2a184fc80f3015406d8b5500f230841d880f11282151c3a5935f012d033626e80f080f31ae403c8c4d01b62d540b280cd188a051c125805501e21e346318c2f0b3e4c641fd8c0f2dba06cc20a887b10ee03942678c3881e330bc0668c450b3e074c62d81a3061a03c20bdd1bb2db903c662d8c2f019a31142cf80db16aa051c12581d3161a19642e7894b129e21f48ac91ad03cd015661780cd188a) (ReplayFast.packedGroup 6 0x192e000864a85b3006c16c46c18002298a35fc00118d5191e00d86468b7f00042df46bb80022eea1e5c01b0795020e00080828d73006c7cf423f800208fa35ac0010dad1aae00d928081ab000406a46a580362ee234bc0012aa51a4e00d89f687d700041f5468b800224022f9c0010be50fd600083f48ceb006c934467380361a2a336c00121cd1176000845c83e700040f9429f80020a7a1dfc001077d13b600084ec89930004264466780021aaa332c0011a01198e0008b188cb3000470145f1800217c2321c00119c918fe00d86668c67006ca3940c180020302313c0012701188e00d8b8e81f3006c07c4439803610e229ac01b0a69132e00d84ca8c2700043a64611800219d2307c0011a891466000851887cf006c1f3460b800228b2303c01b0e3117fe0008d2e8beb00046ef45e3800231e22ecc0010bb1174600d874e820b000408245cd80025a022e3c01b150516ae00d8a808b2f006c53f45918036298207ec00101f90c56000831484e70004139458b800226f22c3c001160916160008b108b070004585457780022b8a2b9c00115fd15c60008b0e8ac7000457d455d80022bf22acc01b0c25155e0008af88a970004581454580022caa29fc001166114f60008b1e8a23000458a44e380022c9a26fc001161113760008b0689a7000457b44bb8002138a243c001160111860008b288037000400d445792e24ef220fc1470c550dd61fe913f1119007600e8c28821b105408643119cde12ac84f43019d7a11cc75f40d9ad1203641c1830b000a0c3c05a83af05420c4401840d98536036425083111b261c042ff881d0616083c002830f041602d4268869706021014591883b03790c061508311019e00c206cc3110616001418780d905420c0418880b507060ebc018430186221c042c3870301b21d4c18783010faa0c2c3ca91a9016a00b41638375052a107c8468b0117ba1f7460a441f81b20dd4222441d81b2035a202c171005a2c6a1f8c59317c10dde4138545138d0dd61c180cf0a22483a1acc4050fad0d260b1862a86532edc1a74325856205d453c430da8464752184c15510f10b6e2398fc28423133c10842d380221dc214dc2c100590a0e0a38be080131c04127800913460d9c060427fa17611cc862427d937e2522062c0c5040d028e60f8c23108a3062016c0a3105600b404781fd89b6317460f8813062201c498d84d103f900b6051882b062200b413e867504b909f618880a3005a1b94415832502aa097c3348d031a5d00b623e84d1005a028c4158071012e033c1038d0b0189098612d93272379097623e8096814720ac26d807106ee19c4268847d294e1d2c0168311012e0c2c051409d84d20272051c6ab1bbe4cf48d580a32059091e26d86e500e20c2c187829a847315b4a27865683fb307c58589d5186d07960088197832e55c20efc0bf264107563c48aca826f106409b41c594f20cec3b441a585260ceca3941a394f20cdc3b4419181c626a468e88bf06b2266a0c4c1df0a12198c4a9415b850e36d401e8f2e82932dec5de94930bc9046e1859430823328dc92541178a9e025a046c621011904460af8161108104360d9822881ff1ce44ae40f19f064434283910481db121c4d840dda6de13f49b291f8819b1c949c44077a49e4cb2028c2d3083900761ba8b4880030144186853f00120074328867706120b0c15b82bd035a000429f811901fe3ae47fe87ad1f69000626e8001062203340fe8092803b01dc159801d06120c3426e800101ba4f84028801d052a134c26e800106220334049931b0b92081c2cc8a4313b9037603b82b301e101de08c84610612045c18682b9003a01dc06e81a301d9037615c801d09ba0004643407785720074148827d0612045c186853f00ee002499184d300a2137408c800108fe03740d18cc726de05d416d892102b6043466193e0821b0004269853f02360444186856b1a2a180c1a440dd8572025a00ec077003a1df203bc30d00ed034e39989be80ef137402880dd250e01dc0008bd1183e0c2406940dd80a201dc22b80dd000213745e8810d029230cc2cc927b0d960c245f6414980a2000426e8bd100ee115c06e810d266a49ec3658309173d0436049859b07e2160a06ec00109ba2f445d5927b0d960ca203bc311019a0144049807701ba1a9ca8c40dd83aa0144049807700023094619839d0b324e4c4db87a707620fa4337933d23060ac49f6407789ba0c449d24051847201dc00080f103ca0754078800103ca0c3403b8117062205240c484dd11c6069406e80cd000203c40f283110b6613749d2830d00a2395c2c88159027e09840a4875902221a9408681c1048e05740c841a5800203c40f28077061a2f540a4c4dd0622178c1c580cd240e05220c4c07707d20c3400080f103ca014203bc311061201dc0c482570976033203bc30903120c3426e8c1f061a000407881e509ba095406983e9034a01dc98d81392355034e26e8311019a034c5f341a5a506317a0c4c117061a000407881e504c213740008311019a2d1c5a9830904ba2d0436580d324f60fa4add928e821b0c44066800103ca13740ea810d083e4f849c986a7199d043699e86a7265d03c61868117061203b618880cd0a7e13740008915256e0024269938f229212040768c1f186e280c4f340ed84ae19a4a21863f182d))))) (q (q (q (ReplayFast.packedGroup 6 0x10145a44069855e2b7c90f815504be0da41eb92c6805b1d4c381946d005a0b1c1858701083a11cc354870509a2182c6a987530d2a026c8d7835b0aa6011c304806906e610dc1a2441d88fe147c20e4105820a570c333417989862b04249846d08d64934447817887571ebc1d54509812e11cc75c43ab8a120eaa2f9c48f1d8916ce40b93aa8b4f1684619459f8b4e2ab22a8c0a100cd0b4636580e30832096ca21907128aa382c115894912aa01cc03a91bf23b6266c340809505a20c769d481b113d90b4650b88772906044445341b181c606c2109c05b05a106c60d981b104250b463408095006a01ec259884d10a2465c44885bb063a0b42241c595185110be160847e885b3814a2187e30dc50b8e06f907084e71cdc28e8227045502de2cd92611296261c43e894911b22554405841520be369c0d981eb0f12461c05b87b90e1620f4112827310ed07b6049859f047e0e0c0a382e300f207b497e842883db024c2cf85730c2607b4440915903be134460b42e38126167c11f838305c615cc30981ed10fe2204439915926764b32171c093028e167c1c18817085909ce070848281b301e494f88f510ca020c08340538bbe1034204854d0a820fa402980d90ce2134423e847324ce2ec43078b730012596c78b80d90bbe102420682730806206c1d8855105c60c2c99184a10e8e1d141b48715119e16cc46192da80a7177c2068093080610242a6800907d2014c1d883cb0af62ec403c86670be6173c40a894b12aa21f447b842f168e300c0a392388be7307c5a991ab2c29177e1d885668b8b061c78e45c18e7a498a121c30f048516ce38086d08adf0aec5b045079b9240e20efc24d03bd07561f781d483b31b940ec41e78716079a24cc5070931159e17489428773093cb1442038a86080a1bbc3b906ed151612783de84930924004453d8e02192a294d501001114862899674827704ec77743598a260d6211dc18104750096012800885d30ba400445138542002227fc567001111c6004847089df353c1a744eb8d6214a226ac3e9140d0b661f482d889331884a8144378be651b2212c8d501250efe0aa86b88757187c92f883f254d0da655586c317010d6e3828d3283df07bc00440ff882e03fa17dc41906b60d741d5426d84a209342c1422ba0de53aa0ffcfd121ee4fa4869417fa58e025a082c105126205fc27741f398be30345a9880919a505261218c18824f13f4af740c1833e10dc0ff8272809b0c4c77b40458e02144a012c24f2a010026022847d008a11ec5d4812705f61fc43f487010a26011412780c10a821e7c004831503e601343e991fb0b5e08ac0a480250d1a2b64aee8dd0829313f48ff81bc809b1c0424c40098e02144c18380090c5210941df80fb097500261838ba9049e03043cf812705f61fc43f487010a260fd41638a1f054a00243e9940d1ba10026022812717520bec3f480c10a9a00242398541049e1e7c02682730ade0fa43e68bb117520024022847301821d642a6824f0f3e088c9dc8cd709fe1a745de8b7b1ab60524318898f2355088e0458a93185101363f887e9049e033c026808b044630a42e28e5881831c040608ba9024e0bec1b48499060e1c0421286290fd209b21b4c24f0e02192c060804508e62ea409382fb1bb2144c24c82c7052a0c1c151845f0eae2e942908a931a490bee380824f1a2e2c84060412797520da438086892bba093c47280c1058e102435f400997521c04127946d279e0c5426a800906d21afc1634009975251b427582b705f61a3409391a90b52002217dc7011752093ca3693cf062a13ac17d866d008913ae5d48701049e51b49e7831509aa138402244d58c16354c3808629056229e436e8016808b1c0435e8701049e2e340228bd501821f24204826d8e02376433986f50a2612ec18a826d01f64e0c22c8b8289a73d9c78c449fa14a55b4895449988120c52234c5c1186110d616d8fc088674acc4a688cd10220e240b1945d14ce4f0a189c62f08b5089620c80e3110d080e13483b5011e46da0fbc3af012d066e69392fb09d505fe12c84d28193355c1894019a8da103400c82250a7651b467782b9049e11cc161862d033619746a9860b0866080c06487f90fe6190c67886df16e21ffc0bf836d0e39032611284cf0032177c29d946d049e0b0c15c84731b7a066c32e82b31aa607dc107801103a6005c5c0849f115230a406484d506622efa112c019033610d40cd865d086651b4107820308d612ec35a84c901f613342b784988033066c32e82b305860b04219946d041e004405a846908fe113479385b3044a12ec26480fb08b21cac00c8b70844b01e41f48383099e4ed440287eb0802089429e963f0a8908968d98cf3194e32ec3c4930713864dfc112446983361974159843328da083c02584630e56005c26487eb276a12ea0cdc4db08d20014185843328da02d41c184d10be6066c01844698daa0b0423446d5875e10cca36820f08e620a4002830b016a0e0c018441d805e44c2000c0011ac10b4e000841c834b0004169401b803606921ccc001073104ce00d813283c300040f043ad80020eb211ac01b046908be000822e8477000411d42498002092209cc01b02711876000861c8cbb000432e4031800200c22e0c0010b8113be00084ee8d870004a79464980361922136c00104d9) (ReplayFast.packedGroup 6 0x9be002862684c300143cd4247800a2fe211cc0050629087e0028c6c83fb001453941ed800a29c20efc00519d106c600294950992588c2764179800a125425d416d800a13149ca85a50975050e13a86350c2e349c3f68d35112504e6071825307250496353811f80de161208dc00500f230b45ee848714560b445a440fd8c263052061c005097502f62c8837881630ba429e40aba4aa30c2018c031062242b2050c0e10215027e1df944a80d714bc958858080d302ac07e405f9dea2af47c840318af60c4473784a7214100ae029877c804350bc7a4400589a20c2c18784db000a305c5ed8573183e305412d8021168e01a44a789c518310086187800509b6307c268830b004200ac1d784a0805715cc12d8c1517b6305c14a85c30cae37c461188bd102225444329263094e54f2002c02109b6134418587530df21c1401880050cd20e0c25082950056055458d840502da13ba015c3990126017c2ab854b1be222ec015405f81260e640159159117654f40378c271be22f72002c0310302136c1cc8413004213441858753000a1c0461b8583148e2f9c5258c2d01ca017c03588f511da219448f91bf03be4c848de930125a237c404980bd017212a402d8d971002143c12f815501623f54259884d18ba40fc31e8c991896047c42c405f89b630b41858be70b06134461b8021061e0e0c25082951be222f443281df0126143c20294ca8063136c1cc84d106160c3c018809300be30dc2c18be7185a01a4479806b019e4c6c8d58c5f0272270c606406b873210c4a2b8429101a31741f485df18bd01a63728753000a1c048ac891d264246f498092d109521fb4035405f8062024c01084d1061654fc45d891d00be155c2a58df1052a12841c18487260212046dc84df29fa27942c2405faa7e4564268830b2a7a206426d839900421344185830f00be02f4334838309420a5403484a9094e498c4a491bf013e17246f88206813f1b943a980050e021d642f28967113a0a34035c8a11fa901a6010838309420a54268830b0e0a0c3c381853301420e146f48d6f19b5017e01880210dca13441858005184e2f745a486cf073a17944b2885d00be09841778383052a128202fc0351bd25064980403189b60e64268830b061e1c0c018805f00d201ac01591592a7a02fc9f08053008101ae0e98c37148e2f9c5258c2d0b7e2d4c36781df00ea217c8df89171be24bfc98092d1043e1a1c04f81b11a5901a60e9806917ce317c2df9287146501a60e98819243630cc5f6806f19fe19949ad405f83a6136c1cc84d1061640b48ac88f31b4600ac18584d1205a217c8df86e528da008426d8753000a1c0c3808c3717ce30b42df856d1be2350c745848512d65122015c94f1032498c2cc84828043136c268830f0e0601c4047847d0536024c010802b0063160c2438577136e486c1ce83e90b0a177c2b8402b8e060c3c26884db00e2023c23e829b0126008433382c1061640b48ac894f0efa199c9f081fd10325482010cc170ae6307c60a80e5005620440208c22801f024c0f68333182900160108383001e02d4187830b09b600141d78030801f003c0108383061e136c9c7400f8e06003c26887030e02017c356806880bf1c0c02f846508d643c202fc7010e06017c255806b07b23dda035c70300be030c21e84db095601ac23e84731d9a411402e8753012a1a0413c80350e06387401083830e0236f47e988ab24be2f0408181011126226c41893a902220c3c55d81432c15030e01b90d480d71c0c02f802f00420e0c21e842f08ee0ae4019911f1cba3f8c76f904b2bd609d401c925f00ba1a0404a8893113622ac5e08831275204440818101024a2aea02fc7030e02413c03487030e02017c0338f7680bf1c0c02f809503a61344380857b131244c426d802107061c0c380847d08e611ac775911300d60acc15c830f0df20d6c8148fef1b7a1dbc399898314fa1914a718c1e80d700d406194c710b5017e02f84db185a024c0108383061e30542088c2880bf017c381870100d300bc354806788e644c202fc30b09a2120426d870300be003c049826d017e16fc2ab854b10321664abc930080bf017c187861280bf1c0c007402d895644aa010c0210e0601ac006802d09a211cc033870300d212a4187805f09420a54185877d0a66025a050cb4b0cae2d02033c7030e0244c2016c4d100be1284034806728da00b4058924a80cf008403487030e020034268829500ce01bc239826f08d21abc254830b0aae195c2a5406780be0554341402189a2017c03487030e02019c14a8179061e01ac7bb90950d52008426d857b090210142878fab03a2532c1f48657061648b45ed406b80d201ac016402182f20c3c02f806709a201a438187011eee425435484db0af615ac4c486f909021ab4333875306161c141ad80a1023613ac3a28021157e176c100834a82f3017c033829509a201a438187010d5212040bc806f0a9601bc32b830b0aad05e6a3687031e5d046e103931b174a173c15189492b7a1722050c0670e0611fc0bc811a80bf1c0c23b805e80d3091c3a9806901421c0c15782391e5d0abe381870121f908e61878c150616136c26880a10e061b947e9919917ba309c24383990cfe08e2034c55106160c3c305946d01421c0c00287050df230c484a8c1509a2028438180690716)) (q (ReplayFast.packedGroup 6 0x8241a3414b860e2d7a0a0c259086223c44c8893310e6059495a9663097e079c9d6866b00ba01d4329845510d63d5205bc0b7028227c20a2d2611296261c43e894911b2096c40a878903d6417cb6e91871b4e0fbc89e91e50176048c6c4831b116622c4437897302961cb40a68d76816f49844a5887d04b602dc0a296dc829b1ce420b92611296261c4a68991119a21cc4a48815071251746e994f105d64f6c385812300ea1954a4488a7114a21bc4b988c7029a1cbc190831920bd05fe2e98949237e25444aa86cb24f64a2440a8d3d1112476c4cd803504660f041e1822508a206440c3875f0722234ca41416d8ca61b1ca66412b867635aa06cc7890366105406c835d06ae08a4aa740d98f1210544d4808911c20d546d340d59336016c04a80350639022e12e8508811309340dd4045882e1d0caa04031876e4f942eb8bd4801f02c440f80310112003c06a833f0fa21e4c02285a50116177c2eb833502da0a84ab78a7b0af658c417d809305c203641f5812a81b30a840188089001e035419f85df0b4a15ec2eb816d2c620bec53d84cf07b23c8a06ac3af0113003c01885dd0542022423b812908ea013c26780d517320f842f840d58062003c04492650bf617dc094847708ea0b1c3bb85d70bba207c43480d5236e1a443e2875705fa11e2044c0310bae16942ee881f01b226cc02287c502fe170c4348661002a133c0478ab709361904044417f81b200c42d2800f054255bc267849c808b02c402240d98a4a02c400780310bae0a8406c956f0b8621a453d967d2d7e42420bbcba10fa103660b685250162003c01885d70b4a17742bd85cd01b259f41e7416d8162100c25840d9802a19d206ac0b10062175c40f8477025212c43e8832d174102c60588030811748343c887d080ab522402d8a52801f015412782a1006216942eb80d9001e06f4258958d190613d402a824f0542207c01885dd0b4a175c04580d9001e06f4258958d260603541d48c8323ba0fac049400f8af60fa4204840307620ebc17d823f0706024c0078b47073615da06cc05502da0e5c1d8840301b10356a2680d506da20ea0b6c055072e015412784b10bbe03660188c290b4a15ec267805e811701541d482a10062169402a808b0bae05b412784b11852093ca36960701b23e620b6cc290032093cb3e80d9936606c2045c0550572093c01885d70b4a22a48798fcf2b1a06f400c84090746541c449916105820b0c159808384723b248788e392015015601885d70bba207c292808b00aa069c55181a915920aec16283b9069e0d2c0d5877d080620ec61492c728e205b48a44055903e00c42ee85d70a4a022c2d282a101b205dc4548083037a0d3c19182bb2c0e01545a64177ab1a3e8c3ff8a0509f1036640f80310bba175c292808b0b4a03644548097174a1dec2b084f881b300c42eb85250106177c0bf4083806214942eb82a107d251c40418b4d1ce23cc4162877d09a62f2429f80d91981022e23b812908ea0d3c1a58403058e0c2c1ad83111711022601885d7103e086ca5b405f80f22fdc61a8c47180e08846204045806205b4a3e8452806300c43eb8249006300c4150946d00be11cc3e1824f0d3a207c26782e9242613fc0228f21074a088c11f809300f21554103861103b21b2407291c680bf07bc018c031056600c440f82a10a8a0ae419f92210f9e343c3c882c3099e51b4656808908e611940bb8717083630a40418b7f00be3cf477e85031e8102263e787931a1e18b45b986470c9230a4235841a8063485c018834901160224018881f05421024201946d07962e949b792211a1e101461489a123da0cca045c0890062102419c922106f60f2c5d240898062207c150808928da022c1a4c47508ee17a2044cc29003a116c1b7834301122a4a018c81f05420a5420984cf24260f2c204840328da08fc5d2922107be2ccc0188c2901262d2400e83cf06921a3c2c48c8a883b3ed4400908a8827102418844058f9e1c5c55c43f5a8ae576c0ef43d98126020c037861309be152c2bb855d1b6e051c95f923a879f0a8443382fb98520bec5a44349982a077c40b8c291692051c56f8349191d0bee0498147182a58844ef81df09c632a42d941918d96038c20c82fb03210d663658a44865f0aec23e81c108ee3f3a0e0c25d08fa070423b8448838311f423b90f12b3e5734b2941bf86263e3a04dc3591b4a0a840df80c3051a026c0238adb120506fe2068da504720d6415085130bbe0f3c0e081bf088e0cbc06185a913660a34a689383052a0ac411b813f12050cbe1e785df04720a8410c9141027e0c149c18295046f199c4888a7c838305b466441bf838236940df823704720d64986829b060a4e0c15882af2296182419783d886b334fc1ac91ec87b310343558344879f0e0c04280ce851f468414740578132266c02b403f8f5e00fc26085ef19550e767ca8fef227612648934393920e030a1c5c70911d1020608688bc803f369cb6e83171625005600a801f0102165a1bcc2e50471084e109809882931b241e74005800a052206cc00501b10926002824886e7001430e4079800a01e21b4c0050a4d01fe002807e86b7001435f4333800a1aea18ac00516cd0c460028696861f0014345430b800a0fd2177c0050cd90abe002845c853f001414f429b800a13b2146c0050991) (q (ReplayFast.packedGroup 6 0x1d943f083f10c990336203825b02761f6c5ec878921c62f8203bc0930472054c5f5859b04b6202c03c8a1324c205b44a4894b12a223644c3817d17b20fec3ed8bd70e722f843929227019a01dc37387ab01fd033603c80cd17ca52b45a182032d3d05f62cd880b0f120fbc51191871bb6369c3dc872321d9054e0a9817d1682284c5078bd907de02da0bec1ed03fa1b3410f415387f61f6c19e413b86662d0207cc55704b6094c1268be70a622d02054c13b1e9e3fcc8289129141640aa034c20102b2054c0aa81a105de58c46d28cb90876153c3f5806908b203e419084cc80d3055417796311972153c03482b105be00041838da5027e029c0548349188502a6053800100f2096c4f586a71a11029e6008b5918be10cc632406983420804177843b0fd61f9cb1881551972153c00483071b4a07d40ac815308fa04fc1638abf0d5602a4a77943702fa549c4828b8b01f201a423980a681530a5400094310e2a180c6e89657059202a4692832306820d265a98c5d14b22fea1a0c07904e60cf65a08beb066710cc5eb432380f22fb462f866509b10bbe0fa820102b205540d0847d027e08e42d5820905de0b1c14a8abf06221a4c2a0823685df068411c82b1003616ac5c5815d041201e40aa813f05de0bfc95b854103b20902177c1a104720ac400d815302aa0cec10485ab03ea05645d288e509162b141f191ed05dd099e4e08c188343175c1d881a1075215ec09f826684c309849398d0b1995099e03c81d904cd0c862db85ad092e188a029c0531f464dbc19d831d865211c218dcaef21b10c36284841d21290bfe03c92b7273213ca08dca2f0235001665a800485f71bbc37586c506190bde677800f158e304403c857118ca024c176c2151861085e62e825b0ae1083e6328c2305ee315a104c5470a7615242eb84730412033c03c83e9099e003c5d4820f060e072435382171832488cb1f8c34839301e42c28c2518ca072461e421780f2167435390f8841f0c1c2aa42098a9214ec2a380dd0bc2175c23984cf001e2ea4183800f0aaa2684aa186ad09aa126c97a849d0c0217e410b82d882830c445d240dda8da074c2a383070a76152406e8c2900f207640678c192446311c61f85870392050206ed46d01ba11cc29d85491aa60824b5884fb115108260f283ad06820a8c27040dd860e51b42a4854708e60bb410782091572006472c8ba5064e0a8c06e42ed87d202d42a3853b0a9251b40e980792446311c61f8c19169a161c0ec963d02810bae071907085c3461c55a8a230e4222d203ec8090d4e168c03e42ada3a6411205bc1b31012166c05b42a188e63b82139c5751071099e1c192b70482058c1cb8dfc847f419c86c40d1801e014c0bc800f01a201e40ec8093256e178c11f826717f6310c60f8163083d099e03c88391462253460c8bf110e62732120c62b2786307a11fc2b1001e4dbc08b40d1801e03445d2417988e605e211bcba5046d05e6270835b062211f423d830b28da003c177817900022e949f0806f1e2905e623d800f00120bb41b381790c5a171a11ec23905ca51dca44423387f658c2117c3ff0bbd088e2d082fe844309341258576843752b45a1969e8417534406141eb801e030a0f3c5d10c9d07161d780ce80b312cc02c805d0a3906c601a8054803705d400d80f3038906ae09491e881f71b8407d93ca8347175c56d8392817b0ab405e83270051029625583aa814305d40d180f30c65027ea4480a11ab9012602480a5013d014602882d50b8d06460a58ab28167005c8b14047808e2e22058c0b30ce901b611c83fb00d9029e34d862d0ab101ae203946c80cb00240588ba8808f019426b4011a8da011c1318011080e328428a91fb0fce1fac183806b047a1462035c04722c60024105815500220d04053806b2562327c177911d088209bc120811a82970fec1d4946d038622343f383e514da51b40e1888d0fce0f941a780470e55033e5a4802180f2033c010814b0321069e20485de80fb01f44bf89a5253506465a98b4700622d5a0a5c1910aee052c00781a68297033c5a94021819e00840078b528043052c01081910aee069e04992df16b1052e06786a716a6003c5ac4021901e15dc0c880cf0356008459d833d034d0086007880f0aee06440108b3f067a052a010cb4d001e2ea42bb819100de51b401041ab832215dc0678b3716d2003c5b5926f00fa26943de8b4c8043167401041a7860e2d720c8c0cf0aee2d4c0078ba916b21a9c0c88b570062209411c8b4703f62d342ce858f07d24a3c1d88e7b0ef6099c5a7859f170e2d4427391250bae44820c8c1a70eb2033c5a9800f16b21a9c2bb9631168e07ec0d5928f032216f42678b4a83230e0c0c88ba48357133c11741a7819e2d4c0078b590aee0fa42038b4703f6163c5a640cf835615dc12d80cf16b24a9435380770cbe389436386c5060e2d645a389e50eca18644eb89db169a1c849e640cf834e033c0d88b470bfa2d320d8c307035715dc4eb89db034e096c40a8b410d96197c5ac823908162a945a8857f109217045a241a78aee01bc0d586a716b2024c1b1859913ba2d044a5890f034e177c1f4929708122d1a0d5c57700de024c2cc89dd1296243c25a41a796ae069c24084ae834f172c2bb806f0186096c483844d08b209cc5a7419186224fb20a6c0110682) (ReplayFast.packedGroup 6 0x194021815d08f60a140d6804301920a2c44d885302d205c4235817302a6047409e4173850a06b4145889512c6226c429889322fa425c84c8f1521164254254843d02860e2c4274171850a010c0648169185211ac0b8811d8a7604720b8c285008603240d6828b1136214c061813d096e422c51a9094827b0a1402180c902e204f45678f7d02ce3dca09ec28508ce063411f90d521ae43640c4813d0e361d940ff8947092243320b8cef308ce3c920a9c89912e6226c42981531efa119c86a4169808614247688ecd02ce11ac761415d83520574ad380ce82bb010c764403f9e6600fc79641539a322b3c18982448087023c0214145a7c201bc000404382a60b040a2804302ba0c1c13888af080e133c2f8415d82ba033c16080710116054c0078161899e264c03c8611040e07240ec81fb0d4e0d320aec2c10eee054e23b82b5058a11f423780c3096e00241428dbd0512242ca1d4145858205120a5cf6126923e120a2c2c5038104ee129810a81131cdc0b28088823b0d2c27e88a8818b01e40ec8611018a4c6a087c00119b20bac03c410b8832038c0ee4107a1fa0ab479740f98ebe26fa074c0e30d96106440483ef01f2042c42f8861237e23644df8877130e0bcc0b080e881f30fbc07186cb0832202403980e1117a237c4d2845105e603a689e83cc81c3220c11481832db903360d480cc81ab3bf462c889322c2522478340cd9ce2033a05bc307000d02ae2c18d9b183e177c62e8079052a02ac11c831117f6532c4e788f1119a57641b5831702ba0acc15a82f516363d7cae740ab852a160c6cd8c1f04b2177c62e807900120da447888cd04720c4415982f505ca2feca6582b120620dac8438fb323a6089c962409d807608e203fc587183233ac61a40778ae6160c2ff84110b0d01661cc8a3118be31745fd8c430e4a3ec201dc0351b36033a01ac0cf0b8601e4010803b006a317c03b8059012501de0aa819080b331741018c4b0e6e202400386cb0406312c003841907f6310c10d954118a500d601d800700b20ef4003807701c6096c41c822b04e641c4a2a89490d0247ac01a91bf11660264429945280ef052c10183b507f6161c26e80850436024c6d784de80b30ef452d8a5f0b0a038c12d811d1c1608ac139945507fa185c34091eb00de2f0a01dc0070d96080c010841900fe205401d8c1318a2296c6328a5f0b0a1cdc071825b107208ac139907112920b2c01a895900b20f240b488768077001c010807f102a1b2c1018419007628746048a210aba304441c80e304b608ac39b89490cbe51544ac87a900ed00ee003809d011e080c1da803b012648bc3c488150d9602ac12d82170ac6414c07f40ab9636057440a86cb0cbe4bb44a48955237e26fc05580e3045609cc444822504f20b3451780d48157198c2b8403b8f122054047825107de145c0d983ef0b36094420c9367250a25244a5895511b221f46d392eb03d204fc091803b1b9e057443b822501d2162c689409d811e0ed41348171207e2c6c09f80930a5e4d9c128817a80ff1b2c0478203076a01fc0b88b1b012614bc6218c5f18ba30346258725101220d203fc203181a317c2c18bfb01c61e2440486cb083231745238a4b1896326407f8281126e23ac48f88bb12f602648ed8a0d18860a6414b82cd0e4a28543a089bb05965abc32a84e925f22a4203bc0e30d964984a6188891292185c32991bf11b2084c8ed402180ee00842a48271076a080c434808f115e08742ad807f061e418ca6b869080ff01fc1da88af07d215240478271002a0874003882d099e1994909857b19de51b404980790062194417b80b1101e0afc240897f06ca2ac42a5407f80fe22bc0188233013901de018800f000e10645a48cef099e024c33280791866121c61880ab040621a43658c2b17e61cdc0b5808904663012003c007047208cc05b4007847203e4066823917ce01dc0038cb901260b5c5f0821b17c636bc5f24077819a08e403b822f17d901de5f3807701c103e61fd80b681c3038463d40cd847202de5ec80b7020e2d04066803106ee0e9c5f18bd717ce01e407c8bed1426155c08796650125043e3c4880b0e8605ac20a8ddb0b364d9c351814512920b844ac86390a3903365ec80b71682041c0668be700f22fb42ab8cef012608545ee41079b362d0205bc0b717da041c0078be6820f038405b81a717d902de08380b717ce599400340b781262f64083807917ce0fbc5098a0f016e155a083c07902a62f844048bd919a620b41d4927f012503865f5823900ef01dc066c00717d901de6cd80cf0aae01dc6d284091b362044049807902761f6c5ec841503662f8441c894b10fa1654ae9819d0202171203dcd9b13b101de1d4840923f608b46d28d9b1042024c2ab809704b6172c03c813b085a0f6c32880770506116a03bc25d06760c7416340078aae2fac11c8077019a01e41da818104b6202c0be8153107253e495d894d1296253c3f08933130e45644bd86eb021e02d4a75810701c201c4003807b163621340b9917d17ae2f8ca438740821f021408783e90f7505f60aa81710c4a01c41718cd0819b01dc5a083a90b960024066809702fa11cc84b417d80f2054e3538bdc819b01e49598949080e202c06681530f6204ec3b387db0dce1d7c4df8bd882a74acc4a7897b1296261c40586eb0dda)))) (q (q (ReplayFast.packedGroup 6 0x30545a48255085227444798aaf03be1e844bd8b1d22d902c623a8f8e814711d4025907880ff11cc23a824f067e010c1428e7d18b2224c8b083e905660ea41c1807f182a408c8fb842b2b9901fe1d4833f08ea093c02182851cfa316444991611182028c1f483af076201fc7178c1516920de4a4482e7186101fe23a824f18b2224c460833f07d20ebc1d48383182a2d2412a842911e221cc03f40a980d63c1a051c47308ea093c19f8043050a39f462c889322c20acc1d4804b00d63fea03fcacf1aaa1c2c0b1815f063d01ae1bc948880bf40cc6c4909680970364035828500be012c03f80a9047202c41598397014609943958d530c1639fc56280f70bf61fcc21040a380d6036402f8285015208e405882b301460e0c1d883af072e02ce33380590001028e9a0804b260602ca02cc079014601645f840b1850a01ac06c805f00fe02a4239847500860b1cae18041023902a61d48011069d01fea36805f81b201ac23a8043050a02c41c1824f066a0acc1d883af072e0ea473e823918b20b94449916100f203540e990df1ad608642bd807f01d6003c63a848d04ca070c09a80cf2b1a0f44146829b0f7e17ec3f585350aaa11940e486a700be052c1ce80f10a1602a2075c2190af6437c0358667000237f40519303013609ba051c07900b2028c61240d580d611d406c80b1049e0acc1d4823900860a1419a8e7d18b2224c8b083af08e6024c06a800f05ca1b4c075942d24de051c7c794891d210356021806b08ea02c415983b1075e0e5c1d4823905ca093c14283351cfa11cc0218285028a3d0c06a8e8481d70c04a44827e81630a14035847500860b1c06c834f009e02c4042807f008203ac183811d8282025a075c041010a074c142834f00860b1c03c80070472108cb188025194202343f480970512047444c835105520df446b88e7071e024470f86af09a60fe435389b881630364142834f00d611d402182c701260ca42e1807f23be03ac0b88307143e0a94058848124ca17ec6e88b3d295a083c2da839f093d03ae4b6831081cf49cc21840c781c6039c06340d980d603ac035847506620ce404682891132235c03f8097008606a423a877d050a0b1c03c83e90282108c1fd840708120c1c049800704421b2c098803b071215c46088c6501c6202406c4131871a0e3c0df818d2a21047603c8043050a336429b800080ff11cc03540578d96015a035c07f056e0474035828505ca11ec12481ad0512224c8b0846d1a0902be805898521e101fe14280af049e36f4159811d05ca01ac0218335072e18b4064828b1126458403f81310e3613f456994070dbe0b547788558826340241eb94892bed01fe0a98043023a0c1c057838300f211fc2268131099e01fa098c0af075e0e5c1d8806b0261054e035811d015e0ebc1cb83b1041204c65fb8c47169a10cc62140af823a0a1402182c705460bf415282a7143e0c1c035815315a605cc098815d02ae19d40aa80af23be42dc124847f0c5a51b416c84cb03d502be1428043058e05543608093030204c409f811d05460c2c0358aeb035e072c057883b100a09242e18543041203ec213924b0fae0c3403b8079299607442ca89b5257612440e7415d850a010c16382a3143e0574142820902fa4204549806902f216c4a56866e82fb08243338249135601e40218ba523561d642ef9443267a25242c9846b02fa2dec0c480392a5d06269f481f122220c64887417d80d250520aec04115d1054e08e828500860b1c1528a1f060e01ac0b9813f19ae0a2444c897302a605740ab81552c0e25e4a16415d850a010c1638cd7051222644b982a3052a075c2849099212a09143ac8097041208da0a9c043060209fc85f84ad0489047608e83a90471047608e800700d6010c142817302aa08e44578cb902a605f403c800102ba025a0bec8af00124f3c65c8155000e010c142817b00f2000415b853700d2336451e8c5e82a7010c0b9806b04720044a3c8285115e00240d6828b1132239c46b811d19421fa440282631972108c0ac81d3000e10641a88d630fca15ec0a98079012e1b2c1c7844b0ca20e5485b83f307f21e2429594db1511054e0aa830300d1047608e815300d6062411c852902e222bc1ee8651000e0c5c0be8b9d034e0b2445783dd0ca201e400086cb23b646fc4ba916d014d069ea5680790126000422186cb29862fec62e8b5318a606d409c417d915e0f743288007062e0a146e886030bf605f401d807901260004053835917f6317491981388313047415b817b850a138208ec153050a010c163943108fe01ac11c88af050a010c163809304da01e414a815302e604fc0038171023a05ec000853703f105ee1428043047205c40b9848b297a209ca3f84ea82a705ec15b800700d60a148c18189047222bc29490b702a606768fd947d2b41062611c83dd115e05c4181417b850a335c02182c705560d44003806b23060a2444c88d70472108cb5180090c5a05f40a9817a82fb20842af417ba10212b41c7417380d60a141a74171830202720aec53719b1054e03c8043050a196429b8d80823b01e4021828501df15dc29b8b5280d70ce403540dd8ef6418a035c33100d6010c0ae406b866211ec08e806b050a010c163811d28e20c4411c80dd02a60fa4a0380ee82a71004a36413d8212203c296411d8662) (q (ReplayFast.packedGroup 6 0x1e843508653007e2244a4487ad26ea2a72017c2b3075230541c180670af61e9c1cb8013027e0ebc5a483b104aa0fd4478887300ba23cc4bd833f000600e4a8388971fbe224c8cd916122fa187c85b802f21fe45d440b82fa805f04fc12a83f511e221cc02e861f009600bc03088c91e660c6c0898da9208d018609f825507ea23c4439805d00720184915800f19be4f9c061845921a1019e1d48013067e093c3eb831507060e5c09f83af169230541d8825507ea23c4439805d11e625ec01c9507112e3f7c30f8003216e019c87f82fb22e9019e01c90f500c30a3c3d891d50dce11846488ced0cfa1dfa02ec2550cd2064c0b18c890a763232017c61f009600bc46490131e662bbc872811301fe5222017d1d50cfe4372009c0a30032012c0de800300860b0c0098ecd058600bc1d482b3050a010c00180c92a0e224c460861f049e012c797900f1542419402d83bd02464bcc870823923da0b94083402f80063df2009c003008600bc764802f05660a1402180030192541c44a8963113225cc30f83af0752093c025801301ae0f546be85d908d6175c2b480c30d4e131c40195f714223b42009c3a9005e004c142804300060324a83889311820ebc1f4804300963ac403f8ed0805f0acc16182850086000c0649507112645841d4802f0086020a017c01305660fa4142804300060324a8388971fbe224c8b083af07620ea41c1823900f20b94a44802f1182012c8098ff90bae38bc95b8a7d1aee0b9c60f402f805e1a8401fc02d201a26bc782402f807e40340529012805b129487d401385660a1402180030192541c4499161075208e41728e8f29123d72005c14d2ae1000e00180a9009605340cb400380d60acc23a824f0706010c0098301005e3a9c7758e8900ba000c0d08ede8007010c77687b114d2225c7ef889911ce226c42e803d0c3e012c75a81131dca12ac0f189af005a000c06583f90bd64dd4005405d8086004c23a802f049e3bac03583011d12012c75a81131d5a3a4c118812f1db100be0218013049e0a84021824f00d6004c6da889512c6224c30d82b3072e0ebc1d883a90706012c239802f007a02a409f805d07aa11942b486a11d4a3b8c3068ed280bb010c18080431dc60a3c3748033982a2d2412a83f511e221cc0c7822702c64a64288402f88e6010c0098e84805b010c14785e71dd1004e23a824f00c2019c01c847500d601841438893232e09fc025861f08e600b406c80b1005e00dc009803300ba4fc445580b90ea204bc82440d988ea3d0a016c47308ea01847a1802d016311d4030806b04fe00e4143889912e611cc44b8fdf112645841598383203e44cc30f803923aa0a3c3d885eb0bde19ec33e936b0e52203c28240618566093c693889311362254429896301d611cc05480b11e8a03648b0861b0072012c810907b1cca44d4a4194890d6e5124232870b0e721b2c3b080f1221633d4342806081b304fc12782b31a4e226c429806b218e2264473889322c200e41c1804b225a408483d913503c61ecca4187a108ca0fe41af87610c563312058c0a9027e11cc0758d27112a258c44d88531126186c01c806b0566093c1c1804b0162036400984a90261036630d804b08ca3cd4a208aef1e223c1c350860c81630364255804b002644bc232870b0162441a098c46501e345f4ac9959501721d44474910300664412075cd27112645f41d783b10752093c1c180eb08e602a409f8c151692119412a83f511e221cc91593e7221503ae6938893118245f41d783b107520e0c02580a9027e03ac2bd81a1182a2d24614846504aa0fd44788873125a48ac9f3906d032614340b18dc681d702a409f8d27112e3f7c449916100d60acc1d4824f070611cc06c80f101d503fe0a7848e81e3349c44b8fdf1126458430d80390706012c078912f203a41dc8ea828f0f621e8402d94830cf619f437488ab06be03fc5e08103281d03c669388970c3600e42dd8fdf1132239c44991610706179c3cc81e30f6a3f141fc83f726ea0ef4a44901b23da3fda075c7d70072430c8649003182a51148d287af29124dd423040d99a4e3c8c44b8fdf1126458430d804b1e823d1c7888f07089e23f409694891e723c2c06ac2e50c2902a603580a3809606f2035c019049e11d419f83e90566010c1428e7d18b2224c035847301523b7c025804307aa035405184ab09523b8c49188c11d2238c47528edd1dae18dc0198edb09ee076c3c740d580863b82054c47300d6010c771833f08ea093c02182851cfa31640358473112623041f483af075202a406a807f80fe38ba06ac04b00863aca054c0431d21028e0218e8480ff30540ca8b4880d711d4127833f00860a1473e8c5911264584239806b22620acc1d4824f014501ae239807f08ea093c19f8043050a39f462c808d0566012c035800d006e004c8998893203e1c2c01791612692018417286811686412a035c47300fe11d4127833f00860a1473e8c591126458415983a9009602a4255801300d6408c8b0805b29120b945bf912f00662d0c891904d012a1d42035c04b00261c2c058806b08ca4052054c2b3075202a2035d16100d502c621e8142814701ac810407f88e611d403f913300fe11cc23a824f067e010c1428e7d18b2224c460808d07d20acc1d783b107520e0c13a80a30e1602c4717901f06c2) (ReplayFast.packedGroup 6 0x11cc005401987060ebc1cb800d07d201e404992b7040a07640b18241028e15e2006c00b041208e2005c3a90582000c15c800b066a0cfc781823905660b947f18fe51d323ebc7e18fe71f3a09ec38587b10c6e016c6ae88a322be079477e800d1b1204bc7d2400d80064cfc5278fdc80170ae411c82b30016000c1728e991fc63e74a4488a322be003400186b5002e118c7e7400d80063f94a36801904223f7433f8fcf08c651bc04882cf1f49002e00182b30572002c7ce800304720b947e784651fb22a3425b80c28017000c00782b91cfa071411c82e507620acc1c18f9d1fc63f9474c8d8b1eae3bf431b8e4d0206040403994890306133c451915f1b123e94356933f1fba305421f80e7024235b2001c00b00ca010c017847528f20a1415b81ad0516224c8b0846d0006010c006850900963a847588a491d8500be03282850006010c163800d0a12012c017803302b6224c8cd846b00720464061924b060e037401b4039808612dc2618ecf0be63a0a01bcd9d028100ce232802f808600bc23f802f00060a1402182c7001a14240258039009e0d1c3be80370066083401e800f099e16d42be803e807b083406185b70b5e1024157835b028203d433a40338096000c1428347006e1df402182c7001a142401e8033001e34c40a081551f520e7a019c0c300be0c1c20484071a9a00ca02fc2af06b60c440a086752d7e055407a8424807b000c021800d0a123a1c7748ee51daa00f40b34039805e000c1428043001a14240258275068a06a473e82871126226c8cb8079019e00dc0668dd70a0e474c04a93ef05ca08e42048407012608840d98125145e121c088810a806f000c1428043058e287c036402f88e6000c0219479001a05a2016c27d0ba90036032800d005e00b4879402f88d611ec01c802d050a36f4145889512c6003401790fd220209dc86b402f805a000c0069096805b1194006800308ea11cc357803918b222544b1808d22625204885400b8016012c016400d8096000c1428347005e01e4353803700862f540068007047200ec20384090302024c2c282470442038c05f813c801b002c01780790d4e012c0018285068e1e0c0068863006e00e4a83889322c2465c1728061056e017a030c2e50006010c1428a1f00fe000c79984d30f4100be01b800d0016018432882b7005e0b9402580030072541c449916100bd00be0258003050a0d1c1f480392a0e226c42e8007047200441fd8f2b018e01ac017807905ba1b2c33c82f1195646fc1c34061850a000c02182c700c20b9450f83070546002c02583470f06000c01b877d001a00e4a838893232e019c03fcd892081019e00196bf1e290186142800300860b1c01b804b04720184a188119099e25b408d4061808600dc006847e80bf025c805805f20c1015e15b84e0806f015c15b803680bf016c1a9829c80af012c0018285068e11ac14280030086015c00584bd143e0b9400680392a0e22544b18893232e000c02f810680af01e402b86a7001612f411c84070812047c0334057801612f414280030086003401c9507112a258c449919700ae0b9450f810708d6017e0308d8900be411c13b903c80af0a140018043058e01e414a80392a0e226c429800704720fec20384090126015c45e88b91106236c01d824b180a30cc111801e80d7000c0218285058e4104328802e80cf003401c9507112a258c001846b00c33ccc78a8f2f04ee3c9201bc00302f500be01c9507113621740638419112e3f7c4499161232e187c9f793f322f2115c9ff878903661b2c8b68809020625d454491bf11b202649db83c50c764daa006c00300960a141a3802f08e60a14001804308ea0b1c01c95071136214c44991970016012c3be802d00c20b941518a1f060e00dc0068d971b124fdc81d40618efa01e414a889b10a6001c11c8f4300ae101c8df846912ea0afa01fc23906e6101c01d81810be100be142800300960d1c1428003008611d41638079001611cc30f80390efa119401f86a70f06018401784d3041a01bc9e285850302102408e406180f21a9ca83889912e6187c9f48d5b0ae2091c2f6840d0e5201bc79b403f801611cc232847500061df41f4828500860b1c03c82950072541c44d88530f06121c61884d30202040c01f8007047200cc20c805707f6101c204803b0af622f46028093186601760d980e0807f0a140018043058e30c414a80392a0e224c8cb82e50546287c1838d8917e65afc60a82e7100240d2019c2391a6200ec0c0811a805f134c255849e805b0534a364013943e001a005c003050a012c1a54003849e000c021800b1d9e00e41d4828505860acc6de90fd047a4042005c013067e010c005830114d2224c001804b1d623b440968ea9034a004c021800b0006093c01680d703423b22016c0430006002c009833f060229a4768861f113225cc3d8804b1d621c2c3949479051e203c09f8397075e0ec41d483830065002e1618013075e012c00582b3005a000c878824f0096000c017886300260cfc09f861f070600fc85f8f3315de43642518113208d00fe0168043049e000c017804b10c600e4a83889322c2004c19f90b7025a59f405780d5208100b61278003005e012c4318013067e00e4a8388971fbe224c8b0861f07520e0c13a81a105663ddcaa187d7005a04b43d8870b0336))) (q (ReplayFast.packedGroup 6 0x150c2a680790d82024c297802900ee0164a6592c724c225344a589551266261c47b800b17e2308c60d8c250e7213c40b5851b03aa30742728e4b180500a600283af0032023c0c0809d0165006600285490012009c0c0809d011e0ebc163801306220abc00c803308e600a2019c155120500a6002808f075e0b1c2a48181013a004c00c80ab014601e42a681d90a86024c03b834f027e055c0cc8aeb033e19d44bc802f035e073404892c701ba16544e081d113e248f4072921917de302200cc0050a92150c2a6801902aa0d3a00cc07903b21b04049807700b2532c9638ec1129a252c4aa8933130e23dc0058bf11846306c61284f103aa3074a568c02801b0ebc03f9229066e51f2005c093252e368c73c92d6800b002c00282bd08ea0de400680d9018d00161bc800d000a036404b400586f2003406c8071000a05045d282c70182020c0ba801b244604a4a04400d801a025c0028379001a006401980d10136037406140198182045a006c005003200a415e86510282199c03c931b001a552c2368149008d00a6002814100e20b1c14980050282199c038837900f218445d2931b010600a422694431292245c69b82070db218fc0548324803300140a0807106f22e94235802909c1001600280190a8e025a00cc005012e001404a82e900e219dc00c856706f215040599329003211cc51e857b2c1616e409f82fe800b1ddc5ea84730cee0ba4800807906f201c400c8095016617d48d586672886253c8ac8567267a00142c9854105220ac472a875908d6181403680b109121acc32d896122c2027c81290270f624012058c0b10d3247b46948a5c81634cf48d5859305220a4c0588069026502c614981bd026a13f404c95f70c0e40241eb80ed04ce1e2c1c2928e80db199c1bc806d0162037c0e38109016a02e433785b7217102ce2358028812b1ddc04a8039012d025633b807106f2032472a8013017a2f5417486770032159c0028541069e0fb423980b300d216da014c291056205d404a82930106035415e8a77064a02a40f3802880e303c4062800f04ba01c40b080ce818b03c412e8ba5056a0b14073802701e24fb412e82b500e20314237829e81e311f45ea40a1a8fe0282005c24f0586002a075c4452101039e23e81ee800f068c003401b8036001a010c2e5004100ee172803a806b0b9401a409d85ca0272070c2e50435037607d800681b3082400340d785ca046a001c00305b5005e00b800681ab1b7c00340cd80061f62014c029000d032e497800681930f8400340c780063f3a060d525000d02f69c180068173163400340b380062ef2058cac5000d02be5688006815303cc00340a5a84e001a051cf09000d02861728fac81332d94003409581ee001a048ca65000d02360018d8c810f0b944824083864e001a03fd147000d01b6182800680d70be4003406780063d4a032c0031f7501860018e9480bf000c74b405b80063a32028c0031d39013e0018e9a8097000c7f3404780063f62021c0031d3d00fe0018f5a807b000c7ac4027803211f40208019010e0ad404782390016097415d8027065e0ce431680bd174900de0018fe4804f11dc00cc027006e0ac411c8019001e0fa4005840d0056100c1498337012602845d8803d001603440c0823905ca0ac42848043009211cc01f40438472003c158820a807f3c5484a81b11ff900de005877d004e0ac411c829306860cdc05081a9174a002c04b4027804e002c16382390546006400783e9081a00ac2018093176200dc01ed4cb252e165460180fd189d00de0058038804f002c163823905460064001877d001e0fa42068093012e532c96385950fb248b46114019803208e401b8209007a170c1f4800b1762009c24588e505620cdc14980a105220d0c2358605046a00fc333823907d2103c049906b05aa01442e38559100a1c74272804323564a5c2ea8bf11fb6306a021c45b028e4ada01ec01900160ac411c803708e6400419b82930142082401982390412150c235803d007f1004a6a80c2807b0fa45d8807903b2103c360852f01260ef403b805929964a5c2ea8a27184630945f88c1b129a2a7c0b6872523621a7c39c89330f0a232483a9462806f0064005823905620cdc14980a106862f5410e83b280672e94059401980060fa400582c7003200cc2a3854104720c44157830b143e11cc5d88037018210e47d485b10ffe2ef201bc54707d22ec42a08003024e0d2a019c01900162f5200cc00b058e0064019840104720c441ad8209054e109c01b834b008e097c0a0803988e600ba01bc31102aa00da019c01904720824213800b058e0a9c50f835b055e103c18884730c5a00cc19c83e70d4a055c01bc141016500ce207834b07a600bc195847908be2e92017c0031f690066001800b058e1f6400c95c302822d5c6328fbd1f7e2a9c3d7820d1f710066001800b0fb2308c049807918ca15c496f8c30801b000c7ce400b8752000c15c800b08e63f54005802f076200341d78033072e0ae41c180190af6175c333807903b229f46fe92b70866251499c8c1e80330ae41c18521003208e410493288067000c15c8434805f0ec4006839704720ebc206800b07060824059401980061ec4711400da8da006400683af072e002c1c1802f03421f5c059402f857200bc00c80031df610d448c8f52805f) (q (ReplayFast.packedGroup 6 0x40028d310af622bc05b840707d21c440078093000e161460980e303662de405f8c32800f000c00088af080e024c03c80051a6215ec0128523016e106438880310042133c12586650012001c0668651057e00dc4bf86a700ba3012003c07910121b2c0458007057e43a43b2875f0d4e2674602400980f215c41768c10800f25fc4ba888310ca2364425801f0ab900160008549000a0af402b4005800600044578407012602dc41682710e2200c4007800514120084a3680070b0a31946248c3300de051c02640078006101c049807907d2202400386a700fa15746698586800f000c2038c31185200743928564800b000c00088af080e02dc388800f004211f416382951752000c04988af07d2001401c822100f21b2c0078187000e161460980e30102266a003c18d030e088403c80070aba0454243400780f21b2c071807d13360204602400588fa024c00784730bae0b4c02785a718510006001800900020af415b800b000e02dc03c86cb0ca200dc02580050b0616143d7852a800b000c0048001057a0adc0058007009600dc04b80b700f21b2c32884191c0a317c00287a509723172005c003081220840ce8b9d02ed001e23d8000800b19dc000c003000202dc004803b030200142c180410ae207843ed8097011a0ac470784dd0e6e001c0068584800f000c2ae803b0b06095c03c88150d9600b2002c00300f2001c00280b70076094c0718001012e08aca2a8013017e01bc2558da5080e05fc70f8246800f000c0028c5d016e00ec12981810002025c66c80070562002c6d2801118bd002e001807901c61b2c20c80090126002c62f800d88120672003c08d18b9001602080018006001415880b7000e00ec0c0800d13b20002006c00300760604003807901c6094c006822b28aa02d400986a700de49fc6d284070fd2029c4fe812b06fd004e0c080d6801b001c0018c5d148e292c01d825301c6060403c86cb0576106400681d31b4a317c0088cd917f6142403a8073002630340c8833b06e9004e39c8079101e094c3c489bf13d233d442f81b9036e1a9ca5f81088023000c93f87e9080e038c03c86cb052227f46b1833b240a02d49ec80d6801b000c03c8c5d101e00ec12980e30d960024006807b173a2fec9198c0d02c604e44f483c7026d0036001809300f2317401d80e30d96106462f800b17f65584621400b800601e44078e0f0fb6312c0448c0c800f170c0019665012609b401580790d96150401a82430a5e051c00585830b0a137440a8ec11b5e25244a584df000e21f407096dd0ab9002e0019665012600ac01a8243028e14bc03c800b107209cc1b1894d04f224b416884410a19002e00180e32cca14bc121809304da01e4365841918be312c404816500160e845fd8743008a06ec62980e11819002e0018c5f1496024c0a3826d00f20fec2b29233181a07cc3d280e8800f000c41383fb0ef2034c2ae40058006001405b8181007500160018007016e11f4001800b00220014131927f080e01a40ac87e90a9e27cc8a887e5193e018c29c4005801a0b1c14a800500f21b2c11d801500ca061c009954b0b050056005800d058e0a5401c8003012600140c380130b0600042b887db0eca157455a8585081220848fd822d00a6153a009c003000a08ec04980790d9614dc071899b19b222f43ed810d18190036239805e801711cc005802f000a0634033400b8006001400582c700f21b2c00485090086016c08786e9030a062c3ed800d1206098c203834506020dc404380610026510c29b89490ae2157407c85848027160c60683c102750036284818500f2024c0a3800d0a6e161a006c583246604ea005c06500a2063401f4007800602dc23e82c7000a001c0019665104e0282003c0032cca024c01582430a5e051c2db803c800b03bc03c4003800e000c15e8475018d000e0038005075e000c1358015001a0aec6ce800b057606aa005c005000633bc3608093001a003c1588379000e0ebc13580150ade002c15d81a9179e04fc19680af01960b2433780eb1c3e4b1c6328501182100360058005000633bc135800f000e0ebc04781ef004e57a4163801920c5002e00283bb00070de400480270016000c158800d0fae001400383af043a006c2bd8005000e0ebc10e813f0046025c03c81d90026024a006c00b04c2001400383af043a000c1588379003604fc01180930a5e0034009d4cb0bfe557403796be801b001c0fb80048007002c0028007075e023c01186610012009c1bc8013002e2cf40068003019a4862006c005011e0ebc00382c70012009c00b80ab0046024c18883790026002c10e815102ae04fc082866108fe00bc96385950019005e00283af000e002c0118009004e005c00cc003019a4b5a00bc007000a0ebc011808f058e14bc049831106f2004c005821d02a2055c09f81050cc211fc04b800d889a01e40ec94cb0bfe498caae8949016a245c2658d3703a1002e2e18004800f11ec2398005011e0ebc0c0809d01461524004802700320ac400580170a9a00341488007012601dc024846b1e1a00a490a806b28fa06f432780db01320e0496d95f720120f5c05d805480532bac0568674802f4c0c057400b800a0ebc2a48009004e0064148800b000f0ac42a18181013a023c58d808506120efc0b78007014a005a005c0050a92) (ReplayFast.packedGroup 0 0x183a90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38062 : (runProg 6 (evenMask 217) (s38062,get4 s38062 0) p38062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h100 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3261 127),(R Z7343 u34 34),(R u1 Z3 1)⟩,⟨Z710,(R Z4156 u102 102),Z710,Z710⟩,⟨(R u90 Z1532 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),Z6528,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3455,(R Z7633 u34 34),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5599 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6718,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z3649,(R (R Z7768 u34 34) u122 122),Z354⟩,⟨Z1167,(R (R (R Z4790 u22 22) u86 86) u102 102),Z1167,Z1167⟩,⟨Z2135,(R Z5850 u106 106),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6915,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,⟨Z1393,(R (R Z5073 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2351,(R Z6194 u34 34),Z2351,Z2351⟩,⟨(R Z3123 u122 122),(R (R Z7136 u34 34) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),(R Z7390 u44 44),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R (R Z4267 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5370 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6559 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z7665,(R u65 Z221 65)⟩,⟨(R Z941 u20 20),(R (R Z4596 u102 102) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),Z5652,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,(R Z6769 u34 34),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z411 1),Z3688,(R Z7835 u44 44),(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),Z4855,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2218,(R Z5990 u34 34),Z2218,Z2218⟩,⟨Z2971,(R Z6982 u34 34),Z2971,Z2971⟩⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨Z2367,(R Z6256 u34 34),Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z7187 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R (R Z7448 u34 34) u44 44),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R (R Z4292 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6608,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z265,Z3553,(R Z7718 u44 44),Z265⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4656 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5736 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6836,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z460,Z3738,Z460,Z460⟩,⟨(R u90 Z1328 90),(R (R Z4937 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u100 Z2276 100),Z6056,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3036 63),(R Z7027 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3992,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1455,(R Z5164 u102 102),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6342,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,(R Z7238 u34 34),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,(R (R Z7592 u34 34) u44 44),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),(R (R Z4312 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),(R (R Z5415 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2678,(R Z6679 u44 44),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z305 15),Z3596,(R Z7745 u34 34),(R u15 Z305 15)⟩,⟨(R Z1074 u86 86),Z4733,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2076 104),(R Z5807 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2852 127),(R Z6876 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3793,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1356,(R Z4982 u102 102),Z1356,Z1356⟩,⟨Z2319,Z6120,Z2319,Z2319⟩,⟨Z3082,Z7066,Z3082,Z3082⟩⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,⟨Z1495,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨(R u104 Z2498 104),(R Z6455 u34 34),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3238 63),(R Z7283 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3266 63),(R Z7356 u34 34),(R u1 Z7 1)⟩,⟨Z714,Z4172,Z714,Z714⟩,⟨(R u90 Z1539 90),(R (R Z5357 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2534 113),(R Z6536 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3462,(R Z7642 u122 122),(R u84 Z184 84)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4460,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1880,(R Z5619 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2727 113),Z6728,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3665,(R Z7788 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4794 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,Z5869,Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6929,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z576,Z3848,Z576,Z576⟩,⟨Z1404,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1404,Z1404⟩,⟨Z2355,Z6204,Z2355,Z2355⟩,⟨(R u63 Z3128 63),(R Z7158 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3298 127),Z7395,(R u65 Z29 65)⟩,⟨(R u15 Z741 15),(R (R Z4272 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2574 113),(R (R Z6566 u34 34) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R Z7680 u44 44),(R u65 Z232 65)⟩,⟨(R u84 Z951 84),(R Z4608 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1934,Z5700,Z1934,Z1934⟩,⟨(R Z2775 u22 22),(R Z6783 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3706,(R Z7842 u122 122),(R u1 Z424 1)⟩,⟨(R u90 Z1267 90),(R Z4875 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R Z6995 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z615,Z3880,Z615,Z615⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5137,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2384,(R Z6274 u44 44),Z2384,Z2384⟩,⟨Z3185,Z7216,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,Z7476,(R u65 Z67 65)⟩,⟨Z758,(R (R Z4298 u22 22) u86 86),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6622,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3561,(R (R Z7726 u44 44) u122 122),(R Z271 u22 22)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u104 Z2009 104),Z5747,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),(R (R Z6843 u34 34) u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3758,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u100 Z2286 100),Z6072,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3050 127),Z7032,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4020,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1467,(R Z5176 u106 106),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6411 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,(R Z7248 u34 34),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R Z7596 u34 34) u122 122),(R u65 Z128 65)⟩,⟨(R u79 Z790 79),(R Z4344 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1848 100),Z5439,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2684,(R Z6683 u44 44),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z317 15),Z3604,(R Z7755 u34 34),(R u15 Z317 15)⟩,⟨Z1142,(R Z4744 u106 106),Z1142,Z1142⟩,⟨Z2086,(R Z5814 u102 102),Z2086,Z2086⟩,⟨Z2870,(R Z6880 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z525 15),Z3810,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1364,Z5008,Z1364,Z1364⟩,⟨Z2329,(R Z6132 u34 34),Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R Z7102 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z694,(R Z4096 u106 106),Z694,Z694⟩,⟨Z1500,(R (R Z5324 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6472,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7287,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3270 63),(R Z7360 u34 34),(R u1 Z15 1)⟩,⟨Z718,(R (R Z4254 u22 22) u86 86),Z718,Z718⟩,⟨Z1553,(R (R Z5361 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6548 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3467,(R (R Z7647 u34 34) u44 44),Z194⟩,⟨(R u90 (R u84 Z904 84) 90),Z4490,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1896,(R Z5624 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z6743 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3674,(R Z7793 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4798 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,(R Z5915 u34 34),Z2189,Z2189⟩,⟨(R u49 Z2932 49),(R Z6966 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3860,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5083 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2359,(R Z6216 u44 44),Z2359,Z2359⟩,⟨(R u127 Z3151 127),(R Z7165 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7423,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2595 49),Z6580,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,(R Z7687 u122 122),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4620 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R Z1947 u34 34) u40 40),(R (R Z5718 u102 102) u106 106),(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,⟨(R Z2779 u22 22),(R Z6808 u34 34),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7846 u44 44),(R u65 Z440 65)⟩,⟨(R u90 Z1315 90),(R Z4887 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R Z2991 u26 26),(R Z6999 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z619 15),Z3884,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5143,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2397 u106 106),(R Z6292 u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3195,Z7223,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R Z7488 u122 122),(R u65 Z71 65)⟩,⟨(R u15 Z762 15),(R (R Z4304 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R (R Z5407 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z6656 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z284,Z3579,(R (R Z7736 u34 34) u44 44),Z284⟩,⟨(R Z1048 u22 22),Z4696,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5752,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6847 u34 34) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3762,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1341,(R (R Z4947 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2295,Z6096,Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z7038,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4036,Z669,Z669⟩,⟨Z1479,Z5188,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z6426,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3225 u122 122),(R Z7253 u34 34),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z7607 u44 44),Z141⟩,⟨(R u79 Z794 79),Z4357,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1852 100),Z5456,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2690 100),Z6696,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3616,(R (R Z7760 u34 34) u44 44),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),Z4756,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,(R Z5821 u106 106),Z2102,Z2102⟩,⟨(R (R Z2885 u24 24) u40 40),Z6884,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z544 79),Z3817,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R Z5027 u102 102),Z1381,Z1381⟩,⟨Z2342,(R Z6150 u44 44),Z2342,Z2342⟩,⟨Z3114,(R Z7123 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,⟨Z1516,(R (R Z5341 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2521 49),(R Z6476 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),(R Z7291 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3274 63),Z7368,(R u65 Z21 65)⟩,⟨Z722,(R (R Z4263 u22 22) u86 86),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6554 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3493,(R (R Z7651 u34 34) u122 122),(R u1 Z207 1)⟩,⟨Z935,(R Z4518 u102 102),Z935,Z935⟩,⟨Z1917,Z5639,Z1917,Z1917⟩,⟨(R u113 Z2745 113),(R Z6759 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3682,(R Z7809 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1247,Z4832,Z1247,Z1247⟩,⟨(R Z2211 u44 44),Z5964,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2956 113),(R Z6977 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z595,Z3866,Z595,Z595⟩,⟨(R u90 Z1423 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2363,(R Z6231 u122 122),Z2363,Z2363⟩,⟨(R u127 Z3162 127),(R Z7178 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7429 u44 44),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1647 88),(R (R Z5394 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2606 49),Z6596,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z251,Z3538,(R Z7693 u34 34),Z251⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4636,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1989,(R Z5724 u102 102),Z1989,Z1989⟩,⟨(R Z2801 u86 86),(R Z6819 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3724,(R Z7850 u122 122),(R u65 Z449 65)⟩,⟨(R u90 Z1320 90),(R Z4914 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,(R Z6026 u122 122),Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R Z7011 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),Z3980,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1439,(R (R Z5158 u102 102) u106 106),Z1439,Z1439⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨Z3200,Z7234,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7585,(R u1 Z90 1)⟩,⟨(R u15 Z766 15),(R (R Z4308 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1796 100),(R (R Z5411 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6674 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3589,(R (R Z7740 u34 34) u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1069,Z4716,Z1069,Z1069⟩,⟨(R u104 Z2066 104),(R (R Z5799 u102 102) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2846 127),Z6860,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3767,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1349,(R (R Z4951 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2315,Z6108,Z2315,Z2315⟩,⟨Z3071,Z7049,Z3071,Z3071⟩⟩,⟨⟨Z685,(R (R Z4058 u22 22) u86 86),Z685,Z685⟩,⟨Z1490,(R (R Z5315 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2493,Z6442,Z2493,Z2493⟩,⟨(R Z3229 u122 122),(R Z7260 u44 44),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3445,(R Z7624 u44 44),(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4422,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1858 100),Z5486,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2700,(R Z6710 u122 122),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3620,(R Z7764 u34 34),(R u79 Z344 79)⟩,⟨(R u88 Z1159 88),(R (R Z4784 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6905,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,Z5043,Z1388,Z1388⟩,⟨Z2347,Z6164,Z2347,Z2347⟩,⟨(R Z3119 u122 122),(R (R Z7132 u34 34) u44 44),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z706,(R (R Z4127 u22 22) u86 86),Z706,Z706⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5346 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),(R Z6494 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7322 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3263 127),(R Z7348 u44 44),(R u1 Z4 1)⟩,⟨Z711,Z4160,Z711,Z711⟩,⟨(R u90 Z1533 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),(R Z6532 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3456,(R Z7638 u44 44),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z5601 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2712 49),(R Z6721 u34 34),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z364,Z3651,(R Z7771 u44 44),Z364⟩,⟨Z1168,(R (R Z4791 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2142,(R Z5852 u106 106),Z2142,Z2142⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6921,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z567,Z3842,Z567,Z567⟩,⟨Z1394,(R (R Z5075 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2352,(R Z6195 u34 34),Z2352,Z2352⟩,⟨Z3124,(R Z7140 u44 44),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3295 127),(R (R Z7391 u44 44) u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R (R Z4268 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R (R Z5371 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R Z6560 u34 34),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3501,(R Z7673 u44 44),(R u65 Z225 65)⟩,⟨(R u84 Z948 84),(R Z4600 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R Z5656 u106 106),Z1923,Z1923⟩,⟨Z2764,Z6770,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3697,(R (R Z7836 u44 44) u122 122),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),Z4857,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2219,(R Z5991 u34 34),Z2219,Z2219⟩,⟨Z2976,(R Z6987 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,⟨(R u84 Z1428 84),(R Z5120 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2368,Z6260,Z2368,Z2368⟩,⟨Z3177,(R Z7192 u34 34),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R Z7449 u34 34),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R (R Z4294 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6610 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3555,(R Z7723 u44 44),(R Z268 u22 22)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4660 u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2004 104),Z5739,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,(R Z6839 u34 34),Z2806,Z2806⟩⟩,⟨⟨Z463,Z3739,Z463,Z463⟩,⟨(R u90 Z1331 90),(R (R Z4939 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u100 Z2277 100),(R Z6062 u34 34),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3037 63),(R Z7028 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4000,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1456,(R Z5173 u106 106),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6346 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R Z7243 u44 44),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R Z7593 u34 34),(R u65 Z118 65)⟩,⟨(R u79 Z787 79),Z4320,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R (R Z5416 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u100 Z2681 100),(R Z6680 u44 44),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3598,(R Z7746 u34 34),(R u15 Z308 15)⟩,⟨Z1075,(R (R Z4735 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5810 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2855,(R (R Z6877 u44 44) u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3794,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1357,Z4987,Z1357,Z1357⟩,⟨Z2326,Z6124,Z2326,Z2326⟩,⟨Z3084,(R Z7072 u34 34),Z3084,Z3084⟩⟩,⟨⟨Z691,(R Z4086 u102 102),Z691,Z691⟩,⟨Z1496,(R (R Z5321 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2503,(R Z6456 u34 34),Z2503,Z2503⟩,⟨(R u63 Z3241 63),(R Z7284 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3267 63),(R (R Z7357 u34 34) u44 44),(R u1 Z8 1)⟩,⟨Z715,Z4176,Z715,Z715⟩,⟨Z1542,(R (R Z5358 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2535 113),(R Z6538 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3463,(R Z7643 u34 34),(R u100 Z185 100)⟩,⟨(R (R Z887 u20 20) u22 22),Z4468,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1885,(R Z5620 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z6729,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3666,(R Z7789 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4795 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5870,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u49 Z2921 49),(R Z6941 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z577,Z3849,Z577,Z577⟩,⟨Z1413,(R (R Z5080 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2356,(R Z6213 u44 44),Z2356,Z2356⟩,⟨(R u63 Z3137 63),Z7159,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3299 127),(R Z7397 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2577 113),(R (R Z6567 u34 34) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R (R Z7681 u44 44) u122 122),(R u65 Z233 65)⟩,⟨(R u84 Z952 84),(R Z4610 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1944,Z5701,Z1944,Z1944⟩,⟨(R Z2776 u22 22),(R Z6788 u44 44),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3708,(R Z7843 u44 44),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R Z4876 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2230,(R Z6010 u44 44),Z2230,Z2230⟩,⟨(R Z2988 u26 26),(R (R Z6996 u34 34) u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,⟨(R u90 Z1432 90),(R Z5139 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2390,(R Z6276 u44 44),Z2390,Z2390⟩,⟨Z3186,(R Z7217 u34 34),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3341,(R Z7480 u44 44),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R (R Z4299 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5404 u22 22) u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6624,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3572,Z7727,(R Z272 u22 22)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨(R u104 Z2010 104),Z5748,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2815 63),(R Z6844 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3759,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4944 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2287,Z6080,Z2287,Z2287⟩,⟨(R u127 Z3051 127),Z7034,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4024 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5177 u106 106),Z1470,Z1470⟩,⟨Z2454,(R Z6412 u34 34),Z2454,Z2454⟩,⟨Z3219,(R Z7249 u34 34),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,Z7597,(R u65 Z129 65)⟩,⟨(R u79 Z791 79),Z4348,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5446,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2687 100),(R Z6684 u44 44),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3613,(R Z7756 u34 34),(R u15 Z320 15)⟩,⟨Z1145,Z4747,Z1145,Z1145⟩,⟨Z2087,(R Z5815 u102 102),Z2087,Z2087⟩,⟨(R (R Z2882 u24 24) u40 40),Z6881,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3811,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,Z5011,Z1366,Z1366⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨(R Z3096 u44 44),(R Z7108 u34 34),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z695,Z4098,Z695,Z695⟩,⟨Z1503,(R (R Z5325 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z6473 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7288,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3271 63),(R (R Z7361 u34 34) u122 122),(R u1 Z18 1)⟩,⟨Z719,(R (R Z4255 u22 22) u86 86),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5362 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6550 u34 34) u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3488,(R Z7648 u34 34),(R u1 Z199 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4500,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1897,Z5628,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6745,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3675,Z7794,(R u88 Z391 88)⟩,⟨(R u88 Z1228 88),Z4827,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2203,(R Z5935 u44 44),Z2203,Z2203⟩,⟨(R u113 Z2952 113),Z6968,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5084 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2360,Z6220,Z2360,Z2360⟩,⟨(R u127 Z3152 127),(R (R Z7166 u44 44) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7424 u34 34),Z35⟩,⟨(R u79 Z746 79),(R (R Z4282 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1643 88),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2596 49),(R Z6582 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3524,(R Z7689 u34 34),Z244⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4624 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1948 u40 40),(R Z5721 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,(R Z6813 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R (R Z7847 u44 44) u122 122),(R u65 Z441 65)⟩,⟨(R u90 Z1316 90),(R (R Z4905 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2237,Z6019,Z2237,Z2237⟩,⟨Z3018,(R (R Z7000 u34 34) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1436 90),Z5144,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2398 u102 102),Z6298,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3196,Z7227,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z7567,Z87⟩,⟨(R u15 Z763 15),(R (R Z4305 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),(R (R Z5408 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z6668,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u86 86),Z3581,(R Z7737 u34 34),(R Z294 u86 86)⟩,⟨Z1063,Z4700,Z1063,Z1063⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5796 u102 102) u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2837 127),(R Z6851 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3763,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1343,(R (R Z4948 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2300,(R Z6098 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z7043 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4040,Z671,Z671⟩,⟨Z1480,Z5189,Z1480,Z1480⟩,⟨(R Z2478 u40 40),(R Z6430 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u122 122),(R Z7254 u34 34),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨Z146,Z3434,Z7609,Z146⟩,⟨Z810,Z4359,Z810,Z810⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5457 u106 106),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u84 Z2691 84),(R Z6700 u122 122),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3617,(R (R Z7761 u34 34) u44 44),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4757,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R Z5822 u106 106),Z2104,Z2104⟩,⟨Z2886,(R Z6891 u34 34),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z545 79),Z3823,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,(R Z5029 u106 106),Z1382,Z1382⟩,⟨Z2343,(R Z6152 u44 44),Z2343,Z2343⟩,⟨Z3116,(R Z7128 u34 34),Z3116,Z3116⟩⟩,⟨⟨Z703,Z4120,Z703,Z703⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5343 u22 22) u86 86) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2522 49),Z6480,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R Z7292 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3291 127),(R Z7372 u44 44),(R u65 Z22 65)⟩,⟨Z723,(R (R Z4264 u22 22) u86 86),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5367 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6556 u34 34),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3495,(R Z7655 u44 44),(R u1 Z211 1)⟩,⟨Z937,(R Z4520 u102 102),Z937,Z937⟩,⟨(R Z1918 u102 102),Z5643,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6760,Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3683,(R (R Z7811 u44 44) u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1248,Z4836,Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z5968,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2958 113),Z6978,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z601,Z3868,Z601,Z601⟩,⟨(R u90 Z1424 90),Z5091,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,Z6244,Z2364,Z2364⟩,⟨(R u127 Z3163 127),Z7180,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,Z7431,(R u1 Z40 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1655,(R (R Z5395 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u49 Z2609 49),(R Z6598 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z258,Z3540,(R Z7694 u34 34),Z258⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4640,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1990,(R Z5725 u106 106),Z1990,Z1990⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6824 u44 44),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3733,(R Z7852 u122 122),(R u65 Z450 65)⟩,⟨(R u90 Z1322 90),Z4917,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2273 100),(R Z6027 u122 122),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3030 63),Z7012,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3986 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u84 Z1440 84),(R Z5160 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6318,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z7235,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R Z7588 u34 34),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R (R Z4309 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1797 100),(R (R Z5412 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6676 u44 44),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3591,(R Z7742 u34 34),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4720,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5800 u102 102) u106 106),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6869 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z507 u106 106),Z3769,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1350,Z4953,Z1350,Z1350⟩,⟨Z2316,Z6110,Z2316,Z2316⟩,⟨Z3073,Z7050,Z3073,Z3073⟩⟩,⟨⟨Z686,(R (R Z4059 u22 22) u86 86),Z686,Z686⟩,⟨Z1491,(R (R Z5316 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u104 Z2494 104),Z6444,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3232 63),(R Z7264 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3451,(R Z7625 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4424,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5504,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2701 49),(R Z6712 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3642,(R (R Z7765 u34 34) u122 122),(R u79 Z346 79)⟩,⟨(R u88 Z1161 88),(R (R Z4786 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R Z5847 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2897 104),(R Z6907 u34 34),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3829,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨Z2348,(R Z6168 u122 122),Z2348,Z2348⟩,⟨(R Z3120 u122 122),(R Z7133 u34 34),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z707,(R (R Z4128 u22 22) u86 86),Z707,Z707⟩,⟨(R u90 Z1527 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2527 113),Z6504,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z7327 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,Z7349,(R u1 Z5 1)⟩,⟨Z712,(R Z4164 u106 106),Z712,Z712⟩,⟨Z1536,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6534 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3458,Z7639,(R u84 Z181 84)⟩,⟨Z864,Z4452,Z864,Z864⟩,⟨Z1874,Z5604,Z1874,Z1874⟩,⟨(R u49 Z2717 49),(R Z6726 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3661,(R Z7782 u44 44),(R Z375 u40 40)⟩,⟨Z1181,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1181,Z1181⟩,⟨Z2143,Z5865,Z2143,Z2143⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6922 u34 34),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z568,Z3843,Z568,Z568⟩,⟨Z1400,(R (R Z5076 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2353,(R Z6196 u34 34),Z2353,Z2353⟩,⟨(R u63 Z3125 63),Z7143,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3296 127),Z7393,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R (R Z4270 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1618,(R (R Z5372 u22 22) u86 86),Z1618,Z1618⟩,⟨(R u113 Z2570 113),(R Z6562 u34 34),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R Z7678 u44 44),(R u65 Z226 65)⟩,⟨(R u84 Z949 84),(R Z4604 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1932,Z5659,Z1932,Z1932⟩,⟨Z2765,(R Z6774 u44 44),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z415 1),Z3699,Z7838,(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),(R (R Z4869 u102 102) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2224,(R Z5992 u34 34),Z2224,Z2224⟩,⟨Z2977,(R Z6992 u34 34),Z2977,Z2977⟩⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,⟨(R u84 Z1429 84),Z5123,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2377,Z6264,Z2377,Z2377⟩,⟨Z3182,(R Z7197 u44 44),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R Z7450 u34 34),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),(R (R Z4296 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6611 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z269,Z3557,(R Z7724 u44 44),Z269⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4664 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2006 104),Z5743,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2808 63),(R Z6840 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z470,Z3741,Z470,Z470⟩,⟨(R u90 Z1335 90),(R (R Z4940 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2278,(R Z6064 u34 34),Z2278,Z2278⟩,⟨(R u127 Z3045 127),(R Z7029 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4002,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R Z5174 u106 106),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6409 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,Z7244,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R Z7594 u34 34),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),(R Z4336 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5417 u22 22) u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u84 Z2682 84),(R Z6681 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3601,(R (R Z7747 u34 34) u122 122),(R u15 Z309 15)⟩,⟨Z1129,Z4738,Z1129,Z1129⟩,⟨Z2083,(R Z5812 u102 102),Z2083,Z2083⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3799,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1361,Z4998,Z1361,Z1361⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3086,(R Z7077 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z692,(R Z4088 u102 102),Z692,Z692⟩,⟨Z1497,(R (R Z5322 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R Z7285 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3268 63),(R Z7358 u34 34),(R u1 Z9 1)⟩,⟨Z716,Z4188,Z716,Z716⟩,⟨(R u90 Z1545 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2536 113),(R Z6540 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3464,(R Z7644 u34 34),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z888 u20 20) u26 26),Z4470,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1886,(R Z5621 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z6731,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3668,(R (R Z7790 u44 44) u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2158 u34 34) u44 44),Z5871,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u49 Z2927 49),Z6960,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2357,(R Z6214 u44 44),Z2357,Z2357⟩,⟨(R u63 Z3138 63),(R Z7163 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3300 127),(R Z7413 u34 34),(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1629,Z1629⟩,⟨(R Z2593 u122 122),(R (R Z6568 u34 34) u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,Z7683,(R u65 Z237 65)⟩,⟨Z961,(R Z4612 u102 102),Z961,Z961⟩,⟨(R (R Z1945 u34 34) u40 40),Z5704,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R Z2777 u22 22),Z6790,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,(R Z7844 u44 44),(R u65 Z434 65)⟩,⟨Z1274,(R Z4883 u106 106),Z1274,Z1274⟩,⟨Z2231,(R Z6011 u44 44),Z2231,Z2231⟩,⟨(R Z2989 u26 26),(R Z6997 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z617,Z3882,Z617,Z617⟩,⟨(R u90 Z1433 90),Z5140,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6280,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3189,Z7219,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R (R Z7482 u44 44) u122 122),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),(R (R Z4300 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5405 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6628 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3575,(R Z7733 u34 34),(R Z273 u22 22)⟩,⟨Z1038,Z4684,Z1038,Z1038⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R Z6845 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3760,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R (R Z4945 u22 22) u86 86) u106 106),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u100 Z2288 100),(R Z6082 u44 44),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3056 127),(R Z7035 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4028,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,Z5183,Z1471,Z1471⟩,⟨(R (R Z2475 u40 40) u44 44),Z6414,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3223,(R Z7251 u34 34),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R Z7600 u44 44),(R u65 Z130 65)⟩,⟨(R u79 Z792 79),Z4352,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5451,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u84 Z2688 84),(R (R Z6686 u44 44) u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3614,(R (R Z7758 u34 34) u122 122),(R u79 Z328 79)⟩,⟨(R Z1150 u24 24),Z4749,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R Z5816 u102 102),Z2096,Z2096⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6882 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z539 79),Z3813,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,(R (R Z5022 u102 102) u106 106),Z1370,Z1370⟩,⟨Z2339,Z6140,Z2339,Z2339⟩,⟨Z3105,(R Z7113 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z696,Z4100,Z696,Z696⟩,⟨Z1504,(R (R Z5326 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6474 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z7289 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),(R Z7365 u44 44),(R u65 Z19 65)⟩,⟨Z720,(R (R Z4256 u22 22) u86 86),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R (R Z6551 u34 34) u44 44),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3489,(R Z7649 u34 34),(R u1 Z200 1)⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨Z1911,(R Z5634 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6749,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3677,(R Z7803 u44 44),(R u88 Z393 88)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4829 u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨(R u113 Z2953 113),(R Z6972 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3863,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1421 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,Z6228,Z2361,Z2361⟩,⟨(R u127 Z3153 127),Z7170,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7425,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z4283 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1645,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1645,Z1645⟩,⟨(R u49 Z2597 49),(R Z6583 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3525,(R Z7691 u34 34),Z247⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4628,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5722 u102 102),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z2790,Z6815,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z3721,(R (R Z7848 u44 44) u122 122),(R u65 Z446 65)⟩,⟨(R u90 Z1317 90),Z4908,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u63 Z3019 63),(R Z7004 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3886,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1437 84),Z5146,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6310 u34 34),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3197,(R Z7228 u34 34),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7568 u34 34),Z88⟩,⟨(R u15 Z764 15),(R (R Z4306 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R (R Z5409 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z6670 u122 122),Z2658,Z2658⟩⟩,⟨⟨(R Z295 u102 102),Z3582,(R Z7738 u34 34),(R Z295 u102 102)⟩,⟨Z1064,Z4708,Z1064,Z1064⟩,⟨(R u104 Z2064 104),(R (R Z5797 u102 102) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2840 127),Z6852,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3764,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1344,(R (R Z4949 u22 22) u86 86),Z1344,Z1344⟩,⟨Z2303,(R Z6100 u122 122),Z2303,Z2303⟩,⟨(R u127 Z3063 127),Z7044,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4048,Z676,Z676⟩,⟨Z1481,Z5192,Z1481,Z1481⟩,⟨(R (R Z2479 u40 40) u44 44),Z6436,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3227,(R Z7255 u34 34),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z152,Z3437,(R Z7618 u44 44),Z152⟩,⟨(R u49 (R u1 Z821 1) 49),Z4360,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5482,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6706 u122 122),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3618,(R (R (R Z7762 u34 34) u44 44) u122 122),(R u79 Z341 79)⟩,⟨(R u88 Z1156 88),(R Z4761 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z5828,Z2107,Z2107⟩,⟨(R u104 Z2888 104),(R Z6896 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3826,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1383,(R Z5038 u106 106),Z1383,Z1383⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨Z3117,(R Z7129 u34 34),Z3117,Z3117⟩⟩,⟨⟨Z704,(R (R Z4125 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1523 u26 26),(R (R Z5344 u22 22) u86 86),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R Z7297 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3292 127),(R Z7388 u44 44),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R (R Z4265 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5368 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6557 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3496,(R Z7662 u44 44),(R u1 Z212 1)⟩,⟨(R Z938 u20 20),Z4551,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),Z5646,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6761,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3684,(R Z7833 u44 44),Z406⟩,⟨Z1254,(R Z4842 u106 106),Z1254,Z1254⟩,⟨(R Z2214 u44 44),Z5970,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2961 u122 122),Z6979,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z603,Z3873,Z603,Z603⟩,⟨(R u84 Z1425 84),(R Z5095 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2365,Z6248,Z2365,Z2365⟩,⟨(R u127 Z3164 127),(R Z7183 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R Z7444 u34 34),(R u1 Z41 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5396 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6599 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z260,Z3542,(R Z7695 u34 34),Z260⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4648,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5733 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6829 u34 34),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3735,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1325 90),Z4919,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2274,Z6032,Z2274,Z2274⟩,⟨(R u63 Z3031 63),(R Z7022 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z643,(R (R Z3987 u22 22) u86 86),Z643,Z643⟩,⟨Z1447,(R Z5161 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6330 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3202,Z7236,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R Z7589 u34 34),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),(R (R Z4310 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1798 100),(R (R Z5413 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6677 u44 44),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3594,(R (R Z7743 u34 34) u44 44),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z4724,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5801 u102 102) u106 106),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2849 127),(R Z6874 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,Z3773,Z512,Z512⟩,⟨Z1351,Z4962,Z1351,Z1351⟩,⟨Z2317,Z6112,Z2317,Z2317⟩,⟨Z3075,(R Z7058 u34 34),Z3075,Z3075⟩⟩,⟨⟨Z688,(R (R Z4060 u22 22) u86 86),Z688,Z688⟩,⟨Z1492,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1492,Z1492⟩,⟨(R u104 Z2495 104),(R Z6446 u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),(R Z7267 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3452,(R (R Z7626 u44 44) u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4436 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5587,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2705 49),Z6713,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z349,Z3644,(R Z7766 u34 34),Z349⟩,⟨(R u88 Z1162 88),(R (R Z4787 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z5848 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2898 88),(R Z6912 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3830,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,Z5050,Z1390,Z1390⟩,⟨Z2349,Z6172,Z2349,Z2349⟩,⟨(R Z3121 u122 122),(R Z7134 u34 34),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z708,Z4132,Z708,Z708⟩,⟨Z1529,(R (R Z5349 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R Z6514 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z7333 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3265 63),(R Z7354 u34 34),(R u1 Z6 1)⟩,⟨Z713,Z4168,Z713,Z713⟩,⟨(R u90 Z1538 90),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2533 113),(R Z6535 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3460,Z7641,(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4456,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1875,Z5607,Z1875,Z1875⟩,⟨(R u49 Z2719 49),Z6727,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3663,(R Z7787 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4793 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2146,Z5868,Z2146,Z2146⟩,⟨Z2912,(R Z6927 u44 44),Z2912,Z2912⟩⟩,⟨⟨Z573,Z3847,Z573,Z573⟩,⟨Z1401,(R (R Z5077 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2354,Z6200,Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z7147 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3297 127),(R Z7394 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R (R Z4271 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1625,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1625,Z1625⟩,⟨(R u113 Z2573 113),(R Z6564 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7679 u44 44),(R u65 Z227 65)⟩,⟨(R u84 Z950 84),(R Z4606 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1933,(R Z5680 u106 106),Z1933,Z1933⟩,⟨Z2767,Z6776,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z420 1),Z3703,Z7840,(R u1 Z420 1)⟩,⟨(R u90 Z1265 90),(R Z4874 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨Z2986,(R Z6993 u34 34),Z2986,Z2986⟩⟩,⟨⟨Z614,Z3879,Z614,Z614⟩,⟨Z1430,Z5125,Z1430,Z1430⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨Z3183,(R Z7201 u122 122),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R (R Z7452 u34 34) u122 122),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),(R (R Z4297 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6612 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3559,(R Z7725 u44 44),(R Z270 u22 22)⟩,⟨(R u84 Z1020 84),(R Z4672 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2007 104),Z5746,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2811 63),(R Z6842 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z4941 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u100 Z2285 100),Z6068,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3049 127),(R (R Z7030 u44 44) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4016 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R Z5175 u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6410 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,Z7245,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R Z7595 u34 34),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z4340,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1846 100),Z5435,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6682 u44 44),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u15 Z314 15),Z3602,(R (R Z7754 u34 34) u44 44),(R u15 Z314 15)⟩,⟨Z1141,Z4740,Z1141,Z1141⟩,⟨Z2084,(R Z5813 u102 102),Z2084,Z2084⟩,⟨Z2860,Z6879,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3800,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1363,(R Z5003 u102 102),Z1363,Z1363⟩,⟨Z2328,(R Z6130 u34 34),Z2328,Z2328⟩,⟨(R Z3092 u44 44),(R Z7097 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z693,Z4092,Z693,Z693⟩,⟨Z1499,(R (R Z5323 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6464,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R (R Z7286 u44 44) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3269 63),(R Z7359 u34 34),(R u1 Z12 1)⟩,⟨Z717,(R (R Z4253 u22 22) u86 86),Z717,Z717⟩,⟨(R Z1550 u86 86),(R (R Z5360 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6546 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3465,(R Z7646 u34 34),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4486 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1894,(R Z5623 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R Z6738 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3672,Z7792,(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5914 u34 34),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u49 Z2929 49),(R Z6961 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z586,Z3858,Z586,Z586⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5082 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2358,(R Z6215 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3140 63),(R Z7164 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3316,(R Z7418 u44 44),(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3521,(R Z7684 u122 122),(R u65 Z238 65)⟩,⟨Z969,(R Z4615 u102 102),Z969,Z969⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5717 u102 102),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R Z2778 u22 22),Z6807,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R (R Z7845 u44 44) u122 122),(R u65 Z437 65)⟩,⟨Z1287,(R Z4885 u106 106),Z1287,Z1287⟩,⟨Z2235,(R Z6012 u44 44),Z2235,Z2235⟩,⟨(R Z2990 u26 26),(R Z6998 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5141 u106 106),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6288,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3194,(R Z7222 u44 44),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,Z7486,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),(R (R Z4302 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1785,(R (R Z5406 u22 22) u86 86),Z1785,Z1785⟩,⟨Z2645,(R Z6654 u44 44),Z2645,Z2645⟩⟩,⟨⟨Z275,Z3578,(R Z7735 u34 34),Z275⟩,⟨(R Z1046 u22 22),Z4692,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5750,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2826 63),(R Z6846 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3761,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z4946 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2291 u106 106),(R Z6084 u44 44),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7036 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4032,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨(R (R Z2476 u40 40) u44 44),Z6416,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3224 u122 122),(R (R Z7252 u34 34) u44 44),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨Z139,Z3418,Z7601,Z139⟩,⟨(R u79 Z793 79),Z4356,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5455 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R (R Z6688 u44 44) u122 122),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3615,(R (R Z7759 u34 34) u44 44),(R u79 Z331 79)⟩,⟨(R Z1151 u24 24),(R (R Z4752 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,(R Z5819 u106 106),Z2099,Z2099⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6883 u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z543 79),Z3816,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1371,(R Z5025 u102 102),Z1371,Z1371⟩,⟨Z2340,Z6146,Z2340,Z2340⟩,⟨Z3107,(R Z7118 u34 34),Z3107,Z3107⟩⟩,⟨⟨Z697,Z4108,Z697,Z697⟩,⟨Z1510,(R (R Z5340 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6475 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z7290,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3273 63),Z7366,(R u65 Z20 65)⟩,⟨Z721,(R (R Z4262 u22 22) u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5365 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6552 u34 34) u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3491,(R Z7650 u34 34),(R u1 Z201 1)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨Z1912,(R Z5636 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6754 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3680,Z7804,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,(R Z4831 u106 106),Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z5962,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2955 113),Z6974,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z594,Z3864,Z594,Z594⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5086 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2362,(R Z6230 u122 122),Z2362,Z2362⟩,⟨(R u127 Z3154 127),Z7177,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7426,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R (R Z4284 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1646 88),(R (R Z5393 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2598 49),(R Z6584 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3536,(R (R Z7692 u34 34) u44 44),Z249⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4632,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1977,(R Z5723 u102 102),Z1977,Z1977⟩,⟨(R Z2800 u102 102),Z6816,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z7849,(R u65 Z447 65)⟩,⟨(R u90 Z1319 90),Z4910,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2240,Z6024,Z2240,Z2240⟩,⟨(R u63 Z3024 63),(R Z7008 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3922,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u84 Z1438 84),Z5147,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6312 u34 34),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3198,(R Z7233 u44 44),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R Z7578 u34 34),(R u1 Z89 1)⟩,⟨(R u15 Z765 15),(R (R Z4307 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),(R (R Z5410 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2669 u20 20),(R Z6672 u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3585,(R Z7739 u34 34),(R (R Z296 u86 86) u102 102)⟩,⟨Z1065,Z4712,Z1065,Z1065⟩,⟨(R u104 Z2065 104),(R (R Z5798 u102 102) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2841 127),(R Z6858 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3765,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1345,(R (R Z4950 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2304,Z6102,Z2304,Z2304⟩,⟨Z3068,(R Z7048 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z677,(R (R Z4057 u22 22) u86 86),Z677,Z677⟩,⟨Z1482,(R (R Z5314 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u104 Z2491 104),Z6438,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R Z3228 u122 122),(R (R Z7256 u34 34) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3441,(R Z7623 u44 44),(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4368,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5483,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6707 u122 122),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3619,(R Z7763 u34 34),(R u79 Z343 79)⟩,⟨(R u88 Z1158 88),Z4764,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R Z5843 u106 106),Z2108,Z2108⟩,⟨(R u88 Z2889 88),Z6898,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,(R Z5040 u106 106),Z1387,Z1387⟩,⟨Z2345,Z6158,Z2345,Z2345⟩,⟨(R Z3118 u122 122),(R Z7131 u34 34),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z705,(R (R Z4126 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6492 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z7302 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R Z7389 u44 44),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R (R Z4266 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5369 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6558 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3498,Z7663,(R u1 Z213 1)⟩,⟨(R Z940 u20 20),(R Z4592 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),Z5648,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,Z6762,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3686,(R Z7834 u44 44),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),(R Z4852 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨Z2966,Z6980,Z2966,Z2966⟩⟩,⟨⟨Z604,Z3874,Z604,Z604⟩,⟨Z1426,Z5101,Z1426,Z1426⟩,⟨Z2366,(R Z6254 u34 34),Z2366,Z2366⟩,⟨(R u127 Z3165 127),Z7184,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z7445 u34 34),(R u1 Z43 1)⟩,⟨(R u79 Z752 79),(R (R Z4290 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6600 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3543,(R (R Z7696 u34 34) u122 122),Z262⟩,⟨(R u84 Z1012 84),(R Z4652 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2001 u40 40),(R Z5734 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6834 u44 44),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨(R u90 Z1326 90),Z4920,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2275,Z6040,Z2275,Z2275⟩,⟨(R u63 Z3035 63),Z7023,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3988 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R Z5163 u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6331 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R Z7237 u122 122),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,(R Z7591 u34 34),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),(R (R Z4311 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1799 100),(R (R Z5414 u22 22) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6678 u44 44),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z300,Z3595,(R Z7744 u34 34),Z300⟩,⟨(R Z1072 u86 86),Z4728,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5803 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6875 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3774,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1355,Z4965,Z1355,Z1355⟩,⟨Z2318,Z6118,Z2318,Z2318⟩,⟨Z3080,(R Z7063 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z689,Z4064,Z689,Z689⟩,⟨Z1494,(R (R Z5319 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u104 Z2497 104),(R Z6454 u34 34),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3237 63),Z7269,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3454,Z7627,(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4440,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1868 100),Z5594,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3645,(R (R Z7767 u34 34) u122 122),Z353⟩,⟨(R u88 Z1165 88),(R (R Z4788 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R Z5849 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 Z2899 104),Z6914,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z562,Z3831,Z562,Z562⟩,⟨Z1392,Z5052,Z1392,Z1392⟩,⟨Z2350,Z6182,Z2350,Z2350⟩,⟨Z3122,(R Z7135 u34 34),Z3122,Z3122⟩⟩,⟨⟨Z709,Z4140,Z709,Z709⟩,⟨Z1530,(R (R Z5350 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6520,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7338 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38062 ok38062)
