import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s33929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105583) (lf 115461069619256) (lf 57349)) (node (lf 121508719763613) (lf 98966985670696) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 9298077831044803428376) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 8043744292016778559552) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3440927) (lf 8560199078488010473528) (lf 900803497552822404)) (node (lf 819750800901554310) (lf 1080973872671359048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8043699236229295472668) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 9396019212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035172900632860393480) (lf 3227987) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 1116971880478474256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130855776862350) (lf 1117005965339246632) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867123) (lf 93467615510536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813353) (lf 7379400274593406222360) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 9298239976024551850036) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 8707709956493916209164) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335435) (lf 17249050873) (lf 129755660517446) (lf 1335435)) (node (lf 778267) (lf 819750800632234030) (lf 778267) (lf 778267)) (node (lf 516143) (lf 864776894657396764) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 8043708267617806041160) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3359023) (lf 909830484728037436) (lf 13624369291)) (node (lf 58827831894059) (lf 981902377450422358) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 918829986595848232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484301) (lf 13288333382) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7379517363785671557136) (lf 1482805) (lf 1482805)) (node (lf 1513271052682723344) (lf 8855274920576303972398) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16980582645) (lf 7453313342881852227592) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715094462613) (lf 98966985793588) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023593) (lf 981868287690604568) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 9150503894947532996662) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 127553281785876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 134156257230956) (lf 4765048839)) (node (lf 2214830105) (lf 963869287243235380) (lf 2214830105) (lf 2214830105)) (node (lf 17248559289) (lf 7600869292068403839004) (lf 17248559289) (lf 17248559289)) (node (lf 108807456308923179341512744) (lf 9150512914241415659596) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472331) (lf 3359035) (lf 1099008059235991640) (lf 13758472331)) (node (lf 1941675) (lf 7379382255796850196496) (lf 1941675) (lf 1941675)) (node (lf 1053962173398212746) (lf 1116992771199516712) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911023) (lf 945864779774967878) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 3211625) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 7600959357463881646096) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007251) (lf 8855256909476329340980) (lf 2007251) (lf 2007251)) (node (lf 16712130791) (lf 1062924286098604040) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 981874338628845584) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 7084369463003828371480) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 9150485882748046737466) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 93469628776486) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 9002839868166017318962) (lf 40133852274697)) (node (lf 319523) (lf 981886984287633466) (lf 319523) (lf 319523)) (node (lf 56630687883271) (lf 7527136358968959959068) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 8855419053356566134862) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3293511) (lf 5301723143) (lf 5301723143)) (node (lf 16040452239) (lf 7895909104260166680592) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 1135012667535654952) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 1062977062656868447) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 3178869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 9298086833846011674640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 8855337974269622157364) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 129751768203276) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537050976269) (lf 1116982327987077144) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 7896071238244798824472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 7600959383852160712768) (lf 942187) (lf 942187)) (node (lf 9445872513900345000124) (lf 127554758180906) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 90119) (lf 2056383) (lf 129754720993336) (lf 90119)) (node (lf 6936696433977169445004) (lf 105564055535656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021045) (lf 9298086838244058185752) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 9150566950839874437184) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3211559) (lf 1062950674377670712) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 927853678659469347) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 7896134290838605381660) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408012) (lf 909804096918732812) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10805715085) (lf 3359063) (lf 10805715085) (lf 10805715085)) (node (lf 133602945179827) (lf 7895990169053459496976) (lf 133602945179827) (lf 133602945179827)) (node (lf 5302231057) (lf 1117010363385823272) (lf 5302231057) (lf 5302231057)) (node (lf 13724936103172250681444) (lf 108860778528776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48929945346069) (lf 3506557) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8855139800492854706200) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825607806998102042) (lf 8855274924974350483510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615731) (lf 8117477196528920117260) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 872488965) (lf 2105593) (lf 14093582418) (lf 872488965)) (node (lf 1319067) (lf 918829992434565166) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 963856087935942684) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 8043744296414825070664) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3522863) (lf 1044938474623008828) (lf 15944059559947)) (node (lf 12550791339) (lf 1080983768276009050) (lf 12550791339) (lf 12550791339)) (node (lf 99740291233316286277107722) (lf 864790088797028392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 14764728412) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 3244381) (lf 14161436819) (lf 14161436819)) (node (lf 33538661834773) (lf 7527109330774125920272) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618214931) (lf 8855301942174068244526) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114357) (lf 7305757404690416893960) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094446217) (lf 89619861667856) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 6862972505321892069400) (lf 101717107974297) (lf 101717107974297)) (node (lf 12839492372788972978204) (lf 8855401025763917086774) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084845) (lf 6789203541226405904404) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 7748434242956652068902) (lf 11208302727)) (node (lf 4362346521) (lf 900819991971561526) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 9150548943038434689100) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758505101) (lf 3350935) (lf 13758505101) (lf 13758505101)) (node (lf 129754989936780) (lf 8043465042451602014224) (lf 129754989936780) (lf 129754989936780)) (node (lf 5167996941) (lf 918836583665713192) (lf 5167996941) (lf 5167996941)) (node (lf 7584211053) (lf 945866978798223434) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537312403) (lf 3195245) (lf 10537312403) (lf 10537312403)) (node (lf 134702859493557) (lf 9150485859658302554128) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810581) (lf 9297996781644673400884) (lf 1810581) (lf 1810581)) (node (lf 16577880247) (lf 9003056017858387312648) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 734172511369134104) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 8855256894083166552088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 9298077849736501100602) (lf 14832738461) (lf 14832738461)) (node (lf 139105067049149) (lf 108862791794726) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 7453331383668640809016) (lf 79791760605864921497911300)) (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 8855301932278463594524) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040960235) (lf 9298239990318203011150) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3244363) (lf 11745239183) (lf 11745239183)) (node (lf 1433745) (lf 9297861653864642740240) (lf 1433745) (lf 1433745)) (node (lf 1062970472097464460) (lf 981894675969933352) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7718199347) (lf 6789032397843495747592) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 3309941) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 9298122862643030704144) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360244374) (lf 7896125296833490157620) (lf 135254360244374) (lf 135254360244374)) (node (lf 113643749955258445145505848) (lf 8707664920497642422284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85835946946058649289785356) (lf 810737553593761820) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 7527172385566955733016) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 9298059838636526469184) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 103366038880306) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 1153058960071049406) (lf 115461338054716) (lf 1106053)) (node (lf 8117414155484147122316) (lf 112155286855720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 8855419023669752184856) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 9298276011418640646208) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3457321) (lf 8707908139066776682552) (lf 5033517067)) (node (lf 57728185999369) (lf 981896879892283468) (lf 57728185999369) (lf 57728185999369)) (node (lf 5973286921) (lf 9298086840443081441308) (lf 5973286921) (lf 5973286921)) (node (lf 16175177963) (lf 9932890132) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 3178841) (lf 1812111379) (lf 1812111379)) (node (lf 102816619585683) (lf 7527082309176361648144) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583932489) (lf 1135026961187029032) (lf 7583932489) (lf 7583932489)) (node (lf 13724936103172250566708) (lf 120955406614536) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48932092846101) (lf 3408255) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136281) (lf 810731499300388888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241098) (lf 8855301946572114755638) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255135803) (lf 8707854071681992327180) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 14764703832) (lf 10000343173)) (node (lf 1269911) (lf 1080959579020197934) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 1134992876326158364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 9150566955237920948296) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42333143932933) (lf 3309875) (lf 9003056046445689634876) (lf 42333143932933)) (node (lf 15772115115) (lf 1135043456478969976) (lf 15772115115) (lf 15772115115)) (node (lf 113813212455051) (lf 963869282075574312) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325524332597) (lf 7527136352371890192400) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668770955282) (lf 9298059828740921819182) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 8560136001704948105224) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278484) (lf 837759150552727568) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853149) (lf 7527136375461634375738) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 8707691946493453205524) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 12953329821) (lf 981884785264377910) (lf 12953329821) (lf 12953329821)) (node (lf 1646725) (lf 7379535384781250838556) (lf 1646725) (lf 1646725)) (node (lf 136905372803273) (lf 9298140910026889052236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758603405) (lf 3473729) (lf 13758603405) (lf 13758603405)) (node (lf 11142328850567594852390) (lf 702640709391581200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241755149) (lf 1135009369000722472) (lf 6241755149) (lf 6241755149)) (node (lf 132507192107241) (lf 115455096979538) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537345173) (lf 3342701) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675520925874) (lf 8043699229632225706000) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 7896071253637961613364) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 666609716570521612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 819744752580083736) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 7379535382582227583000) (lf 138001394393267) (lf 138001394393267)) (node (lf 2097372) (lf 9298122885732774887482) (lf 2097372) (lf 2097372)) (node (lf 141304224653533) (lf 120957419880486) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 8560136028093227171896) (lf 110511187370119)) (node (lf 25841275035655) (lf 1080969474624847936) (lf 25841275035655) (lf 25841275035655)) (node (lf 118210990497927) (lf 7600959364060951412764) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 9298140915524447191126) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3359055) (lf 11745222791) (lf 11745222791)) (node (lf 1974465) (lf 837748699420753936) (lf 1974465) (lf 1974465)) (node (lf 7449731143) (lf 927853678659469352) (lf 7449731143) (lf 7449731143)) (node (lf 16443662515) (lf 630578720528236552) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 3408249) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418983) (lf 9150666003643397701648) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882073) (lf 9298077846437966217268) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 7748461250260765179916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663780156267462668) (lf 918823944650850332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 8855337958876459368472) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 8855355995265201438784) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 11946098738) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 8658067521) (lf 129754989428796) (lf 1138823)) (node (lf 516129) (lf 131952334995496) (lf 516129) (lf 516129)) (node (lf 9298023808194401697948) (lf 9298275989428408090648) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6912794663) (lf 8855355999663247949896) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3244331) (lf 8117459208518689669180) (lf 13624254603)) (node (lf 10920940896786378440712) (lf 981897979403911246) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512009) (lf 9298239962830412316700) (lf 13490512009) (lf 13490512009)) (node (lf 16980517101) (lf 1062930883168428052) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570453523) (lf 3342681) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273753084066) (lf 8855247882485865283600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1513271052682756168) (lf 9297969756748374245422) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16980549875) (lf 8560036922513145774088) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252196339615170568) (lf 3539327) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638497305) (lf 900803493189976088) (lf 31339638497305) (lf 31339638497305)) (node (lf 1126020317460381850) (lf 8855337975369133785142) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980598971) (lf 97866467393556) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1220741) (lf 3260675) (lf 127558113624156) (lf 1220741)) (node (lf 1564823) (lf 837768497676632116) (lf 1564823) (lf 1564823)) (node (lf 106115557171361) (lf 6862999529118679597084) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642281) (lf 9298276015816687157320) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797112474035109892) (lf 3424567) (lf 1062960569982320714) (lf 9887797112474035109892)) (node (lf 129204361715851) (lf 6641512492847125954576) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053962173398221003) (lf 864791188308672552) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175194287) (lf 891810589130145842) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931263069331474) (lf 3260771) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11363716799950966136882) (lf 8855301925681393827856) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16309248211) (lf 9150666020136072118318) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 945830694444744712) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 900799095143686160) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 8855247886883911794712) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 139103053766861) (lf 9298023806540972556346) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419772) (lf 9002857866071852417044) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122313) (lf 3326221) (lf 6936804527508742930474) (lf 1122313)) (node (lf 1319065) (lf 864793393975787578) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 8855274910680699322396) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 8043744299713359953998) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3154255887) (lf 3162439) (lf 3154255887) (lf 3154255887)) (node (lf 11745452175) (lf 7084252365015470014480) (lf 11745452175) (lf 11745452175)) (node (lf 15906480331) (lf 963875879145439272) (lf 15906480331) (lf 15906480331)) (node (lf 17248952557) (lf 127550328922200) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626117) (lf 3441009) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7896134284241535614992) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 9298023803242437673012) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 101164465455116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 918823944382414872) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109979) (lf 9297996766251510611992) (lf 138001260109979) (lf 138001260109979)) (node (lf 2097312) (lf 9150666026733141884986) (lf 2097312) (lf 2097312)) (node (lf 139104664395965) (lf 97867943788586) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110511187435657) (lf 3391773) (lf 8560181064089500958776) (lf 110511187435657)) (node (lf 88859811084653856798556166) (lf 918844286085726280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583378350214) (lf 9150485866255372320796) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9224444023324234301610) (lf 12818907144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 927820693310341136) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 1117004865827602472) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 6936642379230459625480) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 6641530511643681980440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495359512) (lf 9298122882434240004148) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 8707691942095406694412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 963859940924637212) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 7896125281440327368728) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 8043708263219759530048) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 134152364916786) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 90117) (lf 2105535) (lf 12348751928) (lf 90117)) (node (lf 121506572181645) (lf 100066497314856) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 8043708241229526974488) (lf 12953559227) (lf 12953559227)) (node (lf 15906709733) (lf 8855401031261475225664) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803498022609030) (lf 3473695) (lf 8707773031077955321912) (lf 900803498022609030)) (node (lf 1035927981531652258) (lf 1080973869248479299) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973286983) (lf 8855355975473992138780) (lf 5973286983) (lf 5973286983)) (node (lf 110016824881924623630630988) (lf 765688908842614796) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956877) (lf 3277139) (lf 9731956877) (lf 9731956877)) (node (lf 92487031319406406267060242) (lf 1134986279256391696) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1071970524325265550) (lf 1135020364117164072) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727597867109) (lf 97865662087176) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 7526974227183351070744) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 9298276004821570879540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 9002857861673805905932) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335443) (lf 17249050865) (lf 134153707094086) (lf 1335443)) (node (lf 188431) (lf 837765199141748782) (lf 188431) (lf 188431)) (node (lf 1581247) (lf 900805692213231644) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 8855365006862502707272) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3440943) (lf 8560199080687033729084) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 1080981569252753494) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99740291233317385855918146) (lf 1116988373152940072) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9298240007368016167116) (lf 13556768842) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3539291) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 9150404794865009737744) (lf 33538930286643) (lf 33538930286643)) (node (lf 1513271052548505616) (lf 7379562416274619760686) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 139104933028021) (lf 8117396129536604045320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 100066497421366) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023577) (lf 1080947480969150488) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718491165) (lf 8043708257722201391158) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 129752305074196) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 6567806593440074252326) (lf 79187223900077411688054791)) (node (lf 2214830097) (lf 981883685752750132) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 8855247889082935050268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751456828358694338600) (lf 9298086866831360507980) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940485) (lf 3391803) (lf 8707908158857985982556) (lf 9731940485)) (node (lf 1548429) (lf 7526956208386795044880) (lf 1548429) (lf 1548429)) (node (lf 1679437) (lf 1135007169977434152) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 108858027212870) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190675) (lf 3260777) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995733) (lf 7896107262643771342864) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728661) (lf 7084387492795500675124) (lf 1728661) (lf 1728661)) (node (lf 16712130775) (lf 1098953083654438920) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 1080953530431176720) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 7379517368183718068248) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832738461) (lf 9298059835337991585850) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 97867675353126) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 40134926016521) (lf 3490065) (lf 9002857882564526833714) (lf 40134926016521)) (node (lf 352291) (lf 1080966176089964602) (lf 352291) (lf 352291)) (node (lf 98531217821735768226848834) (lf 7600923335263932383260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 9150566958536455831630) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3342663) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 8043483056850111528976) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 918844280247222312) (lf 15906611405) (lf 15906611405)) (node (lf 7852679251) (lf 5460866824533992112136) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3195253) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8043744265628499492880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254360342726) (lf 9150485879449511854132) (lf 135254360342726) (lf 135254360342726)) (node (lf 113643749955258445950943288) (lf 134149814779916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1134996726496591896) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 8855301930079440338968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 8043681241621995257920) (lf 942115) (lf 942115)) (node (lf 9445872513899808129212) (lf 129753781469226) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155655) (lf 2023663) (lf 134152767569976) (lf 155655)) (node (lf 8117288054694580748428) (lf 105557613084712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 8043744270026546003992) (lf 12685107357) (lf 12685107357)) (node (lf 1941733) (lf 9298140903429819285568) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 3309863) (lf 1098979471933505592) (lf 1812045835)) (node (lf 31338833174537) (lf 927853684363739212) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 8043708243428550230044) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590604) (lf 945832893937762316) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10805715081) (lf 3424599) (lf 10805715081) (lf 10805715081)) (node (lf 102816485367955) (lf 9150368766067990708240) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583948873) (lf 1135024762163740712) (lf 7583948873) (lf 7583948873)) (node (lf 13724936103172250681396) (lf 111059801817096) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31337759301641) (lf 3539325) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 9150287705672744402968) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 9150422830154240180278) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 8560235083095773691916) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 17249018049) (lf 127557442535506) (lf 1409359877)) (node (lf 1319063) (lf 927837191689322542) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 981870486713860124) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 8855401035659521736776) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3162419) (lf 1062952873400926268) (lf 42333143932939)) (node (lf 11745452171) (lf 1135026963804553306) (lf 11745452171) (lf 11745452171)) (node (lf 99740291233317385788735498) (lf 900818886352863272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 15570108479) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299827) (lf 8043618164838932889616) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470512453668972421186) (lf 9150449847353957941294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549861) (lf 7453331357280361742344) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349897) (lf 783715955024183312) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 7084333434206809341976) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810651) (lf 9150666024534118629430) (lf 1810651) (lf 1810651)) (node (lf 68727732019261) (lf 6936777493816350752788) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 8117369124431514189862) (lf 13355786375)) (node (lf 4362346513) (lf 918834390481076278) (lf 4362346513) (lf 4362346513)) (node (lf 1679561) (lf 7527091322972686172188) (lf 1679561) (lf 1679561)) (node (lf 136905372803301) (lf 9298122895628379537484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537246853) (lf 3375425) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8855121781696298680336) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 963872580610506792) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211049) (lf 111057050468426) (lf 7584211049) (lf 7584211049))) (node (node (lf 12147925139) (lf 3244397) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 9298059812248247402512) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482261) (lf 7379562419573154644020) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 81373255860236) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 89620398538776) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 9150404799263056248856) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 8855364999165921312826) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 111061815083046) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 79791760605869319544422404) (lf 3326229) (lf 7748479288848530505784) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 9150449837458353291292) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846266603) (lf 9298276019115222040654) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3260747) (lf 13892722831) (lf 13892722831)) (node (lf 1974447) (lf 783705503087001616) (lf 1974447) (lf 1974447)) (node (lf 1695823) (lf 1080973869248479272) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 6936606350433440595976) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3342709) (lf 5838659591) (lf 5838659591)) (node (lf 101717107859607) (lf 8855419019271705673744) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 8043699249423435006004) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955257345633878072) (lf 6936804511016068513804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127537679366701088780) (lf 819744752848519196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 7600959361861928157208) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 7600977398250670227520) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 108863597101106) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 12617187388) (lf 1138821)) (node (lf 8117414157133615890572) (lf 113260637044776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 9150566928849641881624) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 7600977402648716738632) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3506473) (lf 9003074058645175894072) (lf 9597722763)) (node (lf 1333096278779019272) (lf 1080976071694614604) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7047028745) (lf 8043744272225569259548) (lf 7047028745) (lf 7047028745)) (node (lf 16980484331) (lf 891794096455729172) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422724115) (lf 3211609) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 7600869285471334072336) (lf 133603213631667) (lf 133603213631667)) (node (lf 5167980561) (lf 1117024657037197352) (lf 5167980561) (lf 5167980561)) (node (lf 139104933028083) (lf 127552476479496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 3441023) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542185) (lf 819738698689347608) (lf 35737953542185) (lf 35737953542185)) (node (lf 990912328639266970) (lf 9150449851752004452406) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599027) (lf 9003056020057410568204) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122437) (lf 3187075) (lf 15570108504) (lf 1122437)) (node (lf 1269903) (lf 1116988376039227438) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 6641611578635998052380) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 9298140907827865796680) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 8707773038774536716358) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 5756068777307456864272) (lf 15771984011) (lf 15771984011)) (node (lf 120410282221707) (lf 1080962874132037672) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 16375513183) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496389) (lf 3162467) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864341) (lf 7600923328666862616592) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698602707) (lf 9298077843139431333934) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040563618513076) (lf 7748524298456525225992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 828746454143238280) (lf 864780748316999696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184565) (lf 7084360455804573614104) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853197) (lf 7600923351756606799930) (lf 14832853197) (lf 14832853197)) (node (lf 68727329235005) (lf 9002839851673342902292) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 7453331373773036159014) (lf 13355901063)) (node (lf 1319069) (lf 1080963977066709046) (lf 1319069) (lf 1319069)) (node (lf 1876173) (lf 7527109337371195686940) (lf 1876173) (lf 1876173)) (node (lf 9150666052579048063176) (lf 9150666036628746534988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7526974222789667537028) (lf 3506497) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 6641530507245635469328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315496973) (lf 900825483422728232) (lf 7315496973) (lf 7315496973)) (node (lf 16175194349) (lf 990907373118521426) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 8855355968876922372112) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106587207) (lf 8043645206227906461748) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 8707529812508821061644) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 837759151089598488) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 7527109335172172431384) (lf 138001394393259) (lf 138001394393259)) (node (lf 1802400) (lf 8855419042361449857082) (lf 1802400) (lf 1802400)) (node (lf 141304224522429) (lf 127554489745446) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 84122371432581) (lf 3490073) (lf 8707709980683172020280) (lf 84122371432581)) (node (lf 56628540153895) (lf 1116998271643877440) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 7896107269240841109532) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 9150666042126304673878) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3490127) (lf 13892706439) (lf 13892706439)) (node (lf 1974417) (lf 864770297587630096) (lf 1974417) (lf 1974417)) (node (lf 5302181903) (lf 963882476215304232) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 8117197971152999383048) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 9298239956233342550032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 8855364995867386429492) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956283625) (lf 828739303156154380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 927827290380066844) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 9150485864056349065240) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 9150503900445091135552) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 120958225186866) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204359) (lf 8658034801) (lf 134153036005436) (lf 1204359)) (node (lf 778273) (lf 136350381572136) (lf 778273) (lf 778273)) (node (lf 532543) (lf 810733698323644444) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 9150503904843137646664) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3260715) (lf 8560181066288524214332) (lf 11476787339)) (node (lf 1333122668064743432) (lf 1080977171206242382) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15638012041) (lf 9298275991627431346204) (lf 15638012041) (lf 15638012041)) (node (lf 16175177933) (lf 12819152934) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 9150395787665754980368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513252360850833424) (lf 6863008546213539004462) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139104664576181) (lf 8707664918298619166728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210760) (lf 89620667195420) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279119913) (lf 918817891967893528) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 9150485880549023481910) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 101165002326036) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 129757136912476) (lf 2617319431)) (node (lf 1564815) (lf 864790095440904244) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 7084360458003596869660) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129453998121) (lf 7896134317226884448332) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797112474236461060) (lf 3473719) (lf 8707908153360427843666) (lf 9887797112474236461060)) (node (lf 8633913991695749628042) (lf 6715299469142098378768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981897982156300426) (lf 900819985864507432) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040943823) (lf 1062950674377728056) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716799950966136852) (lf 9150449830861283524624) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698569875) (lf 7084369478396991160372) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8707809033486695284744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378259) (lf 918823943845543952) (lf 1946378259) (lf 1946378259)) (node (lf 1116998273120780468) (lf 9150395792063801491480) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810637) (lf 7527172404258653405242) (lf 1810637) (lf 1810637)) (node (lf 114852675792889672658288700) (lf 990873288056700948) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 22541666164743) (lf 3375377) (lf 846770194340085802) (lf 22541666164743)) (node (lf 1319057) (lf 918836589504331834) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 9150422815860589019164) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465800) (lf 8855401038958056620110) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301739535) (lf 3211591) (lf 5301739535) (lf 5301739535)) (node (lf 16040452267) (lf 7379400270195359711248) (lf 16040452267) (lf 16040452267)) (node (lf 13758980237) (lf 981890277923356712) (lf 13758980237) (lf 13758980237)) (node (lf 17248952553) (lf 129749620613208) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312389) (lf 3457393) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258023) (lf 8043708236831480463376) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 7527172400960118521908) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 103363488743436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025421) (lf 927831143637172248) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260044443) (lf 7379562404179991855128) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 9298239979323086733370) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 101166478721066) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 684626317392527492) (lf 3490077) (lf 8707755016679445807160) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 918844280247222339) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177416278150) (lf 9298059818845317169180) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 945830694914506760) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3260753) (lf 1140973581) (lf 1140973581)) (node (lf 32439284424723) (lf 963849490866176016) (lf 32439284424723) (lf 32439284424723)) (node (lf 130855776895174) (lf 1135019264605519912) (lf 130855776895174) (lf 130855776895174)) (node (lf 16309182643) (lf 8117233999950018412552) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 6715317487938654404632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495359512) (lf 8855419039062914973748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410315284712) (lf 9002839847275296391180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730843) (lf 1116982328255512604) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 8043699234030272217112) (lf 68723570810909) (lf 68723570810909)) (node (lf 1089999768121016482) (lf 8855365002464456196160) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 115457138689183988937637950) (lf 103366441533496) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 155653) (lf 2056439) (lf 120958627840056) (lf 155653)) (node (lf 121508719730837) (lf 102265520603176) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 8855364980474223640600) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 9150548936441364922432) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022609028) (lf 3490079) (lf 9002920936257845018680) (lf 900803498022609028)) (node (lf 1035923583015338118) (lf 1117002669690388552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 9150503880653881835548) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314408036) (lf 860288693293219852) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956873) (lf 3293523) (lf 9731956873) (lf 9731956873)) (node (lf 102816619602099) (lf 7084333429808762830864) (lf 102816619602099) (lf 102816619602099)) (node (lf 5302231113) (lf 981902372551442472) (lf 5302231113) (lf 5302231113)) (node (lf 68727597867061) (lf 101164197019656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 7600761203478323494936) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 7084387493895012302902) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 8560181039900245147660) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 729663413244969092) (lf 2105597) (lf 127556905664586) (lf 729663413244969092)) (node (lf 778263) (lf 864786796906020910) (lf 778263) (lf 778263)) (node (lf 1564859) (lf 918820090991149084) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 9150512912042392404040) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 9002920938456868274236) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 1117010366271782998) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99739700883462732043010058) (lf 1135002771930857512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 14093639762) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3178845) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 9297978747454954586128) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 7527136368864564609070) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 8560117987306438590472) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954912905) (lf 734170311808974864) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 1116976278524985368) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846287716428) (lf 8855364996966898057270) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9298289549712696230074) (lf 134150351650836) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9597689991) (lf 3408135) (lf 6936741474914936373286) (lf 9597689991)) (node (lf 4362346525) (lf 837769597188259894) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 9150395794262824747036) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 8043744298613848326220) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537279629) (lf 3277117) (lf 9003074085033454960744) (lf 10537279629)) (node (lf 1941693) (lf 7600743184681767469072) (lf 1941693) (lf 1941693)) (node (lf 6241755211) (lf 864793387331960872) (lf 6241755211) (lf 6241755211)) (node (lf 8855513644349823500462) (lf 990900776048754758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876947) (lf 3309929) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460787) (lf 8043681215233716191248) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443400341) (lf 7379535397975390371892) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 8560280116893024223240) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 1116982327450206224) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 7527091320773662916632) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 8855355991966666555450) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 101166210285606) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 8707908135768241799218) (lf 40134926082057)) (node (lf 417827) (lf 1116994973108994106) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 7896071240443822080028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 9298140911126400680014) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 3162443) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 8855139796094808195088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 927851479636181032) (lf 14832738445) (lf 14832738445)) (node (lf 7852679219) (lf 76974940848136) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 3228021) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 8855401004873196158992) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211594469526) (lf 9298059832039456702516) (lf 118211594469526) (lf 118211594469526)) (node (lf 113643749955258445950812216) (lf 6567788564747913576460) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569877) (lf 89620666974236) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 9150449835259330035736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 8855337980866691924032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 134151828045866) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 2023615) (lf 108864268189756) (lf 155659)) (node (lf 8117414157133615939732) (lf 109962102112296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 8855401009271242670104) (lf 16980091067) (lf 16980091067)) (node (lf 2007269) (lf 9150666030031676768320) (lf 2007269) (lf 2007269))) (node (node (lf 2885787659) (lf 3326247) (lf 8707854095871248138296) (lf 2885787659)) (node (lf 57728185999399) (lf 927853678659469379) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 8855364982673246896156) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314358860) (lf 76972190007308) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 720655664502898824) (lf 3490135) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213615283) (lf 7084360451406527102992) (lf 133603213615283) (lf 133603213615283)) (node (lf 5302198289) (lf 1080983764853276712) (lf 5302198289) (lf 5302198289)) (node (lf 13724918087124272316468) (lf 115457848393736) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 9297861658262689251352) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 7379562420672666271798) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 990868890010189836) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 2105585) (lf 129756465823826) (lf 1409392645)) (node (lf 1319055) (lf 963865988708352046) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1080949679992406044) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 9298122893429356281928) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3227955) (lf 1098981670956761148) (lf 15944059559941)) (node (lf 15772016811) (lf 1117024659922944112) (lf 15772016811) (lf 15772016811)) (node (lf 120410416455883) (lf 918833285130780712) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 15570821224) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 3293533) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 9297996761853464100880) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470404365078690807826) (lf 7527172397661583638574) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 846751502642413576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6789122479188201341064) (lf 810737552788455440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 7527055291976643887128) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853197) (lf 9298276005921082507318) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 6936804515414115024916) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 8707664934791293583398) (lf 11208351879)) (node (lf 10805813401) (lf 927841589735833654) (lf 10805813401) (lf 10805813401)) (node (lf 15369609417) (lf 9150404801462079504412) (lf 15369609417) (lf 15369609417)) (node (lf 132506789388489) (lf 8855419052257054507084) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479093893) (lf 3408193) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 9150269686876188377104) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 1080966172666970152) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 990902975072010314) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321931657349) (lf 3260781) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460757) (lf 7600977371862391160848) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007189) (lf 7527136372163099492404) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 783715955561054232) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 9297978751853001097240) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 9298086856935755857978) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 115459861659686) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 84122371432583) (lf 3277079) (lf 846777890921480248) (lf 84122371432583)) (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 9298023790048298139676) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726091) (lf 8855419057754612645974) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3293515) (lf 11745222795) (lf 11745222795)) (node (lf 12953444497) (lf 810727101253877776) (lf 12953444497) (lf 12953444497)) (node (lf 5302214727) (lf 1117002666804314152) (lf 5302214727) (lf 5302214727)) (node (lf 16846332147) (lf 7305541231908302716936) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3252619) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 9150566924451595370512) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 8855355988668131672116) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554793) (lf 7305739392490930634764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 7896107267041817853976) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 7896125303430559924288) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 111062620389426) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 8658067577) (lf 120958896275516) (lf 1204357)) (node (lf 270363) (lf 117658683621416) (lf 270363) (lf 270363)) (node (lf 16980091061) (lf 9150666008041444212760) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 7896125307828606435400) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3162411) (lf 7453376421863937851452) (lf 10403029131)) (node (lf 1333122668064743462) (lf 1135019267223158860) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 57730333745161) (lf 9298122869240100470812) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 909808494965243924) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 3227993) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 7896017190651223769104) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583932433) (lf 1135039055815114792) (lf 7583932433) (lf 7583932433)) (node (lf 16712114419) (lf 129751499767816) (lf 16712114419) (lf 16712114419))) (node (node (lf 84626873552489231146975240) (lf 3473791) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 837753097467265048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126020867820241050) (lf 9298023804341949300790) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599019) (lf 91269397528596) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 15838576728) (lf 10000375941)) (node (lf 1564827) (lf 1135002774548742190) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 7084333436405832597532) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454227497) (lf 9150666034429723279432) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 1044943972181147718) (lf 81000833945388945089052676)) (node (lf 102816082649227) (lf 684626310882066448) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 1116991671687872552) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1044926379995160614) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 3195235) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 7896071233846752313360) (lf 64325524299797) (lf 64325524299797)) (node (lf 16309215443) (lf 9150512897748741242926) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 891787498916200456) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635278472) (lf 900799095143424016) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614280857) (lf 7379508360984463310872) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353243) (lf 8855301948771138011194) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 846758099712180244) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3260685) (lf 891803991590617126) (lf 13356032135)) (node (lf 10805780625) (lf 1116992774085738550) (lf 10805780625) (lf 10805780625)) (node (lf 1679493) (lf 7600896313666168111132) (lf 1679493) (lf 1679493)) (node (lf 1117024664621465828) (lf 9298239989218691383372) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 6715317483540607893520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625468941) (lf 918839882200645672) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 1062964968028889170) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876933) (lf 3375473) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675319574676) (lf 9150503874056812068880) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254355) (lf 8855301945472603127860) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393817) (lf 91268860657676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043618171440365453450) (lf 864780748853870616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 7600896311467144855576) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181671584) (lf 9150566947541339553850) (lf 17181671584) (lf 17181671584)) (node (lf 139104664527069) (lf 129753513033766) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110510650499205) (lf 3522841) (lf 9002857885863061717048) (lf 110510650499205)) (node (lf 56628003266567) (lf 1135012670153392192) (lf 56628003266567) (lf 56628003266567)) (node (lf 118211393151111) (lf 8043681221830785957916) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 9150666044325327929434) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3178833) (lf 13892968591) (lf 13892968591)) (node (lf 131954281660560) (lf 900799095143464976) (lf 131954281660560) (lf 131954281660560)) (node (lf 100949364644899552838074382) (lf 981896874993221672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 8559919828922833928200) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 3449251) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9298275985030361579536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510664) (lf 9298086853637220974644) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283577) (lf 8117396131735627300876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86322065875085) (lf 927831143905607708) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 9298059816646293913624) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 9298077853035035983936) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 127555295051826) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335431) (lf 8658034753) (lf 13288276038) (lf 1335431)) (node (lf 221207) (lf 138549404860456) (lf 221207) (lf 221207)) (node (lf 516155) (lf 819740897712603164) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 9298077857433082495048) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3309867) (lf 8707755018878469062716) (lf 13624270987)) (node (lf 1400875) (lf 1117005968225271886) (lf 1400875) (lf 1400875)) (node (lf 127556839325832) (lf 837765192095219752) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484325) (lf 11140849702) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 9297969740255699828752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396716463577138528272) (lf 7084387489496965791790) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16443662517) (lf 6936804508817045258248) (lf 16443662517) (lf 16443662517))) (node (node (lf 84628054252200188107194376) (lf 10939293736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279119897) (lf 927825091356852248) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605901) (lf 9298059833138968330294) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 103364025614356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 129757942218856) (lf 4764803079)) (node (lf 855771900466610318) (lf 918833290969448500) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17248559293) (lf 7379508363183486566428) (lf 17248559293) (lf 17248559293)) (node (lf 66527500509225) (lf 8043708269816829296716) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731940491) (lf 3506487) (lf 1062970465587003480) (lf 9731940491)) (node (lf 1548459) (lf 6862873421732043227152) (lf 1548459) (lf 1548459)) (node (lf 1053955576194228362) (lf 918834384642424872) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943791) (lf 103360469073980) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931262867980292) (lf 3342691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447603) (lf 9298023783451228373008) (lf 103916265447603) (lf 103916265447603)) (node (lf 1089990970954113170) (lf 7379517383576880857140) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986667575) (lf 990866690986934280) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 927831143100301328) (lf 3959660571) (lf 3959660571)) (node (lf 1116998273120780440) (lf 9297969744653746339864) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2072797) (lf 7600959380553625829434) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672121417788) (lf 1062930883168370708) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541666164741) (lf 3408145) (lf 909820589123387434) (lf 22541666164741)) (node (lf 1581217) (lf 927843788759089210) (lf 1581217) (lf 1581217)) (node (lf 56630687948871) (lf 9297996768450533867548) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621449416) (lf 9150548944137946316878) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5301723147) (lf 3227975) (lf 5301723147) (lf 5301723147)) (node (lf 11745419407) (lf 7526974222785304559632) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629963) (lf 1080969471201902632) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153054011731837160) (lf 1044956066809110620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147990677) (lf 3482023) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 8855364976076177129488) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7600959377255090946100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 9395961868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569883) (lf 963859940656201752) (lf 51131384569883) (lf 51131384569883)) (node (lf 7010609527555859234970) (lf 7527136356769936703512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 9298276008120105762874) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 103365502009386) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7379382255801213173892) (lf 3522845) (lf 909828285704781880) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 981894680869027912) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 7600977378459460927516) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930667) (lf 74773166751752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973577) (lf 3162451) (lf 1140973577) (lf 1140973577)) (node (lf 63225878470707) (lf 981863889644093456) (lf 63225878470707) (lf 63225878470707)) (node (lf 113813011087502) (lf 963883575726948392) (lf 113813011087502) (lf 113813011087502)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 3219847) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 6862891440528599253016) (lf 1515577) (lf 1515577)) (node (lf 1549304248486395928) (lf 9150566944242804670516) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445854497302812360888) (lf 846753701665669132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223348365) (lf 1134996726765027356) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 8855355973274968883224) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315726437) (lf 9150512907644345892928) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 108863999754296) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 286725) (lf 2056431) (lf 127555697705016) (lf 286725)) (node (lf 121508719730829) (lf 105557411561507) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107381) (lf 9150512885654113337368) (lf 12685107381) (lf 12685107381)) (node (lf 1908965) (lf 9298122889031309770816) (lf 1908965) (lf 1908965))) (node (node (lf 1138699) (lf 3522847) (lf 8707809059874974351416) (lf 1138699)) (node (lf 1035927981061849222) (lf 1135017068199903304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 9298077833243826683932) (lf 4899528713) (lf 4899528713)) (node (lf 13429734148749317144652) (lf 891789698409218060) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731940489) (lf 3342675) (lf 9731940489) (lf 9731940489)) (node (lf 100617462112403) (lf 7527055287578597376016) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583948877) (lf 1080981565829988392) (lf 7583948877) (lf 7583948877)) (node (lf 68727329300533) (lf 103363220307976) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 8043483061248158040088) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 7896044233139708969014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 909804096448970764) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 17249018097) (lf 129755928952906) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 900815593925050414) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 927827290380107804) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 9298086864632337252424) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3506479) (lf 990895278289256508) (lf 1155085)) (node (lf 10994736881380117200906) (lf 1135024764781297750) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99740291179273090748661770) (lf 819754091852234792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 778328) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3195229) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864371) (lf 7084387473004291375120) (lf 64325255864371) (lf 64325255864371)) (node (lf 63228026216531) (lf 7600923345159537033262) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 8707691939896383438856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715631349909) (lf 734172510832263184) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 1134990677302902808) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567303803656044572) (lf 8043744286519220420662) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2072701) (lf 6567788569145960087572) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3490055) (lf 6936777503711955402790) (lf 10134560903)) (node (lf 2214797329) (lf 864791194952532022) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 9297969746852769595420) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 8855401037858544992332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479126669) (lf 3326269) (lf 112710479126669) (lf 112710479126669)) (node (lf 1941645) (lf 7895891089861657165840) (lf 1941645) (lf 1941645)) (node (lf 7315497035) (lf 900822184887795752) (lf 7315497035) (lf 7315497035)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 8855337954478412857360) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007261) (lf 8855274923874838855732) (lf 2007261) (lf 2007261)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 1134996725959720976) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 7896026202248525037592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 9150503897146556252218) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180253) (lf 103365233573926) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 7305757431078695960632) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 1135009371618508858) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 8043645193033766928412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 9150666037728258162766) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3195211) (lf 9731956871) (lf 9731956871)) (node (lf 1581231) (lf 9150287701274697891856) (lf 1581231) (lf 1581231)) (node (lf 15906480269) (lf 963880277192015912) (lf 15906480269) (lf 15906480269)) (node (lf 7986896947) (lf 6567671468958578475016) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691192343) (lf 3277173) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 9150548910053085855760) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254360342678) (lf 7600977391653600460852) (lf 135254360342678) (lf 135254360342678)) (node (lf 113643491687329514818043960) (lf 8560090967907697573900) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569869) (lf 783715955829489692) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 9298023787849274884120) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 9150485886046581620800) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 101167015591986) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958079) (lf 111063291478076) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 112161125400616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559221) (lf 9150548914451132366872) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 9298239982621621616704) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3424553) (lf 9003002001051137835064) (lf 5033271307)) (node (lf 57727112241161) (lf 963882481382768716) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159881) (lf 9150512887853136592924) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091627) (lf 1062926485121916940) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 3539287) (lf 1543675923) (lf 1543675923)) (node (lf 133602810945683) (lf 7379508356586416799760) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583948817) (lf 1117012562409111592) (lf 7583948817) (lf 7583948817)) (node (lf 13724936101522781798452) (lf 9127526408) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136297) (lf 783709901133512728) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 7527136373262611120182) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1062926485121859596) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 2105537) (lf 134154512400466) (lf 9463472261)) (node (lf 1564833) (lf 981880387217866798) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 1116978477548240924) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 8855419050058031251528) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3277107) (lf 8707854098070271393852) (lf 42333143965709)) (node (lf 12550758539) (lf 1135039058432458864) (lf 12550758539) (lf 12550758539)) (node (lf 129206509478091) (lf 927840484519739432) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927727) (lf 15570108511) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944596496403) (lf 3318163) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538930286613) (lf 7379562399781945344016) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512451469747699730) (lf 8855337970971087274030) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 8117414143935113560072) (lf 16980549813) (lf 16980549813))) (node (node (lf 720660063086346376) (lf 819744752043212816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297241) (lf 9150368770466037219352) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353243) (lf 7379562422871689527354) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 6936804525309719674918) (lf 13355835527)) (node (lf 10805813393) (lf 963870386754863158) (lf 10805813393) (lf 10805813393)) (node (lf 1876169) (lf 7084387479601361141788) (lf 1876169) (lf 1876169)) (node (lf 136904835899593) (lf 9150566957436944203852) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758472325) (lf 3440961) (lf 13758472325) (lf 13758472325)) (node (lf 61026049810471) (lf 9297843639466133225488) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315628109) (lf 1116994970222805032) (lf 7315628109) (lf 7315628109)) (node (lf 13577380161132323242088) (lf 1062960569982378058) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163571348) (lf 7896125277042280857616) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 134155184259220) (lf 7600923348458071916596) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 810737553325326360) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 7084387477402337886232) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 8043744288718243676218) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 11140792358) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 110510650499207) (lf 3375385) (lf 8117414170323392626744) (lf 110510650499207)) (node (lf 30239724216359) (lf 981890282822516800) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 7527172387765978988572) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 9150566962934502342742) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3342667) (lf 13892706443) (lf 13892706443)) (node (lf 1581201) (lf 819734300642836496) (lf 1581201) (lf 1581201)) (node (lf 5302214671) (lf 1135017065582231592) (lf 5302214671) (lf 5302214671)) (node (lf 16443662547) (lf 7748263089678137262088) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 3375481) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 9298140877041540218896) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 9150503893848021368884) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775554745) (lf 7453313345080875483148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 864780749122306076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 8043681219631762702360) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 8043699256020504772672) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 115460666966066) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 8658067569) (lf 127555966140476) (lf 1335429)) (node (lf 270359) (lf 119857706909736) (lf 270359) (lf 270359)) (node (lf 16980091037) (lf 9298239960631389061144) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 8043699260418551283784) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3195179) (lf 891816086218522684) (lf 11476770955)) (node (lf 1333122667058085896) (lf 963883580894396494) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15638012103) (lf 9150666010240467468316) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 81370236518420) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 3277145) (lf 3422740499) (lf 3422740499)) (node (lf 6863008549520194945170) (lf 8043591143241168617488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583899665) (lf 1135043453861691432) (lf 7583899665) (lf 7583899665)) (node (lf 136905641320629) (lf 134149546344456) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023605) (lf 864774695634141208) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126020867820175514) (lf 7527172402059630149686) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599003) (lf 93468420816916) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1155205) (lf 3227907) (lf 16375513176) (lf 1155205)) (node (lf 1237135) (lf 819754099167117364) (lf 1237135) (lf 1237135)) (node (lf 12953559225) (lf 7527055294175667142684) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642313) (lf 9298239987019668127816) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 8707908146763358076998) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 6420151563962208682000) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439435) (lf 1135006070465789992) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 1062942977796333610) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182728842672787832836) (lf 3228003) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11363464596172608782356) (lf 8043645186436697161744) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8560199052099731406856) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635262088) (lf 900809545336029200) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 7527082313574408159256) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 9150449853951027707962) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 8707709960891962720276) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 8560199068592405823526) (lf 7305658333200028598407)) (node (lf 12953329817) (lf 1135007172595253302) (lf 12953329817) (lf 12953329817)) (node (lf 125358017413252) (lf 7896044218846057807900) (lf 125358017413252) (lf 125358017413252)) (node (lf 1080992019110461640) (lf 9298276018015710412876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973575) (lf 3547567) (lf 1140973575) (lf 1140973575)) (node (lf 11745452199) (lf 6862891436130552741904) (lf 11745452199) (lf 11745452199)) (node (lf 14832738507) (lf 927847081589604392) (lf 14832738507) (lf 14832738507)) (node (lf 16175177961) (lf 120952655151192) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147957909) (lf 3408241) (lf 12147957909) (lf 12147957909)) (node (lf 1098981675520925844) (lf 9298077826646756917264) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48934106587159) (lf 9150449850652492824628) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 97865930522636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286173) (lf 918817891967852568) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 9150422813661565763608) (lf 138001260109995) (lf 138001260109995)) (node (lf 17181671584) (lf 9298140900131284402234) (lf 17181671584) (lf 17181671584)) (node (lf 139104664527037) (lf 134151559610406) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110511187370117) (lf 3375389) (lf 891813887195267128) (lf 110511187370117)) (node (lf 56628540137479) (lf 918844280247222307) (lf 56628540137479) (lf 56628540137479)) (node (lf 1035945575865450695) (lf 8855337961075482624028) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15772246187) (lf 9298276037806919712880) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3211601) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 918813493921382416) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 1080976068271767592) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 702645107438092312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549287205854838808) (lf 8855401024664405458996) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905641238713) (lf 8560117989505461846028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186389) (lf 927827290380328988) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 7600977376260437671960) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 7896134310629814681664) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 129754318340146) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1204363) (lf 8657969217) (lf 127556637229126) (lf 1204363)) (node (lf 221199) (lf 810743601377476654) (lf 221199) (lf 221199)) (node (lf 516151) (lf 837755296490520604) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 7896134315027861192776) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3326251) (lf 9002902924058358759484) (lf 11476885643)) (node (lf 32438747488267) (lf 1135020366734786638) (lf 32438747488267) (lf 32438747488267)) (node (lf 1663051) (lf 864786790262095912) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 12819300408) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 7084369458605781860368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1513271052682756112) (lf 7527109347266800336942) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028069) (lf 7305739390291907379208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84122774184073) (lf 95668450910254) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 963853888912687128) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398229021) (lf 7896125297933001785398) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250203) (lf 9932832788) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 134155988795496) (lf 4764917767)) (node (lf 1318945) (lf 927840490224205876) (lf 1318945) (lf 1318945)) (node (lf 12953526433) (lf 7527082315773431414812) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820872) (lf 8855365009061525962828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10537246859) (lf 3522871) (lf 1062977062656868440) (lf 10537246859)) (node (lf 1400973) (lf 7084234350616960499728) (lf 1400973) (lf 1400973)) (node (lf 1053962173263995018) (lf 927841584031383592) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931263069331460) (lf 3178857) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 7527172381168909221904) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810643) (lf 7527091336166825705524) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 1044909887320686600) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 963859940119330832) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120764056) (lf 6863008534118911098904) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1810589) (lf 8855337977568157040698) (lf 1810589) (lf 1810589)) (node (lf 114852675792886373586534460) (lf 8707854076080038838292) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 6936804531906789441586) (lf 22541666230281)) (node (lf 1335331) (lf 963872585778118714) (lf 1335331) (lf 1335331)) (node (lf 56630151012359) (lf 7379562406379015110684) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925227) (lf 9298122896727891165262) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3260743) (lf 3154239495) (lf 3154239495)) (node (lf 16040452263) (lf 7600761199080276983824) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849485) (lf 1116998268757737512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990771) (lf 1062970465587028060) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 3539313) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 9150512881256066826256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 8043681235024925491252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 127552744914956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888187405) (lf 1080953530968047640) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 7600923333064909127704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 7527172407557188288576) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 11409227818) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 900799099506311300) (lf 3359007) (lf 8117477220718175928376) (lf 900799099506311300)) (node (lf 127005875364007) (lf 1080973869248479267) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 7896125283639350624284) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727060930661) (lf 1044909887320743944) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140957193) (lf 3195219) (lf 1140957193) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 1080943082922639376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855776895118) (lf 1080977167783411752) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558581) (lf 7084252369413516525592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 9150666023434607001652) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 8560136003903971360780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682645) (lf 95668450738216) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900734477227950108) (lf 9150503878454858579992) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852597349) (lf 9298086860234290741312) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 111063023042616) (lf 2105591) (lf 2105591)))))))
set_option maxRecDepth 524288 in
private def p33929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10741e343c9883a0f222c4c5cb0b1116162e585848abb17342ae455f8b9a157a27ac5cf09e9129622384a48953111c25444a3888e128a298c4490a6146ce21291b2a31b099c8c6513d8c5644f28b5c66722d5450637d9140a39f094c88d5121883a4482889c4452225432621290c885cb10a417250db84d6436a1bac42706e90de6213837886f7109c1bd43e5884a0f921efc42507bd0f7621283dc850f099c143428384ce0a0a144c26705110c5e1358316863709ac18d428184ce0a021b9c42706e50dde2138376863f09ac18f431984d60c6218ec26b06390aee13482ba8887108c22150f9884e43e2344c2670d114736302873290e325d443842858c560a128e5c6050caa47262f8873291570bfc455897b12c21c32447c975111d471e0bb91a3035d2436498890c917325d445c488d911a0bfa8e2c2a907b9470e4348968a3830154315847e8f2709ac3cc8793063d03c607880ed004917562de85d4a1af073c86b51bfa35e1b728c1d1bf23062e641c48cbaa3070e7c8c14b7b873e0e1c5bd51bf97b636341c68cd2a37b05dc8d251bb848a0fac0de81eca3730744072823ca36f180c32c51b583da21f646b887ca3671e641ef51b18c4219628d7c6b50d6617ea8d6c42702ea0dca4b9c97512e53bee77d91ad172e0e2c5c951ad87460e4465c4efb874a0e3c1d08bc09de703141084eeb9dd63bcc0f281e71dc53bce77d81e11de53be631086549dd73be477581e31e5d46ae024803100f5464e3ff88050fb933066609192a353071405f8208a34f208c34c87dea34b1d2c2378568a34743748c691a18e9615a28cfc259036146765f9805f1691466e12c88250ba90f8621283e0a33308a411881aca32f012403d519584b217526c9c663011a1794152893d113f232444f4cc19b260e7c1c48cc09b27337c1c68d92a3272f2c5d2838717c946468c5918ca31f006c03d518d80920a1a8c5c6290c4a20428c4c2a907bd0bfe13282fea30f09340d651859be632141f58dc6a23b208c88e518397860e1c5ed46438c2600f4321894580d621364a2892f1099210e133862105051b9e06c82d48c2f185c373835b0bca09ec421893c87c710941f15181884a1e641f1517f838e083a8bec8150e0a1eea8bdc6c10d7a17ea2bcc5530af145e6131808d054d45de41685d8a2eb45d40c9818f1e9945d67b9818d1ea145ce44a8850a2e320143fe8782a2df05dc2b3516d845208c40d7516b84c602441535169845208c40da4869925e21a28b3c6db0daa2042435c8c910d545962f785f10f49437631590dca2c72024403880504fe0dec11b82e4a2c303ac27f515f884620bc12e8442a2bb1aac21080d905a5255e4c0898312ad456e40c843083eb034406280bf03ea01340125159811a441a8abc6e5022604ec17f9155a29221928a9d135104220428a8c82f228d453e3b88779102145360c7813aa2970244152514992f622aa8a3c25d0bb1451612a914381d604320dbc5fb0e261a8a0d9c1b3045606da8a0c1290a790d8620f8360a27f013c07a847e850b099c02a82df050944f61b290dca277026425d51398392071425d5137919622864c788a0847708bc11d810c90f3260c43c51238e72448a89ac7950f2617ea899c267050944c604c84bca1bb099c86e512f8ce612f425c80210f3617ea896c1bf0b0d44ae355826f05a91f9e07a87e6a253026425f51278f3614e42ca51258ce617ea891c41f04de1aac16a822306c544863c881c1078d447e21287a1223b1acc408511b8b7e175288cc4250f46204288bc03908ad084e39087e0842308441148212a22b0e7c1c68d8ea22718640208466a223027c2f985ef0576443e0e580248f0b1e6440847818f0a1ffc3c0510d90461f72885c909131e21ba884c7af09aa1a2a883c02909a603fc05b51058f5e1c3a881c4e501a544063308686a1ff198c34350fd849a06c24a5c96d129543ee3d8870ea1f31d3c0c08376a1ef06940cf823ca1eb045409e50f38e9e06042b3486792a6219a878c76d0ee62042877c03708ad43b60b48737033625de3b4868d90e624c44bb40858f2e1652041c0850022020a344c62106d6014414345db8d1a176c34450b3a166069c0b050b391ca08f40d0816089e713bc27990b2a1d719dc05184bca1931e841ef48e5823a046c11e488d915625ec4b047e78d8613fa0fec6c30a0507d60fa81fd017e08f408d888c8fcb1f943fe87e6911b099c069802503ea07f4864484390862232470c92f11c123664bd88e4906720cc46c489592f6225246dc8db11cd240e21b83be800f001c0018663054920ee41d89029283184c2324835906a2502457c83b115d236e41a88daa1d323a44b68900a1cf20fc44e48ed91ca25ec4a3488992fa222241fc83f11d922b6456889992da2262872c6150c8521864ae8860a1c705ec0bf8024a1c305f40bc8024a1bf05cc0b88024a1bb01541434433883610ca86dc33f023e0c6a1c2c385072e0dfc1c98cc0870b0e146c9838119bd0e161c2839b197143661158231041d434e1168233041d434613385f106260a22866d0cd21a2434c80d50d790061ff415783e2a19b433419883231ff1435640187fd038e0f82869c3271fd143468668ffaa19f047c01250cda0160cac7f350cba0e21b3483950c980a208f2863d0c7219200a47a550c99dee431e015802d1dc9) (ReplayFast.packedGroup 6 0x22f60b6873d044e22f41b05299828a055401252978a66159a94ac6090e654a4e030819aa52304d412081eca51f1e343de528d82f20dca945c1c30292082a944c169044d4a1e17c9120a50b047c18b5283830215a293fc1770ad122fe45f893c9a6b036c06c8d34a4ef1cf41b050d3a1a6066a927c7fd1002165c11984fe9bab1e3c3c68dd4a47321f40f75217837a1e3c90b81eea1a721c44234d83883a230442283c702c60bdc1bb4d7f8a6643ca0ddc83d113904c609881ba9adf0844869820f1ade04326bec253247135be018806f24c12c6e6b791fd163535be2df8b1a9aaf1e8415883e2977710949274b1b963647dc2de8bba988b21c4467843497772eec6bf82f316352eee2dd8d6f188a49dc6ab82451b0620641fc859b0d0248d43c68d7c96372c6c5dd8d63904a17425ddc5bd16372c6c93b8d57188a360c1fc8d631ade14545dd8d7e9ac72c6c93f8d631afe4a0641685d0895b12b42e985d104521ff42cb4d638a2e358a93fcc4524ee355c122920311a621ec1fc859b0b7635bc05781ef037e35f62d58d7ca4fb23240df878d044e155c2c2527785de2c6c93b82f11afd49ee4219279a1ba127293bc5151ade49d612e882f23c549ce0ba81b0a3a320948e8511b84a620b488d52719192161a937c2530b8648e2936c43324d707bc934c87b11a5499e41291048b8b20942e2526584fa0c440125263915e20e291dc1bd247549860e181c5004948ee1f9923aa4bf059c0cd525d86de0c6a92dc82f0bad49660e181490419495e3ff88050fc5495642c8950a4a720943cc87e2a4a31d1c408524f8f3a0f8437ac6f51021493635882d2a49720fc4405249809601f2923c7a107c549162de87e2a4870974920c8250ba948fe0de83eb03dd480e1fc9202a47b202c172523b8f1e0f2291cc82d0bad48de40c9235886648ce3de923192a623320a0c14d02820092066c0cd02b6082a917c8351291170641285c123a948b617b83c6a4571e442508586a45310c4913c873033548968708378837706ec0f652238d2e17ea910c0c3017a009290fc17506ed487601a80d2a4371a0440b85a3037e1e3425087bd23da161a90cc91b10ed485e3de887d90fa262a90ac1c10f220f22909c1c10b0d48461168237035d483e0ba8378a41b11ac2fd520b809244ca904c6b90db9481e3109132a40b05a40cd5203903210ca882c5c10ba1171612985c50bad32d641691e09777355c6c18819188a091421988d310f6218c2d1882d196a455c5dd82f3163602bc02f91050201451e4169146a40318ac23e51ff8b8647f612985d2a3f708cc08651f98b7647de12d85d2a3eb06fc2d091f38f1a161a8f8c59b0ba547be12985bf0ba547b646489889ac7112c6b1514580f245128f5c24d02a2082a8f4c4ad0fcd479e2e191c6a3cb096c8f1c5bb0bad47862dd85d0a3bf09148eec81f0865476e12d85d8a3b3218c469495f91aa257a8ebc59b0ba1475612d85d6a3a70e7c21651d184b617528e3c2530bad21ce43988d2a38b452c03f51a385de020a8c8c6b105a946263c68584a2b708dc0da515784b217628a6c89f1105452e0228047047944b60a48024a247180c32a511d844e24e2884c6b70a01441610f81eea1db006403d50cf8d6e1b7277dc4690ad1364e3c68920998304a437d831c8f7f254c3df49998f7618043de41f5806a07d24cbc2631b2506de30481b6932b099c8e3461784c2185a321c48d0c85264e133919084cb09948ab4991871e448a4c7c57121d9263613391a2930700ac8a649818c0244124bec601221125ee13590ce92eb10948e2496d8f2a4472373c4210dcd2576214918892833bec66049318836456a497c667229524862e5912c91af11144a042139042084a21ac41b08690b4e21082d28547098c15142a784c60a9a152c263054912ae22384aa88c711142314467888a119a1b1c41f06c509ee130827a84f3098413c42d588420b52253c447094d0d7e20f835e85a31084168430384ca0c0a180c265060110c620d8430885f106c217442d883610b2297c4490a5d119622284648a571124295452d889214b22c3c5cb0b0d160e2e5858290db235c43648d591ae235245fc8d7117d22a646b88a890eb235c43a42279262089a021c931008521ee498887a91e724c447948c992622482431c93110c521ce4988872801f232400748c79192231a42cc8c910b1213e464884e91672324459483d925e20f2496c92f1259215e4978856920b24bc482495b92ba256a452c95d114922464ae8890916b25d445a490b92ea242a4a9c983130124764c1891c9187260c4614935931e24d2422c98f1089246e4c7891a9213263c48448f1931e23c2460c98f118122de4c788b682df254c0b7496792a6259a495c9531255245e4a98916918b254c462492992da24a247cc96d11f123a64b688e890a725b4429491392fa244a47bc97d11ed22164bd8884906325ec41848fd92f623f23fdc9950ff524f64cc87fa927726443fd4939932e1fea49bc9930ff524d64c687fa8bcb24e42f24933926e1792443c9350bc9221649985e4910724f42f2488192761792113c885044d21fe441822690db221c11348479102089a422c87f044d05be436816e8087211c0214841908a010a007c841001d20f641e800e907320e40074837906e003a418c831001d0f2e20e83ca878f)) (q (ReplayFast.packedGroup 6 0xcc01c8ef7022a1b8c22a8451002600444618f151302241441f85310a5e15fc2a884bf1e163c3c9b7855309d64e2a4c0c03311863c5430080391dee0454371845508a2009c0098011089225a44c0870d1e223c3c8bc8f1325fe3c2c53b852f0512154c30f8f0894ef1334330808f120e240441d886b11d204ec9b7857309d629dc41c888108bf183c22f9386a5ff16ac25f48c3918625a401980391dee045437180271e1e0b14783937d10ca23f429782890aa63c2430f8f1322f317fc9864933806600e477b81150a5e0a242a9862b1e11230e01980391dee009c434937d058a3c1a44cc6c725fd210632b86590d6e453a254c62126e109d6019803904ea045477b427590ce09d42f7865f0dc6114401980111e16023c144890111d213249c484a688c3023c26584a88513114401980110a5e24cc78742758bea197c3718451006600e4013801500221124336867727220a2417b8ef71e2a3c0408a860104c602349b988991e0e45e415283c1063a0cf4782846104ea2212230c03300723bdc0138865027606447874275889223f441885310a5e05ac06f827508c2448446188408513004400a8027007200cc22893910cee19b42f7865f0dc6112477b8f151e023c0c08a860104c6023444c82a505963c3c499852f120e20ec459800f0bca0bfc13a835905123bfa499c5510aa64e3a44cc5ef0cbe112444e8899120a20f4499852f0aa211849c748ad860222b497d5391a7224e4e781832d1ded4e4619086770cda17d42f786e308920c7418d83c11dee3c5478081150666098c04692fb1e0a22741b28905107a3bfc29780410aa24e3e23e8f0890cf00cc78b45e18bc214c242ac86710a94e3608a81e30b0202e429888fd10a14e2e23c8f08a71313ac276938788f63c229c2c3c1079a3c0c1968300916324144585383904e1dec9c0c80b0db94dfe3ac8574a6fb0cd40f090f4a6f719dc25f537989a61b3434340bb89a603fc05d5377811e133405b53338cc21b34999536f811e19849b7537587820f3497d8f00a637184c246931aa6e70cd487d81e112d221a487a537186ca0a1a9b7c4cd094d4db61b2831aa6d720143ff872d8e5a1f7a9b4c01909794d9e15781cf07b94d9640e843126ba1d929b1d203108a232a936c24524d94d8608c86e90a6101ae0c7806aa6bf0034180535d91aa25e24a6c96712994d6e40e876512f2235421a5359903a10d29abc83110c94d3e2098356a68b17c42f58658a65f005400f80d2a1f71b8c87d531385e6195a270c4e1262525f6331897c89531604254531b807a4d1274dd31b1d36139c4078803265e1b74214842326a53a6e9a7931b1d364ba411d842908461a6c17a535580d22134320535381920bd29a8c6130c81236e46d84a6a69f3a6c99792e9101e200c214842304764d3636e82f4a69710a4211823b05e94d266c683911bcd45ae2fa82baa29b199c8a6916aa68f17bc351534589da11929a1c425084e4d0608f831ea67f1a340cb52efa5de329a99ec5f50e6502ce42880b2a677109421384290502006c18f85f105054ce604680b6a66f109421493358cee028c15d5333898e1a1a98dce9b263610a421385e705054cc63318884a65f4c5c74d532d8022115a98fc667094d4c6e74d931f08ae4ba498d532b82260cb498e8983a386260a98ec5ff065a4c72994c4670bbe14ba993c52f264b20ec46f531ba636109c214884309394c8e2e780e3044d4c8655d838b157d4c7e213842900220a0298ec6e526194c6e2138429263318ac02a8288a62f109c2148842a62b19443bd53138cda44a2988c01901a5118e3098462a61f024433384a8a61b1d64386530b82521bec18f53098cda1a8a983c49b260b00cc22b530385860d5a980c4e708ad4bfe3d386a29b2338341c88d90915322a449e52fd8276470c3864d4987d6352205cc08d01714bee3319178988f13fc23f4c39987630e41f68c46a5f300f423352f78c3e11f297ac6e9023214ba979cd3d176a0e246a552f1a5da0eea977d2ef070e0e345d952ef97220e2465452ed900620343bd52eb8e421062974c42708524b9e0248280a57315c495c52e5883a1e3c49a4d45a5ca352c1f68d44a5cb0fc41fb8dae87971e440e083ca8deb1be437a52e38f1e1ef2970c0af048607ba96fc60d21dd4b7641691d4a5b71c64395917aa5b309640bb85d725af1ffc2b452d58bb24b4e11684fea5a305dc0d752cf818e093c10752cd83a61e8c2ca52cb90421c843bf52c990521dfa963c0e501ce00928e3c5bf1052471a962c07300da00928ecd1d908694b0e0de878f078d4b062069180a4b7097492d52bf8e9a0dea95ec8290bb14aee39e816d06c54ae60b487370ab94ade2d19216a56b1a040648b82a42f0fcc90b52b3a1c200941838376a5630e440b392af8e720d8a848d2af21221d7486252af8eb21d7c84952ad83ca079c7a852ab8c6e345a0e1c7370ec9049e0e182088247049c091823ca55314cc2b152a782ba08226cfc16702d2367a6e9c78f0f1a374a952c24907ee20641ca8430a54720643c6859d24694a8621281c704794a2e94592a11c6a143c71252a18a1a145c733528b96e22d7c2858b48a4bb018492f50d1a1a24972066c5c9019a4a2c012529f8d8603d4280527782da49da94ec3c92427230c466465d8f22484a32dc65b0bce197294dc2a907c5) (ReplayFast.packedGroup 6 0x41d47d6832d20bd521620a871b234d31761f483f507ee317297fc16925fd07ce1fa946924d207caa41c5e90d8952066c083f9188534661fa83f7193530ce61983f91a3151fe1fa83f7193151f633784bca8f70254049823c862f04941e78316a8f308c41bb448d8746123243ec78d0b4206fc43e547784560ddaa3ac90d11a551ce39b8169267f4cfc3b454718b4237baa37c56d173d51b6400880b262951ae30d8656a8d309141fa8430a8cf17c42fa86c4891b05a439b8573049220741fc89312452233c4858973091951962e781c10f22247243ec1ed10fa45f2a31c395163551861158566a8bf06f4915545d86ee0dd40be9132a8ab201c405831328aa0deaa2dc5350acd516639492c8a8af15042b1545584620f92a29c03502c1514618283e0a89f1724108544d84ce09ac1ba493ba5ca1e3c1f9897f0f75247648e893aa897186c32a543b88d250ea9d2c6bf2749442e2b882472215512618683e08d1b1a349d752ff849204d41fa92fea88f159c2b1817f08f5511613586fb0bf54f661c593d8a8870cd481b5441865a3fc2a1fc05306f550f60c78f948ed7438c2b447678ed61fac3b3543b8a6a158aa1cc53521e520e612c917682df05bc41c54378f1a06fc3dd943590fa07b2a19c169245150c6120898ea2170184885542f8e724b92a16c18106f550ae400880b0ef550967d09425207d50a618f8352a84f012c27e5425865a3fd245fc41f0e7a22fc95d5423860a0d52a10c2290b2950761d183891b55442e0b4941d2216066aa0ec57302d25072a0fc167278d507622d941b8e6e157a4b8c95312e1506645c8362a82f23940c154158e720e443b45413903248a2a08c12504791efe3df88cca11f1a340cd4f378f6a1ec48474ef59e8e3cdc2668ef4a81f06041bc540d803601f2a05cb190a1a35caa04c22b0ad1501e11585d8a7cf04949f35405848a500e1fc8930a803247446653ff837e48e494753fd831e3eda9fdc135032907c60f8821503e51cb640388010e5906764388167032906660ce821703314fe65f48ddf0746386a9fbcbe3073a38329fac3a517c548a61249228a7e70cb47cb53f19746344c2b88d06a7df14dc01253ed83a60f929f5c055226525de39c897724b94e4e9c98f16a7d310c49ae8768a7cf0f3c18e53e58026006404053e38092011c1bd48e1865a3f0a445c88b11c2444a9f0c57124094f7e08f831aa7bb23940b050c18eb643029edc15706ad4f6639c8768a7af24dc3b453d592e625629e9c24f04114ede309899683eb099c0fa49899032262245ec5cd117949961359264a6f3092c9db47098c021c222f2c56d0bc943ee19a90faa6e718049b940bb805202ea999c5fd26f1434602890d0a4bb091c92e4993a5d2264a132c32d04c92236196888c879b10941e653238bfa4cca915c421264507060e0922aa3a7091c8e9512b884244aa961c3f325854f462dd85d2a4070914901492f84c624ba4f6d3d113da299c1f589fc93db0fb41fc89eca7a3296453a83f313dd4f3e04686630549162e2c584be9adf093c6b753cd896203bc27e52838e9e4a0a9e5c61b0c3a2042983c607260d4f2630390eea78f1ce41b053c5855214c29e1c5b11af94f061998f16a77f014c23c53bd846208ac10553bb809e08f29dcc0e30d6213d29dbc42d226e1b9a9dac487203d4ece37a831ca76303ac11e53af8492065a9d6c2670c5644d29d5c9dd0bf54ea6122824b04922aca9d3c92912014e9635d85fa895b16b425653a38142163c25f53a19002201c3ee527190421dea4c4c59d0f1a4a3c9518989042a49c29cfc7290f0148fe122923e81bb036c06e8851016d4e7637282fea7370eb40d853998de21cca9cbc90912dd4e460179390a72b0d24481539180921786083807a88c316042f08460a71f31f42258c70911b044c372888d26394e2e15492c0a7130fac09e538786ca0eea9c2c02f020e01fa9bec03323854c06305803726014dd649f863ea663098c2fe9330a61b0e5497fc19710e610c2384c7af0e1148d6371870ca403047c0b0446589da119213cc61500760a3c13c51fb806206a48e1c049010124de4b9893688cb010430c8464a1eb1b8c48290f4906f20dc8aac8e926dd45361d2898e9cf3028c33b84c081c31bc418e40dd81ba03844184a77a4621ee24c0c721077d24ce39787e0920b470c38748c381c64932459c69b0db9219e40f842e907f48c43dd478585de0efa307c66d0971179639b8169103a0e8c21a88cf10e2242c4b9819b091b157c24687688a631e8c0e983e289f30fe41f98bce88bf20643c69234887701549004439904e1e0a1e6c8230f090c0608986e5065a04ec8aa8300851308a48fd427590524752013c0331e1e00cc01c8ef710ce09d441f83331e0a0cd478393930642045473c86e308aa005400985250a9e009c78584bd097e15fc2c785b70b1a16d42988907113e0a249ba82c51e290a2618b841906d20d9c21c843b047a13e44084027806600e477b883f06663c1419a8f0727260c8408a86e308a2009c00a80110892023c1448907120220ec45988e9058a3c54300866126de0f3413082631dfe3c041b29385062d0f36275800f08be1792144c03300723bdc41f83351e0e4e4c19081150dc60054224852f12660a242a98eff0be2183c7848261063a187c1e083cd1e263c042ff914c907f))) (q (q (ReplayFast.packedGroup 6 0x1b9aaddc879119a10b2adcc7410e7e17ea92ec24b0712311492e54858d265212adbc459253d56d639b85710ed156ce1da865aab630ebc90755af8b7a1742ad6c7430ef53bee2348efb2b5708dc280541b82d215c4a0d55a988d21272949c24725251fae3f58434ab4b1924ad255a7896e140aad2c64f2269568e41087dcab433d2c1968f56a7e74fcc7ec559f804212fa389c71324e156763a18568ab3720a42e8559988ee5224acbc627102156569e58652ab0f3514ac355939052175aac8c6371965563e13382e4a817502cac68b0f0a162c4aac6c5170a1e3572a05d40b1ac148f691e837aab17013c23c5589849610caac3cde907d2370a454c5cf08421ac445482d4ab0b05d40d6558380fe01140258500ab0311dcabfc47d009e13faabec04b00fd52ae1168233018a4f4ca558159258d536e33984b886c3233c46588b91182536c1b0557b8ffa20143bf55798c8e193489a55778e5e1f92abac4150fc955ce3909270aae3192c3229134827f05d41df413984b24af2002c13f000a04e2ab7c6030bde19ac8a78654aadb08c411b80a4aad70fb460f55698c16138c3514cc7998e308c1f58cd29b67318c6d983f31bfd558e6108ce107e63312aa6c3ed193143ee30090faa6e700b49b950d182424342a7ac2af2a9953263cc94f4a8b7091ca64541f8e8e516aa07c391283d175612c85d4a7d720a48ed538d8e9e503a93ec62b27d5132e265938c81bb172c93e408981120372a9cc72f06ad3686a9c8da12ac637ca6d0c38707423682ab3d5670a45558e1c78d8eaa8b5514ab1838f07423632ab1cd9b070e379aa88c6d12a213dbe26984c71edd548ea9195692ac637caab4c3a1074a2f72ab3c8f7129155962a48356aac70e7c5ff5561802a006c040461b8c36181c32b555f8532557644788ce999333246124dc59be237141f58c82999333241f58cd4aab719bc25c5559802e007404055578c7254caaaac1a30479554e40091daaaa3066c439c8730859553e0249516aa9708c42ca54f9a9f2552aa18c639286155360e794c49b7b10548d34933882a24ca6ddcdbd1b76141c6df554b98e231dc2838c6eaa93096c8a15527aa4e3c42312c6250505551e15494c4aa6754cca78554599a633b41c58cbaaa87334c67683a31731550618291b2aa7f445c0d7553d973633541c48cbcaa77055c0d9553999f233541c58cbcaa6f402478a828b1fa93e1e26984c71f0d54d68ac9173279d5486a908f14aa67257ca76553181d20432a97c065033554b631e863b1829179612485e4a63f024498f552b85163f5aa94cf5f051e3d52a93d039051e3f4205ac08d03c602d2a92c27d0779546ea8d83bcaa472e6c67c83a319a93f2e812828f1f9554867ea828f2079547e4b3889aaa3b0d5ca8dc36506a95466a8c8f131dfe0a347825519aa320a441458fd2aa333f141479006aa2f189489955158c4a0b7c89955139e0e405c1478fc6aa23186ca87c6030cad54366718ceb0a0e3392a7bc3eb29ed542e6ef839f17d154261de833d2859541e35d9129291d54162858cf0aa0718f431d8e52aa033f841478fc0a9ff3e7c0c69002a9fb437c0da505789da415aa7dc41d28c953e6a7c85110a1631f2a7ccc830a0a3232a7bc1bd24d9420e7bc84c9210553d620483e28b0f1e442c354f38e6e4fa2a78c81f08694f569ea86cea9df256c36754ed903e1b3aa75c81f0d9e257c8ee54e9845608dc08654e78552071c20583e2838316740e054358f1e06f4a1a54e58f1a06fc2d08584a86b50d43de54e3849209145c554e1863e0d52a6fd4df07da0fe462d54df99360fac6ee5429a8520d5a3dfc3f70f7e51a2a6ecad71679527e1188237014a437a407c80f0ce20aeca4f809b0479536e10e83c6a3db07248f541c190320fb40e091ed25c51d9e382876725491efe2d187be8ecf4d743b3508f967a0fec586427b808209ea0e1c169211e070aa6cc15d0421513e0ae944ea5ff15c497f4ad795ae2b641f98b26a9af16ac92d54d58d024b8aa69c22b0bad53462de87e0a99f0fbc1f88c6ca99b00bc069487d87f621f20f9c13503e551c6a388df495af0fb41fc8ad6a99709648f14933900e20042de8932a99309241208ad8a98f19a435154c5880e0f8aa61c71d06a1521634e85fa8e5b201ca4286990e5a46ba2d7c5af0fb95306a6094c316760e7455f54c3872a0e5c56654c196362c341d18ab8a853101ca144761926a1ea43b054bfa4d25272a3cc30528f20f82a04d4090bb11cb620a872ca97b104c1a85321a97a4c841d18391163d52f659d8acd07122c8aa5dd4bb07ee0fe456954bb95d20fd458e54b98a1a318aa5bc2290bad52d640e881b167150ee405943b274952ce7878487203952c600b802101a552be2368056a623004498854ad86121bf2a55c413028e0822a54c3f927fd529e1f78daea94b101c1829366a9470abc05254a1903e10c2a4fc09f2915527640e8430a9370fb4629549987d63732a4bc3ed18a15256311847ea9273e8c1968ff6a9231bc418d548f81d613f29f4c81d27d15076073805697932f241c58be29b2350746c85055807a00ec82a50b5a16a3cd624984851e6942d679f8487216936a639b87391b5152361fd8e10a91719c415d53f7a7ee3552a44c62308ed521e073817d00ad520e2f39482a0c30ca48304db59c1e31a41f98db4a0bf) (ReplayFast.packedGroup 6 0x128e75984630d9a173c2e684a5094612ac26793a71da2123c3ac851911f215d2251c4a508c615ec75982070902124c2478eaf1da2130c26b8ecb0a5643a4251420788c61b3475985cf2bc613847688ecb09ae152474b852b11fe23f447b89610a32148487d84d301f23af47468207006e026406944e19d664dfc48888fd0a563a92255ced7091e162a252ceb308c61b342e784a5091e245c23184cf1d66129424784e0894b118c25584cf094912ae2558e8d094a3acc23180370d9a17fc2bd85cf0f5e169434189271d9623dc26d85190902115a255ceb308c61b342e784ab1cfa00cc02584990a7e3b5c2d2892711ee147a255ceb308c6146c47d892b0b4a129629f8ed688c7118c2618eb30b9612ac29684e709c613647468ed71d961294475883b1256169c29581e31da2150c74b451b8b9e146a296c4ab1db5146e24995f88957118c28d848f1d664dfc488891511b223f4494852b1daa14b474784db1d9e12ac75b452d8986172c2528ecf09ae3b7c2a185a703c63a6228dc48f09863acc2e584e709c613649bf8911122a236447e89290a56146c2528ecd1d92169c2a181e31d29146e7418e8888c757d4758851b1d66118c2cd95f689c33aa49bf4463abe23acc29c857b260a126429680330b9e172c3ac937f1222244c4198ec112c6118c2a18e871d264c7475c826b02521bec2c995d50a66138471e84c51d7d164e9d284fb0a02026429dc0f3004914e62bd8eb31d4e1d649bf891111fa14ac29c854f1d163b0401c911728763b4c29d846d08d211ac73d85fb0f36449c2c8811d0142009229dd5d5226216442c988050462159a29cceb31d4e1d64317857b1d0200dc877849d153250ec29d85390a66575423693a52bd60092aeac5cf0b9a566c72e543b8b9e172c27085d1100220a4aee8e629533173c2e58e7b08d214cc54c4e7b8b9a566c55248998ba6096c069451babea3ac428d857b1d664c1424c88991cf614b429f88df9d8224449bf8ec311be3b42760c83311fa118c2958ec08a5b3b142968ed69cf715ec2e785cb0b9a166c268854f1cf62a4471e8e45287657542e94e7b8b9e173429c8533151e38ec2e993a52ba922662bd930509323acc2a485430b161344af38ed3113214ac7608ed10a5b118caf6937e8a3757d4758857b1d66173c29685490a86162c26895e71da622642958e7b1da203fc9bf851b11f323e448a4ed38cd619b42c8458b9dae3b4c9bf95ef0a5514b6afa8eb10a5a3acc2c595f79d524dfc7534ea9922223f42958ea50a7e3aa2751c3f9246d162e2bd859b09a2173c2e585cd0a9e162c7488a8f1c7639142e8846b0a72493c33685fa9d23173c2e584690a6638f22c5c5cb0b9a57da296c62f0af6172c2e6849d08ae445c0098e910a5a162c2cd84d12bee153a296c0270a5a3a9a2c5c0a70b9617342c58e151c2e14cc2d58ed28b173a047528ea90992162c75155f981fe146a741c4ab05823a0a255c5cf0b96024433384aa91bf118c46f883b0a5557d62bd84810926123c757d3051cf915ee2bd86072bea3aba341c661094623b434155f5891e3a9aaf1c5cf098e128c28c894991ee239a2edc6cd0b9e133c3d7851911ee25242ed49178a3223ec48b937e8af7181c3058eb32bea3a9c2bd87592bc657e405385cf04421fb441691510dba17448e7880b100e1adc2cd82c30ef61f7c7358c8f1bfa1ec493655a9904e1b72623c8272b5915eeafa8eb30eb257e436695e30c0e179cafe857b006e1734b00849d2b5250ac9f592bd105208b4129877b01a64c443a18099188d56a62e785cd1cce56a473956019c5638d4affc8292b5957f62e785cb089a139426d8e231c5e493c2e8457b9d6617a4afa95e32bf21d6436680370b9e15ec08385190986133c2638ea91d46026489485b101a53a862d595da8af7173447a88fb1066245c231857b1d420614afdc04b09320202afcc60b1d61578e30586070b9e3ac474086cd09a6146447a88fb11b224ac2528ea3089e578c26b85a51d51578e2e795e2abef38542998e16a6eb184c231875910664dd2abec033093255f2afac6071d5d57ce8718564a6ff17349bf55f1858e3a32252c5cf0b96129275bc2bf1d6d14ae37185cb0b9a14aa9d3c5cb0b9a1b8c2d293a70a5516962e587af0b4914b62e6818f0aee14b4af7c8fd1221162e336858aabdb245c46f55eb8126026427f44a38b9e172c33084a288c7173c2e68462894b023c252451f8a3e03e403f452d8b96173408a852cabd3140472c55e78b9e172c2e68e3d1c8a445c2e9846904561592af2c74322dd578e70c8e13120320b486748998b9e172c47f890111ee24a428c88990b490bfe37482fe80d300a403455e190524652aefc7b10c021a12a0ac4270e8a2042911c691244525de2b98976a29b091c02f914ca6f715cca0a462b81464dea02ac0550c55577696985d2abb709642e955d98c9619142fd55d790021402aeac22d0a012bb65768061172118ae315847aaba701940318ab8aba317bc2f48658ab9f1bd418c55cd9846017c5c046f78dee168c2ce8c928def391472585a118fd1bce37b86f3102115ae3a388110dee15aaae5c621050d572612082431585571e4b8917cab8b2fa459f805f19c51bae37686eb1021570e3728119273a22c429755c1a2521e8433b83e2ab7f194436e519181c64642adec6b104de)) (q (ReplayFast.packedGroup 6 0x8a42a085da8437081c2a385cf0a56172c8a88df9040e1bfc3f9821b0fda576c8fe85d11806322c414882d104a398c73085751cc9176e2ca87fd0ba107460e885da8fef09340d746efa4721eea2bac3a307f21fdc53b949c8a5714ac4e087fd040e16ac2e982291c8914ae4e087ff040e302c2958825105e23e44bb85750a6b16ecaed452b981627043fc85cb04361734416882f11fe380473687f70a5638a431b95328a57302c2e689c1105a172c47f8e6d105e38043fb82070a5618243028ee10c723412295c5cd0b962a844e088250dde20042ba93d10b7614d429595dc91ff27043ff820711f315042a388f90acd1fde10386ff0fee086c3f686cd11fd369e12d8c938a8e174a605c9c11816172c2e688291cdd302e4e085cb105220b473a88eb1c62144428b8e4f23f22db2377c9c1105e209441688291cf6081c37887ff0dfe1fcc2e5821b0fda17343778e711c0239bc60595db0b36324c73f837d0716487c6d34c938b9617341f383f907da324c86a8dce9cff1eec918949c981717342e585eb0be2302c73f844b0ae939fe2e685cb1cda39bc71486530ae618dc76c46ef9382081c37787ff0ace08ac49485d29cfb004c22b4e7b840e1bbc4e087fd1252165411485d29c8b15042ca4da38c121a8a54cc51f0bf612d42cb4a7d858a433a4e0c9290ba125de2e585cd1c020e8c605492b874e457a494c547040d249e0e987a307c10ede1db82570885245e4c588d5086507ce1ca81f291ff10d447dd35d0ec515ee4a390fe840f081c3cd857b040e1ffc2d5929711f308ac2e948eb90021ffc77d48df84b620ee2d585d28af7081c2e785cd0af616ac2e885d3105a096c72d8b590a2e145470f844b1c7515ee41d82070af6173425685ab0b4a17448fe85d3249e20b4114822d04b612d498491270a02237c5478b4f1c8e17ec28b846b1c29237e2e688df0a2614547158aa32419237e2e68b6916ca2b8434085a31dbd20ee10388010f3716ac2e846f7876e0bd22edc1cd0049164e1da81b28a5b46842fd4225849e450a110c39112ed081e2e585cd0b4a088473882071cde20a42c942078b9a172c2d2822122a2380429682070aea16ecaed854f1816112c09682251c5115d62e685cb1ce2164c4168e6d22a23804722851516c647bc12d86f70bb6174a29cd2bd0e865182110c5a522a214b43f985cf0b96086c3f682210ace45bc11585d3257a17642cd882d0aea16fc29c8df91916300c7318e651cc238f41d183f90d021d1e91984308a7308842ba852d0ace08ac2ec882d0ac615ec2e584690a7243bc98295488aeb14b42b3822b27a108862d291510ffe202c3a185d123b6473c2ec859b045a09642ba84ff0b7608822bac52d0ffe1764115856504b217442cd91cf23b61d2c3a18747101616948a8857b0b9616ec2c5866d044211a42ba85388443173c2e5822104361fb46fc8c8b16b638f46018e631cca0e8c1fc92e10d0749a4218458bab3e17ea2bac6590db908961d18573044914b62e585cd0b1614b42d28e708a5b45442e685cb0b1638041038eb30ff2086c2c9882d1cda47bc64983f90a5a1ebca75452d8b9a162c2e5852d0b2620a441691511c0215ec2ba82070bb6195476e45db8b9a172c8f78c9307f220b473687f3043616ec7228681246d164e8a885cd0b9638042e891db239e166c5b18c9307f2164c43c88cd2405164e2e585cd04424b848f08e448b1714b42c584690b9e172c2c98e650b4b2094ad745938b9e14b42c584690b96164c2258e3c8b27173c296858b08d2172c8f78c8b22a237e41fc859304b62d6c11087ed015e168c93645938b9e11a42e591ef191645446fc87f30436174c8bb924127a2166c7308e651d221a04751458b8b1647bc8a885cf0b96088410d822b045a096c12c85692b3a1ffc40585d12b5e4784280859b1cca38f46fc8e631806322c5ad83f9074652fc97045758a6a176440092bd22ee17bc8a885cf0b96112c92086a30aea469423791bd046e06042808da31c7a37e47328c031cc20e241de86811d7515d62f885ef0b9e172c2e68e590a7a11ac00f84bf09f514d62e785cb0b9a08ac11691a51cb211ac35f85008a5b15ec2e785cb0b9a14b42ba85bb2bb617442e987ff100220a4416822b04b614d42c986530c3e4684af44593840e3b64248848308aa39fc9248ec68a6b173c2e585cd1c52388453e85350ad213fc239852a8aeb172c2ba882d0a72096c2c5c53f0ba515d629691510af6172c2e685d123b6473c2ec95af0b3614e4117858b0aea1adc37984ff0a0216942898e451522164a2d2c6f30b9617344e08b630b27158423991251021162e2e582210fda378c7198e1718ea2d141fc80af24d915d62e785cb1c7a144c5ad45398a7238bc2ba8e168a7314e45b5851116a114e628985171c9914b611685d30bb220b42dd85cf0b9614b429c8e211c2e03ac2bac515168914e62e785cb0a22145c71e80eb16a114b62e785cb1cc238bc72680eb0a262daa295c4af0bf5148611985988a3f1e6c3cf85fa8a371adc27f42258fee086c11287ed267d13860758500895718743a385fa894b1ec472144a385ae49f2231c2e924f9081e75984630d9a128c2708207095614fc25244ab89c2176a252c5ff1dae4dd47624207894613847598463094a081c25544e1890a123c76144a5899e4e9c768848f11bd) (q (ReplayFast.packedGroup 6 0x58e68e38a32abf3105c13584132c71105e8a88a25082e28d4afc83f907da279cb188a22abf328c420b9643146a1bfc8a88a25103e57e44f396310826288cb1e878f0f72262c46a886704d60df40ae834eac0350e451055f9882e28d437f9151144a57e45179645254957e68a88a251462105cb218a350dfe207cb0c8a230f1e57e4b0056459316235490155f9ac32288c3c79151144a091440f841b0b4628a42568729145628cc2e786a92bf2288439c838b126a232ca0155f9a2a2289420d826b04ce38045168737126a232ca0295f906fa46b44e65643946a1bfc8a88a250bf209ac2f68267143e1ccc1fb8829238e279c1228931119623344608953254a28bcb0c85ab1446175c96182f9045648e451052a58b4256c2498d151144a0fdc135826712624a941be837f139a46b4510563184d609a42058eb68fb30e4c4ff4417ac86105c3ec87cf0bad105e20b8a312c864544512826b04d246cc779963105921f543e585d6882f105c779d15105e9105e20b8269018a0b243ea854d1de5590e8a8825b05e9590609a872f143d58fe41791ceac7b09a433d868105920344514563b848e017c0ca563982ba0d52b1bc15706a558d62dd854eac33074cb0c563384b647c2b18c81f014e03241748a2913ce288c1f581bd24da47442d18a34ac5f1af4172562d8e0a18e43f9554daae2459a3c9c8050ffe1004aa683e08427084c3c98354a4e31c8440295a524e158ae1478fcea37f209c32891bea72f56d49cb941a9d1b1ae474656298e8218b2b13c03300fd20fe40c883f085d5896069921d005e4b42b11c3f7190d588615e83e4ac3f1e743d095d8ac3b1a6436e49b781fe26dab0dc3f31ab1586613582690f460f92b0bc245048626cab0ad3a90859584e28a85071589584630186a2a62b209c98a5363883606fc9b1560f8e8a0de23c4c78b0f12221a8d3c799081a469a3b2c73907161d92a32c41d10365192b06c63927d1582e40d86370441582612494f0a8cb1aa4a325607815e0402b02c399074a2c6ab01c4372a25580641f9202abfb101c182834eabf30e8ca0255f78c7256d2afac22907c557c62a5877ea953091440f94a8abdf0fe475955ed849a0824af4c2310361579e20992a6a4d30fe494892692549578e1d8915e81bb106c06e88d3240557762508d92abab09140df81ecab631e3440c87baab5f1d14964559fa4264b0aa1cc74506e93ade0e383dc8af722542bd4d49a872352230cc30506ea0dcc4028eb684f7186413d558f900a1f7aaa6c2290885536e40d8639229953560578ed4a97f0c141a854a382ee15922eac8250ba95186118822b0419512635b84fa83fb03d40fe4dcf860a373a042c0e119820494042543b875e49caa1cc3f91871352661c8c5d1a9150b61d283a117cd505ea0b8fa506563e62a0bc329066a3fe23e3c7d10f8e20429ffc305077d4fd60e794a2a74f0fb49714cb9872a0e0c65c419d833a233a9bfc6690cd620429bac39d19514d7e28a850715f11a7e34f86950bf5376e209821091c71f9c4714db59b6a4d7c62c83f91bb54d7e1f5954c8407080c8fe533d8bd24cf294ec17b02464a742ec533f8136027433c52fd901620043c150c1a0661d6c81b50bfa18242fa94ec7ff0acd497e5f383f1179d493e050823ca4930fec6dc49c39386142454d52398e8a0dea919cfa106523fd2237c46f287217ea918c0eb01ca12f2906d0070eb2402a8decaf307162bba892c3c326be0a9a87dd31f21ce24ba874cf5f03c63e8286ac4dd261142e63ea8da29f0f4fac09c807a9df71d0c2b34ee185520b9276fc38f1a75255e4ab86ce9c031d3ca1648e39c024702329c019002601fa2f1c6730b1a12fa09bc5f10bd6194a054c58d29b5003e0c78115089200b401e848b0aa63b7c2f185df08ce238c435884f001e04dc05480669dbf063c08a802d007a154c297890710d6213c09b80af00cd3b7606d85cf119e234c4388863044e065476dc1d902013b663a295b09daf0fac8ef4ed5837a0fcc0f74ed18b424ffa1dbc82b076d3b3e1c4925e989f151c1064c3998723174a678c4e9d9b15241aa4ecba29209843728113110a20c413b939c9d931bd418f4ec78bd61a8a762c6e3022a4bf2761c2dd22653b0604c8ebfaaa6458275ec40727893aee6c88c149d7308bc11c81ae9d6f08c41f04eb3903206fc2d0926c9d631d241bc837b06120efa757c3eb23be06f494e4ea985160a3c3b44ea78f3a5122752c81729a93a8e3a287829d3317bc2fa831d28b93a5e19f83be9d2b29a40124e9393b20092748c73725ca25bcada4e8f8c720a62622c24918890bfe40c881d1cad046608c82fe9d1b202caa783789d1719b425f4e8997ba363c1c18d4c9d0f505c11e4e8384d20b22740c6031cda1a8a73fc3a127e939ee60a839f1c1939c67c38f8f099242e2737c39f183139b62f785e90ca9398684b84ed214139162f985ed0ca938a62fb85ed0d45387e134958e9c0343cc86e4df9a50649f49c64dcf8e8a0dda6d8c30706e5302e303861f092e1962346c81d02d21a34ada4aa1a4c2082253bc3f31b612706a4287de92ef098c046883090ab215409d49298906154c70f48ff8c164c2247cc4db0ff300dc06941cd839a04aa3f9c7b90fe21b3a3f6c22b22ed176e3a185628aeb1c9438a85fa8437187c23b4207840e086c494852b8ba6) (ReplayFast.packedGroup 6 0x16b41798a2784ce09a41ad94b12a261b5c1644a21905a168c8f08a5a923720b44e68a25144e288448d85a323c229a248dc91b202928864e68269014e0b2434d8a20944f27341799616923706f476a8877123647cc53781d70b5a0bcca588f5a944b20b48eb858693eb099c13482c90dae1a6ca898a0e8b0f480c4668953103206f413493a713ea49b226fc9cd1446075c4f68a67037a289451381d709be0bcc0de89cd14ea17b42fb8269155e207c8ef926d11a6029c46482c90d4612b42c38aaa89bf000c4e682cb05ea271c50e8267105a0d6ca8984df00be455c4f144df84d23cac79786d70592137ca5847038e0612f2513ca1d153e289c4e3850f0a122abc65a8a94944f000c4e68a75153e1ac4122826905e62abc40f926d014e4fac1648ab10cf60e84aab4a258b36289452b826b04ce174c115837b0ffe1742512c1bd139a29d41228a1d000609ac133826906b209bc1c39045208e413c21683c5119e234c45c88c925762a9c8f88a251556162429282590a720ef2512c22b04b214cc77d83bc944709ac13483dd04520f7c3fe85d8944317b42fb8a690d4602bc17989b2943f091491b49cd85de27324ffc22b0885255e4ab928e93eb19ec05382c893cf09a47ee435b803a005c1ad49cd905e0bc48e791e11349270e417915693571a8c16449a58bda17dc13486a329620b224cfca471c0229b24cbc28b1f9d257e4e591ad140524c613396032a31227e2e3957691071c843c04881904e56fa3ecd4ed12be219a39dc24b29e104ce03180651349000e39d826904ce000c40082e5045a4f44099473ba3c204ca381c5ad0981065e2868517153504ce001819705d60ba4099827713851a9e4de80af13e91996133857baa523b92218c23705c9105e8e38151077d0f261f6958884ef141c28a89bc832f000c17489bb0006099c134819715261ae417281e9845a45da0cbc0030266143c545413381ea1b0c70f40038266279c8a88a2504ee28d41fc819700060074133801705e627fc0f48e830dae544c1adc83900f507a613b8a3522a2289409989e72406234c431887b00060bcc4d583f9105a091420d80a729623acc5179619095a16b45118a2b0bae06f42e780db04b207a41138101030e273213bc003032e04cc134869905920bcc93394b0832f065c51a827724ce28a20ccc13500be06620cbc1330f4e065c2038a230f1e279c0de9151144a2064001827707ce0914363882d2406234c46588cd10f623044a983c923ae48fc91b82fd933215ec9e7427780060bcc13b9151144a04cc4f389ab015e0bf451a8819032e101ca7b8a22832f28d44f39151143e10640cb9619145d0bf61f39151144a04cc4f3824505f610545118a1f247e1f64add4277898604cc4f3800322a2008c00b859b0b3e168c5178a350f2e20b496e85d50d3210543ee89ab296227340b08a1f2c821c8405787d9077e3d32139c0d10d363a0a099d11b0007000c09985c513cd04ce00182fb1446105c8a88a251462207c135824504e60fac20a835506a204b41be843111a621ec09991ba84e7000c50f8273026a17544e64273a2a2289450f83f5048a28c440f87d90862232c460800305f6288c0de8277078e1e1c13942fb84d609a420691b284ef45445128a1f07ea0914518881f0fb210c4469887b000609ac13391bb05f2166c510882504e62014a69837a84e745445128a1f07ea0914518881f0fb210c4469887b237604cc2cd8003082e209416287dc8267166c00184170fca1a84514859f145e20943cb87e08007105c5189151144a28d4a5e89e7048a0fe40018a1f1262234c465887b1182065c5179619144610649618133065a406a0cbd151144a091449888cd12a6234c464887b119e22e43ec83f904ce06fc2d0878d254a45f493481ed0b0a28cc4e6832d0a4a3b64af28a2124ee28b2001ca3522a22894a5e89e707f2091420b8a3104d657e4a0188d310f6000c1aa812d0266288cb0c8a2f0b425752099d151144a46ec2d185a1145228bc2568a2b0a1e58cc4d54003946a454451294bd13ce0914afc940311a2256c46588c111a621ec467897306420fe420b8a31103e267c12f8267080e288c0de92c324760d6c1a38133139a0ea41da89ff1c8a2884519863905f60bf439c87630e06065c00186a704e63ad497240039102220c434889f054a000c046813b03d1065e332867d0d9d04ce8a88a25048a500c4678973103e09ac1338133144238041d58a2d146657dc4ff4133a2a2289412294031196230491d92c30f1e06f4466895311a621ec46788b907f2207c4cf825f05f60bf40b381970266289c0f787bd133202349e78997113a1cec41e827706c5289e8a88a25103e166c2d185a1145228bc2568a2b0b9e1aa428792e513561ce413a8a32832f454451282452806234c43d88cf10e246ec0cb859b0b4616845148a2f0a9e14cc2258a2d0ade289a1add151144a0914a0188cb11824b0c469887b103e09ac1338353025a46ec2d185a1145228bc2568a2b0b9e1aa4972873506ea28841ad8fc4abf3105c8a88a2504d6099c1be835302ae27341d183892c0228caa5ec41704d657e41be87d9297a287a3ecd1510fb22892afcd63d11a2256c4668953146228d4afc8a1f22a22894b188a2307da207c4ff91ff14521a04b169638ac7b28d48a88a252c62288c1f688671461))))) (q (q (q (ReplayFast.packedGroup 6 0x28da534c38d0702273a531c26704d22986a808f0094b70924aa84a39807e0f9c553941314d928d621b83b8946701e498246e99c020ef2181c6e9060528c674d8ead051a3a7a11ac235102128be135826724710f2640c83c8945b0fe49524a2b8b3a5772514c819274d289e2158d488b5f1e5c2d749ab903a26aa512c82923c1288e1d58dce91f3026447c49f582f236c247fc4d911fd1c4e39f871288131024aa040f18596000c07849ed87e650d23dfc8190f7d279e2d09436939b541c27049ab87464bfa0f9c24903e522fe2e688be917b107c45e49a587d2533a4cec0f3295d260640e93d892af09ac133816702d2280c7008a1492370df41358267071a0e94523943914e521e62b8816921a5217602f8100807f00fc2e280030596246c43c885d05e921e643c891ba3a200fa474c023002e17540b04879807e2094134869905924414a58485da48600fa31ad1ad13a9185e52c81bd13dd184639789808b171684948458791962284469842101b2092c373835d044d156e40c95892406269a26fca5709be59144f544df93d62914952961914a11316167893485430b34422427386f6280a01fc03f14462734001825f098a130c13984df1412287450282a110320bcc516878f143219ec355891b240609142ad88cb119a53ac10388c125ca254c30887b90bfe185a2adc5a10b0d137e13984c5007e288c4e684df03ae27b42c582f3145a19ec31a8a7110ba15fc2d0855b0c724fac539486191d24c7a42eca6f04b616b42e94635945a19ec261825b0c6a298c8f885868c6b480c46689531196230412288190006097c35594eb0c6a18c431c885d0b0e168430b485da7d6299230bc4470f1e4b0c91d87b90dca199c925930e8b17273451184df03ae27b413984c5000629d412282f3145a2abc33d86ab29d618e49f58ab089bf09cc26f899d13f9137e26282730192288c4e6858b13da137c52c83f1289e28ea26fc3f707da137a2c5c91b04e5156e0018a7114de1aac4ab4273898a288c4e68003059609a417a82730d3627b416480a70ab6162c4f789fd134e206406c824b0866234c43186168b17000c2c589c701b2288c4e68a752c2e0b2c17a84c504e6156c134869b0592029c4f6885d02022184468843323a6204ca6589e290bb288c2c589c700060b2c4e682f5098a09cc2ad805f1072278a2c5c9cd1446000c16582f5098a09cc2ad89ed0b1626cc4d280031366036452c9617059609a417a869b0592029c080885d10f23b542cd9280934b099c02c805f2a26275436d91568b172734511800305960bd4262827304d21a6c16480a713da130c01f8eb3144a279c3338091261e439c153455b939a27b45048a1d140a28944f244c5807e288c4e684c50ab6282450e8a05142e0a84507859d0b0e27942c589a90496131c951458b8bda17dc13482f3018a26aa2adca230ab60bcc4d2455b939a156c8f789ec8ab7000c16582f52236289a262ca23098a273450480030596156c17a93c313da289a2adc9cd141217b42fb826905e6162a262c03f1446273400182cb0bda17dc134855b05ea1a8c16480c513da269450e8a05141e27942628586934b273400182cb05ea09a42f685f70b171a8c16480c513da26922adc2f304d2156c2c582c88ab7288c01f82f31452273400e8017058e1b5c2ad84c90cca01ec7ad89ed039307242db91ea8ab7156c1ad89f4945309a450e8a05141e26a440c83c9119a254c2c582c90cf613149d3458ba78652c201fca23139a000c165803f0b1628a44f7458b8b1627344f6899d00060b2c4cf458b8b16273400182cb13fa28a64ce899fa2360bd24cec5ed0bee09a406282f31339162e2c5891b8bda17dc13482f3123603144cec2c923fe1a8a48dc2f313ca47e44d248f185e617b42f98a2a8b1720644e6800305960bd41ad858b13ca269c51380d90496562426188d313ea218c05386178202017c41c89c88b1717e42f685f70be609cc9e1858b201d156e54a83ed14b5137ea278a38854328741f68a04847f1734944403f89be273451181d713da000c48d8a29007e2694516867b202a168411f8a6114b2298c25682450d5653ac52e850f0c7226c413a8a64847f06f433d800304d6099c2d082a114e229bc40b84ad14d6038c30b8955114208fc895899e847f000c07188170d5610842ad823f27a1185e00186ab0d9e143c31c89b304ea29ca2adc5cf11e24b94422855b09e90a862d081bd0cf6000c122920311a6232c46888c112b648ec4ce826f059e0b3430b82a1095a2aa24cec26709b2414a30bc8f31032000c135826704de0b3c16682a114a62a6c70085cf245613d4551855b25c90a86001881908420b2c13582670d9e081c31c92e5108a0bd439a816304ea0dec52a403f800626745048a051432206412292030f1e06f43558eaf0b0e234c46588cd0542168c2d088f3114223044a98a0f142e4b0c2568a2d142619ec2e780e3245613d48c894eb0f724b9401f85ff0c2d28a648d89cd03ae27b42cd8a29145e161c5044a2f83ae27342f689a5145a43548074957902e255a516c003059609a49a982c8934b17b413385f304d2269471482c9020e544c515d3eb0ca928a62cd89cd03ae27b452c8a6323be234c4648d9314c216b452d8e2914431a0480c491b939a075c4f6891b14b2281490188d31192288480a8d9314c2) (ReplayFast.packedGroup 6 0xf9c433842d155a092c17989c4898b00fc099843706fa0b0c162811700060b2c46788cb111e228414a91910c5e125454e8a85228a4d32208c26704d63f0c01f8321068e0d24201cf951fae044c372860111550a7e01f8133086e0df408b83e704ce0a7c52383bb103a10bc1a488cf111e0a541498fd70eb258aa14fc03f026610dc16182c5022e000c165801d002e0a7c17a86c708060d24537807b087a10441338f54887b099c7ea441184ce09a42698fc11fae3bfc331860122b249543434403826600fc21b83bf00060b2c41c82f4853f099c1358e2905e6099c1358e01007e04cc21b837d0586045c1f38003077e10542038665103a10bc46788cb111e25cc4509191053e552402c82990c722a8c4ef82a182d215c452d429f95362a5cafb89da826700fc162811704d6099c0998fc51faa0a7c15082f305de39147e986cd14a62ab48d68e7e854304cc08b82671f8a0a7c01f82a108060e941d08411081e2aac51b441184d6099c31a8a46880700741338017163629544e28a6f00f6278402f8efe854304cc08b82671f8a0a7c1cd8aab14a90a7e01f8381071e0e1c58d840f14e505be411961c826709ac1339439026605bc14f82ef148e0e7c09c89d0853f000c16589af053e291c17a839f1072274214fc00301b2099c13581171f863a74210803f05e2103c201841114a628dc5348a4513d61aac1928327037a090c3738f951fae229c2a282272bca3f347e78557149d08fe2a595e08267045c1338fc502660e041c68387047e0bbc09c89d4847f00fc4d6840f136504ce3a9803f0586045c1338f5501f203fc01f82c5022e099c11f81331fa908fe13382691f8104ce08b801d04ce005c3318eff00fe126424d84811f923f4c36685fd026505be08b82671f8904ce3099333245e18fa08bc03f087a101c08b82f3000609bc21e8133053e05bc01f83e7000610841358267082a104c2078a5714ce27f44e3945b14ea38040de80d9085a2a9c11f88d2853f00fc20a8a5714de278a099c117087a000c137803f026605bc207883913a227546e783a113c105be08b839f05e2246a099c11705e2045c099843d007e0b140b78651104e1b74394946c82df00fc21e811705e6000c209826f084209ac133883902de291c4f789b30c2e27545398e012c2e036402f8a6d0b9a21e20b7c00304de10f408b82f3007e104c41c83e7084209ac133855b2752234c0b78a5513c2271453289fb1c0203640de823f154905be01f83e7087a045c17984130ab6234c43188cf12e6232c41c93a9103209ac133816f1c020a7c4e482a113f10a7e40c84c5105a0a7a262c8c1000610842fc85ed0bee17cc9d589d30b9a1cdc3c784c524750a7e40c803f07ce000c15089bf053e036402f9606854305a42b8873712610a7e8f08a8e82df00fc0018017003a01ec1628117155209bc13383bd2a3254dc7ac86db09a647845254117826610f4554800304e209bc165803f082a104c207840705ea05bc1a393eb1c8a0a845378079148e295c4f58a4514a6298c40c8245240606f435582cd053e234c08b88ca85434fac01f834906fa0f9c1358267077a380433282a1155e278c5538ab10c7209242b894f285433914103826704d63804332803f07ce206421788cf119621c44b988f10e6a1fbc1bd816329d20164150873713ba27e451c82490eaa06543ab8f9303c620fa150c8c10006108453289fb29c606f4150923a91e32064478803f07ce277c5518aad02d215c4498cea9245123c600186ab25ca299452f95f713a519960018a7114ea29644ea8a7314da1aac40d86390b9a3a420b7c003059610f401f840f05ea23c400182cb087a00fc20782f50266099ca8c8079273e000c137816f14a629544a08639200d05be00182cb04d617cc70f945c826710f42f685f30266364c32b41338bda005c22b85350265045e3c7803f07ce23041e38a6f13460614001842104be099ca8c90c7076a081c52a92e5044e1cdc08b816e826717b400b8457007e0f9c13395592a3224c40998a25077904ceaac8aa9007e10f41339519068e431c5318665011a3a0ca90866306920f9c49885ed002e115c190826b003a17cc700847d1d5e0bcc0998f130bfa4ccc78b8f031e123bdc4a384451d9504ce09989b69d5f099c135800305960bd4a74837b0ffe4792756d3b51e253a0e162803e9b2719646e782f31b25373e1358267075650e26c9c00304de29244d78513144a292a21ec03f00060b2c21e84371b26373c17a882d10720efca038a2e9b9f373c6c9826704d638a60ba837b1c3f1ffc8ed4dcf807e10f421b8db1a7d60efa440c6b71101102e20581609b2700fc21e84371a930eec09c8a34887b000c1378d49146e364c4d7843d0726291c1788a530a2a49d4525443d9a92000c1378d93087a36c21adc003007e0b2c208835b05e936c64d7801d002e274403d805f1e0910f641c8003059600fc17a843d22ad364e001826f1a9228dc17982ef14a6291c1c98d9313a223c4133951900f2292431d90069b273524001826f05e6294c133818511e254640858017003a28dc2fc826b004617b47c38a550bb247bc31c882502c21ccca124d4980060b2c13585f328ba1ffc8ed8aab8bda099c13594390be646b400b801d00f6546432a87ed06e52aa6161803e94df09ac13383a9235929a653489d10732)) (q (ReplayFast.packedGroup 6 0xc06c804313ca0c8401f83e7084209ac13383c1037a106441182f91406380450a85cd044e058c1bd91930b364b842e38a0e85f306f401f83e704d60be42d780af25c2133c7b445af837a00fc1f382f9250e0f1c3c387dd0b8e16bc54846238e861dfa2fcc26b04ce257a2e7c1692619162e3c685a1107d156e0df858a8aaf15c4a19435d9052479a16ac24d23d60544af4400b8b42002a139c27304ef000c1658ef284e709cc0218017007e209c53e8651135228342898a25141d09ce19085f90bda1694399419790524b52011c22d0bb1005e13b855b032e09cc65a801722a229aa00bc0210046007400b850922a23a52139ca9b14e2142416a41978ab609dc1398a9b032e2a04284844b152509ce88d855b06ba09cc4168cb50b9e2a2c353883913b616942e885570b3620640f945cf905a008c00e8021002e142441c8e930b4a174454a859b0b5649a40df8a9084e7188c01f8415007e104c2e782730ab518ce12185a329a9173e2ad803f081e28fc284927514790b5693a8a9284ef09dc2e789bd13760b5493389c685ab000c355881724ea09ac13491ef23c24f444d387fd04520b541f289b08b9f000c35582070a1e2a2c9338a9f102e173c93a8a6a8b9f00fc1f395891196499c54f85cf144a2a722e7c26b04ce09a48f093d10ffe1ff4114822b06f60f94526942f14b90d7602189e485ab06f400180e30b9e00fc1f3826b04ce585c4d9843311a6232c91588a125ca058c16a873506ba0dec4d7413382ce05a4099458784b206ba2adc043135109ce01f8407007e0f9c001842104d6099c02185f70aae28144f28a13049620642ad81bd0f1e173c35888d3119648ac49a81630e6a161c13946238086280230bc043141d183e05795ee8bef010c5044557808628722a5d0df035d151602993ba89bf193c32485fa89bb074c3d1840728a11316930820a887b09348cc82088823406c1968fe888070ea493943c58b8e1f921afc1bf07f246240058923032246d2005c1bf23125004a0240018002002c09d435b85d64cd2181c5f30bda1962180c5f30c42187c02b8024853f205c340928e84bf202c400877c847f16ac2eb822b252d04ce445827a80d700ac03541178c46565a06fc4dd0c1d016ead08f62808700fc099843700b60d6402183491a91010e02d8359026600fc21b804307760d1c08b8267047e3e5401f8133086e016c1ac83bb080e1054190837d022e099c06f825f14e62ac453283010a89097e06f805b06b204cc01f8437077a06141dd832106fa0b0c162811704d6099c7e181130dca000c12f826704d23f047aa8fd5005a22b40f186630c0204ec1e28fd110ca21a447e89690e1e205429f8fcd08924bd444286af117d037e02d8359026600fc21b83bd030a0eec209841506420df4162811707ce099c13489ef13f6266c4fe8005103a10bc3808865119e223c7e08fd5052a18cc998404380b60d64099803f05860b1408b87530086104c51a818502a208fc133826901be1b947e08f551faa3e540168601053e152c7628fd10a7e3f3206fc26b04ce3f0a021c753007e0b0c162811704d6099c134804301be0c0c7b2904d20863e9c2a185492092412c371829e86071d4c13382690dca3f047aa8fd51f2a0a7c2a48fd0853f25f44a6870881bf045c11f404380b604cc01f82c3022e099c2a5829f082a101c1da8fd70ea6045c135826706063f0c02d816702660df401f82c3058a045c001825f04ce09a408986e51f823d547ea808d005a1804386896112ca23f44a5897d1fa214fc7e78fcd031e112497a82931062154c44980df00850c0e01f8133086e0df408b826713aa274c4f189c924060c0646788cb111e230496181130dca3f3c14a8293130645e214fc54b06b200fc21b837d07ce099c51a8a3b13d20614122842d119e234c45c88c9257629043a181772bca4a5c2928a43047e3d540df802d03c616143f7879106020d7a11fc2671fad016e01f8133086e0df408b829f00b60ebc1da8a37082208fc2a5843d148e00fc1f3815113d6091421688d310f623a44f58a47007e0f9c52b830308321ebcb0c95d514a108fe14f813300b60ed41d7803f086e0b0c08b82670dfe1ddc11f8fd30e420c0c12685f7035e0a7c09986ff007e10dc02d83af148e0ed41be82c3022e0f9c0018a57103210bc46588a123222934181835b05e64514529863b14910c0e523803f07ce10641e084de847f0a7c11f805b807e0b1408b82671faa099c01f811705863d5414f803f0266045c2018a35145e099c1358e01086e0b0c02d84c50aae00fc13582671f863e5408985f725d6099c1358fc304d23f042fc80230782586497d853d11363f3445783028bef151c9de45578a9a131601f8133086e045c01180170a96131421e454b84ce3f5c135826711c1131620b8160887b099c7ca405b853e00fc0998117080628d4517822b0046005c21e805b238e058221ec1330eea176202dc11702660a7c201803f07ce10dc51d837d139e092421688cf111e2684099837d022e09ac12f826704d23f047e18f951fae0a4c046802d0226016c931939c88071d4c01f82c504d6099c1908347069210f42018fc2853f0a7c208c117007e099c1628fd4853f04cc1be829f007e10dc5398545119e223c52a811704d6099c2088293077e05d41bd87ff101613147e74545807e) (q (ReplayFast.packedGroup 6 0x199c04884ed11b61192822c33d2089365e1378d96a1a7437c01288e5036142fea5990b18922120c784509b807e0092841c4270bf61d3437a945ca04f3d842649026a0a713b49b789490a393dbe7b79082a09f32ac669837f1975411e413877b101a411a826c60d08ad412e13481a111ca00e411e80572093027c0125047904e1dec62388052b31411670080552505410e5c88b97072e2e927e8d03305223c3a76fc2830502179c996496592ca2c6c1d08ede9f9f330c670838b1a2d3f3627c8b8c9f93208c3ef4d9b9b362fcc5e1838b17b53f0637586f506a9060e3a181829b374d241c483a31b353e9e5fa8bdb170257bc5f74f738e9a0dda542c237045a06c253eca8514f93da63a6837a9ecb19e42fd4f2f8a6e159277ec7a10f3a137a779c81b0ed12a461f2879d152104ae19e834702553b8e40588010efd3b6630f91a09dab10944088a97a23e2a5a765c14b00493aee3ce83e49d6720147594eb5ab721dea759c6790e993abe3d193ec9d5318b42fd4e9d8dd64a5274ac6b30aea51b2749c54508fd3a4609a887c896312c427f4e838a8a11f2714c0510501373e127820a9b2720141e8837a8fa71f243e94d918e9a20426a4d00b1fce0cb47cd4ca7a53206ba5e4c54508f12f1e1bc837b067a0efa5bed42b25fa16bc1dc4ab190425052557c17300ad2aae5558ab4955b0ea490f4aab87122bba553c38919852a968c5828695470db44084a9f9ffa13b47ff4a9d8256009254dc66b152f1e742fd474ba4a21d2c2fd4a959f3e510481b4a918f4217ea547c429022e44fa0c6c18d1dfa06447a04a8ba12242fa542d1751dc6064477847d38fa6204253ed1751dd129d67b987591eed29ce08b847a8e9b1d343a485fa94e31ce45e34a6f8596000c36086bd14db15d4a154a6b8ce62042534c5470f01299e3b7877510211e7e37c87a4835b08b411b879f0359298e5318a6721621d748544a678eb61d7c8564905849a082209ec905027929965338a651e61299e53284872135299624284931e511df6adc877c94c741d4838875920d9297e01f88232af21f7a52ec331163506360c9818d1f7929663918a5790421f7a52ac233045a0832529c8050ffa1df2528d51b077d293e1858024862b0c542fd4a4dab72454a525c7cb0dd5292675883bc948f403c276900c948b06ac0d1947a948700ec30a935494830ccc80d4a3f88721e0430495b8947b498411e4a3b8212040c11e46ef837e1e343774a39808a509a51bc233046e04aa517c821226a1f7250ec425061651ec0124a17a1be43f250ac5410ac9284e15886788b23147c2c84a0f866640da502c1210305280e6c88bc91d7527fe966933493fb142c5ef49fb8aea257a4fcc0a1013a43da4f7cde10a1e3792428d33912ee21424edd3070b76276a4f5c3cf07aa0b224f4c6f50635276e8fb89da93cb1b54a3549e385e20eea4efc26f10320e1c4eed55f0869276e24d95db0105165e28f859687b70f6c15d44cb805a132a4e9c4252c3e204242ac02d10aa4dda259c1d1096602924e7c1050479271e0e7910e938b028425f49bf8c0643524dec5d30ba208ac96b417982f204aa4ddd2c7021926de213817504791e7e0a1815301e103a612a80e9047910462088f9c8d4f017c123839f244e1cea290c4e12b0512d625a879f0a42140a200c30508021a9a4d9c25902ee06c24d8d17b135f03c4172405180a2013411e46fb82521bec9b649ad8bfe43924d4c09f0479269e122839527f5268e25e84bb0ce616523c1c7430f05260e405862722c211ea4bec97d130626860c9899b831e3e6a4c1cf0503223bda4bed4ff1e1d25961c28ca716360e2c6544683848a0fac34191ba92bf56e43bf45e1805e17824abc02d1f3502d601584d101fe02d20ecc11103b204f2498c6cd21fd24762f885eb0cad246e23284ed22aa237247ec2d7059123c62a995c291df10dc1de48ed8bd61952474c4e52791238627290ee917f0e84a6f48b38dc64cc2457cef906f522b63038ef8915712243c9489390d623ba230c8d911fa1182445c61f08fd1e4e2a98793264a4bd243cd6210831219630391b09063188432b47d985ca0bd23dfc77727291e4e2a991128ecf18dc31d8c2e8d5f1abc63d45cf857a0b922c4c2490b9d15662a984ed0ab213c448e8588860700f4181472781b64932384c39d0ecd1c1e1d086390fb11abea4b8c5e89f313e45be83ed16fd1a9e1d3879328f20ddc3fe89fe8ccb004c00c809f00f618d60d595548bf3055c2c945f7872e1c1434087be83e720642d180af03e516be39387170bf515de93e92828607154c0c781150aee244441988fd26510bee37286010f62198c3878961112a452489242f981de03cc94c40178086005a139c81929ed005e4d48273140200fc2098415081e101c4f28a1d1412281490188d310f618cc507844b135200fc1398a01080e281420989e5082a28742078a092406234c43d8633141e232c0de96170006036400b8421141a081c28b88451432255c35b882d139622cc09c8302827f04fc1bd42778e6e15b49f4427384ee09cc1be804305e217dc1bf83950bf109ce13b911b008609dc3638273002e13ac01f83e705e217dc16282c313522794125842d11a6232c46688c91182254c17c8a052c320bec50b8a1d2bde28b48fa85a108be02bc383936f11da440217cc87b0496) (ReplayFast.packedGroup 6 0x1f5499e438187320e4c1c08bc08cdf19bc339914f1cd9550e2d68274aa830e641c98bdcaa0b1c846d14a6b8cde29aa9bad50519ed32be6598507195d35ce99e8da2962735cc28a8507162535ce58c85091ae545266788cf70a1e2bda821d14920864dd4a31c3a328c54dd69ba8cdeaa7f1f14a574aa5a82a2a92a9ec6ab2a65203e27e84fb253e08b411b880eaa534f8c1dc550ba85620a43c094af282a0ee2a84c4270e8a4dfa9a3c5e7268d4efe3ba93beaa0f16ac0ea4f8989a6131c7c455018aca15a429f87ff23a953662df94d8a9ff1a743be54f38a22141467f54eba97a5842a1bc63d286e3832a6ad43719b9263e124898ea8a320843be47e190421f826c8c4271b213eee1cf838717993e367c681e11f7545ae49994c69cff1a4c3a689330f8d2a9e5538d9487ab0f548b5831e9cf739ec5d1945119b939ee73f8e7aa99f338c67c8573173552f62f785e90cad52cea858ce28b5f16bc7714e6f9cde3842a58d29f21d552be40287fd0ef539e699a89271cf123b62f888ec997f2e7465f838919ad52ae5ca83ed174d52a61fc8daea22b4454a9e5227802e01ec91385faa92f09a4094930b055e00923b3c767192e18f4616548da74a1402a36cce31c3618e470c546b900a201c31654518746344aa22c3051ee551062329542a87f182c26c9304a86f18ec31b8cdea86b320c31c8c84a8670c141f08805224950be8b2918aa84f20742ab541399f22e6c2b88cf2a8071d3491253ff9cae37cc1fc8c84a7df320c72a83f91be13b1e2fa8ec6a7db2b0c5aa8571169d463e00a918e9b8b18e462d4cc9a30a371431c8cc89d2f46ac74b53d986ca1bd49da53c39f3e00b47ae53bf8ede4dfc2ba52ff860a0f7a74bd0ed006201ec9128e9727c5450e115820893a7209c4e949318bfa24c22abc3a30aad0bee19582fa882f057420b45cb848a172a550c03f1541076601681d8853f167414f4765903a1d92346c3a30d191c0e20994aa8cef19dc381479d8f3a4bfa25ac6bb096903a621480e88df31be48a1536385e6005a8c5c26d23153b761238edc81bb168406e4a1f87f2287a2e5c5cb26c54eee2d094a88d1b15c434646698cd255ba6b7c03f1add4acea2692b2a76b1a5c1798017244646bc31653ab9a4a33541378d8ea74f34cc61b83f31a3d4e761d28b3aa73343e413f9444a1db004c876431583960c527b2c2f3002e3d92332c09b0cc94d861d4920e8e07028c38152fba6c2356a88ad11525f54d8670e8e1b18de2fa470b8e9184823a42458d3e3214504669b088b102313dce7b9826706e54e069c09399072e48e467c539999aa0e6c6f95381995a48e46a6537797b604d462f5355929a1a129a9d48d18d54d361d18c20a69312e425d85ef26730064899533187420e7c5d74c0787420e7c6035225a89a48922cbc5990a7e165a994c6f30acd4c96979837f072a2f0a986c41514b10c5601f831507c54a1e1cf84f9250d4bfe18683dea5f72f741c38bc4a5eb00fc96352eb984633bc1fc8cd2989331ac1c78c488a5b05dc93f880d0a594b7697592dc9b2b36545f35287873e4a1c5ec4aa7954e2e9a975d56307f20fac66852dd986255ac61052d786160f723a3c2450e8d4b561fb874790321d1a924c8150e0a1d8a18ac2b1062a0f826a1d61b1a8526964d29248a59f438c2b352a587d6370a7b2d1af1ec94a2661e8d4b07f23592943c3eb1f991d2e3a58810a4e755c48a7526dab7255ca934c0a10975498e0289132a4a309ac1838024a49b11c49f790f2a497091421a5243a4fa48a291cc39307422c6a7e4c7991f9148be39783be8fc7201c3f152299e1e58ac8195227809258a2063d2cf018e0a2290fcf2d092642a28f8cf0705163f1a8f5cffb202e0a4478351e79ff63f1c1469016a3cb2074217415382a6050c012509783964b12794cf290922121c84b51df8dba3a1e35986b50ae92df635986b516f928161188a051d0e0d5212fc6b30d6a16bc12f51d784da0a0c8c5ce9b23151c7e9c1871f237d46ee9df91baa3a749f430f943f08f946ee93e92bf08ed15de2bb8e0080a7127402981aea36b1ff440386dc9d2b1ad474a446588ca2f6c1d08bf2948717fc52151b3a24a0ef28d6c25b0219466601f820f042200c493051898e9a449228ecfdd1eb6403428e900ea2f308c405290e0a2eb29948c1514387b2049418f49e987c6072c4f483dea147109c8708025047a04941bd49c583a22712454c0e311513a4e26490a29b2b33841c68d949b9f0a246e7423b851208ec8a18e92955b0c14556515582ee182ca9f4d97903a53da2b5cce31b2e34b2296c56b0a594526b02914907260e6c5f25149a2922c6a797c0332bf505ee0bd8f2ea2930e941d08bb2a28b182c98242a1973a335c68082a119f944fe67d8cd519f22e6c67988150aad2596212823c870b0e144b251318e42568a60ecb77174e2e5caf78ba088ff208c36e880724890e2e6178c1d07163082029c05302ee11fa895c7ff270144961bc93ff06f5447e26d91309f97438486f83bc94870a3c5214f0b9f963c2a882c34527311476264851c911b3e8c820888d1fed44065ce8d010746335a260c0a103a2130287ec4931e11439624284871e254356a8483be9e533ca42418f2c92930ef47598bc68a3b13b428e8949263d236e1d2839f18d5199e238802488cb0e941cf8de68123)))) (q (q (ReplayFast.packedGroup 6 0x4f9419e836906120d946e482c9266a0aec2f49305289e13a42d68d369b933cbc04182f30cb655648a284e30d3e18b440091d49b8f37246fa83eb190d36c61fb83f518f535be9de837a822f045c23e4d459d5e0af44934d3786ce08f44f581d48e8f0fe43a34c1181be4fac04147179a8a561c6b240df8e2e0bcc06f8f2f18220ef41df83411a6e0b044ed803322564f8c03d4d3781be3cbc38b8c11077e0d049ca83bd05e634dc164802f00f64f8c24d912a9a6f0bcc00b86090d221d349f1803300f5304617980170eee1dbc3ba80330c1a01ec0248c110dba46fc5be86f127c5304638a93b48e2f037c6d3871694cf4b746da863929bd28ae01f8e790146138440588b0913f42ac36690a88e2f037c797801721da0bd438b83bd14560b6416b89db0066183444f8fcb1d6128ae00b90ed231e0bd41df8341077a00cc03d8fcb01e2012491e47178ede00cc306807b14561c5c3789528945701ec024918f01e21ddc00b917b14ce0b9433a922681bf037c1df849b2a1528660179391135d037e24d80de91e30cf416445db880e508a06fc8f10bb6037c50c8a2b182200bc876882d0ba2473c8814c11877a44ac8768017006601ec8708049224a55cc164948b14b720b436e4a478dba433ca3e4a2b85d623c250cc8f10bb6037c79786d90da60ef400b86910d2e0b143a68e9727b20d52478c49b11e1264e9f693a70a1e42e2478cf2f01be0bd42ed83bd231e43b400b803300f6438407880491d62113c44fd17b05ca0ab43a68ea88e7f105444f45db81be176c00b8651262a4e0c39f87412445176e06f83ab05ea126c2ed488d96621cb62878dea8bb74af411682292b3620a48c7942b295e264caa382e51d920af476644f38d321cb436e42a181e258ba06fcdb11e5e4fac1de928323ee14fc9f58f2f05e6041c082810b00ea037c2ed83e709e6112c8ed88010a02276c20a840700de0df4150888d206a134c7ae488d80b244fc7238617143208f40b18a470c7240ca150d3eb1e5e0bcc083810501be176c1f384f306420cf41a383bd05d2112c8fb91db100214044ed8813082610542038359093e0df451582a11822223447884d314b522363ac888d09a63d8a608cc110eb240ba478d0c5216e23c48324c119f16134c85d42a18b3616ac1508e0d1a7239dc73a8dd9192e39cc73386b129f6155400542a185425684269903c8543016436682a09457166c02c913f1c8e155c2d5842f119e234c44788c9145618e414d4a5b9f263e144788f669457371c32e8e4e9433074493444f389e636c24a4d3f5004913ce2ed841309e5155e5158dec89e74fac1de8f2f250658cc79780df0bb60cf49f582e9057a101c20a84f307ce041c73883bd020a13f403a806f02160bcc1be80590896155c723913f22f208f40e891db10261ffc1bd826d129228646308bdd286237ca50cc42f119e223c747829929c6393c72b86cd08bd252652d8ded23ca557474744f3820a01d408382f323b6204c40091f709fa0ef494183e706fa112c22785ab0aae45e44a4826d09e628647018e0d0ae22f8a50cca191456141c6fe857117bd28ae5ee85711be528666f685071bed155e02c80431ade2862279c42f119a254c46588a111a62324467888f00b213cc72393f1053234dc51585570eb2305cad88c10945739dc73a8e671456325a69bce5b232234da279c0591ade0a6474786cd14b60a846428e4f274e395c5ff84f31bab05a42e54d6fa82244fa52dce490a0e39722edc5db1b61291e6e38e571be62ffc1f68a5a8bb7042c0828a4700ea01bc01f8f2f0bb60ef48248355140b15248fb45db807e505c012809f047a0eac50285db292e150c1aa4a4781be041c164498f82ba2a8228ec5ef231a58ba06fc2c500ea01bc085810701be2a842a48d6e81bf0b141608f2f27d60ef4941849b00ea01bc01f810502164fac1df9417004a0ef433d810705e603e4797848106fa0164305844b22d614042ec91f70b561694409859b01be0ba4a52898f2026291c749851d0543141c15086391baa323a749ce931efd37567358dfd1baa1d1a523ca47274f390471d857117ed263e179805925ba36d49d38db329be526431c8fcd131e32229d3cdb50a0e4e9aae1cdb329be52647e68571191152661fc9498a74f36d496e8cc9274e1aac36789592b7f223c14d55bbab76353461f83f91ae1547e98e951f279d5686ad08f5ea82f239450483548823505c20855bbab7637d41fd8c60ab770fd4b1155a18d9a3d82accd4df18d5565e22785fa822f459408b55918f961f046c8549585ca1b0ca4a55798c561f9a824c3671412412411e5573858a44ac5e34ed1902a3b428a1c231228508061ad82c883f708040fd823c8d7713f427086bb2745504628382a0913f1a8444f48e391c649f2946c42714124a32759c80b1d6547262f391c894370094504c1212821272e50d89cb07462822723ce531be22ff4a138e46aadf1ad431641b78f82462c0db4ea390523a8aab5c3bf077220a43bdc7450ef52e4e5c9837f172d4fce9f98fe4a9ab0f3c0fd8418a86f50dca6a555599560e745cc4cb9873232e2aa0d5412aa9558e9bf9504aaaf29ac25c5555976e0e7c6a64965824a04844b28318aa072c6ca818cab0c723582a81c63d2b2151b6a36950319ee18dc67c555194d612fa85ccbfd1c8e15c47294bc1a172) (ReplayFast.packedGroup 6 0x2bf2592cb2516e62d84596935316dd0fbe1f78c9b07e2316aaf4c5a11bc5466e3ea919aabcb30bc0578b00994f096465355dd867e249aad0c8291d6956660658024828302fc0658140972709b474d8b92828309340a0854aab0f00d4a299201023a0f72357cec7268e1aba98cc43b21e64c62a54c74d027d03ce27e84fb01e6545aa32d36729f939262b78e48a77f2b9c28b8c96882f16fc20b8210a54b15cc2b68ac6a52b13e46088a6725ba15cc0328f3e87b30d9c1b483d9046a08f2357d3bf25290fce35792a529520f041f986aea6a71ce4a32525f9bca38dc1fc8c769a3334649a94d43a02e30e680987592035289e92f83e907ee2f624d2cd431872289c4d24d43944e350c61c5585a1ba11bc8e046c58d8a204229dc0ef0a7555fe1d982f498a30fa46285577a4b60efaab9c5d5077d558e6ef83f518dd5586400862caabb527c0d7555983c23e82aaad2bf077904fe09f83ba9b5336a46d5873d1ce552168c59484aa8f1d2c2b3548b9fea3f0c1478f029cbb180c72e41ff9d52522a0fcc1ff03f208f2a98cd61161e14546ad46c5a3161b12a94c5110a262bfa9eac81b27aa3bca73fc4270d3a39fa41fc3ed107d542e5f28c1907f22e2a142d0dd050a36421ecc23d07b23772a7ed0e106f539365a58e370a1e389a71ecb4b0a2a38da5a8ce3d1c9a143c5a8542fa85e44caa5bc3df07ba1ff4a5b54e3aa923aa417a54ab935e0bd2a4bc0ff1eb551d6a3a941aa5574aac68a4b219786017c590548baa26456a952d2a51bd122be3a688aea44f489c17a533babca43cc1dd49b1a676522a185c30b1361436e86d831b02e206baa45c2831c521be48c54fd79e2e40fc1478fd6a8cf10fc22085d8a8632c4c5888d6d0a1e359aa11d15101bd505e3ac8f5ea823519c7e053f58c121a4c96d9590a7e3468c06f53e587660ed406f46698cd258423b7c76f2ac51d2e402880b101a1d2a4b2c96506354f8e94f90dd1d514bfe1d483a701bd489e75490dd03f9461e0a89186a0c73b941488f5e9f730e845c54c4d860a2ab440283de98931e8497f4c07980e37f41d2922693530a4481c443d82a226a421e45998a3e16621c5cc49071519062da862a8c2b00ec30a8640989331241d0838718993eae7dc8333064e3eaa7dccfb9064a418a7c5cbbb1f160ada9ecc2592b094ed689a87dea64b1d3490749a9819602fc86f91868137026c4d441ad835a0b9215bcbbb056d4bce08f93b2a4c716ac2eb447788ee11e48efc5ef26d13d9e1848e969d33498c74c4d8d8e823d9a1c1d2f3264a2f6c1c18d8ca1270bcc00b91de9e6f3cdc84987b321190f5e1eb913e95572aac579508fa976423c56c528994564a229cecaf315a20fe458144f385e6005c41184f2a2f30dd41b9874d046e19b48bc4fa9846e45e2195c32b066a3ea27b2c3351ec94e567fe8fdb1f8a02447ff538f8dae1a4451f4a4fa9ea293c1ef494585d649f2320c9450c814d069979452a5fb209c97e86dca65316f4abb5315819602fc912530da8f6034a6dec2f3002e44d46de52efa9562e5a976cced173215c467344ab9db217ec2559328a4c7498c1cf939ca4c72afc1d08acca3f747ec0c65227980e2f7a911cab3157e2b24af78ace983b2ddc0578c1ca41330441d284f8a3f7134c53e51bf95ae2d5a8dec2b129893e2e15885fa99570d449a083569727051c0fa48bd9f16334c655839719d9086e06c88bc809f11f410d804f095e13fa1c0c38117264bba87ad57f04353f362698f409ecb1ec487a4ed586ae2ef2212c2f3002e109476a88051eca1bd41ef44f989f23f345f383eb17b13046a6f8c10a10b42043ac90849f77151c92d4d958a8e566a553cd951f762a9a8d0cbfd22d72b0c2878bf6a2b72bd4672850f19d544fe33a87a4a20733bc90d8ce8a18b462c93150bb84b654c285bc82d24114196504831aa09316f43f2502f807253f27e8c22d22b53e4e8de8b009f1748e46f3839b1a950ae615c82e4951f4704547962e9f0b140407992069eff4f2c2fd4997932e400a7bdc74d06f13aa63618ea89ecf1d0c23e4ecd81fe2bd2765cfd120053aa607a82e49d332ad458083a315e50ade92385fa85430adc1504e978e9a0dd269dcbf10c722fca65cd27d09392ec6302865491c7238c24e471184660b92385ca09063d177638885dd0e15057e0af8eca94eb29d47bd4b9399722e4a1c6c7f12a650e061c0838d17660e1c5d8438d873e0e3469d405180a2481a73cd20700363a626fcce792c0a2fcc1cd8bb482ff37e4140927d050605fc8d04e79aaaa33b272ec61f0cad265e4cb8f0e9c9f04941f14ddd94120c721f7c3ef07f63772723d3a509f5299e96e8db514ce18e46084db1a9324e3a608d5991b6e0fcc7084a2b9b6237a41fd8c5e81bf037c21383b9077a1ca406f8427077a276c97648b18c561472391c723295e4c32398ce3b1c822fdc2f28dea81bf037c041810b020a041c9f2955905d230441de83bf11624e541a0871d0e623cbc0198547260a3f2c8e192bf0d3e0b2451584e89b9338746ef83f918dd34de6f386391bc922c660883bf077a037c041810b020a4f94aac8d3700620cfc8fd8e1f116134de60883bf077a037c041810b020a55849f295590bb634dc1aa8413006600948e188b122961ffc0ea85ab23a934de60883bf077a176c06f808305d2042c08281072ac2)) (q (ReplayFast.packedGroup 6 0x5c1798a808ec320543b04e4f8352412a2cbc51f0b2d1bbe2d086ee943b09ac50e41c38ae2070a1afc24906bd037612280dc938300fc4e04e47a7324e32545c37d151513f672384fd061e14ea6e9c44b028912c668c84b09b9729049ef90cc9b633ea47bd443186121d341bc917b086136962878c909a3311b4afb4ca390024b4a64fcb2d03ce07947a6430b861a0c2a05cc08d017245cc1524b8f81a2513a0adc15b22590c6618d8e4f06312cb67d6906f03c63daa595cfa906ed2c96abc8ea895af2094a684a9b8be21d24a2e41f584da3a6c0fa4145a3de0512520ca9b066229047ce433186620cbc7d24a9b9ff6402c19a8f9a951f01dc03880248e971ffc3a54591971e328c1d18c9e85432a6c1f14145a2a22b5c2d28e810542014c16085910b4a051456b82f505822a3c82180530c161a8ca638ffb134a491c11981cf05ca11449324a8f95ae169474082a100a60b0459285918b222a3cab44b2585823b1c18d8319024a491c58fc60b0d452b5e150805306ad2a3e86489a514c62c6c388cfab20bd0a860a285a51d02152415085910d1b00e4900459180a643341608b1b296e2a3a150c54900a605142d282c1058e0bd41a8811f05420c142c890ed006246ac912880b135d1646740812d268e19ec00b860b11fe150cab685910d1a47ac5318cf91a2e337c6178d132bca4eec68742a180a60d4408f82f5058215240a285a51d8e32ac1508031235626bc40088072bea175a150c2c10b4a3b1c0298cab0a6215243888e8b06a2047c17a8e810c1600e42a186a311c60a82388d0d70ba108e6842907c828b45442d28e8104b23b1c00b805322ae200c11c807100ee051402993da863b4c2420b423984b206cc7e881b511ca05d40b9953b25320c6c5274145802e05140d88237047205d486f9065149d051600b9299028a293c18e9343039e1c42527d0cd26ce293a547c9a514c5293e4d28a6316351c4687b80f105e9140e1d0838f163d105e8cf81b300ee527a0a5d01328863e7a048c63927a9014e02982c5058e105a029c091144a024429a82c50582014c04884d909c6052c28146fda9ba2b5c59683eb15d1140e2e985d1045208b43fe880107c613fc22a854f0a063304208940a8a070d54a8d81292955052e0488535077e024427180390a8617443ff88010ffa0b0429a8017067e052c37e869f05ea58ac1de4315ac62487a048c0530c16115c88b82c1058a024441485a5298e1a8c9a38ec72a120c541e4c13907710c56008835529c20bd49b88711248d0246029860b260a445c16280912ae623fca6393471d8e0c5412c9155035e45b475c92111d0605d428190db07910c5604883be83ff346458d409180a6182c22b9305222e0b142d286a31d8e19ac0ff83a922da02420ffc60b058a014c88b84570b4a1a8c9a38011260a0b04163951b03fe0ef494194e308f5086679c80271de107fea8d865b002211f41de8c4905ea086479481fe84334a541f94091a37a5382029c44b043204e402983bb08a216949a391230432096430586a30cd6531c47f805309020b0416282c7002e0bd41b0955d09321f9c1e48365135e0c544d29013149e40348078fdd01223f1a527ce931f06132485243c9882250c21b0c5492bb508662d2860b0d46014c10c88292a120ee210cc3bf00a7169447f848105820b1416380170cf60df454783b5075209648ab95db244e204c3ff87fd0b36138c2a493471d020d5402982f700661264038927f0b56293c6d882190ab20d845a8888d0496117a1b0d6192c2e145428487371b96374c6fd8da506c20f222acd1850a2a14247344219840e2cac809901b042a08648068b251d262d445a68b4f0f1a1562749d6190eb23a4a592cb57164a2dd2547c44b151d46fe28a85091cd232341fc8dfa951f182c2d286a30cd6531c47f82c1058e58449f28829032e0bd49a58669093a56b454751859caa143c7214b2b96562d445ab845f16612caeb0c8b25165658a26d8d1851b6a46fc28785151b6236ca8dfd1bf15ae2c92446c88d1be12cae22f92370f1e2caaa70c01500725382ab6c4510a92150c2e887ff259e55b42b35611858a58441aa84510b4a182ca6382c12a3658b2b08c4510c161694a6388ff0582150c0a59611084e4bfc33482f511c626ba346c4f925ba299c608868d00be3c4ab08c5492b360ef2a38d47118c1319eb088c6718d9584e2878e40a2d7584c8b55185ac324612b1cc7e705e958c624784911e611afe23586bf09f558b617a83bd060e26bab15c27f135d58a656c8b39166e486c599562794aa034ab11d2dd16de30b42878c26ac430124b135425891e5092079c7e724fa03cab0fcadb18ee143c638561d8a4a002ab0dd6170ae25866b0c85150a12399ab0ccb710a0e2d7ab0bd6170a2a142472d561796ca141c5ac56118b3e168c70545638ac614fc4de45638ac615943ff940698cf167463342f985f213fa171c2e30501581e17c8500ac0701543f39318ab2b56541f954a9a9520eea978c42725e14db69b685f126e1503600a940cac031444282851316b957ee58d8d690ae22eda260c2330a021302afcc36907a22042afbc53b0a0112c6012853b09612f269d88bc8a3ab20948ea5587ab0e26928ddce012375565627c857318211a36a6e8ad70d1a2da29a9c7c10f9656525b7cad115f22c0c57f8af72436) (q (ReplayFast.packedGroup 6 0x28ce789818f1f41283699986cd2acd280663c8de71c6257bc71c49cf9bca31dc71795ef1c6d1f7e63c8c730ae22e023e3c02b14850f5e37a83d7102117b677384d31e35081632d94bd0bda180ca8894eb2b721f1a0fcc20525ea07e23eac801100e1f7a278c7ef0ec50f6e27883f518a108d63ea8e8a813f027c11a867507b5260eab18d5a8be71d9c6118c790c7231da2f6c5f30bda195a49dd49320810a8601f82a09253028425e477d8efa4012406c2df15451d5e2838e0e89e3529c62f4489ab724b2a1f2c6ab01210b563ff813e84ab48cc80b4171a4e2295a074c9a52a2501e621d82e51d525222036c06d02a203a403c8107036501e603680e90b7e0b52039d0df253206c2036c48900f247e403680e91ae6055c98285eb04aa100c0d88171285101b6244807923f24c142f685eb0bce276c039806d01d235cc12a810505de0ba489987812482576c2ec85490ffe1ff440181b1241e434c83283e5149d1226244825501d206d40b9817115524882244c25501d253a40da40e9a3de03a2241c483207a180481f44838bfe17f482040e9940a03a223ecc770b4638da0e6d4371a6d03a612a80e9242206bc0b88173039a31021eac03f1d4e532415c93470bf50eb679a849509123c220e7c4c7263d0736074921104aa0b0c0864027804e070680f848b1e25009e24484951e66009c77640e981d201e4aed81a31ae607041d483550b764514082810704aa0b2417481cd1006476a0e6c23d14120f520e0c2ef04aa49046b982f300f2276c97895db01d200fc12a93eb077604144db81cf134a16ec98285eb1bba1044a81901681d301e4aed853f00e601b40d1825501d245bca5187ff100a203453993b103824c142f485ed138a260a0e0c4d7130503a607484152bb6073412a81c1100617620e6c5ed0b7628ca0e0d5db0a7e03a419e81a3039a0ea41d883b507ce0bcc03c89db0b3601cc036837d04aa101c0838105058a0ba411e82810b764c142f385e923b611f44e28813100214841d681c129f2407c2418dbb0eae24a428384f11b5253ec7174929890638844948e27001637823abc56b20ae384a0e0c1c128da123c10394f91b76273c31c87590eae388c71b8d2f0d6224ea4e7ce311c7238d490d8e248383070418b43ad9ce251b4819431799ca33ac611910319c5070618b81c10ada30a46858cfd1a0a486c68341c19a2e344c34081c0862f33e42b68cf281d3276c6b9825501d2273c1d683171402490420c4a0184aa04140e789b6939f10dc9f583ba8d7703ac35d431780f2010c5008da3141903a6aed807900e6068c12a82f3062e109c1d68369139e171c3e993050bd64f9c07493b12905273e13582550832535418892c7136d0c5e21b81a3062e35cc12a92f1139d368ea128a9487cb08c420c83e504d20abc86f41cf839e425a0e6c255237207349624d9182ea06ba6b9c5472bb5310601f92210219307657b8aff0d022c0a5e0c6db14d52eee5918bbb161529c639b8a70977709bc5804b6f8b6e44ea53ec15d243914de00f8537259d07dea0b8f6282c307dc0b04a378022006c68c49eda7522dfa0a2c2c502891b4e2d189ec8d5f01c42a5466b8ffe5582334c8150f6d18469308a9c838720540e1442984964764080441787ba4d9c88741f5834e00d40d0814f261907066878cdf1a2e340467c81c1199d05260a481f4828b112c0a2431d89f2017c37e4145a2a20c7451f831d028a0b1c160801705ea153422885410c22105c397872127ea0eea20bc4290c124d1ca6393090d5e527c1a083a9082e46342c34611863a0514308831d028a153406f82f50852150422886090582005c33494c726121abc1a088e3082d0c760a280530db21a5c34c86910da61b5c18e8839002e3ad417580df077a12746c8927d22ee1744114822b0b5650cc75887a4863b051402986910d2e005c36c86d71d6a20e41df4145889619ac0a282c70582055c1ab872f1072182400b831c8cd7112c8af866b146e28fe2a39280946f19ac0a2831906ad19ae51b8145058e0b0400b8dd305ea182438e872f22f64c243518e810cd65364228854d0a8e150476987e70ba61744114822b045a1ffca62856705ca465c51f91eb1d9636d437e850f2b8528fe8a492dd2c462dbc0578a7d183928de0a2872906ae1f2e2a4959a8efb26a4788441785ca28dc4d7414588961df441c877d028a105c8cd8d72882f0514390877d028a182416382c1002e4c2420b95e08efb05143be8a3f22be1f2a51fc6d90d321b4c74e822f22ed1f2e3be81450582005c5e08d7305ea1f2c2eb822d0e324b6c172477d802e4e3c8af877c93d31b5c51f477d828a1c8417a8429028a18241608da3298e19ac4149509070227a47fd91c71349051616382c1028a1b6434b86990d220bc436986d71072005c3be90430632290458d8a6314ea473c2ec89a5211e56ec114822d17760adc28480af188226fe235948c863315249404145a2be051400b83190d261a74410895e86330514acd8145058e0b0400b83190f0226fc20bc549082d0c6676381450582005c3c0957b09be3a4c86495af06313a4ead783811ff647bc4d247198e321f043e594849d171a4c3e894fe86bf16841af43d5813e0f52741c4cf1f1124c6269893085c70134171478390521e0a15cc7a1237903b607682b89527005c1798a929503) (ReplayFast.packedGroup 6 0x3b5c46588c1078e0bdc87c8d0902d209ea258c249074601b4082810b1536108c11e816304f70bcc0368a9b1cf6207c03a806f020a042c10a817904da24cc821894106fa0ba418485912416179c4df8d012322229c450922b119606f42198c2f07da171468b417980da05e413d8ccf198a0e8c5ca427b80da24cc82189410846271c11e94a521c105e60368933208625042118359060a09ec01288e50246072c0bc427b80da410ca528940842b01b454d8933208625041be806f00ea27d401294a504f608541acc359073e0e946db435997ae0e845e7421584f601d41be806d1536250482189f500de24cc01287df271a0bcc73d810b083a085440d8639074a0e84a16820717c21e3c39b8359126a255436786810cf90d661d083a50d4a1aa43558c0717561f9c25884b71649085613d87df153601b473782e900da2a6c4a0904300ea0df44fa806f12660094a5287df020e042c10a83e7131e304210ac2f300da2a6c73d82151a561aac821806f020e042c1ac86690cfb4f44a9146699d4a166c2d18d3f18d516c62598527896e371a1acc37d00da25049c68e050b9a0bcc73d88172086041c085897f11824b9439a837505ee4b0c8908c6b06b2382210ac06d0f1e0bcc54d8e7b102e09ec1be8941271a0e7c99883ed181e1aac2e6852712fe262c46092e511aa1cd42198375042a48b2293c06d153609ec1cf82f31cf60fb408591ef27a22e2ca91845d8b463a9213dc06d15362504821807506fa27d40378933004a52943ef827b1a2e333c1748cdf05e601b473d8817174a09241f68433119623041be8941271a34242e69043020e042c2c886ab25ca1cd41ba82f7025e44846178d0f06b316c469f427b80ea0df40368a9b1282410c4fa806f126600943ef938d05e639ec083810b020a206c7668b9719b233842e6873705d252942c88cc508421aac3c792e5127225544bf890d2572506c13d8ed10d9e4b743ad8d3f0b3619a213dc4590d5610842e687fb114a282c503894106b219fc33e86812a464f3466b88a91186117413d829d111212cc443852719b53b463c7881b25ca25544bf86cf0eb61ee2766c2f300da2a6c73d881b00ea0df44a0904313ea01bc49980250fbe4e341d18b9f0b9a1cdc4e5c06d174e410c1798e7b1282041c08582e9294a16449778b950d564b94465897f1dae2ddc69f85c30b363a94a9149338086272a3efc06d1536410c3ef8415007d1f7e0368a9b208625041be87df0bea17ac7b347df80da2a6c82189410fbe01b454d8933020e410c20a82c8926701d41be806d1536250482189f500de009449989db082a0b041598f2f1d9a18b4acb4ecda6d61d32076c5fb22f603b254dc07500de3e1a184c3091535371e03682f32a4639ec2838c071a01368e2498ecc8307202c40287ff002200540c14d37900a1ffc8c58da298a315cc79f410d845608dc05e810c8f9b1f343914a7780ca092440f863b2abe3bb23efce7f23a911e623c85a51b8d12fe14e82c888f311e4a4d8c6088f30fe453b4027804e1b5c17980170d221a5c2a395a0804f20b42ec822b05e6005c01386970d2214fcaa341179bd2378c7688c5e804f16ac2d2882d0bb208b411491cf1072454436b82f30d2e1a4408b82c505820b1c04183dd004e1f7c976847923d60ef41b2951288f3510462892891a6e02bc18283bd1eb1009e8a082f301061b5c22b85470022004c25f851b08f2009a08bc6d7105a16942ec822f239e20e48a89595022e5654175869705e64bb404182c52a264cb4a1741178d2e0bcc04184570022045c1628f288df3445c2a742b5803e004c15a89ae8d131a2451d806d06ca210c37c82df05da453c1de407d8096126403e4f4f89ca576a7a6c61f092e195a79cc04927092916019807e81031b54afb407f80fe01b40404951948a43b2498c85912a224c279ac4e32289231626d90ee9137226c1fd83f91951226e60d83f718410ffe44d88c507fd0cae19590611f653cce98a90d906f106de41081b728a13c6e127807500de2a82333c2eb057514de3b585370ccd1f6615f87d894b31ffcac747cd807e569452c47c38f9a1f0c3758f7e9e1320743b1410184960402773c8230db9292e0308af692cb181c418421f843e03ec0f748b3a41a1d7c3ae903e8da301b41df877b07710f661ec89648d1f208c30287c10d1e1b445258f7e8893112445940239dce008a4f7c9ef165d060ea0a8182827b1b94089813c9ddb0e7c21a48eb849215c439b83a326b511a60b4856f2a5d008e23488eb00461402773c4691002202ca044ed38e52548a211c423084e2502763d54119aa2e6c1ca8cac9d7310dc06f4eb186a621e274ecee328953a6e0368e9385de037a097d59f2405022609780889a7f104c8cc438987120e5469f4e8b90321ef23f1c8010fc538c60d98259205d08fe2d58533047e175c40294209c4b0d1caee4dd39c322cfc2878e129b77005400d807e81ef011407b4c5198a237226d4cc7b02b231ba633cc6728e1368e1b682829a6f2cbc1fc8b4a875b0a3ca1e41c1875a070263ac63b1ced083e93e91ba83f300e455441598b46167463a4147849e083c0a3815903f13416759837a98e72e041fc8bda98a34ffc2b98bdd17060fe46004c4198824ab47c64c419f6a3df40f190a69553181c22b4aa3898e3d3a52bc4e709ca1f92521c53f0acd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf66920825d00a50dbe5aa8ac3166217945a742cfa1d240e2166c233045a082a03cc43b1d52562c03c42979df239b474b4269a69a30ba117c3a1070e36b210ac8270efd07de03682f483b7200c11785d8833b01bc0a241959e6e41d483787af20e505e6304868f26a5050603680170281058603686f682670934036801700ee01c40d181fb0989049e126806d002e24140938a8f22d9048e70e8ddf07ee356a082c11d02c102ce03683be814b1a7434982ef0fb600fc3e8806d0da23ad473f83bc80df01b4749806e814707dc7ae4087995e32b203ac6f507b101be052806d00de3cbc7fe406f842a02947e280a5020e3d6404380a51fce028c16080a3058a02947ed80a51ff60104222845901f20f0c0598123007e021c103806f00ea0ba41778417193a1084082412380ea041c0518087042a00fc30591790cf602940378059007e01b417982e905de105c09181331a3a2ea468d8249033a5822099c26f059e36145df82492c1254cc467863910e2362c0ca816302d256746c341239a4209bc6c440a3814a028c80440b3811a00b408981e112ee02ca082c0a500da041c02c82f30902333464e8b95198a0b3409982492c12233c4698871044e06540ed812d1e36307a051c06d1e5e021c10a80a5020e042c082806f00ea276c2408fe71eb2134c07c8ffd01460a5c80340a39f8a03e48038e9f20063f6c0bc82690146009409188ab20010d3e3669006810f01b479780a5020e042c082806f00ea021c1b7834f05823dba1a7c087014a01bc03a8481069e276c803810502160dbc08380f902f10dbe13593370146286a1a7c2c1010f0854052806f00ea1204043834f06de112c03a806f014a08541a7806d05ee01641798cf717360bbc66a96090492233c43888b91f0e2e6c67c940f197a4e34a09920519e50dbe30589db04d6042c08282f3146228240129395200e19b447f80a109b20bbc16285c5258249b46648ffa869f041c052808704d6042c082806f00ea0dbc7428a09004a029408389db1eee0b147b582ef27d6476c86b834e86df0dbc043810b1926042c4ed87810ba6152416283570817290458d436f93b602942689003200a151c4594087814a041c043900909a63d6214bc663141909ee80386cd2011021e08382c901f2276c0368107014a01d4135806f020a042c74f8a09004a021c804827b052e047c1a1840b25090a5e03680a5020e09ac10a810b020a01bc03a89db01f2109c9468025010e402413d834323de4f7213dd0071eb2255c05b89311fb50856052810702160414037807513b603e424092e905d24b9c93e8297058a09ec10a8f6f02f2401a13dc10b04f6369c1a985490ba509ee14b827b0216041c174920b0c5217c42f7927d25ce2a6c037951525d2099c082807506de2cac260842323921f143e790c48847042c08382e925ce482c2f7807500de041497485f106de49f4a8a82670c5209ec59584c1052e108c177810b020a01b48ed91ef0ffa4f74758442385d2482c314806f25d20a5ca8a87d323a90dbe1338a09042a25246ee434f85e647bc8e88a66852f042c08382e9241609ec17982c9089649049a3427b82160ba490592e725d204140378075057a444411e836f04f60d3c2a6835084f709ec08585d884f7042c17492e704ce01d408292e900de482c888823d21c20dbc15e82ef1536276c41291c923de293a10ac26714120dbc927802482f340247ac8ffd1ffe1b3482940a585de01b4083810b020a01bc03a8a9b1282410c499821504da05e413d80a5052e0e942518c0705d234ac93e9191114e4a0c702816906ee31ac93095e686ef0904a2f429784f60bcc0368a9b1cf602945f28639020a08541368933208625041be805905d20c245d5920b0bce26fc60391911146223c14b40a584f601b403a806f020a042c0838a9b1266410c4a0842307420e7c1bb8b8b24c208f487084b3014a12c42d88c1289670af495344b18afe01b454d810b00de09ec1d0839f06ee2e2c8218107042a128c1748d3f0b864d22251c10500de0854a8a84630a010dde0368a9b00ea01bc085837d1282410c1bb92b30ffe17621bbc2f300da2a6c73d807500de04140858107042a05e476b88d31192232c1f58245037a09ec1d0839f06fa108c4a09043126612c460785cd103e0f0420e8377182646e40b1822709660b5c25180a3101e2ebc0718c06896707441d084b30a4e02921bbc8c10b9a10744a087912242485417b829d06ee3ea424f91f5096f169460c43779282108c1be823d06ee028439a80f3126a1aa460344b180da1d3c87c818125660bdc11e91b90372498460984b7171509ee036807500de04140858a9b02f224cc82182f31cf62504211837d04f62e5c2588b9f0e9e43e40c092b305ee08f48dc81b924c22e845bb84b78f220fac76b9213078d12c6174806d153609ec5d287370b9a0bcc73d881b172e01d40378105021608540bc826d1266410c4a0837d0612164490585e70c5226fc9598b9d139646442e288a116ee232c76b427b80da01d4037810502162a6c10a817904da24cc82182f31cf62504211837d04f6337c40d82e906121644905927d0bce17bc31489bf19ae4a0c66c873711521e1c3c786c5104a338213dc06d00ea01bc082810b153605e449982f31cf625041be83a3049212c40dc81d124c2343c617879107d6) (ReplayFast.packedGroup 6 0x2e4465488eb196132f65a38b7115962d942f28b38995f1a84aba4cad837a0f1a64fcc9f1eb10a3681e828d1fa9327e7af828d1ea9327656e8c7d0a1e320a3adcf5f2ab2405a0edc1db0eb5228e0ed88a28c6b076c31a470b83b61c2a099c1db0265128e0ed84a282f3076c0bc495183b625424fcc1db13f1026e0ed809a8d13076c34447c383b61f0a0a3c1db028d01d60ed807483eb076c0fa420583b608121ebc1db07ad20360ed880c98b3076cafc4bc983b62f22627c1db28211dbe0ed876e988b076c97944ab83b612aa619c1db2aa128260ed8a0883f7076c0fd4a6b83b629aa60fc1db2aad2a960ed8aa49837076c93947df83b61f7a607c1db1f812f860ed90d294e7076c5394bc183b638a2526c1db149928ee0ed8a3a8a8b076c2a2466583b619925dfc1db2a992ef60ed95ce975f076c94e4bab83b64dfa5d4c1db1d912e860ed93b2973f076ca3d46f383b61bca375c1db0dd52e5e0ed91c4972b076c9d84b7983b64f2a596c1db22cd21060ed88408deb076c37a4b2b83b6452a4b6c1db12d92b5e0ed914e9543076c8a94a9b83b643c254cc1db216523960ed88e49023076c408423d83b608f254bc1450591293e01891c300de46aa142d3ad050914ce94b85332a9528f602593848577076c04d82ba94630ebc3a288292bc20964af8943a9447092476746bdaa464d846d045af8d7a16ba50dd403128107360e6943719a528364028a969417076c4a894cc940f0e8ca4e49ed848609145ee806d16610dfe5db837f17890e261c48e8884a7094c2df91a924b25664108495b83b6093451e49318a2e142c5a6467d905a19f242ac03312611ee66da86fd0a2a11e2367d261189d12fe1268aa0865f112c32d43238d6e4a7c7c242d38c0e3d32111c323065e3e620cdc42b00da21540cd839f0425066e036885504920bcca40881f08560ba4a7882131866233c46886ab12e6256c0cd95bb0a224a249f58b1b0c72141c36786811aea56d40118d78833710ac179948100da215440f824904260ba461994f1119e21c446588a111a2256c0cd844b2511066e06486ab07ce1ee431d806503361b3c111867b097e0b4a42acbbd07f22de23dcc57327d62c6a368c6b70da251220f7c5a10f1a06fc12288d3119a21ec46489532baa07bc8f985851d1645f408a885489e313c43dc48379166430480140cf807e0afc067841690132024a864447988a4eba047c447011e20da4e5c5531395190e321945b13d927d60d480de80a34c5c02849cba64e4be24c5c81f249521364c58fb71ea6079c7df406b807601ac3ac884c934f2de460d805f15a501ae24a806a909b21344d349bfab8a018c0328ac2935b107c39c93d693530bcc0368ba2934f0a3c4d6498f8f5e133c72a498b931607940f08f9093173e040f190ae93074aac677497f99220fb462a49579e5a3d0c3d88f40929b25342ee4955848a4d6203dc06f00f5252606f81ab0bb124de57a850919c924ceae68ada909f307c6e28c5880cf14fc940402981fe00a4427885900ce0024883470f8c024d5438749318096126403f48a386d638a2404d4f326e905c639081708fd3506445144f18fd213c2244c65b007e1a4c30184890d421a4c49888091552005430191170cb61dc441089e50cae247410288110a9e1e5c29e94d31db120264048ad69263541432d48f7a22e0d5a211c033084522ae2698f5e914f027429d84bc8eb705dca3d875a9137131c812447f858611fa076c02101d9221e1248eec8e931d24a5646f7803a1bda38cc2670e310c0e2458302814b1a84052407d806601f2439c04d1d85203e07795a68397072c96b4431944650ca135c26b0861200e1f395868ff739e442147df834e393a185c26b061513f613584fc8fb7099cac2428584ce0a123e9c03f28c9013e30f804e856f00fc15b47d1807e3e2a3c2c42b250d1d6e03696248def004468c419987320662368c61f21e91b1601f93b48d3b26a4802468f83a61e8ca62467f8a2a1424711467d84b2498a337c9370ec519a640d88171c71190e1208243048a2afa313cead21ca43f2249c49320f2121c7924493890a124c78f4609a3e23fea109c89b19c232dc1fa8c30836f327c5968f7503c23eba052c0a523a20512052c0a50c4e06da052c6990d3a115c88b91450c4e029400880151ab60b14109862f19c651b4a89872126da1042109c2c122a2377c1be86991c32207c2e28c6f014a356ca3488d112b6091453c869d0d2619ec30494ed05d21a940298dd32b224f8a0dbc2c522a219a40db81392966571432141b7858a45446ef86991c32207c2e28c6f048a10cc468895b14f21a74349867b19c6084c0db91e68cd345446ef85c518de091434c867b0cd201b417493f928da1822334c2c7058a454459f85d527f23dac07f864381063c72313d1510b8a02944c146099bbe3864a9e8d2c8427386431786cf0d560ba469640a5a2a2377c34c8e19103e1a7420a867b08ae445c2e2872f002a31bc1ab824500a601b45f48ce31dda23444ad82e91a5a1aaca76862f28da02941d582128acb159c2b2862708f5173612483f510e6269a088c11126ae07622e1c491091e3c922d8c2c506ad16463fe88788a4f103c8af44c5a24e2a62148c2910ebe064c32144c1a4aa43fa259c69b228912c6036878489472f04337442791ee1462211c04900fd)) (q (ReplayFast.packedGroup 6 0x32b2132c62f05e62b0c1259359119623044678973103a1d8c940859b1b2e1a0c0568265258616946004391975a09b493e832323222fda158c62f0ea6548c5cd82b1178a09bc14a42b1905a0bcc00b86470c9a28343a981450fda4494405874d05624a0433c85a50b56127c60091f517f50e3e1798ac303ae092c3a9842b2a464d6446588a11736051441686dd2256433c3528bf70dce56f41368bc50fda44941bc8bc708f2037ca8942ed8b564a02110c05f0482233c469887110c6089c76d963a82e712ac1108c7f05da30940b982f315ba0e3c5c1857100be091c9028871119e4d643b4438f907205ce1108c7f0956320c1c7857117061754643915118c2576c2cd85ab02e61e34640438f89561d4c612943519060bb41108c7f0e6e3bcc4bc88d5071e31841c88add29b6270c5c1439199060bb4255822118fe1cdc3a98c25286a3bcc4bc88d50aaa0e3e176873b2c12146c56e42ed871e0bb4625438f89560e3c61242ed85da31842558391170630941cd8c3f02ae272a1c8c3a509550bb66c284aa844312ac8a88c61103a0884625874f0302160c63787531b062e0c2b98249074610d446788cb10e2223c46082ed05e620b456e80612526143410e8c7d0d6e20443c38c250c7a0a641368e01224a0bdc6298479078d0bb66c184ab0b0631bc641863722a231845c183a30442312c3a781810ea6309432d806514ee09b49c68bc7224a037c23c8f308443160c1108b831072160c1108d8717050886255873918de15cc1c88221190618dcb058ef315ba25e446a960918c20bb463784ab0722088464185730e7218dc779896f116e22844c88c24844312ac110881d0ed1088625582f315ba088431e8c248b07158c25587531816160c2c2917704564a040a2912b148516162c180231939160e255875305e601b46418b8323b647444178c870b0a31822aac2ef18c1146e0368b8285db0bb461b44ab990a15541798add0b0631bc255850d18f912ae3898c870b0631bc1798add02722e0c41491770d6e4544acd822b045a318428d85011032116425590cf004e49743f944ab93e2192c612839f0fd631fc3a18a6b09551c4e2de92808b0730948bb825d18c24a04328813917060bcc56e8247105227c41cf858318fa0bac61b8713190e206421a88cb114256f43f9cc4b0a8e1dea389c2f3028a1c4a2c1c2f3028a22022aacc8502722e0c641915118c2106c40f8249184a0e7c44388cf11a6232c438888f11924fac56e805f0fe631bc64e80232b3631fc2cd92050b7a16ac6438c810f1a0bd43f38b25093e09b42c182990aaa1b2c49a47f395ba145c641476985e231820b9c769170601b456e824b0856360c63f87370f4e106c40d82591b0a53c446588cd126a254c35286ab0d5230dc63e80f509fe1fccaed917d187e055c2d5840302e51fce1f395bb08f20aa462693e28ed31d4c2c2c249190a0e8ca7888d31192233c4b988170d8e1fcc63785730c6e179428b937b0ed231fc56e94f918961fbc075825b23ee06048798d7f047a166c2928c81037216123f9cc25049232141d194f1119e25cc465841b102e1b1ca1a95b518fe008c63e86a90a1e2b748fb85ab19021e3449a8739189614fc87944f1902e1fcc4b984f10ec6261c3fa94ee8fe7205c4ac89850fe536261d885269b0f31bc641806d0a2e2b721d2c3a5184936161d08c249b0720e4641806d15ba360c011851718dd360e0368c9c9af30af475449cb84ae05d49cd428f8c26272a035c28f00d535d6512928a839f24bc87381ce94eb18e43a986c701f2051432d80831e264544363875301f2051432d867b0c72206c02f806308ca2f6c125953329e21fd446789730ec61bfc07f8053058e29d269fc0ff1ebd34ae8ca95769a430bcc00b8e94934744e44d1494d8f622534aef430d880e0c341aa47fb85061fec8414d1d8e8a475a374c437067a1ba2664c07d2bed15b62b685731c9115b65ff856d17f130cea238567046e146a3fbd6070fed27ee408851f1865188e01a8cc92681013e41685ab0b76307a00ec01d0022181c24b861f05a6302c55488271dc6188c02789fa9a3720949224629a10e41ec79383031f610dc63a28bbe850f0dc4314828700362ea24d6c2f3002e46ba001c2cb000645ea103c207135919be103866e9a33081c88e4761840e1d8266dc20725c9294e1038d82908f081c423487f840e21fa113c207044d2116103884490db081c436493d840e24f249cc207127124d610389348f9f1f3c3e288108fc305d44ad47c194a61f82375c7171d6e4a22299c6050dd617ea0bcc1790f822a6a11fc23f0ffe1ff42994ccf96f21962664c0d30342069c5cf49259052188a2d3c9250b4d331628b8b308fd31fa4373499fa2a2267a658c445276d24265fa839f1bd1241679384d31dd11fde90885008e3f46d4886420d838e101410646af900e178c27f42098022006435741c5849a01b400b91a90a95049e48281c5024d05ce31593e2829f104c8d4414d80da005c0a6819f12b505060a787f702e645b4126841302820822377c2430ddd1c4e32887130e3d1fae124816908d215bc43788711212233c3f5855e91f720443cb8c1e8faf205c95b43cd903a23ec4aa41798fae00fc0bc42018d421ddc3038cb110464d8c36a95d10cb21f0c274861d16f20f343e2820099631ddc32d4b919636) (ReplayFast.packedGroup 6 0x4a0424d89db008e15342a4804b00de576c03e8a630896116c24c8543006600fc87695f3039d116e85590a7215a227c26787af0a35012e03e80470a9215343f2849b13b6298c2a18033007e291400c804b009257cc8f38d011a2e3424676845b213e42743d79098808f215402389db0066132c22b860d0815132e24d89db00de404c20585470ac64a04aed81ce808f00cc225807f008e47e48cf8082893701f4265849b1202454424c929f00de0bd2290c22d2bad132e265860d0066148430385490816508c03691571002560a290c033007e576c2e891f7281a200466444cb8066115c26584d710aa148440085d0899700cc265407d80660674a1f807d099728e403f407d8582276c0ce91450d2a1a6c79a943f2602182c019803f144a49d4aed91f90ba2037cb108d7500fa19ac6d88a630d3e1a942a685410dbe3e6c837906b1ed641a426590588e875864729440b86ae102a398c13928451c7e037866512a22a5a04dc09b0591102e531878108151c4e7ce8ffb064a3fa2387c1b3007e57b40178a1680d7125403546e78f02297203dc07b00fd1b861088eeb02e51afe4fc92988d4f01c403b89c68703583c1c04689964a0b5c9f146838e421f0232fc5a50831183e17993eb0cb517e691094e88bc71e146d945df8036572a2ebd12f24d212ecaad933f047916de12c92d08b172f74600858b17f516a65ee8c0100162fea11fc5ab047d1546ae289bf14962e6a281d16516f112fe40e88191ced12a6ae98aec894b0bcc16944a1805e2872246c5130a222dca1afc35f06ce0dbc212cde10a122cba1b7c36f16822d145a58adb2bde12841fc84d313110dbe2848c711c42183c71343679c262fa40b98e171bbe2cfc70a8e1d01b637521afc35f06de1434398435f8a2614145af8b3316b22b145b0848d15bd0c7eb00867f1682141c65e430b8ffa175a17fd4f9047714442828e5b1cce3014734848d1bf5063640883d11741062e08180932c4d05ee1ab835514120d9c18f415982b236a42d0859f1c39056670b81591c65042616187e481db051407682f300de476c8e8825b0ffe12748fb95690bde0b1ca748a43047503b607691f9028903b607691db028903b636b8829104a3a0204bcf930a0612fa04ac2c30d0600dc15f809502f6126c24b8607017a0bbc1748a05007e040c084806d05e60d541ab868914120094a43941d077a08c43248779189e17ec923831e812b1a0c24d80370c0e0b0c04a844b02ae17e41aa81b324220ec41d482bf058e071404b88f9265e191c36a86db084a2ea204bc607115a512c3ec409583161a0c22582c302f6126c24b8037012a0bfc8a884fd0b4a47bc2b1814501a64c440e780972b36152429f8355031a18a425480ed0f3a1ee49fe8f1485ff062c34182c302f6125c32886d705fd02560c58683058605ec24b867b012a194417fca5f0896029c8a8911b0ac60bb417584a506160d7c06d95232826155c0b1805f05fe10a20b1c16317fd129625285510ae2488a2a8cae116d22cd4af78b62894b2dd459d8ae72bde2db21afc50906170d7c1858b8518122f7caf78c0286bf397c6fb8c892bde3962185c5711cd637f469a8c8f01ba398a04ac44b002e126c24b8037014e181c8a884fd0b4a47bc2b188f901a602540e786490b2e0c2cb0b84c706be129428a91bf19fe017c79544a596ba1a045b0435f8a0e14245b98b3915ca2dac1af83f90aa64252185c173111a2d44af7855916ad073e27e961b1325062e341844b058605ec24b80370c0e15448a885a523de051447c80d32622025c04a85b70316129417a82cb039e1ee49b384a90615073e73090a1039e416a0c5c037089647bc0698095012e23e42d2814509fa454400b849b092e177c3dc8f2d0b5239840c58cf1111a38fc3538b4c8bbf3a9c92394a509be2502252d06d20ee41f484584c709da12922dbc01721561ee47539247294a137c1de8941211116a62d490aa8aa30b0c2a890128b53131c26790a10b52429a2a8c551206d16a65b788f88aa31a0c36b817b0936125c2408321206a154432f86610cc6447c15f905c8aa318043d886c70d0a1c3c4a3894f0bbe1b943718833125a3c3c3d8901d1fe240a497c853f0a8615448188f9f2282133c0f2857f0b5113f68d0916b180a1424565430f8a2a141c56f417b85861b843038683092e13f43708683092e4a7c303817b0d7e5124abf865482f7181c01b8683092e1b84373801709b623e404c815d06aa0c1c187812902f64e942a785b70bc644a456b85ef0ea2128a373c017253e57dc040957f289513f601b835706a213f426d809914f91b8634184972aa61382352d3211406145c6cd46838c0e43bc327ca25196a196a2c2cba717461a045cd4583855a0bd2076c64f0ca2192407682f4897f2c0459d8387164505360a684be8aab1b8468c4489858a1222299c2df2a9d0836128820c8a37395c38f8e5289574c6c276886111b90d8e13786e70fea0d8a1e3c76d14d614ca1d2cf0527823bda1cdc4b321690e4606893c8871f181c32c42b18db6473a0b1c16304cb446c0b9416385d62eb41c782f305d62eb4561824b0ea610aca9193591196228446988c9119e223c1c882b117a606f40eb842b08f218bc1798ac304961d4ca91935911962304467888f1736106c06c884502c60a541378bc504ca1cd43f7837b05ee))) (q (q (ReplayFast.packedGroup 6 0x4b722d4c06d0779162e41186990fb914e628a8ce2853f0a7c29c829f04ba20bc8f0917719f21454689429f8b1647bc2d2829e8b17162c88d8c2e8b17169468b8cb519f20bcc0eb95e519be57bc1768d0e8a730bbc58045318fa21a9c8b4452988262e3a14fcd1719be30bc689829f19da142c680851119f212b4687920311a623241fc82450b42117c8fa95ef0cf6146e24f80a7098b16ec274429f898a01b46898d17053e30ba262cd13160214542258cf8853f337c90188d310f62e941fc8245053e2c0428a850f19f2340401184ad1a12343c0b485a1043e172a14fccdf07f2480c466895323ee47e467c829f0b56343a235cba3174a18dc5cc4367aa5a34ea0b1cba315fe018467540d780ca2b2a056cb2b00f5023e8a885a5180247bc0b98bdd240623344a988cb11420fe41b38ac3015a023c1be816317fa205c35c8ec70dfe146c3dd8bfb0f1e035c5e94367a7d61af45ff40ad815a166c92d9523011d02b62cd959a811f47bc0b985a5180211ac3a993eb15864544047832106ce2fec2d080ac86cf11ac0b5c5ab2b3502b62d28c0117ba480c466895311a621ec1fc816317fa205c5fd85a90b161e34af795d5133202b476240d782c62ff42038531278a0d9a047cbb7098a169460091ef02e645445ee920311a6232443d83f90a722fa423593eb2b922b0c4eb84eb0046566c5fc859b026214a42d58bfb2bde06fc8f9816b015a035c047416ba406234c46495ef037e47cc2e580ad02d6023a294c59b23de05cc2d28c0122a22f741fc846b27d6572422f86b2898b11ac9f5865c88d72ffc8f781730a722fa42d28c0113b245445ee920311a6232435e869317ee14a42e885d3100208a411684ff0a02127c23591f517f6113c26245298a722fa48f7817322a21af43498bf700462fe456185a518022f7490188d3119221ec1fc89ed0b3616ac5fd85a90b1657bc0df91f308be57542948705015a4dbc449813a8d7b47bc0b985a5180245445ee83f9240603e48fb81ef0d6716ac5fd469389d619760b184fc8ac70df435c41c7838e0c144ba453982c62ff428b8ac305de2f7429c91ef02e514e60b18bfd0a2e2b0c9f58bff04b61694600920307f207bc41d8bfa86cf0a748ae8bac82c70bc41b382f31586058c5f4850d17ee029448041638a72058c5ee453986ce2764052882d0dba1acc35a8a6c86cf14e42b1836706fa516476343678a7219448e3856302e60bcc5f486450c962f7456189d906fe0d9c1d58bb707ea585446988c90a1a2fdc35b81971082274cacd849f0b1a2f4c2cd865d17f50d9e29c8651238e158c0b986450c9618bc5ee8bc50daa0bcc2a8882d17362b0c12589d915422044600851f13be480c1b38bac8ac71dc41bf453997ba058c1798ac3105a2fa42868bf70d6e17641168c0b0a010d9e467888f17360bcc5618be90aa2143414c8bf704da2c921afc5390d8e2a4c179837f06ce20b48a88839250217648e79523045a400c1af85491f364c1c29c837f0ac6155c782818f02c50d7e8a88607268a16942b185ab291a0d7a1b3c319014a44ac349853905e60dfc480882d216e45444cf8839250217640b986432a4608ac8018f9b0ad2155c9f693a70ada16942d5841b01b60d9c0b1818904424d649ff842c8d2714e41bf882d22a220e42ec95230456400c2b494128a730bcc1bf80a52afa302c4a282f105d644ac29c9003063206cc7cd869319f22bdc66a8b9b0836092c40e84351202267c0c7818919e23b740b9469386fe302c17989452afa546229cc6bd27010dfe02593eb06fe194424b93070c0e566c09c92bd0a9208b42a38e9d0a0225f427e437f86fe4c1c55481f9002206ccacd85a522a247bc9f592bd0a7e151c2d5822d0a723b8c97b850106ce4c1c85f46178c3e4c4a1bfc7810c1a115c00a85470e424c142a681b325be1ca48b891c71d463eecac9817329220dfc1148879036d165e1df83bb04b2364223dc0272501029605282f3028a029430590ef08ae4c1417992811072009c2a3853f0aa2086218bc03300f502960528145062e23fc8a882f50fce126a18bd1510d2602940a284890c16445c98282c7058a185c16082f5062e1c64029945111ee2904a369381162234fc79243179d52126a052c2c7058a185c160860b05de0ba40769305222e0a249e9831725821224052847906290c5e305845700224c14a7594c7268e23fc8b082a10b2e44cc23d847914ca544c18b46df8d021f5a369c3331f4519d69fb946317720e5c60a4389998a37c21bfce8907120dfa338c6710cea2b5a35cd5232b5e4452352c7410c8a55ba297c6e30aa614ba29dc1a1034e08f2265c53b004a132c27f42f980de005c51b807b0d7e0be2335c60d0de226b2329c6b90d6a1adc99c947c8b13481ca8b86dc8a37092c16a44cb814208f224dcdd3126238fc2868b5288b715bc2c442d59032245cad84137902e1a04369407f97562c7a03ec1372399011e93e86250a01011602380450a8e4544aed80de808b011c022915113e901160238e9b008e01f4019845b00fe194c0418dbb008a18d416a853523de576c50589eb2a0d0b5622d9621008e0d548a8873105aa252222dc04700fa00cc01f844b089e1c7c8f791510e62252450580df105a0b2403881ab0b060bd401282d705b228241aa94a8808f276c023804b9b2a1e02023c0470a92) (ReplayFast.packedGroup 6 0x5c60d88230902181c66787990dae171c40295d1078a10dc11a86ad0d06153a356c5c7195d1a0e660813e846b08d41a394a8885317c42fa85eb149a4d120edc25903b50f86121842d11a621ec057821f0851054602c93d8807b06749f0803d07c1049e0a881268bff02bc3dd44f781b221721f0c819083656d4a0d88eb0e6e17fc9a886130e0224fc41a8833110a1e2446b86ad12790f661a487cf08310f5617a843705910cc640384f726d229ca11ac33f1889082e3ed94e50b02117a03fc69b01da11ea029cbdb025e2f42013c33109350046008802700a60f6402986a1004e01fc412876f1f7648ba03fc5d500a7009c03f82590022174c8a8854700a501fe03f88290022009c512876f046901fe1ea80270a8223fc03f85470a9a4c0432d80110106496c1df83bd0692376c1a090f30ba2174c3ff87fd100208a4115822d06f60f8427f843b04163ca4aca90b48417020c10583f32c3e3e74809818f1dd50f560138011046b4544029402785e20b1436b8699046a1a6c416807f00220bac2e885d9239e49f41608027045a44241cd90131b920fcc94484250d1e0dba11ac69b105a01fc00880170c161a6434889490ba220e42ec91cf058e0b040138229045648a411a827325ba0f74a628205068252ba139cf7d1e5a368c85442358a8e55aa102d189077901fe0a28011a3ee03b4177806d01be0bcc980954905d2182c16084e30a8e081422b956b0b7a16fc00893472266387c03f882905120b141ea88092a2656549144179904208d4a8795110e8205e43bf4235802e0b1411a868284bf0aa47544125846608a4472812506a9093e416865104be1b741d58b7c829b03b420a87cc809b01c403b814c808f0a040268046841b49f486e843b1c8e43ca105cbf315822e6453a8bf0838b054412681c483e72dfc7dc8b7680eb10fc03a41a584a20834101917e833f101c1548c4c82c7058c2cd8d6302c603f467b8d15034a341c0cf8cff095a34342d081f2834b34540b1859b047e34348fe85a11859067e0b1859b2bb62e8c92d80fd19ee289473d829f033e2bfc88587d682c7058c8f78c2c82c7058c2d281a483e747fc61641638b76067c29a81f31e22112c0b141f38896020a0d2d15103e634342d58d1522a207cc0d28d0c83e7067c57f8cf7015e3374af78d14834b067c67b915119ba2bfc0d28cb303e6333475e82f483e702bc13941a5833e2bfc8a88cdd03e6576c5d1419f833e47dc8f78c2d135209242dd85bd0b5633dc68a8d0d07f21f6caf784cd2545056e127823301ca039c0ad820a833f0bbc66e419d849251d49ac409b833a01c40d2819f02a62e7c04d47c79bce0fe463c47658022006413e92248ebb1454a604711a4fa0c8a2d3c2f3002e1dc44e94461822a160423085a68bc706f43c78d188913005c3f542a180da0bcc5f1850717bd031e07680c723f24512063c0ed05e6031c32d94bd091255a413a40c78c160b1416380ed05d20bbc17982a1018e115c008913323a24d1a063c2ef058e0b1415094e90512182c07682c105d201b426186950d42138c26c80c7291e1c447b9875d0eca178c53282752881178e03682f325ba0fcc2f1850b1b691d9618283e322e2410a3aec49309560fcc18292888e23096c5e042a1a9d20a2401f860b01da0b0403682a12a321c4426186950d42138c26c8f7b018e4b748ba84aa8e230bcca8c86e7aa922022150c3e328d60a822a2ce35074637920eac1d50a891b7e37f875d0dcd1afe3c7883e896714940969634873b0e8c0b389810eca288c95887c7275d0c9e2d6959a864b3524193832486570cac388421b848602bc36f41dd873a0a7a0dac571077e400a07ed1ef0b3647dc2d281b51862167407e8c2a836b16942d1859f1a2203f607e8ad10a2a0bb461640fd8b4a166c2d180fd196e496c0da95db174d06d6670857f0fda26ac0ee40fda9ae16942d1859b2bb63384581857f0fda166c5d381b501fa086c0de8cd109ba12ca07ecba719c22c0c25980fd0fa20a7a07ec0fd284d12ce5d38aa72b360a7c1de85712005086e0b4841b0486089c46984b303bb566c14f41b584860f9c96e81dd278a249c26e8ca505ee330c553821a836306d40d880710d7d1fb6688823f1a151fae8c790ed0066012401242f980620be23edd203280247d23ebc44b19d51f463a2872907564b223e1c2ab173e2a5a07bc06d002e437c03880f712b51f0663a8e388f77168ca0283f924d51e764a083bd20050436a01810d1ef50e061c090428f0b39b4457476d93fe18aa3b4c827058e424c9c14751812a1272398d5d12362551499294408e1f01dc0a0420980da005c10441c5a3521c3a0d7c151049a06bc0e280cb22851c7e8488a8b20051c663af849517e5097e179801704be56a2255cf1d20d2416483884ab20cd071e20381c68def1e84509455b87f6156a143c7ff050d1af60838a0a8cff08c445143318a2619fa195c331065505c601f8170897f207c25f46b98b4a4412259c249140d12160ce84b28863041c4a8442780361bda088c485084d022e045811087ab101c1ea4401880210c22e6c3a12c190a5e7228296851b0a348044395872a1732359c6050f85087e121821e828f051c9e94417807e105a349c3211b9501563ed8054891b123471e41f580da07d2193c32706663e62192cfa51ff20c946a4465da412)) (q (ReplayFast.packedGroup 6 0x122c82796372305139e0768461002e12147fa8603002252f44af865a890b0044230862f058a3fe47f38fe906a21b7c7f844618d6611842a68f9888c31ae424284e309b2139c2a08ff31fda11847f746b9814a121624286a1858e3d5c26884c91fe63fb42de88fe890b1a8424246b3858e3d5a242c48501491a862719280890b0bcc00b860b00223f9c2618691090a03b478191170dae27a47f881b312fa1c647fa44e789ce138c7ab81e31fe51a6636395a927062a04743461b8c3650aa039c06d002e007c00d8072808f4a7c0234669803e004c334468391d229a233ad3c9062916ce2d9854e8cd722e442340ad806602b232cccc727164baa31bd27d240e1272302d38d11e238022ffc25b29d20a245e490b48b63230c85d8d2c8b4f01b406f95488af30df43c090428ac34ddc6a545578dd64a2438b90d12541154e00885b087af0fe467d43d38f4a0f5c1e983548a9701b44a0452ba6564102290c6370c760a7a278c29f0ae651ba254cea30e8a008496444719a5a384c6ef8e151c3a385c07180dc803b007460544678a921f92000c5530af2244448c883310d6000423344298daa1b6c0c643cd86ca10fc22089b0878b56a4335938287231a8423c433585e2446c34c92dc837702340dd93ce865f004441385a7219d0c2e3ae867485ab174429085d2801f241410a853f001e15247cd400f801e3dc41818f6c842b085426984d1211908567bc84cf1ee9003e269907b001e421a00ec49705a600746c68214859b03b48db86d70b4a4d1a14bc5d10ba61ffca3b4251837a17fa0dbc6cb127104368318f5881af54ac805407d81ae058a02bcf071dee0cd478b405380a62fd2010c02123a2005c01086831b2a1814a258e6d0d66358a010c9db021a365430286b900fa0a5c0db80211b2a1a0c1188ed91761008631786ff0952365402b807d06fe18143418ef9036e4e348018f05021a09441a68f9b031e0b342a586b9004211448718537142a11c42b08a9c859b27244ea89e1079a2742128c6b90e660af420c941f04623aea0dbc37f1e0a400c08686831b2a06dc0c78f9b069a472a0dbc10d057a01f402b8d950c0a1ae434184a90dfe06dc60a8b8b18322f944c588cd12a628b46098eaf17ae1afc2cd852a836f04341bf900300fa152c02b8d950c0a1ae41f386831df212a437f862f036e206c128876312f223548f28be7089613c4340855684a31cd41ba8a70836f2e2460683c517c501f608686831b2a103c8e54057821a36543418057082601f202bc9db1b2a181408686b900421a0c77c81b71816150422885470a9a4ef41668dcf00ae005c30841b7858604360868d950c0a06dc197854d0a8e276c341839105aa094477c830a85ab0434010803f006e0b540db432f806e00843418d9508520cbc0694429806e00fc17782d58d063654254837f0c0a39b477c8a1a836f47bc1bf900313b63c142a68f9b031e3654248810d006e151c34184a90dfe06dc225852b22a20b520dbc02111310436086854d1b2a1504605842922a24c1c254837f0592151c10881b70cb21b847b7837f23f61b3a370ce8310991b3e6ca84a903e51966a58876c836f084404786e102e606dc0c98c4088531a0c07694ea852f1a0c6ca84a906fe181414b8940821b112c2a54021a2a2196421484a90e02008400f80130d0636541bf860528963be44a0810d05ea19a615589ae8cb31a0c6ca8e6c8a973654341865a88530dfc25487011e0a1b3c010801f00261a0c214844b0e8110a68f785a506fe1b3c80184a90e023c1424891510d06365430286ff0c5e196430e854d0a962e045ed8bf305aa091421492a90e6e2fb216acb8117e22fbc5ed8bf5048a0b543348c7313cd0b567d38bef17b62fd40f081e305a91d0680185470a9a17448fb8f9b1002063cafb84fc8e030064009807a8d9f1a0c6ca861f17610f3639c83cc8d5b1b6c2e846838db6151c2e8466788260b222a5c37f1e0a266c801453d845a4af2296c6d5289512a64ed837f0a9a06ca1c0c73908510dfe3bb83810cb61ddc302838128963be41bf806d002e112c98384a923960d2c1d8921105ea0b9422882ab04b2152a254c5d506fd10a6784935d26b10f1639b83cc870320e41bfca3f22a21efc01f87770c0a0efc1de83410f0a08ac649437185e2037a185c21128c2295424b8057007e00dc3674235846608b418585948403092c1228ae483f3566c60589bc830712040c1886503060bac42182f3002e0dc20c1c6d503f2060c36b848111d204220fcc48103f2574417980170a5907e60c1848103f2120432589e483f30bcc00b95710c8a208c21483c5058627020c1c2f3002e208c24086d70daa10a410082350a7a199c32586452ae2276caec8ab1145e2efc6de82f1234e0af45de867909ae0dfc0fc8aa903660c940c1838109522412333c607090208d44118ccf0f924a0229ec8230c0a0f143e28cce846b120417980170daa08d41e295d10a5b1acc94043c585e6005cab88a9a846b1b5c824420189020bcc00b86d50dae306cae88201046a0f147e48aa90026199c16443c58daa0bcc00b8c1b1046120436b8201046a10dc1e287c90c0e333a1e2c2f3002e306c21488230fba464c3cb95d103f22aa43038c0b0a9e005429e852d21a908d624086d505e6005c60d95d110461acc3978d2a8403120410086d505e6) (q (ReplayFast.packedGroup 6 0xac03691830a16552465f406ba7d6012c015803f00d603b434f91b700f65464056c463018d01ee01582f30dcd01ae025802b051200fc0358d570bf600ac01f860d06ae0d4408f803904b626ea035c2c900560ba4a74807b0bd201aa03dc02b05d20b2499a82ef29d20a240a382f30caa02b403d810190e646b203dc2f30caa00aca748289028e01b4a8c837902c61ffc03d81010cba041e80b86cd2031040639786c480f70bcc03d40ad805601b417982831282546403dcf6f02c6432c037d2dd0b8211e2025c02b05d20bbca748289028e01b417985f10bd63a9c025806f06120a0c03d89410caa54640b180ad05920854865933509d211e2056c2f3005654640b180ed1ff6331c96e8511072101ee025827480df00ac1448ea70bea0ba4037404b80560ba42fa82891d4e012c037c011059253a4035c25b0575012ea6186f12ac900ae015804b09ae47da029c0531701012e0158e9b10aa031c08384c48057042c03680ad046201bc74d8855018e00cc03d937d2346041c6d389db05e61e040159003009628e47b7880928da540464f828d20a241e4840856d1235012e037806d260a17a408580ad274647da015c06f00da0bcca208e7b0a22548a014c0451e0e404c0149019002202947fd81930922012c03680ed05de2f6c9f581008053404c0228f07092207e40148021202e17f42a68f9d0c1a01ac808867b2026011478386cd0606403401596032632231447e402b808a3c1c015901720263f1ca898222805307e480980451e0e084480b828f11d2152401494971f3a302c0c78139094a2b02147c211202e181c0fc806b0c9e1be2108d01b03f201ac808867b0c5e30e436682110a9240543f287af1c721a6471b42118c5e406c3719013008a3c1c7ce839b022a0a3c806406b80d6150c7ce406b80d607e480980451e0e04b40c78541203614fc80a82911eb612441084291852210ec1cd4291a02601142488f0680d715048068455202e404c2fe80451e0e150c7ce802b05223fec0c7853f202a122c0fc867b2036350c3f2932b0f5e01ac71c8fe917ea3f1c2c986fa88ab07e480980451e0e403424580210a86406c7ce818f08763d6c10880292029084633d859b0f5e078c3f2821118f510ee0fc80212036181c9e488e114ae40543d795db17e907e60fc8045093a10ec2a38549073510ee80980451e0e405421d84cf089615347ce818f2bb6023a21dd015099e07e480b86cd0cf6406c6a187e50f5e112c72b9383131d0e6e80d9017202601147838f9d081601ac9958fc7227a3fa20fcd013008a3c1c24b900d03f240542a4853f1f3a0c0c8084029a01a404c0228f071eb614fc2a490111f3a0454010818f203600a4483852e83f3404c2cd8497089607e494091f72b36576c16a81ce866b02940254329831e3e7218fc0ed26010c2e052865125f90a2e052912a84e709cc1af844b04d109ce2619307105a029436e8533225645dc1158379239e20e421c82f105e643b44a087f9148e3dba134c2f31072020a121c62f06fa1d7c21c829e844712540c7861483ef029416441f383e6236c13441bd80da2d1c261802702c6096471a842b074207dc07a8223037206f494f89b71b7e437412f422380da2d1c05782450f76175471b420da9ae097410692411c6d0836717882f041a473c63b420d9c6a33ac1778b47105e090c10682231ac23624207892b17e20b9c6cc8d2f083e059c13792b101b219aa111c8151d220fec3828bf10dde02bca658e18813f19fc04f823c841b06fca6b8e2e82a35104aa2817506fa05420f3c17502a3055c8cf407f8d8e2a041be807f0c0e1cc203fc1012882551445e807f216e01fc8958aad1b5e0bcc597817506fa348c27980d91bd21e3c0a8918707e6317c05a81bd14a621dc31985351bbd054603f81751d1a296a0a2c43b06450406a2091ef00da079caa2837d117a051410683a119de308c975920311a621ec431853519c6168c057821f03e204040968150841b083429a8e1a841b38e440c824b23de1f1c21988d310f631e40578633140213746e041e78baa51020a2caf507422d22052c0ed00ff1b5c05282f3002e004434889e90db20bc403f91570736510480140b58486092c62f40a581da1a4434b8011041a0bcc00b89e9058a0bc434d86d7058e20e4041951908f6400c3ce82732086186419a405584463c7a025c5a5028a23fc305801122a2015401c803308aa06cc05294c70d460b1405a804b03ce154c2a385410ba61744115822d0ffe13fc2b3831e83cf4cf41858a412006170ca9840b5858a182c02a8455298e051401c88ff0022008416683571482065ca054055828a182c22b828b1aea289429a869509c6130c8a891ef260223fc00882c1058a020c32d8461021a1df48f581e7016a0e84a8c8055065111860b1915b0a16145c57c43298956124c72683f92c3d0a2e8a888ff2c71088e2768f20816b317ca5c8ad880d31c4c1118f9b06523f9a01dc4851fea180c23080ed13b63c0c01d84870c2e3faa01dc46101da4c047ab84851fea276c78180111fce180c17988311f860a2c01d82c11fb203e43508069014a212442584e309b223644298ff31fda4c3c05a85811f32150c7f74461890a3fd436b84e701da11842428ff50c06004432d8e5d106250e44158feb1f863fc43598f030272020a359cfe70516) (ReplayFast.packedGroup 6 0xef2090d3eb00a20bbc00882f30b560734861411b80a20bbc6ef85071bc2169c062805105de377c2838de10b4e029c8e88de90d0201b45ed825b0022317c2d18241026e36bc75f849f0242378c0e98b95023616ac7df411b80a201b408d8e2528a504860df91f5243207aa081c02b051253a4209814681cb118ca904055805603141124051a7d6015401582f308c60144456849c80a3014416180c501920ba4177805508c64fac015806d05e6196c072867509263b7c8e892df208652fc32e40e5a7d60bcc32d82e900aa014416382bf05860314064810305de096c036806b2882432c8e891db0aae0fcc3ff87fd28f23b7a028c25b00a2174a03dcc072201014602a802b04b60ba4144805108c6127402a802b235a21cc2f782e904b60a2402882ef08c64fac03682f300f6410c24985bb246247442d585bf268e3dbc97d407b8b760154174802b235a21cc12d82890bde012c0bf8415058a099c38180512a920bbc9f5806d05e601eca7c92310b563b2c072823b0ad9039603694411ede11c206bd61d0acd021e05e80c3084e0b0c84d405580aa4fac177806d1282476c3ff944d0241015602a80c505de021c06b82f302c64fac14f91d123ee0c7c2a485470e3e0b0c98186cd0426405a043c0e500aa4fac8e880d7005601b4179831f1816400c8fb85490b56151c29f8f9b139a025431480870b0a063c1d240e5819201560be91f9005646b407294e92a924fac0368c0b200647dc16685492a0216ac7cd84bb1ede01520bed3eb01ae0a7c8fb8547106d035e021825b257a47dc8e891db0ffe035c8f781bd03360486015837506f205f409085f8833700aca8c82f30c1223b401086932aca066a0ded1f70b5600aca8c82f304b64af432d91f923b61ffc0768e6d05de265c03682c3037a55248d694e90972039c5e3888b128215247b78f9b00ab4e9c047818f00a906f60159519058653a4605856881af00aca8c82f304b64af432d80ed2a6e476c3ff88131cda0bbc8e882e923ee265c06b806d23f216ac10684eb03f212e43d88609058653a45e38941037a3dbc3aa8df2841b00aca8c82f304b64af432d82ef23a2265c036820d1bfe2f9c70880230ae2381a106c02b2a320bcc12d92bd0cb603b4a9b82ef01ae1ec430482c32a9237ac3408dfa837b0bcc01595191cda13ac25c81f9037a34a42838d2483f30bcc3ab8df4837b00aca8c82f30cb603b4a9b80d700da1ea43d888a90c120b0c7b794e9178e4eaa06bd5190042035c78b406f80de24920c9cf5109a63ef20afcfcd1de104c62bd84d32a41020e0158082823f0114783411986c21a32084c01107aa027e16b8d3705ea0e9c21f844105c6189404f4101904e10e48b882eb1a3903560528021225502d605a802101a902d606a80b5014a0b0c52f88e881ab029423f40c787260e5c14f40b5816a029408440b5814a0b0c3f180211dcd02c65608571168502b68f780b480df00843c1406b816202b46f291ef18ee01ac71785a100de02ac5f885351c3100f61249359119e25cc485887111aa4f8402f803c815b08340358e2f238e31dcacd859b0b7616f470c8e37015645446f240ab848a57bc3ed83f9099a117a035c0b1015602b470c85ab2bc2535c8f7806b1bc902b605680b18b4a38da056c535015747bc0558de500de2fc2055c5ab04ba564c106406f98ee01bcaf7842b0f4e273c124881924be10cc46588c1119e25cc45c890b10e2235453f8a83047e16ac715959b1c6a1514a13803d13564ae42b8805f0a4a0e749668119258636fa037c24910321e9c215925f0866234c4648c77014e01bc71791f50416127c264867b098a3862037c0a7049220643d3842b24be10cc055806f1c4602b45a380ff0162289471a40b18f4e10ac92f9427047e38aa056c5ad098615fc46588a111a623cc467890b01f200ac8d690bb2a86148c06a82351a5e38d447a85250d62230c8c8883311b24ae4987911309e902ae05388190f4e10ac92f8433119a254c46588a111a621ec63b8a7f15063864269847d015e02ac0588e8b25c62d1c3c58dbf00560ba4aa48d2f1c462024461919104e20a74153868f113a3584098883c80df01bc3d3842b095a273a037c4eb049220643d3842b24be10cc46988c918ee130c28c84ad11ea38bc46c91f526de082a035c1bd18ed012e02582e900d6118c03791f900560bcc056927b093a0eac77c40ad9dbe445c6d3951c80df01ac01585e7020101ae0258011059200ac17482ef29d20a240a3806d00de01aca90857b2a26134c9f583bd08024cd4262847880df096c03682f327d60ef47368401057501ae2d38011005653a4144814700da4fac8fb91d1077a19dc200806b25ba4062035c2f302c61b3480b889b00dd012e025802b29d20a2401f806b0bce17bc05680210c423dec65580c705825314085c7fd23b5031e02580ad004201ac2f385ef007e00aca7486211ef632ac30f941d06ae0b24157815e815b01ac17780ad0592042c8e882f3005654640b185e70bde00fca748f7b0512051c9f5854b2196552406390eb1ede05cc1eb8cd4818f00aca748289028e179c2f7803f1ef65464225802b2a920bcc0b180c700f6432c2e092eb0a16309c68183f919ad042e05682c900d617bc2f3802b05d253a4144825b057651145e040ad815a03b4015951923f201ea063c2f302c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf56015928a873b005c550439b802e44d21cbc01721c10e4600b90de81a700ac06942f580560bd21bdc02b15950de601589b886eb00ac4da431f80562c7218ac02b16190c260158b0e860b00ac58a430380562ae2012c01700490bfe0158afa85e700ac57542ef80562bda174c02b15dd0b8e0158ad0859b00ac57942c180562c9a15dc02b15e10abe0158abc854f005c2fd42a180562c1a148c02b16090a3e0158af8851b00ac5b0428980562d6213ac02b16bd09c60158b5a84cf00ac562425b80562cca11dc02b159d08d60158b2e846300ac5a5422780562bd2112c02b1581088e0158b3e842b00ac5a0421380562d9a108c02b16c9083e0158b38841b00ac5a641f980562d520f8c02b163107b60158ab483d700ac5a741d380562b8a0dec02b161106de0158ab6833700ac585417f80562c420bec02b15a505960158ac682b700ac55d415980562b320a3c02b160504de0158b74825700ac56c412580562b92091c02b156504860158ad4823700ac573411780562dc208ac02b16e5042e0158abe820700ac59a40f980562cea075c02b15c1039e0158ade81cb00ac57440c980562ca2062c02b1661030e0158b3c817b00ac5ab40b380562daa048c02b162d021e0158afc80db00ac564405580562cda00bc017005747bc01540518e5e0492025c44b011d010e7ae818f1dc900fe7de8f8f03c642f2015d1d105de47dc025805100da010c9f5803f01660ef419e802b29d242ec9f582f323b61ffc048837a8087010c01f802b00aa1444285804b2a9242ec03680510056183c2a4825b257a165c1de833d041e15dc85a85bb274d010e025803f005601b41799549235a53a407385bb008601ac30793eb0a7e159417f90b90bfd010e17993eb0166058c0218086812322b465c408780a200ac14494e904b611444dd853f0255012e161803f8b760144015806d05e600fc9f580b30096021c6da8163077a151c2a480952a3a544a043c05127d602cc025806d077a0c148ed87fd057e0f7a01fc05100da021c01f84810a22142c3078deb0122169c0758ec12b76030c23c408780a201b404384810a22142c0b9860f01220fe4add84791c86012c05e80eb01870afc35783df060a4fac1de409180560c52043c59b00a200441be805527d6040c04380b3280a0fe4469887b14420144015804b014e07c4783801100da03e4047403f80a24fac059804b00da00fc0648df3057e33541de8639012211e4182810b07bd0246028804b01ca405a01fc05502061a0428384c300a24fac059804b007e01b406180bd018a0a841748d270d560ef408a8dfd012237da08ad24d2505024639b857100a20df40488cd6818b02f406193eb04b6014403680eb077a3f2c51d86bb08da118c70f90a2810f040c02893eb06fa01b40438b7f18d647e40b985070d02318c0118c650ae21cdc1748c3507ca3082043c10327d602cc02580c5010e01b495a408780da031404391f9011d021e03680c50206141c5c284c327d602cc03691db0b56021c4008b8709f2458424f8988818b040c40b805127d602cc025859b06fa09248fc81730a0e1a04a7888cd12a628a42d58115022e315401189cd018a315a08bd1db0ffe0144015804b27d600fc0438c8b0f1a1edc06180bd0dfe14dc2d48751060a47043e94115a7d6323c0438c5a82074fac059804b020631b48fc93eb193601b45c6805106fa05cc2838c91004632540ce84590b562732081c5ab27d6040c708881b23f207e46ff80231c0e1cdc0368be700a202cc025837d1c16273404384591b72506c9cb841d0f2224340db4103a7d602cc081881f0096029c2cd806d0b7616ac04785071812021ca7b8bd8816702cc028410380a2012c8fc810307d64fac01f837d23b616ac3ff8801022a045c23c8c110a0e030c05e8dcd0a6e13840628dd0822f476c3ff8051009609149f5803f06fa021c08b850713160ba406180bd11a634cc29b922b02d2392a08bc05106fa00ac73580c3017a14dc72f88eb033a1bfc22c8750810f476c400804b22c218ac0e58086822b06e40df8e511bae141cae091611cc9040e028802b0096029c122859b00220df4a508f0711a621ec0f880f9831e227c072c37f012901568fc8054818b11640ce405591be045c40f91d100a20df40368055022a03e4081808f1c26582446988cb119a22844a980e5018a385c53c802b235a046c947859b02b5046e015828929d20bbc1f381470245040e8e88055022a03e408b805106fa01b4179850717d63884124859d0f1a02ac96a94f91aba031408141159c4e141c70e40f9a3a2015408b805106fa01b4340808f1c26582446988cb11420394062810327d612c2072c8c910f6385c3c6806d011e092453d841b00a20bbc1be802b01f205640b98dc9124257bc0df800b03da13bc053802d022a089c2d8816510a1015608b805105de169c053811b01ca1a0470b80552bde05ca08dd1d127d6014417785a7139a1164075811704b60df40368a8717ea38e40ce8e2d08ea2ebc91040e5a7d658cc17980510cb60bbc2d389cd014e045c8e8837d02360314028801100560394611411b83ae0fe4af78747140233a43f88706822f474402882ef00da0bcc6ef8bdb1bd2141c34088171bc2169c053811b00aa317c2b085a30482485c6d793eb1d7e196c6f381210c5644a408b83e71892) (ReplayFast.packedGroup 6 0x471c6f994db223637c2040c185084a05cc04080ed018a060c6f580db00ce37b40b482470a1e37c41758d25084206644378845037e0bb46f741998102019c6f68169018a335402f8247030a4f841208df3049e0c520c1c0810d4211ac06280671bda335404086a11be2536c6f991c702e6566c0b4805f048e06140cb849f084a0c8c2d58df51bde06fc8fa891f124621c435182411a4a0c543e88688810303146ef80810a2e37c20a2c4791e0d02066ef80c5030637cc2d2882900ce37b42868deb0c9e1adc32586450d8a05148e3817303321cd439e88110cca29ac24a8d8f08ea1e7c009801f164a474c0404199818a060c6f985a51bea019c6f6850d1bd615bc0b48cd5048e06141c48875033211a418a87d122290e26033864f0d8a127c322864b0d6e20a46f6890f1246157c2ae91f508b214946f784b5101e118c3324183818a019c6f6850d1bd6335431e94db229a37c440a864f030637d2191c0ed0b7a121a033c0671bbe0e2403380c51bbe107c19184550a1a37aa22ac1811df620b435b864f282a1bcc22a8673032d0c8e05280670936020c04780c51bbe33540318df32a4615cc2868deb0c9e060c35f8df512ae031420f874f0302019c6ef849b0a1a37ac3278bc7128a0c8a033c41f21e6008c6f580c50a1e019c6f8441f8936023c66a9115018a363c0b3823f048e37bc20f8d25018a1a246f5850f05d637c220fc41f01b247bc0b981bf10fe211c45288b906c5158e42f885b117222841b1449b8936377c282c8390711126e062883900461cb46f8418784da097a045c187026a022c42244259d8e3b4c2b1436f89360dbc212449b8a2614140738271051a02ac12d446d81da05c4ad1846d2a7d11ae36182f4862b126c18a846b0a1e3552243c4872261126e2358d550b3e2c6c18a8d4f0a2a353424d8d4b0046354429a856d1765167e2358d55062a14545128d4c88d70c5441c8bb308d6352c03085130a1a35346a7926f24ce12b43278c3b1ab2354c4ed85a1144a410c1df85bb1e4511ae41683150d42353c284846a8adb536c654446ba3c2353203ec06300f905e620a817182e21c848248011014a05e207bc07701ed08661b3846a826700cc10c404d82660132202c0a5148d0ae620382b88157167c05540b18ada02c2039c01500e50cbe35b832e833b0e8c0ce433190020cc20d2c40503491b1635086d08d8302949c141dba3de076a35fc37f1e09188e1018622850f202c143467f845619fa0b8c0ed02e100ee01d8ff68cdb029436e464f814a24022ebc0a5236916a6310864e83df0fe40f7432d8cda175a0bdc22b02f5086601b8218827b0cb409e41a98ae251ca045c02d011504ce0d4813284d709ac2d446bb8c023d92120c24127f519ae3358026819f0b0c06746b9a3de11ea1e3c773078d1a4e19a95a889370c5428b8d54804f126c349802700d51a3620b89a48af354642bc900309e313c4976454f8d1a153a13fc27f05e917262e4854e808f437402340178d82005a15ccea705720a9a359c6ed0f420a9a357c50704b51a9e8978ad6801f125c00746a38842036443641278826049a32ec94120860f9ca3c865c8d4320b405288810d6e1b7460581e92211132e47284ca8d3f2fd4677805f0461182e3058a988d370b7c17a4699874e0b9c1404027804e126c28382148b5f144c28881f0805700ac4f74017802e16ba084c02b0211027e015809e8d2f005c54740b1805602c219ac02b0669080601582008c23005c308407d805601f229bc0170a6d1a5601587f88137005c04d438980560e22349c02b2c01009e0158026840b005c102424f802e093a0bcc02b02f11a4601587c28363005c0d844898056122233dc02b0e85132e00b84ca8a63005c29841cf8056073a1b7c02b06dd19d600b86a6884b00ac212430f80560c3a2c1c02b0b050f1e00b83c68c4700ac311466b805635d2332c01713f5193e00b87fa8c8700ac54b4629802e1fda312c02b133d10f600b843c8c33005c3f044fd805613f2129c01704a5185e00b895a8c2b00ac3dc460f8056190a305c017114d182600b8f68893700ac24d46038056269a2ffc02b126d17ee01589328bf3005c4e345f5805655fa2f8c02b0fb1054e00b81528bd7005ca7e4081802e02022e1c0171c61170600b8d04863b00ac18e45b1805630722d6c02b177516a600b8e968b4f00acb0c459d805622322ccc02b2c2d164e00b94a88b0b00acb0f4581805653322bfc02b16a115d601595308adb00ac952448d805612322b4c02b2a51159e01593be8acb00ac5904561802e1d2a2abc017194d154e0159340812f00ac04b455180562aaa2a5c0171521151600b93248a67005c2cc452f80564e72291c02b0aa1147e015919c8a3300ac74c44ff8056452227cc02b0df913d6015915a89db00ac58944e7802e306a271c02b231d138601593ec89bf005ca0144d9802e3aca264c0171389131600b8fca8963005c5f044ab802e3bf2252c0170e99125600b89d28927005c26f448b80561992243c01724e11216015961488df005c237447f80564d7a23ec0170ae911ee01588f888eb005c28f41d1802e0742236c0172b49118e00b95b888c300acae4445f80562e5a22ac0172bb110fe01594ba887700aca5a441d80565302200c02b26210f9600b876a87bf00ac99743d7802e4a62066c0170199)) (q (ReplayFast.packedGroup 6 0x504c9f4418f83da0b340c782fe82df335c5ce818f19f9057e05290eb0132013c0548013059220e400f865111de2cb43a782eb0e6a00643178481068e0bc406f86670c1e0cf41f38415080e0df4363816f02be064c0cd8bdf04ce30241288bd483371944317819b04b609d40c782888337026402f80af1dc9064e5c28c8f18c6324464489f701ce27cc01e415f8c1e14240c9815f0246046c095818f01d5064e0de8291036e066c0c7c57127d1057e284860f08421ac4071815f01f2042c06182c1020620540b485e282bf038c35884210a12120424f848511a6232c47988a12772464429f815f02b208ec157881d19b5057e0208445013202940af818f0bda1e4c77784d31e75063e04c80a5031e3d2c2698fa282bf098404c80a50326057c045804282df183c033808f090a05bc0fc84e127d105be467888f00be0a6a098cd1f1a661e3c91d8a29247e206417e404f8516013a06ac099014a04c2009c82d1072007c00c809921d6029416482f101aa0eac009828b0cda194ca038bc681ab20e400f8019013243ac05282c9069223bc0b795ff0c8a03520b7c0a521d6026417581f7059220e400f88ef00320d2423b86a50d82035600f86d50c961a9a04ed1e5085e206464d401f85da007c009c82d0025007e32889db06be0a0417886db22ae17442a482828033007c416801900272aa4009879b0975006600c801f05e220b4134828b056e101460f8a6b0ca60cc4009904d0f0219f49548578803f007c176408580b2002200fc9db0032194414082f11072410a00cc099003e07ec4f18175003244e4126823d013a072425d4019803e07ec4f18175003212e42f785e904b20cb200cc1fb05e2026487580a5059200640b7840d0b6a1e5c2c5808501aa04fa0b7c2f1003e07ec4f18175013243ac05282c9083235144f5831106d210a4416825902de10120fdc139003f0bc41df83b9104e1d1453584bd1252004c00f81fb238e182a0fdc2f1077e209c1dc874514d612f400f8c1f013243ac05282c9003207eca0a88fb223206340548d6f083107ee17883bf104e0ee43a28a6b0d6a11f436a82f882df027411e4019a1d6026405282c905e20bac9a48d370cfe07dc1b28eaf003217bc535896d10e6209c20c83bf03f647b200cc2eb269243ac0fb83651d5e0bc404c80a50592194c25e80130032027490383170c3205bc20c431785d612f400c920721d6026405282c90ca61a4c48142f985e20efc1dc88270ef50bb6176955b056f20b4336428186be0264052828085070264052851923f614246038b9c8503003c80141f78506477c14040f783ee026604c80f704d109ce690866c81ef0264139809906e2026407b844b0d7903de04c86a108620bac07b40b5a28e252204cc2f1016a0be432886470c9a02641bf80a5012a278c1df91ef08f60c5c1618081057e0f7c200916d0daa1b6c17584d90b120adc5d0813e862f112c17cc0b511d24a020cac8270756475a05ad11b016a139494040b5813220e417880b50ed20ef205ac19505d6100431b80b5006e026416182f1032a00a441c80a505f20efc4d283c50e8a1f4a17cc44f105a4a0429f866d0bae151c3a489ac832b026416182eb05e21a542008037107202d422b87690bce0ef41df9133294a00a4aca922925b9040622586228197209c175810110861d14010877e81330264185868325010266065809905e20bac16180b50516175c41c92810c4a19742a385490815032e01086db0daa026417882eb057e0b0c0528607012a410c1c280cb08f6136490788650c4214c42d44099814a026417c900881333c14161847b087a02642a48d7c8133136c801809908f600dc05a80a51f36063c18b8195209a150435089a2832b29040ca8ed4862f16fc23d42f99ffe32d4263835e8197461c05f80cb072104f60f187af0279090611f816484731c8423641f589a613048ac41998542230c10641838132034a0b6c2f505ae034433340f181ce09c43c68a1e81b7171c20c40278ac20f92004cf0501b6009c004407386c226ca013c02700e6139413991512bb6174c2e88489045a20042f84073804e276c35c807306be276c01386b900e6215419a915105ea4a7c13d8a9f1c7d01ce26784c720fe151c11c402784e605b40c1885500664544aed825909ae0bd494f80270cee01cc0d885ab01e205d428e84b883072154019808309121c04271827322a20bd494f819882db1d4c0b6818304e60c5c51c885520060cd42a384e9137a073a0c1cd7302db400c4ed88b28013036c78280091ffe09cc019818302da020c244870109c6066622590eb28fa26bc088416dabb6135c09c85a702d9060e42a929f0223454417a4009a006276c19a8661098e09ec80385fd10aa123c24f8a9f1ffa184c088863f11ce24fc25388330012235a0b6c35f1ca6584c0fc40db866a4022040c1f50c45019e0338ddf0102141404740c59be2020441c808e80cf02040478ea100ce37b406d8df30e6e020404788391be203140c181991b1e3684344816d1a4a4eac35587e883330204047818322ae20042d28df51bde1e348f78c6719aa20e46f880db1be618e40338ded0e6e09640ba80ef05f2467c201837d062a56ecae3924881df455c400842704b2155c2c3801301de132a0c1c081011e20e42ce40db810204e4047408180ce37b40628cd50102) (q (ReplayFast.packedGroup 6 0x23b2141c0130ecd0a060098e6c84eb004cad94273802610ea134c0131b69099600983d484c7004c77c425b80261952128c0130cb5093e00986568487004c17a423d80260dea119c0131885088e0098d408443004c6a3421180263762107c0131bf508160098e6683f7004c60a41f7802608420f8c013041d07a600981f0824b004c09241d5802631a20e4c013177107060098d76837b004c706419b80262e220ccc0131a71045e0098116822b004c08a4197802636020cac0131ce5064e0098c8c831f004c73a4189802636aa0b7c01317c5057e0098e02828b004c64c41338026325a098c0131ad904460098c1681ef004c70740f3802639da059c013016503ae0098d7a81d30f0498540e38ba6328c2e840e18026044206ac5c50d2901a6161806881971cbc1aa409383aa0092034c2c70b7a17540b890492652494c0498015005e00d4070957700d208b49204093a09216f492993290b8a17540b8926707be034c2a980e101261c04abb8069802641240108d1b0f2a1cac37f85bd24ae1f8c99485c5104a17540b8915f00d2410c2f88f051f360a14301945717221a740f291ea814b0e6c33c82a681330fbc58d407f872e0dca03dd3e50f01013e042953a803b0074a9040438da6410200fc41901d100763d88fd6802732d441c801280330d842db4013803a013c02180a5003e01ec1d9864f049e004c2ff804f003a01ec1d980a5049e010c32793e500321ca482381c08027013c00e807b00864f9400f8729295e004c175819480f7007c00e82f1077a026403d807e8133007417880df05d6007c04c927d019601fe41691cf0086193c178804f250213cc03f40cb8086127204cc82d003a0bc406f801f0032010c00984f122ee113c115866d149226b2009c0430026026405295210af602d62668f0a80f7013c04c80a525062514302874f089e114423782b30a6d007e047804f008600741be80a5105a193c065801f07660eac03382eb0e4601ec70982231a5a15ac3589379239e372203dc04f0032010c2b78729188e38ec28681ea803f006406594cf04d202d400f80430c9e007417883bd00f60bac1788019105a473c0b982690086193c027801d250213cc28685ab1b9211c48228f06819702d40278043003a02948a39177049e446c06f822b077a0a2c24e894523662f1c0a240b5803a013c02180a500b2148c17891772236093c11583bd051612744a291b3178e11e4014404f85e2007441c83bf104e010c1dc877b0e4a1c544d68692803300640528013013239c200cc83904ca006400e82f101be3c3a00cc019104e010c1398522807b0f9c0b895ba803f010c05a82ee8033007402782f1077e019c1de80df0196120423081d7011e0df404c86c71e1e0bac06a829d04c6190c1f3833d080e1054242857711a6007c02f829f142233ec01e801881ab13ac06a81f9033244dc4aa40d580be0a7c6508955226e1c9a065c52304d23c3a027c2eb009d02d678981f90c7a088a03dc0431c26390431e8f12809f0bc400e80df009e148c787404f80861a8424e924319e1010e00e837d00260294363804f09021a8432686470ca220e48a391772502446c1df83bd045208ac2cd8c0b2506169417582b9008611e4047806702e6121446988cb119a21ec45088c112a604c403d80b515122a347208e431c7600f410640b59cc2464419e82bd04da170203dc6c7003a0df402791470086446c3288839077e191c8bb82290c9a0ae423c8067090a234c43d81732502166c17585a51196230446689530262106c04783bd18164a0c18c86db016a1a849d3941309c2038c02f822103123bda021c04f0b4a007441c8651228e0ef4605928322361a84240837d0026026405286c71ce2010c0c985090246046c2b880ea80870294009801d009e02643288839228e0efc32391770452193415c85a525021b6c29f85330632166c05a86a100f6032c0218aa31ea5032e065850917be30240558c028197042c1578d9702b101ee04c80a509a6409a027c6db0bb208ac8a8804f003a20e41de85d1268a57443038865199e12942d585a5040a2f1c89f80f6809f09a436a801d06fe004c8a886450c961dc456b839d238e04e40cb847506de05cc29182eb009e30ccac08aa9026642fc238404f8db614fc2e8401d85e20d7c00e86a1002602640528f6f00f620e4027407b86160072027c5190a1201ea00ec013003a03cc41685d1107209a406582f1013202941af854905063dba00ec26900260d7c02782b10db60084178801d289217442d2807f8b560dba027c0a5013239c47b7828b01aa090c21c82f11dea124403f401382be013c00986b702de07a4280416f8c3e302c1e3801c82bf193c009404f8026013c32740c9846621e2054c2cd00ca042a027c0130d6e0264052804f05e247bc054832f09ce0ed41ad8419059102a602780130d4209a435b8c0b0c51013e1788013105a1a8435b804f0c8a1dc43258e7d0cc9013e00986a105d61c4435b83bf01920cf402780a88193004c04c80a505920d6c315832f09ba0ef2054c8ef21aa2f1c8e995aa809f18741c7401380261ab4176401f854203240f5816906ed00666858cd905fe332c614825119e5004e00980a521d6026417880190cce20e430782c907ce007c1be80a9009e18bc3288b2d11de1cd43a7815f053e05bc0c7850900ce) (ReplayFast.packedGroup 6 0x58c166817d089605fa0c8c5bb25b105fe0b18cd30a2e0b320bec51519a9059647e824280eb110403a40b78ea602da0adc7290079048e195812282b30d44866803c82774a7c132413186a60c9401e412386aa00f2087c03d2c0a0772085c16308fe0b02075c63b1e25037652083570079035e2df81a4816305e401e406d8b4a08ec8a880d7011e02c403691ef024602ac08540d7944a08f493a810b103e47bc09180b100da056406b803d083a51a40f780ea81af49d406b873f0475035e0ac810b23de02c4036812303de480a058d1ef0246169411d80d7007a0fec11e823f0b56059492d959b0216183c20e81590bee1c1439b808f26ca112c05840d7a2a2169411d91ef0246037408592031196228406b82af0d1e137414e810e81af169411d91ef024603740859203119a254c1fc823d036e1aac06b8159064e1174047410f82b608f40db86ab03da09bc16840dd81ba03ae2d2823a81bb08f406e82250a22142c04791e904cd03768f78123047a112c04783730d02168c361842705ce042c30783f901ba48dc41487870f1e2a9412f82ae81bb47bc307810b03da048c11e81590a3218e41c6874681af232c11e881719b61cdc120403d827600f408791ef01ae16940cb823307f205f446788d301ba242c43d81310b464b8431981b9037e088407587a30b5608fc2ca81c10a4a4ae4acd8b1a82fb16940cb91ef04660fe440c958901ad037622580dc821f00f48f785a5032e0724119825927a204c40558ea101d5037601e816301ba00f4035839b0261037606e9239073e0e1c08780d702fa28c428b8bb482fb035c28b8d3c821f0724518822281bb289421580dd0a6a0efa06ec0d70012018c01e806a81af00f40f440918ae6400a01fd171004255ea01ec03d007e2c6c2d291512b36471c512831f062a16ac0be809102fd00fe8a8803d01ae00fc18287530a6a0c0c20e81b481af00f401f83050b4a0c7c0bf83350d02454418a80d723de576c0be85ab012302ac04840d7a2a20c543a98303083a15c406b91ef02f9035e2d2831f0b4642f43a3878d021d00fe01e803f02fe0e6c1588023061100fe01e85a5063e1d4c93a8535047e16ec18a841d23fe02442e885d302fa1ffc11580d6807b145c28a80dd007e112c01e813ba2a20c5206ec50f0a2a56342258d66807f356c2568d5f007e49d418a403f8a2e169402385151ab60cd48f78c3d2bde146c3ed403d807a47bc215850f0a2e14542d28d7105fa359c0b995bb0046480c6b488d310f600fcafd95db0b3616ac10f80dd1ad500fe28b82fd0a2a00f458d85a51ae247bc0b9842b2b76143c6b380231ad2480c467897311a6232439b88cb066a092c20d813b041642ac6b582c3083216ac9668543007d04ee36686c90ec100f68f7842b0a1e14542d281390276566c2cd8a25011e35c46b38173007a008c9018d6911a605a443d821f0b9616ac6b5413b8a2e14545128d5a821f16ac04840d9913640f205bc63d073902366bc824280872e7c2c0400581f206f428785151bfa12b40334001906e1e0404280ed0002010c1b18fa1066640fa000c2c7106e03b42418781010a120458d8357000240f47d08eab207e064415e93030afa3f847af88ab1222246448a89130cc60234016889510d621644a589630d160a9409d800503b202dc343870d0f5a1ea435580d9021e077c2aa40019636126404280ed09020d8c8108fa30c260644000902d260615f47b0891910d6001429f81e320750d8e366844b09320e2416ad29f01c10b1e24c883701da120c3c08085090240d481b8f9f141e40cc80e86cd0c2618fc4a18967246a40a4225853f05aa0e2204cc75302e226941db8098841f083c28481f08573058c15c85170a160a3a052c4db09ca0b1c52b92570fc61c6c31680a4863719c4140413d8c0204f217cc5df06350ab602383690c7a0e3a10ec2ad2c5d011e0238bf505f20872118c2cb0485087629a8e1c808f011c0c283c5008e0df42938d65073233ba023c23100d645446f4873b11962304467888f078e0614677869f0a1e389c0238e39077a536c7478e2d04da35fc121825f1d5238047198dc3053a0bdc1e54047830a1a7c1e3804707563594414823100d645446f4873b11a621ec8e7959b18f64a242cd8395043a4a42023c829046201ac8a88de90e76061434f850f1c4e020c67788cb1142233c45c8d9d02ce0d8c69886c301ea473c023825f0b9e0fcc78343c7830a020c34f8f04878b242467743c18646141c08a43b3944a2aa21cec52102c505b678986cd1e29004e009816c80fb004c03e439b802616ba1cbc0130d3509fe009827e8057004c01541098026042204fc013013d01ae009806a8723004c30d4201802608020b1c01302c50e3e00987c08433004c10c4389802619ea1c2c013097d073e00981ce86f7004c2c14377802619aa0b0c01302c10dce00984fc85a7004c1694371802618521b7c013109d0da6009898286cf004c2fa435f802617c21adc0131d390cc60098964865f004c2f941cd80260732196c0130b610c8e00985588633004c2cc431780261612185c0130afd0bf6009857485f3004c24642f5802615a2178c0130acd0bb6009836685d7004c53342c1802613fa15cc01309e90ade009891c8567004ca5e42b1802613b2150c01328fd0a460098e7a8517004c9f742858026)))) (q (q (ReplayFast.packedGroup 6 0x12047008eaf04da0a6429082ad0506002c0c7409d813a011404891ef0b4a45440ff409d8902018c07b8061012247bc2d295e30486001402294df05520cd4164409785ae5462031d1510b4a47bc048806304860014a6f82a90902025a031c091053e1204128809d202e148408b8063023d0276240809122a2090c15e809780f204ea048d15123de024406b8097013a145c171409d812e120412880610486024406b8005016e47bc2d283a1014e405c04e88cf111e03bc285826d1af2145c07340a7800a0e8412180d7103a106c05b91ef0b4a029c1fb803d0a2e13e40cf8ebd0242074c39c878d01ca085c07887630cde25bc35488b701ce061c95740f187ce1bfc0ab835505ee4f1c45d88910535039639c80050742207420d89dd29e20e0413688cb0f661ec412f89350d5203c2053d1ef0b4a145c072409780c2090c04880d7000a207405b91ef0b4a091404b83f9014e0e844ee826d0a16145c27c825f0519029e00283f5007a0fe48f785a5028e4b7428782a9033e4f8c6814097800a0914240825100c2090c04880d7103a02dc0c290170866233c44780a704da03bc28b8005030a03cc1be80c7012e079c01e40f38b4a051c12280b704ee0bfc0f7823f010d03be1d08e8e814f0014122881d086602dc28585a51af2145c146828f074209dc05340d7800a207405b91ef02c608041d084352b7e233a048c005016e01848f785a500b202440b1820100c60e8408a812507f2035c13b81f681af47bc09285a5022a16dc11f812d02ae02cc43e803c8123018428b8090814f07bc144823f04e10246002853500b247bc2d283610b6e124428880bd05de05cc0f583f9048a1cdc2e6407d800a031ca9d803c80c312041288061014e01f40328521053e035c12180f301de01b428c809081df03bc05340f3800a019414f807d077a145c032848100da179417f82b905ea06043f3929f0a46114c2578473283e0a9a06bc07d103601942d2840f05ce149c80b892b06fa03bc036814705d20bcc2b987390d56081c3d593d4814f0184079852701e60b9c240808301e610dc78380f904a200447a38061074e035c05385a5020604dc2d686810f6a3c640fc8f4509ca0422081c481010603cc07c825100c2035c28b80a7853e045c0fd8247081e0b9c293892b03320df40c4816704de158c78c84f7014e042207cc0f301ae0a7c030848101061484176840f05ce149c0cc811712560df4123818902ce09bc2b184f7014e042477f40f381ae0a7c0308481010616941218005070a03e4124839f1e0a10d41de88cf111e03cc29082ad022e143410281031e0e35e4136829282070fe41f68133038e0842079c4810106035c14f800501f20e7c78283bd00c209242d2838504a22774136810f020603ca087c39f049210d4467887108d2084c28b8194820700447a38e010dd20d0478387b11e9103e6036851703f5035e05b84810106094478940618902020c12880610206035c05b8c5081af0184240808301f23c141df84370b4a035c079c0f30a2e04da06bc48101063c1c1df803d07f60fc40878521065e035c108410f807a0fec2408335010609447a387b51e8a16fc17841038902018404180f91e0a0efc21b8f07007a1694081811107f658fc0cd4061807a169403e80650a420a7c0878005020615cc0308709028d043e032848104ba20bc17a91e30a45040e28b806c81f312040418251021e08640368f1301df145c03e40c582ae00f2032c06300ca01b203ec07d02c5030e05e83c1051902a61df8a5106aa26749284067800a031c01e841300ce0df40e282910a32145ca204067800a031c01e837d02ba019c126870f04122a140a784b080cf05741be89410826473c2df82530ffe3ccc13e824280ab0aa4121402b9e720592002c02b018a0014077853500cd00ae015800502fa015411a805f17b501560be8063015100ae002815f04a203e40e68f3f018a1694077806723fe090c08195db1e8a00ac8f480550a2e011caf48c5e80ab030c02a85a1025500ae132802b0ae627f2081c005020603120b7c243072e09fc47e880d0d660f620b5cee10485057e0028829018a040c2e840f9800a031407c81038b7603bc03340f9800a576c04140f78106076c51e819081df144428a8234818b001403581f1018a14d4002806b01de28940f880c58a260312077c16f03e20014041817d00d6018c0de8251039a3142057c80106bd0016002844b00cd00168f780f702d600142d284c301da008c0bf80af048609642d280f50d121f9c0ba89b70c5603bc0d8867525fe106432140af8986319c0be860f015e145428c812b01f2030c081827300aa01b431c86810ae206a43c695b51f1e07844b887bc815f05f40f8816f03aa057c14881bd00be02bc2b8900301be3bc20bfc4c30d2a57ac361824282d7130c002959b0a8e090c0b580f781ee083a0b5c829253e1a24169877a800b08fc00240f78a2a1aba002cea102d647bc30785a501da05f400285ab036a03dc0bf81a50a2a01b207bc17d03e20a440b780f702be017c0e141b5800a03b40be81b503e20a440b781d501ee057c02f85a30e0a15c40048f3d007a4bfc3ce41b582fa05fc382803d02fa090c75e81a500da2f3c10d8b7e834b069428a8102834b1a04a6d85710256168c85e419785862944981417f97ce030ca6d8e0682fb) (ReplayFast.packedGroup 6 0x14e00280230486002c025817302161f9c24f959b0fb616ac67a404b8a2a058a005c0231052014c00282490b4a002c025852f0896090c0b1800523ba23344a9814705de0cb407e8ea5246e042c15d87870d864a7c12f941521b9012e8e380228017008c8e3822700a600142d281470a5e0b8c0b1824900464774469887b009600f441487290fa215443cd80870156168400595d509660bba025c163103e04d42ad8087047e116c17f4023853e008c0258091044d012e12180230b4a014c14f91ef000a0e8c124816329e223344a981470a5e0b8c22582ef01fa17dc0558ea5007a021c75e82ba8047008c2df91fd0047058c28b804b0a72012c0b185150216001414f8053004633cc12195b70339012e0b185170096112c611404b82c6145c2d2804b00bb112c023404b8b7600140b185170896143c67284ad009633a202bc00f273d014e02b844b00a5015e03681630a2e2e62029c06d02c61454047404b8fb6127c0714027866a15342334021a73e00f200dd49912fd00565f28b8b183204bc5eb400f8c0e008412d82630a5a014c00d8015092e276c007915100ba090c821929f05ca400c11b91a500ad003e01382c30c0e008413182810a5a014c00d801501da276c2078243035a0b94135822d12821e74782800f0ba615244d0804a8043009c00d860700420d6c0308407081e090c95e959b259208b42e782870a9204c2030c01b007e009c2d29151257a471c07382430036181c010835b004e4af441484a9045a1bd417c85ce80a70af4013c0210036009cabd805301c24a6c11492bc80a7454402982430036009c303959b2592118c10e82870a92048a029c53d004f181c13180210036005424b89db00a600e40138fd1155e01844bd815880c3276c00d860704c614b40138fd105021514142802101ae095c22190d70e16056202ed15101ae170a013c0530072181c140852d04c6006c00a8497004e4544121866909be2502013d003007245441218669253e009c02bc44b039d014e01080dd00374544029801501da181c121805d00c2006c15482c90272098c29685ce8037276c030805d0486015c1bf860700360ed4131852d050a173c0bd85868037018402b89db0272006a030c0150486015c029837f01da022401e83bf07721de4030808b0592104418d82db0dea124a045c5a5238e1062030c779002a181c25582a915ae2034030408980ba0054121805706fe181c4ed808904c614b412d8285077a173c334816b06aa05ec1838451060102260448015092e090c94f805700a60dfc1be80ed0c0e1de43248771029a0eac0458003054e19c425186f70cce0252045c3ab029a090c94f837d01da0c340458095ab36025422580a6815b36940a240958b36001422585ab02160dc41b980b7012a02b418587db2bde172c07d84ef041902b640c80ab015a09c428380b2815b017c1f0409582e60c3c09285090325022e209866705b6303a044c015092e4a0c1de959d04564af202ec05d13b6015c908822d257a0efa02ec053002a03b412182d90592276c02b921105ba08dc1168607067a4af412d92bf11dd015e02b8053002a03b41a382c9013e0cfc01c84970c0e454412182ab05b21f7c3e5825b098a555202bc60722a247bc08c87cb04c60a042c94053802a125c1bf89db0ea2040400a849706fe276c3a8803d0586052c029915101c205c4002929f2b3604e42728373014e0fdc194805680a7005424b837f13b61d4400dd1510b2d0056010801513b60b4c85f401584a24544072860700361de43b885a5002a02541d582b3056e093c169839116f2014c20385032b361d4c2c684fb06ed014e00883550592090c15483d3261653842d98456802b16940239151007a005400283f70051005602985a504a2006c3b8877922a20394303824f07222de40c683d1002a04a420c85c908ad014e01e825100361de48a8833101ca181c4ed8411057a038412783910b9e2de490891630771006e12880e501ba04c4abd8ee30036011c4108179081a2ac45de401b80d6454407289db0366006c02989a117b6207c03680ad01ba0f9c21988cf117204c417b82510f4e017403784a917da2f0c1c1927680bb04c417b80ef01b9014e072813105ee03744ed81b304a245441d2803d02f24d3c203897d00a5006e4ed8f0f00d60b4c00d82270a1e0b54672401b93b60394198915104a203c41be80cd00d60014b0488cb030a092440f841b05a641543bc8607049e2de41c882b70ee2004402f805d206a038400d8095075605e42b2804702ce1a042238f5d030a148c1bc837506ba4a7c2fd82150112022a066c25113b60394198915101e21de4303824f16f20e4416982b70ee201ac070801b04ea01b4287929f17d5006e334803d152a052c0c682c30b9e0f449f38015003604a4116921108ae033406d854e81e306cc4cb897d173103be9a7840700a50396072825081cf08a443c40e580720eca06bc6690485030e09c8018816f05a418c8d9e814f0c8c061409d87f21694023407387f22dea00ec01d2a25018e31c851e80c35154001401980c2018c00c806100c605dc0488481013a454412180a7057a01cc97f898d1d520992053c06100c602748a8824300b202448f785a5057a01cc002838507ce0a7c91c842f119e223c20c848126760eec29280a706ca097c13240a7853e)) (q (ReplayFast.packedGroup 6 0x9f42a18039004a0284471401d886e001c19083bb077e4e1c12182dd05960af48b6801d001b24ec00d800c803b1834073401b80b624eca9a93f2801b431c78b8ef71dca3c0c09e8f10800f00f4003801b001a4f9400c824302c60074016802b23de089c2878ce504be331c014402d807a001c00d800d003a037c0d181ab048601dc0388691004a00b415f81cb005200bc75491ef00d20182017c24305ba185c03492dc805b00f4003801b001a037c0d181ab04860074348807700e200944fa82c9024e0aa416c8a090052032c96e401da7ca058c00d80df0356006400289f525fe0df41f38867119e22e400e8091197609b44ca92bb19cd007600d80df003a023429a810a803b006c06f824325fe4374225807100ee022c085401b8762002a006c03d001a001c055400d800e00f4006814100150036003800b000e00f41da916d0486006400d82c3001a1964014400d80360afc01e83a90019006e01e82430596001c1da829f0032007419e8349057a006c05180fd01fe089a00ec2c90552169496e8028803700f41d482bd001b090c90885b704b2082407c849c800f454401e8007001a090c06f801b27ca00640148855003a122c15f82a905b218d494f8053024e1a5c0288060803b21540148243000a4f9400c82c91d5247bc35e809d089a029406f86bd000a090c9f28019013a01c403080cf034606ac00286bd013a018403884a080374bfc02492e705ba1a6447e80df005e10c40d186171e9e034a006c03d000e4f9402c837d07ce0cf41a3834901ea104c20782c3057a3ae416580050096233c4478293053609b40468855001a3d84820903500763e8c7f19021263a044c0168445008225dc4b0400d80363d740068f6280372154130801b001a3f7c7cf901d1fe24f0c07d401b84c23f947fc8fa52046044c0168445008206ea006c6cd010d001e01e80f7000e00748a8809f2a26090c154800d076a05c40ae806c801b090c16c82bf013e15ec00c82ab0552057401c84c52a260d2c19f801b077a038c006401b80720014a90834b034e1f7c0a1853b02a6024c00d95750b72163c05a8478803713e41f982690a1e267400d401d807a001c1a5833f01ee0074a90951314c2522c17d8fd6803b454400380f7007a0b24101834b067e090c00e83b502e252bc4ae806d0051007600380f7007a0b2401a8203067e055c0798417005201a40064007a2a2007401e800701ee090c154837b013e0afc394860d0682544c00c805d0e5e0fcc225837080bb05048a1860907790076003803d01ee027c8a8824305523f5c00e8355057e15eca899521014e1cfc057805d07564c2c05485290639017600c805c814f00f4003809f01ee007415f857b2a26548412182a9014e1714aba8479099a190478540a784860aac154803d013e3f5c1aa82bf0af6544c057837103ae450c053875307564c2c2ee896910ae02ec054cef726e63c32053c019077a011c22880a9014d02be86383a9076a06bc98582eb0eb63e8435d902a80db0c740b68268801b0c741758f12800f001c2a3925b000e03dc01e854700520d0412182cb001a3c547818ef71e023c441e1866305461ed40f283fe801b090c00282c90a8e00a400680d12bb60334225809c801b090c30682c90a8e00dc01483410e5e1ca40c585410e3a000c1af800d01e60ef420b836b063a02fc308400d80520b240d7916d08f60f7423c82eb01b1001e01e80f7059200a4003806d01c2139417385d32b36576c2e8822d032e02ba003c03d01ee0d5478a8f131e1e3bdc78b8f010eb21ec4331894d0bba18c44b0896912d622542248869118e3c3400382cb048610ac1d380e907f9001e33180e1054a0a8c00382e7001a4e24002406d86aa0b2403682cb04860d9c1e683b1074e48a400e8fd700d204247e98a3304de2f32036c2c9006e00a41be80e105ce001405e80d50202040c44888d100da471c087406da07a40fc81987b11466044439d806c81ab05e43ea80d5032e035a087c197245200747eb8109875a1d6460c4103817a038417382c9006e00a41be85a50202040c8e38197245200747eb83ad0eb212da081d03d052a40fc819826d0f6228cc75481111812141c047410181a60c742ed94f5295e0ef205ec3b501c20b9c1648037035e060c06980290b4a02f417590d722ad02f681e903f1fc2036481287b1051643ec28780bc81ef00f419e834706920b0c15e80f5059603dc07ecee51e2e3c3c78a8f131e063bdca8f8f0081ef03dc08080fd2a6a3f7c7f28f9726563f62080d03d2a6a3f8207ed035007614ac7d140fb8082044c22281ba81f34374a4a40f79e963d8c7ab8f5f26563d7207ac40f048503cea92824281e3150447140b7883248f46c980c88167169420c9195016e02cc13e85f881df458c35940e7886e05d491e839704fe0db42a583d8813b136c3f3809d062d03961c9800481c729642f540db8272002a066c065001502de2d28591232902ce3ff8801056a17aa055c157001502564008311135d024621b808d0571022e07a81fd0c6a074445884c880474e7c293805900460022044c13904a1021e3ac85350711018600284f904d2143c00d40538b4a47bc1f9404b885a219c10040238032054200bc37d000a090c1af83a1073e0e1c40580170eca2f2a005d1510046471c0118a2500161694029804b19f5) (q (ReplayFast.packedGroup 6 0x8c416182bd00190046007800b0002000c0088019002600b4232401380d60944005800900c6401a008d1510162003c0018001000a00440098047002a00247fd83f9238e17ea00ac0010026003c01791828027004400280b1001e002c0008083000601940048f07005e471c0398aa6802308c4007800300020b0c15e82c5002212a48c180150011004615e800f00160004041800300ca3c3c037802b2161003e09c800f00020942007c019000201ac001800f066a4544013827a801f031400080890006000401181b28007004400780028003003c8a88000800f03940054001800203b40018085000e007c07680030042001a000c00701da00040b880030026002ca8c803323d600c400b81490052008200bc0ed0002000c009800b23d600140038171007e25f400d83f707ea289c00b8b8c803703b4000800301ba056c00340138272001e8f780ed0026001c001801b003a021200dc0ed0026001c000800300160014118801b23d600cc1f48f052012401c1fa83f71fb617f433182a3112a251c34286390236017c5c54013802600f2019c09701c1008e011803c806323f4070402f8fa200f2016c527007900ae03c80e080530c844014027864222f2012c3211bf100761909042802f539c0704013800e000400180050486002c009808500ce07cc00b82d70552479c1f58358802f138c00582430c8628649c885e105c2005a009c0030486001c005809700025464321801d00ce004c5c9900912fa03740478547099e401200ec00b23d6001400e81f312820e7c1d083eb2a1610245eb401da012401c7ed8643059611ec7ff892f112a251c9914007803a001c00d803d0002000c04d81c5005254e400d803d000a0094afe838b07f208bc7e74025800a22fc96e401d800601f4003c003010a06cc0038001087a3fec013854d106e07fa003c003009d00060038003010a000401e801d003f00141c980da803b000401e80070006021400dc0c7000900060038003010a006c0008031149e0d0c1a6807b003900060018057000e000c0008345003602140198489003b1c0403f89408037055c00180071ae60002003c003000e220c20a82bd0586006c01e4007803a0af416180070006001406d83931e0a401c8048fdb1eb20d3c2fe81f4803b001c16182bd0037090c00182cb000a031c7828015a01200367ed95351eb1001e01e800300ae0b0c01e8007069a000c0d9800b12fa04342258547011e13443be4007857a0b0c20984070486000c41b829f2a320434a9d8007068600342a48296801b120c165894121ba401c8048fdb20163f9c7fe86e51961001e4be813105ee0052001c003001a4fc406191ef22a216940068003000e04e49f840078006001c190928900d6041c006800706420eec00193f1034606ac15e8419048600cc211845f079e02da006d46723de007c00e8171001a001c00d8029000a002c06680eb0541006e00f801d02e2006a00fc01d001a001c19085a508320af44148243077255ac537941518b21c94077401d800e0c841df800d86c2003200dc00300d6001c1909289020d00360038321001a00a48b69211003600643138161075e29bc04c90dd02d5006e0148003000e28ac1ed8055230100361f3800706420df4002804b119e22d4006812d066e0bdc0aa82430272152405983ba801b001c19081390b2d000e8a891ef0006037c0d181ab001a006c22580428037000c06f81a30356090c348869713ea001c00282c905b20aa45048255008a04e4012400da3de000c0038321001a037c09c832107760af406f80770346090c00d85a51292025420c401b8642169405b400d8586037c12182dd0c6a013433a865e800747bc8a8800d0a92000a006c243000a00340038321005a00ac0b8801b0016544c00f83f70039006e908916d0052006c04c402b805a000c006802b0a8e001c190956a8057090c9088a6f0b9d000e92d8003001a001c01482430b4a001419083f707ea0a8421f8c5d04be369200ec25f07ea02b421f401b84860aa41f1880702d5000e1218005001a001c190837d07ce0af402588cf116a000c096833b066e1bfc17b801d077e068400d401d847250aca5780c905c9006e15e8243077604fc8c980b680070af4161824305960034863800300165484a93857b14c2135433193cf0172225c16781e311123bdc13c8f9480070df400283e70096233c45a8243001a001c190921122da173c405880700061bfc19c82f7027e08e443c400390160c84a1593a1077604fc20c8313089e000a006c00d0a920034003801b086e0c8401580348037003400383210036007401780358a8e104200ec01b02ca001c19093870039006e12182d7001a001c19082c3005a00bc2a3801a805f0d941e4401b84860b2c003801b272500b600383210b2d00ae1e682dd05be01d2006d25b001a0afc16180070642090c0158239005a0ee41b2827d006e1a34014402d875e49e2015c243001a0b0c0038321270e0efc1dd827d003a020406083d6803b0074208402587d20fd41b7401d88f603c2006c00d24b60592006c00706420df41f38437000a012c46788b5003a08e4006812d066e0cec17b86ff295e21e409c8039020900360038321086e007412182cb057a578451a83650e8a00343ba872502dd007621b824305ba001c19083bf0776007429d811d0486) (ReplayFast.packedGroup 1 0xc000800f0022001400c8025002500168a88011001e002c0018001000a001c0048065001a05c47fd83f7008d003600780030022001c00483352012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33929 : (runProg 6 (evenMask 217) (s33929,get4 s33929 0) p33929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h82 h84 h86 h88 h98 h104 h106 h108 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3250 127),(R (R Z7232 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z713,(R Z4198 u84 84),Z713,Z713⟩,⟨Z1527,Z5028,Z1527,Z1527⟩,⟨(R u49 Z2546 49),Z5738,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3463,Z7664,(R Z191 u84 84)⟩,⟨(R Z964 u84 84),Z4578,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨Z2767,(R (R Z6035 u18 18) u82 82),Z2767,Z2767⟩⟩,⟨⟨(R Z374 u24 24),Z3701,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1260,(R Z4782 u84 84),Z1260,Z1260⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5290 u84 84),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2966,(R (R Z6749 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1396,Z4911,Z1396,Z1396⟩,⟨Z2300,Z5585,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z6990,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3291 127),(R (R Z7263 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z734 15),Z4318,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5062 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z5763,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3536,(R Z7707 u108 108),(R u65 Z238 65)⟩,⟨Z1038,Z4674,Z1038,Z1038⟩,⟨Z1873,(R Z5213 u84 84),Z1873,Z1873⟩,⟨(R u86 Z2799 86),(R (R Z6199 u18 18) u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1288,Z4828,Z1288,Z1288⟩,⟨(R (R u40 Z2055 40) u48 48),Z5451,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u106 Z3003 106),Z6821,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z594,Z3919,Z594,Z594⟩,⟨Z1412,(R Z4932 u84 84),Z1412,Z1412⟩,⟨Z2358,Z5623,Z2358,Z2358⟩,⟨(R u127 Z3165 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R (R Z7292 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u15 Z759 15),Z4398,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u88 Z1650 88),Z5107,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2670,Z5794,Z2670,Z2670⟩⟩,⟨⟨(R u86 Z283 86),Z3589,(R Z7848 u108 108),(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4741,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1923 u97 97),(R Z5245 u84 84),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2850 127),Z6579,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z486,Z3794,Z486,Z486⟩,⟨Z1318,Z4860,Z1318,Z1318⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5518,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3049 127),(R Z6876 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4030,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z4980,Z1447,Z1447⟩,⟨(R u112 Z2388 112),Z5670,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3208,(R (R Z7173 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z159,Z3395,Z7577,Z159⟩,⟨(R u49 (R u1 Z827 1) 49),Z4494,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,Z5139,Z1785,Z1785⟩,⟨(R u49 Z2706 49),Z5829,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3649,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1165 88),Z4762,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1960,(R Z5267 u84 84),Z1960,Z1960⟩,⟨(R u49 Z2914 49),Z6703,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z506,Z3842,Z506,Z506⟩,⟨Z1364,Z4882,Z1364,Z1364⟩,⟨Z2229,Z5548,Z2229,Z2229⟩,⟨Z3092,(R (R Z6915 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z688,Z4114,Z688,Z688⟩,⟨Z1496,Z5006,Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z5709,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3226,(R (R Z7199 u18 18) u82 82),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3256 127),(R (R Z7236 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z718,(R Z4210 u84 84),Z718,Z718⟩,⟨Z1533,Z5035,Z1533,Z1533⟩,⟨(R u113 Z2572 113),Z5745,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,(R Z7680 u108 108),(R u1 Z195 1)⟩,⟨Z969,Z4589,Z969,Z969⟩,⟨Z1826,Z5166,Z1826,Z1826⟩,⟨(R Z2777 u22 22),Z6071,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z3716,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1265,Z4807,Z1265,Z1265⟩,⟨(R u40 Z2034 40),(R Z5301 u84 84),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2986 u42 42),(R (R Z6755 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z569,Z3878,Z569,Z569⟩,⟨Z1400,Z4918,Z1400,Z1400⟩,⟨Z2321,Z5595,Z2321,Z2321⟩,⟨(R u63 Z3125 63),Z7012,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u112 Z3296 112) 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4334,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5067 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z5774,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3543,(R Z7724 u108 108),Z249⟩,⟨(R u86 Z1051 86),Z4698,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1896,(R Z5224 u84 84),Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R (R Z6219 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3745,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1294,Z4840,Z1294,Z1294⟩,⟨Z2096,Z5461,Z2096,Z2096⟩,⟨(R u106 Z3007 106),Z6830,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z605,(R Z3982 u84 84),Z605,Z605⟩,⟨Z1423,Z4954,Z1423,Z1423⟩,⟨(R Z2373 u42 42),Z5640,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3182,Z7095,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z7326,(R u65 Z117 65)⟩,⟨(R u15 Z764 15),Z4430,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z5805,Z2681,Z2681⟩⟩,⟨⟨(R u86 Z289 86),Z3613,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4746,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 Z1928 40),(R Z5249 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2862 40),Z6607,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u106 Z492 106),Z3811,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1327,Z4866,Z1327,Z1327⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5531,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3057 127),Z6882,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4050,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,Z4988,Z1471,Z1471⟩,⟨(R u106 Z2392 106),Z5679,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3213,(R (R Z7179 u18 18) u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z164,Z3418,Z7635,Z164⟩,⟨(R u113 (R u65 Z856 65) 113),Z4518,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,Z5145,Z1796,Z1796⟩,⟨(R u113 Z2727 113),Z5836,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3665,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4767,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z1974 u104 104),(R Z5272 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2932 49),Z6719,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3848,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,Z4893,Z1371,Z1371⟩,⟨(R (R Z2240 u108 108) u111 111),Z5553,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3096,Z6969,Z3096,Z3096⟩⟩,⟨⟨Z692,Z4134,Z692,Z692⟩,⟨Z1501,Z5012,Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z5716,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u111 111) 127),(R (R Z7242 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z722,(R Z4219 u84 84),Z722,Z722⟩,⟨(R u86 Z1540 86),Z5048,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2596 49),Z5752,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3512,Z7685,(R u1 Z213 1)⟩,⟨Z990,Z4602,Z990,Z990⟩,⟨(R u40 Z1836 40),Z5171,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u86 Z2783 86),(R (R Z6103 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3725,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1273,Z4817,Z1273,Z1273⟩,⟨(R u40 Z2042 40),(R Z5306 u84 84),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2991 u42 42),(R (R Z6760 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z581,Z3882,Z581,Z581⟩,⟨Z1404,(R Z4923 u84 84),Z1404,Z1404⟩,⟨(R Z2342 u111 111),Z5605,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3140 63),Z7032,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R (R Z7283 u18 18) u82 82) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z4358,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R Z5072 u84 84),Z1629,Z1629⟩,⟨Z2654,Z5781,Z2654,Z2654⟩⟩,⟨⟨Z265,Z3560,Z7731,Z265⟩,⟨(R u86 Z1058 86),Z4730,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1901,(R Z5229 u84 84),Z1901,Z1901⟩,⟨(R u63 Z2826 63),(R (R Z6227 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z465,Z3763,Z465,Z465⟩,⟨Z1301,Z4850,Z1301,Z1301⟩,⟨(R Z2108 u42 42),Z5472,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),Z6836,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z614 u108 108),Z4002,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1432,Z4966,Z1432,Z1432⟩,⟨(R u112 Z2378 112),Z5654,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3195,Z7116,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,Z7340,(R u65 Z128 65)⟩,⟨(R u79 Z787 79),Z4450,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5128,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2690,Z5810,Z2690,Z2690⟩⟩,⟨⟨(R u86 Z293 86),Z3617,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1151 u24 24),(R Z4751 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1939 40),(R Z5257 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2886,(R Z6655 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u106 Z498 106),Z3817,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1336 u82 82),Z4871,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2189,Z5536,Z2189,Z2189⟩,⟨Z3068,(R Z6896 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),Z4070,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,Z4992,Z1480,Z1480⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z5697,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨Z3217,(R (R Z7184 u18 18) u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z176,Z3434,Z7640,Z176⟩,⟨Z923,Z4542,Z923,Z923⟩,⟨Z1800,Z5149,Z1800,Z1800⟩,⟨(R u113 Z2739 113),Z5856,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3680,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4772 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z1983 40),(R Z5277 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2947 113),(R Z6726 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3859,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1382,Z4901,Z1382,Z1382⟩,⟨Z2252,Z5558,Z2252,Z2252⟩,⟨Z3106,Z6976,Z3106,Z3106⟩⟩,⟨⟨Z696,Z4154,Z696,Z696⟩,⟨Z1507,Z5018,Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z5722,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3268 63),(R (R Z7246 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z729 15),(R Z4242 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1549,Z5056,Z1549,Z1549⟩,⟨(R u49 Z2610 49),Z5758,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,Z7701,(R u65 Z227 65)⟩,⟨(R Z995 u24 24),Z4630,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u98 Z1848 98),Z5191,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u86 Z2794 86),Z6163,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z426 1),Z3732,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1283,Z4823,Z1283,Z1283⟩,⟨(R (R u40 Z2051 40) u48 48),Z5430,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u106 Z2997 106),Z6776,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z589,Z3886,Z589,Z589⟩,⟨Z1408,(R Z4927 u84 84),Z1408,Z1408⟩,⟨(R Z2347 u111 111),Z5614,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3323,(R (R Z7287 u18 18) u82 82),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z752 79),Z4374,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1644,Z5103,Z1644,Z1644⟩,⟨Z2665,Z5788,Z2665,Z2665⟩⟩,⟨⟨(R Z272 u22 22),Z3575,(R Z7810 u108 108),(R Z272 u22 22)⟩,⟨Z1065,Z4737,Z1065,Z1065⟩,⟨(R Z1918 u97 97),(R Z5236 u84 84),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u127 Z2841 127),Z6415,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3771,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1310 u18 18),Z4856,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2115 106),Z5506,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R Z6869 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4011,Z618,Z618⟩,⟨(R Z1441 u84 84),Z4976,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2382,Z5662,Z2382,Z2382⟩,⟨Z3199,Z7127,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z7423,Z141⟩,⟨(R u112 (R u79 Z791 79) 112),Z4470,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1765,Z5135,Z1765,Z1765⟩,⟨(R Z2697 u84 84),Z5823,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3642,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),Z4757,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u98 Z1956 98),(R Z5262 u84 84),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u88 Z2900 88),(R Z6679 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z502,Z3828,Z502,Z502⟩,⟨Z1341,Z4877,Z1341,Z1341⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨Z3085,(R (R Z6905 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z676,Z4086,Z676,Z676⟩,⟨Z1492,Z5001,Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z5705,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨Z3222,(R (R Z7189 u18 18) u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z185,Z3452,Z7657,Z185⟩,⟨Z940,Z4554,Z940,Z940⟩,⟨(R Z1813 u97 97),Z5155,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2750,(R (R Z5962 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z353,Z3691,Z353,Z353⟩,⟨Z1236,(R Z4776 u84 84),Z1236,Z1236⟩,⟨Z2019,(R Z5283 u84 84),Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6737,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,Z4907,Z1392,Z1392⟩,⟨(R Z2266 u42 42),Z5576,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3115,Z6980,Z3115,Z3115⟩⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,⟨Z1516,Z5023,Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z5727,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3252 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u1 Z4 1)⟩,⟨Z715,(R Z4202 u84 84),Z715,Z715⟩,⟨(R u86 Z1528 86),Z5031,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2568 113),Z5740,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3464,Z7665,(R Z192 u84 84)⟩,⟨(R Z965 u84 84),Z4579,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1823 40),Z5162,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2774,Z6043,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z382 88),Z3703,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1261,(R Z4783 u84 84),Z1261,Z1261⟩,⟨(R Z2029 u111 111),(R Z5291 u84 84),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2976,(R (R Z6751 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,⟨Z1397,Z4912,Z1397,Z1397⟩,⟨Z2316,Z5586,Z2316,Z2316⟩,⟨(R Z3122 u108 108),Z6991,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3292 127),(R (R Z7264 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z735 15),Z4322,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5063 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z5765,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3539,Z7709,(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),Z4682,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1892,(R Z5220 u84 84),Z1892,Z1892⟩,⟨Z2800,(R (R Z6203 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1289,Z4836,Z1289,Z1289⟩,⟨(R (R u40 Z2056 40) u48 48),Z5454,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3004,Z6825,Z3004,Z3004⟩⟩,⟨⟨Z599,Z3923,Z599,Z599⟩,⟨Z1413,(R Z4934 u84 84),Z1413,Z1413⟩,⟨Z2368,Z5627,Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z113,Z3328,Z7294,Z113⟩,⟨(R u15 Z760 15),Z4402,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z5112,Z1655,Z1655⟩,⟨Z2671,Z5795,Z2671,Z2671⟩⟩,⟨⟨(R u86 Z285 86),Z3591,Z7849,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4742,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1924,(R Z5246 u84 84),Z1924,Z1924⟩,⟨(R u127 Z2852 127),(R Z6583 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z488,Z3797,Z488,Z488⟩,⟨Z1320,Z4862,Z1320,Z1320⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5521,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 Z3050 127),(R Z6877 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4038,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z4981,Z1452,Z1452⟩,⟨(R u112 Z2389 112),Z5671,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3209,(R (R Z7175 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z160,Z3397,Z7587,Z160⟩,⟨(R u49 (R u1 Z830 1) 49),Z4502,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,Z5140,Z1786,Z1786⟩,⟨(R u49 Z2707 49),Z5830,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3651,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨(R u98 Z1967 98),(R Z5268 u84 84),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2920 49),Z6713,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3843,Z512,Z512⟩,⟨Z1366,Z4889,Z1366,Z1366⟩,⟨(R (R Z2236 u108 108) u111 111),Z5549,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3093,(R (R Z6916 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z689,Z4118,Z689,Z689⟩,⟨Z1497,Z5009,Z1497,Z1497⟩,⟨(R u49 Z2522 49),Z5712,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3227,(R (R Z7200 u18 18) u82 82),Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3257 127),(R (R Z7237 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z719,(R Z4211 u84 84),Z719,Z719⟩,⟨(R u86 Z1534 86),Z5042,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z5746,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3505,(R Z7681 u108 108),(R u1 Z199 1)⟩,⟨Z978,Z4590,Z978,Z978⟩,⟨Z1827,Z5167,Z1827,Z1827⟩,⟨(R Z2778 u22 22),Z6079,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3719,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1267,Z4811,Z1267,Z1267⟩,⟨(R u40 Z2036 40),(R Z5302 u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2988 u42 42),(R (R Z6756 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z573,Z3879,Z573,Z573⟩,⟨Z1401,Z4919,Z1401,Z1401⟩,⟨Z2326,Z5596,Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z7024,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3297 127),(R (R Z7280 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z4338,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,(R Z5068 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z5776,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z256,Z3553,(R Z7725 u108 108),Z256⟩,⟨(R u86 Z1052 86),Z4706,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1897,(R Z5225 u84 84),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z6221 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3746,Z455,Z455⟩,⟨Z1295,Z4844,Z1295,Z1295⟩,⟨(R Z2104 u42 42),Z5462,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3008 106),Z6831,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z608,Z3990,Z608,Z608⟩,⟨Z1424,Z4955,Z1424,Z1424⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5650,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3186,Z7096,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,Z7328,(R u65 Z118 65)⟩,⟨(R u15 Z766 15),Z4434,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5118,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2684,Z5806,Z2684,Z2684⟩⟩,⟨⟨(R u86 Z290 86),Z3614,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1129,Z4748,Z1129,Z1129⟩,⟨Z1933,(R Z5252 u84 84),Z1933,Z1933⟩,⟨(R u40 Z2865 40),(R Z6611 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3813,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1330,Z4867,Z1330,Z1330⟩,⟨(R u106 Z2181 106),Z5532,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4054 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1473,Z4989,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5684,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R (R Z7180 u18 18) u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z165,Z3420,Z7637,Z165⟩,⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,Z5146,Z1797,Z1797⟩,⟨(R u113 Z2731 113),Z5837,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3666,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4769 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z1977,(R Z5274 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6720,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3849,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1375,Z4895,Z1375,Z1375⟩,⟨(R Z2241 u111 111),Z5554,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3097,Z6971,Z3097,Z3097⟩⟩,⟨⟨Z693,Z4138,Z693,Z693⟩,⟨Z1503,Z5013,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z5717,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,(R (R (R Z7243 u18 18) u82 82) u108 108),(R u65 Z20 65)⟩,⟨Z723,(R Z4222 u84 84),Z723,Z723⟩,⟨(R u86 Z1543 86),Z5049,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2597 49),Z5753,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3514,Z7687,(R u65 Z221 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z4610,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u40 Z1837 40),Z5178,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u86 Z2788 86),Z6135,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3726,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,Z4818,Z1274,Z1274⟩,⟨(R u40 Z2043 40),(R Z5310 u84 84),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2992,(R (R Z6761 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z585,Z3883,Z585,Z585⟩,⟨Z1405,(R Z4924 u84 84),Z1405,Z1405⟩,⟨(R Z2343 u111 111),Z5606,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3151 127),Z7035,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3318,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z748 79),Z4362,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5088,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,Z5782,Z2656,Z2656⟩⟩,⟨⟨(R Z268 u22 22),Z3561,Z7774,(R Z268 u22 22)⟩,⟨(R u86 Z1059 86),Z4733,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1906,(R Z5232 u84 84),Z1906,Z1906⟩,⟨(R u127 Z2834 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z470,Z3765,Z470,Z470⟩,⟨Z1304,Z4851,Z1304,Z1304⟩,⟨(R u106 Z2110 106),Z5480,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3013,Z6850,Z3013,Z3013⟩⟩,⟨⟨(R Z615 u108 108),Z4006,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1433,Z4968,Z1433,Z1433⟩,⟨(R u106 Z2379 106),Z5655,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3196,Z7117,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z7345,(R u65 Z129 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4458,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5129,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2694,Z5814,Z2694,Z2694⟩⟩,⟨⟨Z295,Z3618,Z295,Z295⟩,⟨(R Z1153 u24 24),Z4754,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1940 40),(R Z5258 u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u88 Z2889 88),Z6659,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,⟨(R Z1338 u82 82),Z4873,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2191,Z5537,Z2191,Z2191⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4074,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,Z4993,Z1482,Z1482⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z5699,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨Z3219,(R (R Z7185 u18 18) u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z178,Z3437,Z7641,Z178⟩,⟨Z926,Z4546,Z926,Z926⟩,⟨Z1808,Z5151,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z5860,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3686,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4773 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 Z1984 40),(R Z5279 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2952 113),Z6727,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3860,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1388,Z4902,Z1388,Z1388⟩,⟨Z2262,Z5563,Z2262,Z2262⟩,⟨Z3108,(R Z6977 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z697,Z4157,Z697,Z697⟩,⟨Z1510,Z5019,Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z5723,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3269 63),(R (R Z7247 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R Z4246 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z5759,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,Z7702,(R u65 Z232 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4638,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u98 Z1860 98),Z5192,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u86 Z2795 86),(R (R Z6170 u18 18) u82 82),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1285,Z4824,Z1285,Z1285⟩,⟨(R (R u40 Z2052 40) u48 48),Z5431,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z2998,Z6816,Z2998,Z2998⟩⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,⟨Z1409,(R Z4928 u84 84),Z1409,Z1409⟩,⟨Z2348,Z5615,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,(R (R Z7288 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z754 79),Z4378,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z5104,Z1645,Z1645⟩,⟨Z2666,Z5790,Z2666,Z2666⟩⟩,⟨⟨(R Z273 u22 22),Z3577,Z7840,(R Z273 u22 22)⟩,⟨Z1075,Z4738,Z1075,Z1075⟩,⟨(R Z1919 u97 97),(R Z5237 u84 84),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2846 127),Z6487,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3773,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1314 u18 18),Z4857,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2116 106),Z5510,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),Z6872,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4014,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1442 u84 84),Z4977,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5663,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3200,(R Z7163 u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z149,Z3392,(R Z7439 u108 108),Z149⟩,⟨(R u112 (R u79 Z793 79) 112),Z4478,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1770,Z5136,Z1770,Z1770⟩,⟨(R Z2698 u84 84),Z5825,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3644,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),Z4758,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u98 Z1957 98),(R Z5263 u84 84),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u88 Z2903 88),(R Z6683 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z503 106),Z3829,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1356,Z4878,Z1356,Z1356⟩,⟨Z2209,Z5542,Z2209,Z2209⟩,⟨Z3086,(R (R Z6906 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z679,Z4090,Z679,Z679⟩,⟨Z1493,Z5002,Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z5706,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3223,(R (R Z7190 u18 18) u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3456,Z7658,(R Z188 u84 84)⟩,⟨Z941,Z4555,Z941,Z941⟩,⟨(R Z1814 u97 97),Z5156,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2753,Z6007,Z2753,Z2753⟩⟩,⟨⟨(R u40 Z357 40),Z3692,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1247,(R Z4778 u84 84),Z1247,Z1247⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5284 u84 84),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),Z6744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,Z4908,Z1393,Z1393⟩,⟨(R Z2267 u48 48),Z5578,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3118 u108 108),Z6981,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z707,Z4182,Z707,Z707⟩,⟨Z1519,Z5024,Z1519,Z1519⟩,⟨(R u113 (R Z2540 u97 97) 113),Z5729,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3247 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3253 127),(R (R Z7234 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z716,(R Z4206 u84 84),Z716,Z716⟩,⟨Z1529,Z5033,Z1529,Z1529⟩,⟨(R u113 Z2569 113),Z5741,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3465,Z7666,(R Z193 u84 84)⟩,⟨(R Z966 u84 84),Z4582,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1824 40),Z5163,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2775 u22 22),Z6054,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z385 88),Z3704,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1262,Z4802,Z1262,Z1262⟩,⟨(R u40 Z2031 40),(R Z5298 u84 84),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2978,(R (R Z6752 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨Z1398,Z4913,Z1398,Z1398⟩,⟨Z2318,Z5587,Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z7006,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u127 (R u112 Z3293 112) 127),(R (R Z7269 u18 18) u82 82),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z737 15),Z4326,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5064 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z5766,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3540,Z7711,Z244⟩,⟨(R Z1046 u22 22),Z4686,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1893,(R Z5221 u84 84),Z1893,Z1893⟩,⟨Z2806,(R (R Z6211 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z3742,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1291,Z4837,Z1291,Z1291⟩,⟨Z2083,Z5455,Z2083,Z2083⟩,⟨(R u106 Z3005 106),Z6826,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z602,Z3974,Z602,Z602⟩,⟨Z1414,(R Z4935 u84 84),Z1414,Z1414⟩,⟨(R (R Z2369 u42 42) u48 48),Z5629,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3175,(R (R Z7052 u18 18) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3342,Z7296,(R u65 Z115 65)⟩,⟨(R u15 Z761 15),Z4422,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5113,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z5802,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z287 86),Z3602,Z7852,(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4743,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 Z1926 40),(R Z5247 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2855,Z6587,Z2855,Z2855⟩⟩,⟨⟨(R u106 Z489 106),Z3799,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1321,Z4863,Z1321,Z1321⟩,⟨(R u106 Z2172 106),Z5522,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),Z6878,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4042,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,Z4982,Z1465,Z1465⟩,⟨(R u112 Z2390 112),Z5677,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3210,(R (R Z7176 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7630,Z161⟩,⟨(R u49 (R u1 Z831 1) 49),Z4506,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,Z5142,Z1788,Z1788⟩,⟨(R u49 Z2713 49),Z5831,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3661,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,Z4765,Z1181,Z1181⟩,⟨(R u98 Z1968 98),(R Z5269 u84 84),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2921 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3845,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1369,Z4891,Z1369,Z1369⟩,⟨(R (R Z2237 u108 108) u111 111),Z5550,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3094,Z6919,Z3094,Z3094⟩⟩,⟨⟨Z690,(R Z4122 u84 84),Z690,Z690⟩,⟨Z1499,Z5010,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z5714,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,(R (R Z7201 u18 18) u82 82),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3259 127),(R (R Z7239 u18 18) u82 82),(R u1 Z12 1)⟩,⟨Z720,(R Z4214 u84 84),Z720,Z720⟩,⟨(R u86 Z1535 86),Z5044,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z5750,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,Z7683,(R u1 Z200 1)⟩,⟨Z979,Z4591,Z979,Z979⟩,⟨Z1828,Z5169,Z1828,Z1828⟩,⟨(R Z2779 u22 22),(R Z6083 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z401 u104 104),Z3722,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1268,Z4815,Z1268,Z1268⟩,⟨(R u40 Z2037 40),(R Z5304 u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2989 u42 42),(R (R Z6758 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨Z1402,Z4920,Z1402,Z1402⟩,⟨Z2329,Z5598,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7027 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u112 Z3298 112) 127),(R (R Z7281 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4346,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5070 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z5778,Z2645,Z2645⟩⟩,⟨⟨Z258,Z3557,(R Z7726 u108 108),Z258⟩,⟨(R u86 Z1053 86),Z4722,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1899,(R Z5226 u84 84),Z1899,Z1899⟩,⟨(R u63 Z2820 63),(R (R Z6222 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,⟨Z1298,Z4848,Z1298,Z1298⟩,⟨(R Z2105 u42 42),Z5464,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R Z6834 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z612,Z3994,Z612,Z612⟩,⟨Z1426,Z4957,Z1426,Z1426⟩,⟨(R u112 Z2376 112),Z5652,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3188,Z7107,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7330,(R u65 Z126 65)⟩,⟨(R u79 Z785 79),Z4438,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u98 Z1750 98),Z5125,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2685,Z5808,Z2685,Z2685⟩⟩,⟨⟨Z291,Z3615,Z291,Z291⟩,⟨Z1141,Z4749,Z1141,Z1141⟩,⟨Z1934,(R Z5255 u84 84),Z1934,Z1934⟩,⟨(R u40 Z2871 40),Z6615,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z496,Z3814,Z496,Z496⟩,⟨Z1333,Z4868,Z1333,Z1333⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5533,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4062,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z4990,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5686,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R (R Z7182 u18 18) u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z172,Z3427,(R Z7638 u108 108),Z172⟩,⟨Z917,Z4530,Z917,Z917⟩,⟨Z1798,Z5147,Z1798,Z1798⟩,⟨(R u113 Z2732 113),Z5854,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3668,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1216 88),(R Z4770 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z1978 40),(R Z5275 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2943 113),Z6722,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3854,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,Z4896,Z1376,Z1376⟩,⟨Z2250,Z5556,Z2250,Z2250⟩,⟨Z3099,Z6973,Z3099,Z3099⟩⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,⟨Z1504,Z5015,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z5719,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3265 63),(R (R Z7244 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R Z4230 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1544 86),Z5054,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2598 49),Z5755,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,Z7697,(R u65 Z225 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4618,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1838,Z5182,Z1838,Z1838⟩,⟨(R u86 Z2789 86),Z6139,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3727,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,Z4820,Z1280,Z1280⟩,⟨(R u40 Z2046 40),(R Z5311 u84 84),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z2994 106),(R (R Z6762 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z586,Z3884,Z586,Z586⟩,⟨Z1406,(R Z4925 u84 84),Z1406,Z1406⟩,⟨(R Z2344 u111 111),Z5607,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R (R (R Z7285 u18 18) u82 82) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z749 79),Z4366,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5091,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2660,Z5786,Z2660,Z2660⟩⟩,⟨⟨Z269,Z3566,(R Z7788 u108 108),Z269⟩,⟨Z1063,(R Z4734 u84 84),Z1063,Z1063⟩,⟨Z1911,(R Z5233 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6283,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z471,Z3767,Z471,Z471⟩,⟨Z1307,Z4853,Z1307,Z1307⟩,⟨(R u106 Z2112 106),Z5486,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R Z6851 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u108 108),Z4009,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1436,Z4969,Z1436,Z1436⟩,⟨(R u106 Z2380 106),Z5660,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3197,(R Z7123 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,(R Z7365 u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z789 79),Z4462,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5130,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2695 u84 84),Z5815,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨(R Z1154 u24 24),Z4755,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1944,(R Z5259 u84 84),Z1944,Z1944⟩,⟨(R u88 Z2892 88),Z6667,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z500 106),Z3826,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1339 u82 82),Z4874,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2192,Z5539,Z2192,Z2192⟩,⟨Z3074,(R (R Z6901 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z669,Z4078,Z669,Z669⟩,⟨Z1490,Z4994,Z1490,Z1490⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5700,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3220,(R (R Z7186 u18 18) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z180,Z3439,Z7642,Z180⟩,⟨Z936,Z4550,Z936,Z936⟩,⟨Z1809,Z5152,Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z5866,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3689,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4774 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2003,(R Z5280 u84 84),Z2003,Z2003⟩,⟨(R u113 Z2953 113),Z6728,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3861,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨(R (R Z2263 u42 42) u48 48),Z5565,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3110,Z6978,Z3110,Z3110⟩⟩,⟨⟨Z702,Z4158,Z702,Z702⟩,⟨Z1512,Z5020,Z1512,Z1512⟩,⟨(R u113 Z2534 113),Z5724,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3271 63),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R Z4250 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5060 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z5760,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,Z7703,(R u65 Z233 65)⟩,⟨Z1023,Z4642,Z1023,Z1023⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5210 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),(R (R Z6171 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3735,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z4825,Z1286,Z1286⟩,⟨(R u40 Z2053 40),Z5443,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u106 Z3001 106),Z6818,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z591,(R Z3907 u84 84),Z591,Z591⟩,⟨Z1410,(R Z4929 u84 84),Z1410,Z1410⟩,⟨Z2356,Z5616,Z2356,Z2356⟩,⟨(R u127 Z3163 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R (R Z7290 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4386,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u88 Z1647 88),Z5105,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2667,Z5791,Z2667,Z2667⟩⟩,⟨⟨(R u86 Z276 86),Z3578,(R Z7844 u108 108),(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4739,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z1920 u97 97),(R Z5238 u84 84),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2847 127),(R Z6515 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3774,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1315,Z4858,Z1315,Z1315⟩,⟨(R Z2135 u97 97),Z5511,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3037 63),(R Z6874 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4018,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1445 u84 84),Z4978,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5664,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3201,(R Z7165 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z155,Z3393,(R Z7463 u108 108),Z155⟩,⟨(R u112 (R u79 Z794 79) 112),Z4482,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨(R Z2699 u84 84),Z5826,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3645,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1161 88),Z4759,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1958,(R Z5265 u84 84),Z1958,Z1958⟩,⟨(R Z2906 u104 104),Z6691,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u106 Z504 106),Z3830,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1361,Z4880,Z1361,Z1361⟩,⟨Z2212,Z5543,Z2212,Z2212⟩,⟨Z3087,(R (R (R Z6912 u18 18) u82 82) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z681,Z4098,Z681,Z681⟩,⟨Z1494,Z5003,Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z5707,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,(R (R Z7191 u18 18) u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z189,Z3458,(R Z7662 u108 108),Z189⟩,⟨Z960,Z4570,Z960,Z960⟩,⟨(R Z1815 u97 97),Z5157,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2755,(R Z6011 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u40 Z360 40),Z3697,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1248,(R Z4779 u84 84),Z1248,Z1248⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5286 u84 84),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2961,Z6746,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,Z4909,Z1394,Z1394⟩,⟨(R (R Z2268 u42 42) u48 48),Z5579,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3119,(R Z6987 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z708,Z4186,Z708,Z708⟩,⟨(R Z1522 u22 22),Z5026,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2542 49),Z5730,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3254 127),(R (R Z7235 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z717,(R Z4209 u84 84),Z717,Z717⟩,⟨(R u86 Z1531 86),Z5034,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z5742,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨Z194,Z3467,Z7676,Z194⟩,⟨(R Z967 u84 84),Z4586,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1825 40),Z5164,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2776 u22 22),Z6067,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),Z3706,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1264,Z4804,Z1264,Z1264⟩,⟨(R u40 Z2033 40),(R Z5300 u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2983,(R (R Z6753 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z567,Z3877,Z567,Z567⟩,⟨Z1399,Z4916,Z1399,Z1399⟩,⟨Z2319,Z5592,Z2319,Z2319⟩,⟨Z3124,(R Z7011 u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3295 127),(R (R Z7270 u18 18) u82 82),Z35⟩,⟨(R u15 Z741 15),Z4330,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5065 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z5767,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3542,(R Z7723 u108 108),Z247⟩,⟨(R Z1048 u22 22),Z4690,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1894,(R Z5222 u84 84),Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1292,Z4838,Z1292,Z1292⟩,⟨Z2095,Z5456,Z2095,Z2095⟩,⟨Z3006,Z6827,Z3006,Z3006⟩⟩,⟨⟨Z603,Z3978,Z603,Z603⟩,⟨Z1421,(R Z4936 u84 84),Z1421,Z1421⟩,⟨(R (R Z2370 u42 42) u48 48),Z5638,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3177,Z7055,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3347,Z7321,(R u65 Z116 65)⟩,⟨(R u15 Z763 15),Z4426,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,Z5804,Z2679,Z2679⟩⟩,⟨⟨Z288,Z3604,Z288,Z288⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4745,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z1927 40),(R Z5248 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩⟩,⟨⟨Z491,Z3810,Z491,Z491⟩,⟨Z1326,Z4865,Z1326,Z1326⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5529,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u127 Z3056 127),Z6881,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4046,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z4985,Z1470,Z1470⟩,⟨(R u106 Z2391 106),Z5678,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,(R (R Z7177 u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z163,Z3417,Z7634,Z163⟩,⟨(R u113 (R u65 Z853 65) 113),Z4510,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z5143,Z1789,Z1789⟩,⟨(R u49 Z2719 49),Z5835,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3663,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4766,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u98 Z1969 98),(R Z5271 u84 84),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2927 49),Z6718,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3847,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,Z4892,Z1370,Z1370⟩,⟨(R (R Z2238 u108 108) u111 111),Z5551,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3095,Z6968,Z3095,Z3095⟩⟩,⟨⟨Z691,Z4130,Z691,Z691⟩,⟨Z1500,Z5011,Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z5715,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3229,(R (R Z7215 u18 18) u82 82),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3261 127),(R (R Z7240 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z721,(R Z4218 u84 84),Z721,Z721⟩,⟨(R u86 Z1537 86),Z5045,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2594,Z5751,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3510,Z7684,(R u1 Z201 1)⟩,⟨Z980,Z4598,Z980,Z980⟩,⟨(R u40 Z1835 40),Z5170,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2781,Z6095,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1271,Z4816,Z1271,Z1271⟩,⟨(R u40 Z2040 40),(R Z5305 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2990 u42 42),(R (R (R Z6759 u18 18) u82 82) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,⟨Z1403,(R Z4922 u84 84),Z1403,Z1403⟩,⟨Z2330,Z5599,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z7029 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R u112 Z3300 112) 127),(R (R Z7282 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z745 79),Z4350,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z5071 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z5780,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3559,Z7728,Z262⟩,⟨(R u86 Z1057 86),Z4726,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1900,(R Z5227 u84 84),Z1900,Z1900⟩,⟨(R u63 Z2824 63),(R (R Z6223 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,⟨Z1300,Z4849,Z1300,Z1300⟩,⟨(R Z2107 u42 42),Z5470,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),Z6835,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z613 u108 108),Z3998,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1430,Z4964,Z1430,Z1430⟩,⟨(R u112 Z2377 112),Z5653,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3194,Z7114,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,Z7332,(R u65 Z127 65)⟩,⟨(R u79 Z786 79),Z4446,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5127,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2687,Z5809,Z2687,Z2687⟩⟩,⟨⟨(R u86 Z292 86),Z3616,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1142,Z4750,Z1142,Z1142⟩,⟨(R u40 Z1938 40),(R Z5256 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2881 u24 24),Z6623,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z497,Z3816,Z497,Z497⟩,⟨(R Z1335 u82 82),Z4870,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5534,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3063 127),Z6893,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4066,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,Z4991,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5693,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z174,Z3432,Z7639,Z174⟩,⟨Z922,Z4534,Z922,Z922⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z5855,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3670,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4771 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z1981 40),(R Z5276 u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2946 113),Z6725,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z536,Z3858,Z536,Z536⟩,⟨Z1381,Z4897,Z1381,Z1381⟩,⟨Z2251,Z5557,Z2251,Z2251⟩,⟨Z3101,Z6974,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4146,Z695,Z695⟩,⟨Z1506,Z5016,Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z5720,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3266 63),(R (R Z7245 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z727 15),(R Z4234 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1546 86),Z5055,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2609 49),Z5756,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3519,(R Z7700 u108 108),(R u65 Z226 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z4626,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u98 Z1847 98),Z5190,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u86 Z2792 86),(R Z6151 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z420 1),Z3729,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1282,Z4821,Z1282,Z1282⟩,⟨(R u40 Z2049 40),(R Z5312 u84 84),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2995,(R (R Z6763 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z588,Z3885,Z588,Z588⟩,⟨Z1407,(R Z4926 u84 84),Z1407,Z1407⟩,⟨(R Z2345 u111 111),Z5608,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3321,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u79 Z751 79),Z4370,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1643 88),Z5093,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2664,Z5787,Z2664,Z2664⟩⟩,⟨⟨(R Z270 u22 22),Z3572,Z7794,(R Z270 u22 22)⟩,⟨Z1064,Z4736,Z1064,Z1064⟩,⟨Z1912,(R Z5234 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6343,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3769,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1309 u18 18),Z4854,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u106 Z2113 106),Z5496,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),Z6860,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4010,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1439,Z4970,Z1439,Z1439⟩,⟨(R u106 Z2381 106),Z5661,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3198,Z7126,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z7374,Z139⟩,⟨(R u79 Z790 79),Z4466,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5132,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2696 u84 84),Z5816,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3620,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1156 88),Z4756,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u98 Z1955 98),(R Z5260 u84 84),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u88 Z2898 88),(R Z6675 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u106 Z501 106),Z3827,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1340 u82 82),Z4875,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2193,Z5540,Z2193,Z2193⟩,⟨Z3079,(R (R Z6904 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,⟨Z1491,Z5000,Z1491,Z1491⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5701,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3221,(R (R Z7187 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z182,Z3451,(R Z7655 u108 108),Z182⟩,⟨Z937,Z4553,Z937,Z937⟩,⟨(R Z1812 u97 97),Z5154,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2745 113),Z5872,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3690,Z349,Z349⟩,⟨Z1235,(R Z4775 u84 84),Z1235,Z1235⟩,⟨Z2015,(R Z5282 u84 84),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3863,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1390,(R Z4904 u84 84),Z1390,Z1390⟩,⟨(R (R Z2264 u42 42) u48 48),Z5574,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3112,Z6979,Z3112,Z3112⟩⟩,⟨⟨Z703,Z4159,Z703,Z703⟩,⟨Z1513,Z5021,Z1513,Z1513⟩,⟨(R u113 Z2536 113),Z5726,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3273 63),(R (R Z7262 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4314,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5061 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z5762,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,Z7704,(R u65 Z237 65)⟩,⟨Z1037,Z4646,Z1037,Z1037⟩,⟨Z1871,(R Z5211 u84 84),Z1871,Z1871⟩,⟨(R u86 Z2798 86),(R (R Z6186 u18 18) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨(R (R u40 Z2054 40) u48 48),Z5445,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3002,Z6820,Z3002,Z3002⟩⟩,⟨⟨Z593,Z3915,Z593,Z593⟩,⟨Z1411,(R Z4931 u84 84),Z1411,Z1411⟩,⟨Z2357,Z5619,Z2357,Z2357⟩,⟨(R u127 Z3164 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R (R Z7291 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z758,Z4390,Z758,Z758⟩,⟨(R u88 Z1649 88),Z5106,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2668,Z5793,Z2668,Z2668⟩⟩,⟨⟨(R u86 Z281 86),Z3579,(R Z7846 u108 108),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4740,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1922 u97 97),(R Z5239 u84 84),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3793,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1317,Z4859,Z1317,Z1317⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5512,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u127 Z3045 127),(R Z6875 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4026,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1446 u84 84),Z4979,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u112 (R u106 Z2387 106) 112),Z5669,(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨Z3203,Z7168,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z158,Z3394,Z7567,Z158⟩,⟨Z811,Z4490,Z811,Z811⟩,⟨Z1784,Z5138,Z1784,Z1784⟩,⟨Z2700,Z5827,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3647,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1162 88),Z4760,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1959,(R Z5266 u84 84),Z1959,Z1959⟩,⟨Z2912,Z6695,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z505 106),Z3832,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1363,Z4881,Z1363,Z1363⟩,⟨Z2214,Z5546,Z2214,Z2214⟩,⟨Z3091,(R (R Z6914 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,⟨Z1495,Z5004,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z5708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3460,Z7663,(R Z190 u84 84)⟩,⟨Z961,Z4577,Z961,Z961⟩,⟨(R Z1817 u97 97),Z5159,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2764,Z6019,Z2764,Z2764⟩⟩,⟨⟨(R u40 Z366 40),Z3699,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1259,(R Z4781 u84 84),Z1259,Z1259⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5289 u84 84),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2965,(R (R Z6748 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1395,Z4910,Z1395,Z1395⟩,⟨Z2295,Z5584,Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z6989,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z710,(R Z4194 u84 84),Z710,Z710⟩,⟨(R Z1525 u22 22),Z5027,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2543 49),Z5731,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33929 ok33929)
