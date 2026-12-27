import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s39484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329366109) (lf 1004417079401119814) (lf 57349)) (node (lf 1319055) (lf 1080971123154092056) (lf 7231970447087142141994) (lf 1319055)) (node (lf 1564859) (lf 1134990677303197720) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 138553095848026) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 1122313) (lf 3187075) (lf 8117333079141820743688) (lf 1122313)) (node (lf 22542605918217) (lf 1116999922454822970) (lf 8707773038774536716358) (lf 22542605918217)) (node (lf 42336231399437) (lf 1116978477548535836) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676901) (lf 122606687084582) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435957257) (lf 3522881) (lf 8707754992490189996044) (lf 5435957257)) (node (lf 385041) (lf 1117024662070427760) (lf 385041) (lf 385041)) (node (lf 120410953392339) (lf 9298239969427482083368) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104396091621) (lf 1004393986301149204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910037) (lf 3482023) (lf 8560054952304818077732) (lf 1677910037)) (node (lf 16577388711) (lf 7896134284241535614992) (lf 16577388711) (lf 16577388711)) (node (lf 8120885333) (lf 9298113878533520130106) (lf 8120885333) (lf 8120885333)) (node (lf 112434676557187077582389332) (lf 1099000915765919782) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1138823) (lf 139104664527037) (lf 1062972121162809418) (lf 1138823)) (node (lf 4362346525) (lf 1008895937198424092) (lf 8707908131370195288106) (lf 4362346525)) (node (lf 1728707) (lf 8855419023669752184856) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095471648) (lf 1008922871206674508) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 756688309946753158) (lf 3178773) (lf 8707529812508821061644) (lf 756688309946753158)) (node (lf 15637749925) (lf 14362001443) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 8264925063722461151272) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 860290892048072712) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570207763) (lf 3260747) (lf 6936714443421567451156) (lf 5570207763)) (node (lf 7583637521) (lf 6420223621556246741008) (lf 7583637521) (lf 7583637521)) (node (lf 51132995625029) (lf 8855301942174068244526) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 1004423673115541524) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107144219) (lf 3408255) (lf 9002857874867945439268) (lf 6107144219)) (node (lf 2039961) (lf 7822122132363240767512) (lf 2039961) (lf 2039961)) (node (lf 50033349713947) (lf 138551351017536) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549861) (lf 1099000916034355242) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 1044957723861254236) (lf 4630618117)) (node (lf 15101075617) (lf 1116999921246863400) (lf 9002893916859104002108) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 7084333436405832597532) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925349) (lf 1135039055815114828) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 7231871351402665394188) (lf 7453250302387237781643)) (node (lf 499755) (lf 117660831105100) (lf 499755) (lf 499755)) (node (lf 8781650092016033906830) (lf 7822284270745919422504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150666052579048063144) (lf 860268902083624972) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 15944596496389) (lf 3293523) (lf 7748434233061047418900) (lf 15944596496389)) (node (lf 133603213631667) (lf 7600842263873569800208) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 9150539919346505515054) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507057856721) (lf 1004410480049553444) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129237020685) (lf 927831143100301328) (lf 8560199067492894195748) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8855193843688383250456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 8855401031261475225664) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 1099000916571226162) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 8658034753) (lf 6936642379230459625480) (lf 2617319431)) (node (lf 30239724216359) (lf 12215148598) (lf 8707854098070271393852) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 8855301932278463594524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315726437) (lf 9298167936022699835476) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301739535) (lf 3359031) (lf 7453331359479384997900) (lf 5301739535)) (node (lf 7315169293) (lf 1135023667417153620) (lf 7315169293) (lf 7315169293)) (node (lf 132505178595473) (lf 963862685006004264) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943819) (lf 909832137485139980) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 9002956945263654748180) (lf 7822122132367603810436)) (node (lf 2007205) (lf 8855301925681393827856) (lf 2007205) (lf 2007205)) (node (lf 1761367) (lf 123157516910646) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 1098983323445657636) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914386137229) (lf 878294296514854936) (lf 9002776811174164250662) (lf 103914386137229)) (node (lf 106115557187741) (lf 10201169944) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556749) (lf 123159127523406) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 891820491177246788) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 548869) (lf 114852675792889672658288700) (lf 1004423676470984774) (lf 548869)) (node (lf 1269903) (lf 783715955829489692) (lf 8560136020396645777450) (lf 1269903)) (node (lf 11806492703664705601568) (lf 9150512885654113337368) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 794719) (lf 136355548954736) (lf 794719) (lf 794719))) (node (node (lf 9740061028098481635332) (lf 3260675) (lf 7305757404690416893960) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 927847087293972544) (lf 8707809069770579001418) (lf 57727112241161)) (node (lf 51132727140421) (lf 8265096193911231774748) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003074085041038983332) (lf 122609640030271) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417976457) (lf 3227973) (lf 8707773006888699510796) (lf 88520417976457)) (node (lf 7583686697) (lf 6420151563962208682000) (lf 7583686697) (lf 7583686697)) (node (lf 133604958691475) (lf 7084387489496965791790) (lf 133604958691475) (lf 133604958691475)) (node (lf 138554573168874) (lf 860290892853379092) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 2214797321) (lf 3309941) (lf 7231925407792333471780) (lf 2214797321)) (node (lf 1499305) (lf 8855391997673941401616) (lf 1499305) (lf 1499305)) (node (lf 8120885273) (lf 8855446063959214129210) (lf 8120885273) (lf 8120885273)) (node (lf 13724936101522781798484) (lf 882810541734133802) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1204363) (lf 9445872513900345131196) (lf 1004423677142073424) (lf 1204363)) (node (lf 6509830169) (lf 1116982328255512604) (lf 8560136024794692288562) (lf 6509830169)) (node (lf 11953940561512599404548) (lf 9150593950447406153752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564941984) (lf 981902372551442508) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 2885787659) (lf 3375385) (lf 6936714439023520940044) (lf 2885787659)) (node (lf 1400875) (lf 15033983072) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 100066832859176) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044900) (lf 891817738707189768) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 82814444134824463330082835) (lf 3359055) (lf 7748371182666264117268) (lf 82814444134824463330082835)) (node (lf 32439284424723) (lf 92368640737296) (lf 32439284424723) (lf 32439284424723)) (node (lf 46734814781461) (lf 116559910174766) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 1062972117538930708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550643867) (lf 878285499884830736) (lf 7748515306650433257508) (lf 12550643867)) (node (lf 1116998272919339160) (lf 8855139800492854706200) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 104576584825608357357895706) (lf 1008911876090331200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147507) (lf 891817741525762098) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 9463472261) (lf 2023647) (lf 1062977068226936936) (lf 9463472261)) (node (lf 352291) (lf 13087653934) (lf 8707755018878469062716) (lf 352291)) (node (lf 127008023044231) (lf 8043564128240474112028) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 9150548944137946316878) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3326245) (lf 7231889365801174908940) (lf 42333143965709)) (node (lf 2885984269) (lf 136352529055820) (lf 2885984269) (lf 2885984269)) (node (lf 44535523155985) (lf 8855301938875533361192) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117024664621449384) (lf 860278797688422412) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10182981046451145187346) (lf 3359067) (lf 8560136008302017871892) (lf 10182981046451145187346)) (node (lf 1466533) (lf 9150368766067990708240) (lf 1466533) (lf 1466533)) (node (lf 117112149942421) (lf 8855419035764380090414) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 1004413778584485924) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127663781805736280084) (lf 1008913528579162128) (lf 9002947946860493013028) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 95667712540696) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 9150593972437638709312) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926621122665) (lf 891817742196850748) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4764917767) (lf 17249050873) (lf 7674584199774221926408) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 864793393975787578) (lf 7453376426261984362564) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 117658213859356) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852630117) (lf 9298140915524447191126) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956875) (lf 3506487) (lf 8560136003903971360780) (lf 9731956875)) (node (lf 3154468903) (lf 1117010363385823267) (lf 3154468903) (lf 3154468903)) (node (lf 131955422773392) (lf 8265069178910537269288) (lf 131955422773392) (lf 131955422773392)) (node (lf 15772246187) (lf 1004418175020449804) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 3260771) (lf 7231871364596804927524) (lf 5838921751)) (node (lf 16443220117) (lf 113259361976336) (lf 16443220117) (lf 16443220117)) (node (lf 7986667591) (lf 8855446061760190873654) (lf 7986667591) (lf 7986667591)) (node (lf 16443662515) (lf 1004400584578973734) (lf 16443662515) (lf 16443662515))) (node (node (lf 6936696433977169445004) (lf 878304192119652376) (lf 7674692302657953431590) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 119856968712216) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218715) (lf 119860995244116) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 945863686705791044) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155659) (lf 139105067245805) (lf 1062972120894373958) (lf 155659)) (node (lf 1564823) (lf 837759151358033948) (lf 8707746001783609655338) (lf 1564823)) (node (lf 1597507) (lf 8265096191712208519192) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 963883575726948428) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454791) (lf 3350935) (lf 8707745983091911983112) (lf 92918464454791)) (node (lf 7046766601) (lf 1008913531800387648) (lf 9003074078436385194076) (lf 7046766601)) (node (lf 51132727140365) (lf 8265123215508996046876) (lf 51132727140365) (lf 51132727140365)) (node (lf 6912794663) (lf 860268901815189512) (lf 6912794663) (lf 6912794663))) (node (node (lf 720655664502898824) (lf 3162439) (lf 8707809035685718540300) (lf 720655664502898824)) (node (lf 532521) (lf 8264825971336519286800) (lf 532521) (lf 532521)) (node (lf 8929188018558074372242) (lf 8855274920576303972398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211051) (lf 891817739512496148) (lf 7584211051) (lf 7584211051))) (node (node (lf 88520954912905) (lf 3219847) (lf 7231970443788607258660) (lf 88520954912905)) (node (lf 12953510041) (lf 8855419019271705673744) (lf 12953510041) (lf 12953510041)) (node (lf 8120967193) (lf 12885524544) (lf 8120967193) (lf 8120967193)) (node (lf 16980549875) (lf 909832139498405930) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7158066364012550996100) (lf 1007727) (lf 1004423677276291154) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 864783498371137576) (lf 9002956961756329164850) (lf 10805813393)) (node (lf 116561454579844) (lf 9298275989428408090648) (lf 116561454579844) (lf 116561454579844)) (node (lf 876645) (lf 1008926169741606988) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3473693) (lf 7674584201973245181964) (lf 9597722763)) (node (lf 102816082649227) (lf 16644333688) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 7084387486198430908456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13282196226605860028456) (lf 990896930509520904) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 14161191059) (lf 3539279) (lf 6272640663966070390804) (lf 14161191059)) (node (lf 11289920815357227327522) (lf 8264898028930557345808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6241820693) (lf 131953073193006) (lf 6241820693) (lf 6241820693)) (node (lf 7584194641) (lf 1004393987374891044) (lf 7584194641) (lf 7584194641))) (node (node (lf 12550627467) (lf 878294295977984016) (lf 9002893903664964468772) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 6715371531134182948888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 8265069192104676802624) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 945860937054306354) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 10000375941) (lf 9445859000902036996286) (lf 1099008064269221996) (lf 10000375941)) (node (lf 1400995) (lf 963877534318641198) (lf 8560199080687033729084) (lf 1400995)) (node (lf 1035945575395639430) (lf 102265050841116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 8043744303011894837332) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3309863) (lf 7748398199865981878284) (lf 86321394720907)) (node (lf 499749) (lf 1008919579315667022) (lf 499749) (lf 499749)) (node (lf 62128917192781) (lf 113260972589096) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449960523) (lf 860285394758287372) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235091) (lf 3490139) (lf 8117450179329202356244) (lf 117108257235091)) (node (lf 12685041813) (lf 7084387473004291375120) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206549) (lf 9150666020136072118318) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586640) (lf 990896932388569124) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86322065875085) (lf 1080971122617221136) (lf 8707908128071660404772) (lf 86322065875085)) (node (lf 4094124061) (lf 8855220865286147522584) (lf 4094124061) (lf 4094124061)) (node (lf 51133398229021) (lf 13825065036) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712130793) (lf 1004423675799896124) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11208302727) (lf 17249018097) (lf 6272640657369000624136) (lf 11208302727)) (node (lf 100617059360903) (lf 107214866579514) (lf 8117477227315245695044) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 136349911810076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852564517) (lf 9150593986731289870426) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222795) (lf 3506491) (lf 7453367388276404027404) (lf 11745222795)) (node (lf 131403384938639) (lf 1080983770423492698) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8265105207707556298792) (lf 1728595) (lf 1728595)) (node (lf 62129722712141) (lf 1062926485121654796) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14429659287) (lf 3211625) (lf 8707610890496253411364) (lf 14429659287)) (node (lf 30239992635415) (lf 123154966773776) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 8265006138411358617658) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315699) (lf 1004411579695415334) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414155484147122316) (lf 89620398833688) (lf 8560172046994641551398) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 138548666662936) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766813) (lf 138552693194836) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 1044942878508122180) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 1004418179181199434) (lf 1138821)) (node (lf 8191210140627507527822) (lf 107212853313564) (lf 9002920928561263624234) (lf 8191210140627507527822)) (node (lf 680003) (lf 8043744270026546003992) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1117005965339246668) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3293449) (lf 6272559594774731063308) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 1135012670153392192) (lf 11342766217) (lf 11342766217)) (node (lf 59928551661581) (lf 9150666010240467468316) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1004393985495842824) (lf 15638257831) (lf 15638257831))) (node (node (lf 936836693155233928) (lf 3342663) (lf 8707908114877520871436) (lf 936836693155233928)) (node (lf 925761) (lf 7084252365015470014480) (lf 925761) (lf 925761)) (node (lf 6241820755) (lf 7822284274044454305838) (lf 6241820755) (lf 6241820755)) (node (lf 16175194343) (lf 1004417076045676564) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 3506557) (lf 7748479277853414228004) (lf 1269787)) (node (lf 1581209) (lf 9298239956233342550032) (lf 1581209) (lf 1581209)) (node (lf 1794139) (lf 119859653066816) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 1044940128319766570) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 1062972121699680338) (lf 2483101701)) (node (lf 12953329817) (lf 1008898681950502947) (lf 7748515319844572790844) (lf 12953329817)) (node (lf 1630279) (lf 8855193845887406506012) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1080987063388209228) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3408159) (lf 8707601870102859120652) (lf 11476787339)) (node (lf 1053937981793255562) (lf 113262784528460) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092566125297862) (lf 9150422822457658785832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789388457) (lf 1062954524547579912) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161240211) (lf 3162451) (lf 7453250299084138692628) (lf 14161240211)) (node (lf 16308953267) (lf 6862972500923845558288) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 1080959575597350958) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 1004400584444756004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 864780748316999696) (lf 8707755005684329529380) (lf 1286173)) (node (lf 102816351084699) (lf 756688305382555672) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 8043735284817523802176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 1044957721042681906) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 8658067553) (lf 6272523563778688778248) (lf 13221666949)) (node (lf 11342749829) (lf 1008913530592428078) (lf 8560235109484052758588) (lf 11342749829)) (node (lf 58829174317131) (lf 105563585773596) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990819) (lf 9150566961834990714964) (lf 1990819) (lf 1990819))) (node (node (lf 79174300680324) (lf 3244337) (lf 9002776796880513089548) (lf 79174300680324)) (node (lf 892989) (lf 1135020368882270286) (lf 892989) (lf 892989)) (node (lf 12396716465226540220432) (lf 131952670539816) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040960235) (lf 882810539720867852) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 3408225) (lf 8560226080294565445652) (lf 117108257235077)) (node (lf 1548453) (lf 7822284257551779889168) (lf 1548453) (lf 1548453)) (node (lf 1098999269653364884) (lf 105565330604086) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679219) (lf 1062939679261188132) (lf 7852679219) (lf 7852679219))) (node (node (lf 88521223348365) (lf 734172511369134104) (lf 6936741474914936373286) (lf 88521223348365)) (node (lf 8389140541) (lf 8855274908481676066840) (lf 8389140541) (lf 8389140541)) (node (lf 53332555767837) (lf 16107044940) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284712) (lf 1062954528037240892) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208417415) (lf 17248952513) (lf 8707610875103090622472) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 1008908582051905594) (lf 9002956971651933814852) (lf 8486322021408760414342)) (node (lf 59928820162635) (lf 963856087936237596) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241477) (lf 9298240000213807661152) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3408193) (lf 8560172032700990390284) (lf 1187857)) (node (lf 1071961176664227982) (lf 1080987068958376032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 8855446054063609479208) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194637) (lf 1098983321835044876) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429642887) (lf 3244397) (lf 7305676355290286866468) (lf 14429642887)) (node (lf 12282388647) (lf 927820693310636048) (lf 12282388647) (lf 12282388647)) (node (lf 1108007568553951382) (lf 12482871354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867123) (lf 1004423674323501094) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 221199) (lf 963859940656201752) (lf 8707908129171172032550) (lf 221199)) (node (lf 516155) (lf 981868287690899480) (lf 516155) (lf 516155)) (node (lf 139103053717661) (lf 136353804124246) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298289549712696230074) (lf 1098986074036666436) (lf 9298289549712696230074) (lf 9298289549712696230074)))))) (node (node (node (node (node (lf 90117) (lf 68727329366077) (lf 945864786217418822) (lf 90117)) (node (lf 1564833) (lf 1116999920173121560) (lf 7305757423382114566186) (lf 1564833)) (node (lf 1564855) (lf 7896134288639582126104) (lf 1564855) (lf 1564855)) (node (lf 1135028616763703452) (lf 131956428636256) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 22541666230281) (lf 3195139) (lf 8707628889501600137224) (lf 22541666230281)) (node (lf 57727112241189) (lf 12886237248) (lf 8707800060372300988486) (lf 57727112241189)) (node (lf 59929625469003) (lf 1134992876326453276) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443547845) (lf 122608700391487) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3547567) (lf 7674755338759085572108) (lf 79724190736521)) (node (lf 925743) (lf 1135039060579942512) (lf 925743) (lf 925743)) (node (lf 133605092925651) (lf 9298275998224501112872) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135039063399416036) (lf 860280997248581652) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143619751945) (lf 3178869) (lf 8707628904894762926116) (lf 18143619751945)) (node (lf 100617327796375) (lf 8855364976076177129488) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167513) (lf 8265105217603160948794) (lf 5839167513) (lf 5839167513)) (node (lf 13724936103172250681444) (lf 860285396771553322) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1204359) (lf 139104664395965) (lf 1098989372571549770) (lf 1204359)) (node (lf 6509830173) (lf 1008913529384468508) (lf 9003074050948594499626) (lf 6509830173)) (node (lf 1613893) (lf 9150566928849641881624) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 1080980466318344268) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 756688309946753156) (lf 3277077) (lf 6125057699778824273932) (lf 756688309946753156)) (node (lf 128104447385737) (lf 14362894422) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139655) (lf 8855220874082240544808) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 1004406080123928584) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 3391821) (lf 7231862348601457147924) (lf 3422740499)) (node (lf 7583834129) (lf 6715371526736136437776) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 9150449847353957941294) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911055) (lf 1044940126843371540) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107389979) (lf 3441023) (lf 7305793448880598712356) (lf 6107389979)) (node (lf 12953395353) (lf 7895909108658213191704) (lf 12953395353) (lf 12953395353)) (node (lf 104576584825608357357961290) (lf 954868679756578880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549845) (lf 1004406082942500914) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 1062970471157170268) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 864786796906020910) (lf 7453376421863937851452) (lf 8265006124671490523280)) (node (lf 12027736546106338197510) (lf 95667980976156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990885) (lf 1135043453861691468) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3195173) (lf 8560036924712169029644) (lf 1155085)) (node (lf 352269) (lf 119859854393420) (lf 352269) (lf 352269)) (node (lf 1712209) (lf 7896071247040891846696) (lf 1712209) (lf 1712209)) (node (lf 1080992019110461608) (lf 1004384090159480844) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190542357) (lf 3342675) (lf 7231970434992514236436) (lf 46731190542357)) (node (lf 133603213598867) (lf 8043564121643404345360) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 8043744282121173909550) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303419347153) (lf 891817740586237988) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51131384569877) (lf 954870333050617872) (lf 8707773020082839044132) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 9150341748868272947224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817037) (lf 8265123235300205346880) (lf 53332555817037) (lf 53332555817037)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4764803079) (lf 8657969249) (lf 6125057697579801018376) (lf 4764803079)) (node (lf 30239321546759) (lf 13087719478) (lf 8707908141265799938108) (lf 30239321546759)) (node (lf 99740291179273090748661770) (lf 9150449837458353291292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852597349) (lf 9150666041026793046100) (lf 7852597349) (lf 7852597349))) (node (node (lf 5301723147) (lf 3408183) (lf 7674692288364302270476) (lf 5301723147)) (node (lf 7315365901) (lf 981902379597906006) (lf 7315365901) (lf 7315365901)) (node (lf 132506252353681) (lf 1008898681950797864) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943787) (lf 1004413776973873164) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3539297) (lf 8707908119275567382548) (lf 1237015)) (node (lf 2007189) (lf 9150449830861283524624) (lf 2007189) (lf 2007189)) (node (lf 5839151175) (lf 131953610063926) (lf 5839151175) (lf 5839151175)) (node (lf 16577896691) (lf 1099000915631702052) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572181645) (lf 783715955561054232) (lf 6936777503711955402790) (lf 121506572181645)) (node (lf 139101174472891) (lf 113259898847256) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995575837) (lf 131955220676686) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255332443) (lf 1004411581708681284) (lf 8255332443) (lf 8255332443))))) (node (node (node (node (lf 90119) (lf 114852675792889672121417788) (lf 1044943978019749958) (lf 90119)) (node (lf 1564827) (lf 878297595318222876) (lf 8707709972986590625834) (lf 1564827)) (node (lf 12953559201) (lf 9298086838244058185752) (lf 12953559201) (lf 12953559201)) (node (lf 778331) (lf 138554572243056) (lf 778331) (lf 778331))) (node (node (lf 9740061028098951421958) (lf 3285391) (lf 8560136001704948105224) (lf 9740061028098951421958)) (node (lf 2751766537) (lf 954868685058244672) (lf 9002956974950468698186) (lf 2751766537)) (node (lf 59928820162629) (lf 9298113862040845713436) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 127558314950719) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3260741) (lf 9002920912068589207564) (lf 114908697043081)) (node (lf 4362461201) (lf 7084234350616960499728) (lf 4362461201) (lf 4362461201)) (node (lf 133605361377491) (lf 102266258800686) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554371817700) (lf 1004406080929234964) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10330320810210796666888) (lf 3252619) (lf 7674647265562168016932) (lf 10330320810210796666888)) (node (lf 1499289) (lf 9298113855443775946768) (lf 1499289) (lf 1499289)) (node (lf 8120967253) (lf 9298167921729048674362) (lf 8120967253) (lf 8120967253)) (node (lf 13724936103172250566740) (lf 1004410480452206634) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1335435) (lf 9445872513900345000124) (lf 1044957723055947856) (lf 1335435)) (node (lf 6509830161) (lf 1116999920441557020) (lf 8707709977384637136946) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 9298167903037351002136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9445746397716005126304) (lf 1008923970718318668) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5033271307) (lf 3424537) (lf 7231862344203410636812) (lf 5033271307)) (node (lf 3959808043) (lf 16107462768) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 8264961092519480180776) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282160193960349040680) (lf 1004411577682149384) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10134659219) (lf 3408207) (lf 8117306064141126238228) (lf 10134659219)) (node (lf 63225878470707) (lf 756683907336044560) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 117659421818926) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1098983322371915796) (lf 1974385) (lf 1974385))) (node (node (lf 14698127515) (lf 734172510832263184) (lf 8117450188125295378468) (lf 14698127515)) (node (lf 1531963) (lf 9150287705672744402968) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1080969471202000960) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 1004411580500721714) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000343173) (lf 2023615) (lf 1062977070374420584) (lf 10000343173)) (node (lf 417827) (lf 107214061273134) (lf 9002902924058358759484) (lf 417827)) (node (lf 1035945575865442498) (lf 8264925057125391384604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 9150593980134220103758) (lf 1990887) (lf 1990887))) (node (node (lf 5167521805) (lf 3162407) (lf 7305676342096147333132) (lf 5167521805)) (node (lf 7315218469) (lf 138551552344140) (lf 7315218469) (lf 7315218469)) (node (lf 62128917192783) (lf 9150449844055423057960) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 1004393985764278284) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 8707709960891962720276) (lf 10182981044251920580612)) (node (lf 1466517) (lf 7084369458605781860368) (lf 1466517) (lf 1466517)) (node (lf 134704470319253) (lf 8855446057362144362542) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 936853736860024868) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85837127663781805736280076) (lf 1080943082922598416) (lf 8117513238520078680100) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 7822203197156533583896) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605909) (lf 9298167925027583557696) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131113) (lf 1004411581171810364) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4765048839) (lf 17249050865) (lf 8117306057544056471560) (lf 4765048839)) (node (lf 100617059377319) (lf 12483584058) (lf 8707755023276515573828) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 119857237147676) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693637) (lf 8855446079352376918102) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3522871) (lf 8707709956493916209164) (lf 9731956871)) (node (lf 96218744414351) (lf 1117010368419266646) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 8855364989270316662824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224444023324234301610) (lf 1004423672578670604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893331) (lf 3309923) (lf 7453232293481722200100) (lf 10268893331)) (node (lf 16443023509) (lf 116557896908816) (lf 16443023509) (lf 16443023509)) (node (lf 5839052823) (lf 105565599039546) (lf 5839052823) (lf 5839052823)) (node (lf 16577880275) (lf 860290894061338662) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117288054694580748428) (lf 864780748853870616) (lf 8560136018197622521894) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 123155503644696) (lf 12953559197) (lf 12953559197)) (node (lf 123709890977949) (lf 123159530176596) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 286739) (lf 139105067180253) (lf 1098987173548294214) (lf 286739)) (node (lf 1826967) (lf 878304192388087836) (lf 9002893906963499352106) (lf 1826967)) (node (lf 565315) (lf 8855392002071987912728) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 981897974504865868) (lf 1827035) (lf 1827035))) (node (node (lf 84122371432581) (lf 3178761) (lf 8560226073697495678984) (lf 84122371432581)) (node (lf 11342766245) (lf 1080969474624847936) (lf 9003074085033454960744) (lf 11342766245)) (node (lf 59928820162573) (lf 9150566931048665137180) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674566190327676371080) (lf 3211591) (lf 9002956940865608237068) (lf 7674566190327676371080)) (node (lf 335889) (lf 8855121781696298680336) (lf 335889) (lf 335889)) (node (lf 8929206032956583854226) (lf 105564793733166) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584211023) (lf 1004411578487455764) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268876937) (lf 3375485) (lf 7305757420083579682852) (lf 10268876937)) (node (lf 16711688375) (lf 8855446040869469945872) (lf 16711688375) (lf 16711688375)) (node (lf 1549304248956272724) (lf 113262583201856) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443662549) (lf 1004413778987139114) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 1044950575089516626) (lf 1089541)) (node (lf 12953329821) (lf 11275624488) (lf 7305793462074738245692) (lf 12953329821)) (node (lf 125357547602052) (lf 7084306414808068325404) (lf 125357547602052) (lf 125357547602052)) (node (lf 942181) (lf 1080983764853276748) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3490077) (lf 7748371178268217606156) (lf 10403029131)) (node (lf 129205167055019) (lf 16644595832) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 102265856147496) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803303) (lf 1004423672310235144) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013723795) (lf 3211601) (lf 6936723450620822208532) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 8855193839290336739344) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852433477) (lf 136351119769646) (lf 7852433477) (lf 7852433477)) (node (lf 8657969257) (lf 860280998322323492) (lf 8657969257) (lf 8657969257))) (node (node (lf 14698111115) (lf 783715955024183312) (lf 7453376408669798318116) (lf 14698111115)) (node (lf 103916399648939) (lf 6862945483724127797272) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 8855365002464456196160) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 1004418177570586674) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074117765) (lf 2105473) (lf 1099008066416705644) (lf 11074117765)) (node (lf 1466531) (lf 981891932828155950) (lf 8707773033276978577468) (lf 1466531)) (node (lf 8486466157489704943750) (lf 7822257242551085383708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 8265105231896812109908) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 3326247) (lf 8117333081340843999244) (lf 86321394720901)) (node (lf 303117) (lf 1080977171206242382) (lf 303117) (lf 303117)) (node (lf 53331750395921) (lf 116559507521576) (lf 53331750395921) (lf 53331750395921)) (node (lf 8255266891) (lf 1004400582834143244) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537312403) (lf 3539291) (lf 8707745989688981749780) (lf 10537312403)) (node (lf 16443220147) (lf 105562780467216) (lf 16443220147) (lf 16443220147)) (node (lf 134704470204565) (lf 9298239972726016966702) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1004423674189283364) (lf 1990771) (lf 1990771))) (node (node (lf 103914386186381) (lf 1116999919636250640) (lf 9003056033251550101540) (lf 103914386186381)) (node (lf 8389107771) (lf 9150368770466037219352) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 14362001484) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 1044940129527726140) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13355786375) (lf 17249018081) (lf 6567788562548890320904) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 927843788759089210) (lf 8707773037675025088580) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 138548935098396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6778560549) (lf 9298167939321234718810) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 3522875) (lf 7674728317161321299980) (lf 11745222791)) (node (lf 855780147877691534) (lf 1117012567442522202) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 8855401018067335692328) (lf 50033618231379) (lf 50033618231379)) (node (lf 68726792478797) (lf 1062954524816015372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282159251) (lf 3260777) (lf 9002758795676143108132) (lf 12282159251)) (node (lf 65424633258023) (lf 131951059927056) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 8855301948771138011194) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 1004413778718703654) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615890572) (lf 107212584878104) (lf 8560199068592405823526) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 927825091357147160) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218709) (lf 119861129461846) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))))) (node (node (node (node (lf 1204357) (lf 141304224653533) (lf 1004423676739420234) (lf 1204357)) (node (lf 1318945) (lf 954870333855924252) (lf 8707800044979138199594) (lf 1318945)) (node (lf 1614019) (lf 8265105198911463276568) (lf 1614019) (lf 1614019)) (node (lf 6510321745) (lf 1135020364117164108) (lf 6510321745) (lf 6510321745))) (node (node (lf 684626317392527492) (lf 3326217) (lf 6936642381429482881036) (lf 684626317392527492)) (node (lf 15637749927) (lf 1597516) (lf 15637749927) (lf 15637749927)) (node (lf 59929625468941) (lf 7084333443002902364200) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911047) (lf 860280996443275272) (lf 16040911047) (lf 16040911047))) (node (node (lf 936836693155217544) (lf 3162443) (lf 9003056020057410568204) (lf 936836693155217544)) (node (lf 925713) (lf 85771570872336) (lf 925713) (lf 925713)) (node (lf 5704933445) (lf 7896071250339426730030) (lf 5704933445) (lf 5704933445)) (node (lf 16175194319) (lf 945860935041040404) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946378259) (lf 3539325) (lf 8117414159328276348964) (lf 1946378259)) (node (lf 2040001) (lf 6198808653873847435288) (lf 2040001) (lf 2040001)) (node (lf 51133398278219) (lf 123158187999296) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114405) (lf 1044957720505810986) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630585349) (lf 2105567) (lf 1098993765584617535) (lf 4630585349)) (node (lf 15100813465) (lf 1008898681950724136) (lf 8117450201319434911804) (lf 15100813465)) (node (lf 56630687948871) (lf 9150341751067296202780) (lf 56630687948871) (lf 56630687948871)) (node (lf 876579) (lf 1117015860944044108) (lf 876579) (lf 876579))) (node (node (lf 11476885643) (lf 3440927) (lf 9002749775282748817420) (lf 11476885643)) (node (lf 1053944578863022218) (lf 116553870311459) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 105564391079976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835899561) (lf 1062972116733624328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161436819) (lf 3195219) (lf 8117333085738890510356) (lf 14161436819)) (node (lf 12550824083) (lf 7084333429808762830864) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 8265069182209072152622) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107217) (lf 860290893927120932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944730714125) (lf 878307490117713936) (lf 9002902910864219226148) (lf 15944730714125)) (node (lf 138001260109995) (lf 7600815246673852039192) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 8265096213702441074752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 1062954527366152242) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 8658067521) (lf 6936606350433440595976) (lf 13221798021)) (node (lf 15369314469) (lf 1116988376039227438) (lf 8707809062073997606972) (lf 15369314469)) (node (lf 50032947060747) (lf 864776895462899740) (lf 50032947060747) (lf 50032947060747)) (node (lf 1597603) (lf 9298140914424935563348) (lf 1597603) (lf 1597603))) (node (node (lf 85771571798154) (lf 3326257) (lf 8707664920497642422284) (lf 85771571798154)) (node (lf 892941) (lf 963886881576763476) (lf 892941) (lf 892941)) (node (lf 12396716473473078755344) (lf 136350717116456) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16846266603) (lf 1004410478438940684) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 3440993) (lf 8707800032884510294036) (lf 14295441557)) (node (lf 1548437) (lf 7896071233846752313360) (lf 1548437) (lf 1548437)) (node (lf 1098995421161226388) (lf 8265006136212335362102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896979) (lf 1062954526426628132) (lf 7986896979) (lf 7986896979))) (node (node (lf 103914654638221) (lf 878287699444989976) (lf 7231889380094826070054) (lf 103914654638221)) (node (lf 68723839311901) (lf 105563317338136) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 16643981388) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615731) (lf 1062952873400983612) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355901063) (lf 17248821441) (lf 6936741458422261956616) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1008913531397734458) (lf 8707854102468317904964) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 981870486714155036) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241445) (lf 9298276029010826690656) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140957193) (lf 3440961) (lf 8707745985290935238668) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 1117015865977405536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 9150593959243499175976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389501005) (lf 1099000914021089292) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429905047) (lf 3285391) (lf 7453250307880231714852) (lf 14429905047)) (node (lf 12282388631) (lf 954842291477512208) (lf 12282388631) (lf 12282388631)) (node (lf 1108007568553853078) (lf 136351925076026) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306159701) (lf 1044957720237375526) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86441664369572614215221262) (lf 963877532842246168) (lf 6936777505910978658346) (lf 86441664369572614215221262)) (node (lf 516151) (lf 1008889885857775640) (lf 516151) (lf 516151)) (node (lf 1135030266232520916) (lf 123159932829786) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 68727329235005) (lf 1004418178912763974) (lf 155653)) (node (lf 1826977) (lf 1135014318682636312) (lf 7453331375972059414570) (lf 1826977)) (node (lf 1564847) (lf 8265069170114444247064) (lf 1564847) (lf 1564847)) (node (lf 1135030266232471708) (lf 136354475212896) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 9739988966106397196292) (lf 3219847) (lf 6936777487219280986120) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 13087801408) (lf 8707908146763358076998) (lf 2751782921)) (node (lf 51132458688525) (lf 9150512887853136592924) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443547813) (lf 122608834625599) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3178821) (lf 7748542315054057996300) (lf 114908697059469)) (node (lf 4362461225) (lf 1135043458626453624) (lf 4362461225) (lf 4362461225)) (node (lf 118211795902611) (lf 7822239238048180518958) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135039063399416036) (lf 1004396185324437524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2214797333) (lf 3195253) (lf 9002776810074652622884) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 8043735258429244735504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 9150566947541339553850) (lf 8120967255) (lf 8120967255)) (node (lf 13724936103172250681428) (lf 1004400584847409194) (lf 13724936103172250681428) (lf 13724936103172250681428)))) (node (node (node (lf 1335431) (lf 139104127525053) (lf 1099000918181838922) (lf 1335431)) (node (lf 2214797329) (lf 1080953531236483100) (lf 7231970451485188653106) (lf 2214797329)) (node (lf 11953940565911115702338) (lf 9298140881439586730008) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709890896033) (lf 1117009263874179148) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1138699) (lf 3293461) (lf 6272631652368769122316) (lf 1138699)) (node (lf 15637749897) (lf 14631329882) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806795) (lf 9150368779262130241576) (lf 61028331806795) (lf 61028331806795)) (node (lf 1908841) (lf 882810539452432392) (lf 1908841) (lf 1908841))) (node (node (lf 5570256915) (lf 3457357) (lf 7305649324896429572116) (lf 5570256915)) (node (lf 11216124835161132302352) (lf 6862945479326081286160) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51132995624981) (lf 11677564974) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 1044957719029415956) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537361555) (lf 3506559) (lf 7453367401470543560740) (lf 10537361555)) (node (lf 16711688361) (lf 8043483061248158040088) (lf 16711688361) (lf 16711688361)) (node (lf 104575551798932480008470554) (lf 963875879145537600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298276040563618513108) (lf 882810542271004722) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 1062972122370768988) (lf 4630683653)) (node (lf 303139) (lf 878307492130979886) (lf 7748524327043827548220) (lf 303139)) (node (lf 12027736550504384708614) (lf 783712102170083356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876163) (lf 9150539936938691559502) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3260709) (lf 8707610877302113878028) (lf 42333143932939)) (node (lf 892971) (lf 123158389325900) (lf 892971) (lf 892971)) (node (lf 53331750412365) (lf 8043645199630836695080) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117020816129425576) (lf 860277698176778252) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10182728842672787832836) (lf 3277145) (lf 7305757411287486660628) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 8264925050528321617936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 8265105211006091182126) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419314385) (lf 1004411579561197604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85835946946058649289785356) (lf 963877532305375248) (lf 8560226089090658467876) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 9297915701458217795608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 8855419045659984740416) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 1004410481660166204) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617368583) (lf 8657969217) (lf 6272631650169745866760) (lf 2617368583)) (node (lf 56628540153895) (lf 1008913531129298998) (lf 9003056046445689634876) (lf 56628540153895)) (node (lf 99740291233316286277107722) (lf 10469605404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047258181) (lf 8265123247394833252438) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301723143) (lf 3424567) (lf 7748479264659274694668) (lf 5301723143)) (node (lf 11068532865973654683660) (lf 1008923977362178134) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 131956429430990) (lf 1080956277062467624) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846250187) (lf 1004417075508805644) (lf 16846250187) (lf 16846250187))) (node (node (lf 3691192343) (lf 3162467) (lf 6272640672762163413028) (lf 3691192343)) (node (lf 12684927125) (lf 9298023783451228373008) (lf 12684927125) (lf 12684927125)) (node (lf 7986667603) (lf 136351656640566) (lf 7986667603) (lf 7986667603)) (node (lf 16846332147) (lf 860280998456541222) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719730837) (lf 878297595049787416) (lf 7231970444888118886438) (lf 121508719730837)) (node (lf 12685107357) (lf 116558433779736) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 136353267253326) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 1044957722384859206) (lf 155655)) (node (lf 1826971) (lf 819744752848519196) (lf 9002857878166480322602) (lf 1826971)) (node (lf 17248559293) (lf 7896161310237346398232) (lf 17248559293) (lf 17248559293)) (node (lf 778327) (lf 138555109113976) (lf 778327) (lf 778327))) (node (node (lf 9740061028098951421956) (lf 3293443) (lf 8707709954294892953608) (lf 9740061028098951421956)) (node (lf 7046766629) (lf 981890282822516800) (lf 8707854105766852788298) (lf 7046766629)) (node (lf 44535388872717) (lf 8043744272225569259548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274567) (lf 860264503768612872) (lf 7047274567) (lf 7047274567))) (node (node (lf 114909770817677) (lf 3293509) (lf 8117504218126684389388) (lf 114909770817677)) (node (lf 7583834159) (lf 83572547584016) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 138554573168868) (lf 882810540257738772) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 84122774184073) (lf 3449251) (lf 8560090981101837107236) (lf 84122774184073)) (node (lf 2039991) (lf 8265105194513416765456) (lf 2039991) (lf 2039991)) (node (lf 6510256153) (lf 9150666026733141884986) (lf 6510256153) (lf 6510256153)) (node (lf 139104933028083) (lf 891817740988891178) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1597579) (lf 9445872513899808129212) (lf 1062972121565462608) (lf 1597579)) (node (lf 6510092321) (lf 1135014318951071772) (lf 7748515314347014651954) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 9150666008041444212760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 1117010363385823308) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 2885804043) (lf 3375389) (lf 7305649320498383061004) (lf 2885804043)) (node (lf 3959775243) (lf 16107724912) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 8855256902879259574312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282196222757368004648) (lf 1004413776705437704) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403094675) (lf 3457359) (lf 8560027921910960783380) (lf 10403094675)) (node (lf 63225610002451) (lf 7600815242275805528080) (lf 63225610002451) (lf 63225610002451)) (node (lf 6241820741) (lf 119858445107246) (lf 6241820741) (lf 6241820741)) (node (lf 62129722695761) (lf 1099000914557960212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627475) (lf 878287698908119056) (lf 8560172045895129923620) (lf 12550627475)) (node (lf 33539064487979) (lf 9297861658262689251352) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1135012667535753280) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147447) (lf 1004413779524010034) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074084997) (lf 1958111) (lf 1099005865245966440) (lf 11074084997)) (node (lf 1351843) (lf 927848737299611694) (lf 7748542341442337062972) (lf 1351843)) (node (lf 963883583311200390) (lf 8855220867485170778140) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892547) (lf 9150666037728258162766) (lf 1892547) (lf 1892547))) (node (node (lf 5167620109) (lf 3211559) (lf 7453250294686092181516) (lf 5167620109)) (node (lf 7315365931) (lf 963883583041880142) (lf 7315365931) (lf 7315365931)) (node (lf 53331750412305) (lf 9298023796645367906344) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315742795) (lf 860280996711710732) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981046450943836164) (lf 3440987) (lf 9002857866071852417044) (lf 10182981046450943836164)) (node (lf 2007219) (lf 100065222246416) (lf 2007219) (lf 2007219)) (node (lf 134705007206597) (lf 9150593962542034059310) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837136) (lf 945860936114782244) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85837127663780156267462668) (lf 1080953530431176720) (lf 8707809048879858073636) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 7895990173451506008088) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 9150666030031676768320) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034793) (lf 1004413780195098684) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 9597689991) (lf 17249050849) (lf 8560027915313891016712) (lf 9597689991)) (node (lf 96218610196615) (lf 13087752250) (lf 7674755369545411149892) (lf 96218610196615)) (node (lf 981897982089117834) (lf 123155772080156) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693605) (lf 9150593984532266614870) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3359035) (lf 9002857861673805905932) (lf 11745239183)) (node (lf 131403384971431) (lf 1135024766928781398) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069898670224) (lf 9150512894450206359592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941613) (lf 1044940126306500620) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3342691) (lf 7674593222366639472676) (lf 10268893319)) (node (lf 1098981675118133396) (lf 117657408552976) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 135804116164807) (lf 7600923351756606799930) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1004406082137194534) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414157133615939732) (lf 10939990040) (lf 8707709970787567370278) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 131951596797976) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766869) (lf 131955623329876) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 990899682979577924) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105067180221) (lf 1099000917913403462) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 864780749122306076) (lf 8707755008982864412714) (lf 1564815)) (node (lf 581699) (lf 9150539907251877609496) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 1008919572671742028) (lf 1827031) (lf 1827031))) (node (node (lf 92918464454789) (lf 3211529) (lf 8707908112678497615880) (lf 92918464454789)) (node (lf 92919941079177) (lf 1080971125838446656) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468997) (lf 8855446047466539712540) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 860277697908342792) (lf 16577798375) (lf 16577798375))) (node (node (lf 936828446616682632) (lf 3260743) (lf 8707854071681992327180) (lf 936828446616682632)) (node (lf 925737) (lf 9150269686876188377104) (lf 925737) (lf 925737)) (node (lf 8929206034056095482002) (lf 864786791067549742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449731119) (lf 909832138022010900) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780617) (lf 3391869) (lf 7453331372673524531236) (lf 10805780617)) (node (lf 16711606425) (lf 9150593946049359642640) (lf 16711606425) (lf 16711606425)) (node (lf 1549304248285167640) (lf 116561118134336) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104933028069) (lf 1004418177033715754) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 872488965) (lf 2105595) (lf 1044957723190165586) (lf 872488965)) (node (lf 15100813469) (lf 107213658619944) (lf 7453367414664683094076) (lf 15100813469)) (node (lf 1026937276495052932) (lf 92369446043676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876647) (lf 1117012562409111628) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3522845) (lf 8117306059743079727116) (lf 11476770955)) (node (lf 837765199679471754) (lf 16912769148) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967755) (lf 8264979106917989695528) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789404841) (lf 1044940126038065160) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 3244369) (lf 6936741465019331723284) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 9150341744470226436112) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5704818709) (lf 138550143057966) (lf 5704818709) (lf 5704818709)) (node (lf 7584161873) (lf 1004396186398179364) (lf 7584161873) (lf 7584161873))) (node (node (lf 14698373275) (lf 878297594512916496) (lf 7674737337554715590692) (lf 14698373275)) (node (lf 103916399583387) (lf 7084306412609045069848) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 9298086860234290741312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 1004423675128807474) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221601413) (lf 8658067577) (lf 5460866824533992112136) (lf 13221601413)) (node (lf 1351717) (lf 1008901984982138926) (lf 8560226102284798001212) (lf 1351717)) (node (lf 1663051) (lf 9150422815860589019164) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 9150548947436481200212) (lf 1925283) (lf 1925283))) (node (node (lf 702640716170477700) (lf 3391789) (lf 8560054939110678544396) (lf 702640716170477700)) (node (lf 892965) (lf 1080977173353726030) (lf 892965) (lf 892965)) (node (lf 62127843418129) (lf 117659019165736) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255266859) (lf 860290892316508172) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537345173) (lf 3318163) (lf 9002893894868871446548) (lf 10537345173)) (node (lf 12013838485) (lf 864770298393133072) (lf 12013838485) (lf 12013838485)) (node (lf 1098999269653364932) (lf 837769591349788726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255348851) (lf 1044940127917113380) (lf 8255348851) (lf 8255348851))) (node (node (lf 121506572230797) (lf 1134996725959720976) (lf 9003074047650059616292) (lf 121506572230797)) (node (lf 68723570860061) (lf 100065759117336) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767885) (lf 14630469708) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712114409) (lf 1044957721713770556) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11208351879) (lf 17249018049) (lf 6936723444023752441864) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 954870335869190202) (lf 8707800059272789360708) (lf 8486322024707362447522)) (node (lf 44535388921925) (lf 927827290380402716) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906709733) (lf 9298276025712291807322) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706439) (lf 3350935) (lf 7748515293456293724172) (lf 13892706439)) (node (lf 1071961176664260774) (lf 1135026965952036954) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026200147) (lf 9150548923247225389096) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727060930637) (lf 1062926485121916940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429642899) (lf 3309929) (lf 6936741473815424745508) (lf 14429642899)) (node (lf 11437512784544503578646) (lf 136349106503696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 9150449853951027707962) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 1004417077253636134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270363) (lf 927848735823216664) (lf 8560226090190170095654) (lf 270363)) (node (lf 1564735) (lf 954846689524023320) (lf 1564735) (lf 1564735)) (node (lf 123709890928797) (lf 123159664394326) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335429) (lf 141304224653501) (lf 1044957722653294666) (lf 1335429)) (node (lf 2214830105) (lf 963877533110681628) (lf 8707854088174666743850) (lf 2214830105)) (node (lf 1630403) (lf 9150548914451132366872) (lf 1630403) (lf 1630403)) (node (lf 8657838173) (lf 963886874261880908) (lf 8657838173) (lf 8657838173))) (node (node (lf 756683911430455428) (lf 3326221) (lf 7231790286609372577804) (lf 756683911430455428)) (node (lf 128104447402121) (lf 13826023502) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 95668786282536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 860285394489851912) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3195211) (lf 9003074034455920082956) (lf 1204243)) (node (lf 4362412049) (lf 7822122127965194256400) (lf 4362412049) (lf 4362412049)) (node (lf 7852433491) (lf 8043645202929371578414) (lf 7852433491) (lf 7852433491)) (node (lf 16175194287) (lf 1004418175557320724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378251) (lf 3359103) (lf 8560136017098110894116) (lf 1946378251)) (node (lf 1384601) (lf 7084252369413516525592) (lf 1384601) (lf 1384601)) (node (lf 67626206978123) (lf 131954281152576) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114389) (lf 1062972119015325738) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 1098993770618060882) (lf 1409392645)) (node (lf 12953329809) (lf 1080956280485314600) (lf 8560172059089269456956) (lf 12953329809)) (node (lf 47834057990151) (lf 9297915703657241051164) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 1135030259721961548) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3490079) (lf 6272640659568023879692) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 116561319460940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 864783492532666408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803241) (lf 1098983321566609416) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7748434236364146507923) (lf 3227987) (lf 8707628896098669903892) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 95667175669776) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 8265096203806836424750) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192074449) (lf 1004406082002976804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 33537051025421) (lf 10939924496) (lf 7748542328248197529636) (lf 33537051025421)) (node (lf 138001260044443) (lf 7895963151853741735960) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 8855392024062220468288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 1062972119552196658) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7231862348606289805445) (lf 8658034801) (lf 8707493781512778776584) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 1116999921649516590) (lf 9002956967253887303740) (lf 1026913085091496068)) (node (lf 58829979639883) (lf 7600923335263932383260) (lf 58829979639883) (lf 58829979639883)) (node (lf 8929278100447367282850) (lf 8855446078252865290324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 85771370446980) (lf 3162419) (lf 7231970430594467725324) (lf 85771370446980)) (node (lf 4093943821) (lf 1008922877850550356) (lf 4093943821) (lf 4093943821)) (node (lf 132506252353743) (lf 138549740404776) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906726091) (lf 891817738975625228) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312389) (lf 3473761) (lf 8117513229723985657876) (lf 10537312389)) (node (lf 2007229) (lf 8043645186436697161744) (lf 2007229) (lf 2007229)) (node (lf 9003002017000365523092) (lf 8855301946572114755638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332435) (lf 1062939679261450276) (lf 8255332435) (lf 8255332435))) (node (node (lf 121506840682637) (lf 756688302966595608) (lf 8117333095634495160358) (lf 121506840682637)) (node (lf 8389107741) (lf 8265006119719660945432) (lf 8389107741) (lf 8389107741)) (node (lf 53332555702301) (lf 16912449612) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615723) (lf 1062972120223285308) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13356032135) (lf 9482761497348356702400) (lf 7231889363602151653384) (lf 13356032135)) (node (lf 1384489) (lf 1080966176089964602) (lf 8707908145663846449220) (lf 1384489)) (node (lf 51132458688581) (lf 1008892084881031196) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443613413) (lf 122604673818632) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 3473729) (lf 9002893890470824935436) (lf 44531361882121)) (node (lf 385065) (lf 1135030264486920288) (lf 385065) (lf 385065)) (node (lf 102158438002440724053245970) (lf 9298167911833444024360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630988) (lf 860277698713649172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 7674611236765148987428) (lf 7896026202252887867526)) (node (lf 16577388723) (lf 1080943082922934288) (lf 16577388723) (lf 16577388723)) (node (lf 9076798001593970114710) (lf 1116994970222952506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867109) (lf 1062954526560845862) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1319067) (lf 981891931351760920) (lf 8560090984400371990570) (lf 1319067)) (node (lf 516143) (lf 1080947480969445400) (lf 516143) (lf 516143)) (node (lf 1008927827197329564) (lf 131956025983066) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732084829) (lf 909835989198389318) (lf 68727732084829) (lf 68727732084829)))))) (node (node (node (node (node (lf 286725) (lf 114852675792889672658419804) (lf 990900782491205702) (lf 286725)) (node (lf 1269911) (lf 756694358065217564) (lf 7674692304856976687146) (lf 1269911)) (node (lf 1581121) (lf 8855364980474223640600) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 138553498501216) (lf 1826911) (lf 1826911))) (node (node (lf 9740061023700435124228) (lf 3227907) (lf 7231970428395444469768) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 105564055633984) (lf 8707800062571324244042) (lf 7046766631)) (node (lf 59928551710733) (lf 8043735265026314502172) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 108864469721158) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3195205) (lf 8117477196528920117260) (lf 114908697059465)) (node (lf 3154452497) (lf 6198790635077291409424) (lf 3154452497) (lf 3154452497)) (node (lf 133605361361107) (lf 8264961095818015064110) (lf 133605361361107) (lf 133605361361107)) (node (lf 131957302051044) (lf 1004400583371014164) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1677893641) (lf 3277173) (lf 6936777502612443775012) (lf 1677893641)) (node (lf 1581239) (lf 8265096187314162008080) (lf 1581239) (lf 1581239)) (node (lf 6510272537) (lf 9298140900131284402234) (lf 6510272537) (lf 6510272537)) (node (lf 13724918087124272316500) (lf 1004406082405629994) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1597575) (lf 9445872513900345131228) (lf 1004418179583852624) (lf 1597575)) (node (lf 4362346521) (lf 1080971123422527516) (lf 7748479285549995622450) (lf 4362346521)) (node (lf 11953868503918561476612) (lf 8855446045267516456984) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214564942032) (lf 1135023662652096588) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3326229) (lf 6567779557548658819084) (lf 1006739467)) (node (lf 1044928033423917192) (lf 15033720928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028331806791) (lf 7084369471799921393704) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528037642281) (lf 1004410478170505224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570453523) (lf 3490125) (lf 7674584206371291693076) (lf 5570453523)) (node (lf 1466419) (lf 7084306408210998558736) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 113261375242286) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040714415) (lf 1062954525352886292) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537361547) (lf 3539327) (lf 7674728330355460833316) (lf 10537361547)) (node (lf 16711688345) (lf 8264843990133075312664) (lf 16711688345) (lf 16711688345)) (node (lf 104576584825608357357961242) (lf 981890277923455040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 1004410480989077554) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 1099000919389798492) (lf 4630814725)) (node (lf 319523) (lf 11678277678) (lf 8560181066288524214332) (lf 319523)) (node (lf 98531217821735768159698950) (lf 7600842270470639566876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 8265105228598277226574) (lf 1876131) (lf 1876131))) (node (node (lf 1946296333) (lf 3309861) (lf 6936741460621285212172) (lf 1946296333)) (node (lf 4093992997) (lf 131954482479180) (lf 4093992997) (lf 4093992997)) (node (lf 62127843434573) (lf 8265006128515753967656) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117024664621465768) (lf 1004392886252634124) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 83418980732527781374738436) (lf 3293529) (lf 7748479269057321205780) (lf 83418980732527781374738436)) (node (lf 1548467) (lf 8855220860888101011472) (lf 1548467) (lf 1548467)) (node (lf 134704470319301) (lf 8265123225404600696878) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 909832139095752740) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85837127537679366701088780) (lf 1008895936393117712) (lf 8707800041680603316260) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 7084333434206809341976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 8855446067257749012544) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 891816085010505788) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764852231) (lf 8657838145) (lf 6936714436824497684488) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 1080971125167358006) (lf 9003074060844199149628) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 116558702215196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258149) (lf 9150566962934502342742) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3473719) (lf 8117414146134136815628) (lf 5301985295)) (node (lf 1433647) (lf 1080981571400237142) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 1116985074618302504) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846250155) (lf 945860934504169484) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838675991) (lf 3195235) (lf 6936723459416915230756) (lf 5838675991)) (node (lf 16443220133) (lf 9664299024) (lf 16443220133) (lf 16443220133)) (node (lf 5839151127) (lf 963870381587398710) (lf 5839151127) (lf 5839151127)) (node (lf 16443662547) (lf 1004396186532397094) (lf 16443662547) (lf 16443662547))) (node (node (lf 121508719730829) (lf 878301993096364056) (lf 7305757421183091310630) (lf 121508719730829)) (node (lf 16980091067) (lf 117657945423896) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 117661971955796) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 1004417079266902084) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 286727) (lf 114852675792886373586534460) (lf 1062958376529264710) (lf 286727)) (node (lf 1237135) (lf 878301993364799516) (lf 8560172049193664806954) (lf 1237135)) (node (lf 1153027620231151776) (lf 8043735262827291246616) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778319) (lf 954876376337989708) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3326211) (lf 9002857859474782650376) (lf 84122371432583)) (node (lf 57727112224777) (lf 1008911880586788928) (lf 9003074072938827055186) (lf 57727112224777)) (node (lf 59929625501773) (lf 8265105201110486532124) (lf 59929625501773) (lf 59929625501773)) (node (lf 7047274535) (lf 1004379691844468744) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817673) (lf 3342661) (lf 8707800028486463782924) (lf 114909770817673)) (node (lf 7583686673) (lf 7895891089861657165840) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 8264979110216524578862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 1004410478975811604) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 3187075) (lf 8707664933691781955620) (lf 10268893321)) (node (lf 12953510057) (lf 9150548910053085855760) (lf 12953510057) (lf 12953510057)) (node (lf 8120868889) (lf 9298276008120105762874) (lf 8120868889) (lf 8120868889)) (node (lf 139104664576213) (lf 1004411579963850794) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 1007735) (lf 1099000918584492112) (lf 1597587)) (node (lf 10805813401) (lf 878301994170105896) (lf 9002893911361545863218) (lf 10805813401)) (node (lf 125358554259650) (lf 9298239960631389061144) (lf 125358554259650) (lf 125358554259650)) (node (lf 843877) (lf 1135024762163740748) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3391773) (lf 7453223273088327909388) (lf 5033517067)) (node (lf 7181131819) (lf 16643981347) (lf 7181131819) (lf 7181131819)) (node (lf 100949364644900102929465358) (lf 9150404808059149271080) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860044840) (lf 1004418174752014344) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 12013707411) (lf 3490127) (lf 8707601874500905631764) (lf 12013707411)) (node (lf 63225878437907) (lf 7895963147455695224848) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852499029) (lf 123156980039726) (lf 7852499029) (lf 7852499029)) (node (lf 7584194665) (lf 860278799299035172) (lf 7584194665) (lf 7584194665))) (node (node (lf 14698111123) (lf 756694357259911184) (lf 8707745998485074772004) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 6420223625954293252120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 7822347334334842257472) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986667575) (lf 1004417078058942514) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 1958079) (lf 1099005867393450088) (lf 13221568645)) (node (lf 1368227) (lf 954858784151855150) (lf 8117477222917199183932) (lf 1368227)) (node (lf 1035941177349128326) (lf 7084387479601361141788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892515) (lf 9298276019115222040654) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3227943) (lf 7674611223571009454092) (lf 81000833945388945089052676)) (node (lf 7315218445) (lf 1008919577168183374) (lf 7315218445) (lf 7315218445)) (node (lf 62127843434513) (lf 11274911784) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315742763) (lf 1004396184787566604) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981046451145187332) (lf 3473755) (lf 7748515297854340235284) (lf 10182981046451145187332)) (node (lf 12685041829) (lf 819734302119346192) (lf 12685041829) (lf 12685041829)) (node (lf 121510330671253) (lf 9298167915131978907694) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804368) (lf 1004418176631062564) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663781805736230924) (lf 1080943082922860560) (lf 8707854084876131860516) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 8264925054926368129048) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 9298239982621621616704) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554793) (lf 1004418178241675324) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134560903) (lf 17249050817) (lf 8707601867903835865096) (lf 10134560903)) (node (lf 127005338443943) (lf 102265520750650) (lf 7748542345840383574084) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 131951865233436) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852564549) (lf 8855446081551400173658) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3391803) (lf 7305793435686459179020) (lf 13892722831)) (node (lf 131403384971407) (lf 1008926176385433690) (lf 131403384971407) (lf 131403384971407)) (node (lf 131956429430928) (lf 9150539916047970631720) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727060930667) (lf 1044957718492545036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12282175639) (lf 3178857) (lf 8560036937906308562980) (lf 12282175639)) (node (lf 1499191) (lf 119856431841296) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7822284280641524072506) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315731) (lf 1004410480183771174) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414157133615939724) (lf 13087473688) (lf 9002857875967457067046) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 136349643374616) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733455517) (lf 136353669906516) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))))) (node (node (node (node (lf 1106053) (lf 139105067049149) (lf 1004417079669555274) (lf 1106053)) (node (lf 1826959) (lf 13087506460) (lf 8707773023381373927466) (lf 1826959)) (node (lf 614467) (lf 9298113859841822457880) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1080977167783411788) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3260681) (lf 6051198665889813790732) (lf 92919001391241)) (node (lf 128104447402149) (lf 1116998271643877440) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458639373) (lf 9150593952646429409308) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257863) (lf 1004392885984198664) (lf 15638257863) (lf 15638257863))) (node (node (lf 936836693155233932) (lf 3293511) (lf 9003001976861882023948) (lf 936836693155233932)) (node (lf 532497) (lf 6198808649475800924176) (lf 532497) (lf 532497)) (node (lf 1744981) (lf 7600923345159537033262) (lf 1744981) (lf 1744981)) (node (lf 16175194347) (lf 1004413777510744084) (lf 16175194347) (lf 16175194347))) (node (node (lf 720660063086346376) (lf 3416479) (lf 7674692301558441803812) (lf 720660063086346376)) (node (lf 1581225) (lf 9150666003643397701648) (lf 1581225) (lf 1581225)) (node (lf 1549304248956256280) (lf 117660629778496) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139104933028053) (lf 1004423674591936554) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 1062964973599031378) (lf 1409359877)) (node (lf 10805780625) (lf 963877533915988008) (lf 7674728343549600366652) (lf 10805780625)) (node (lf 1026937276495052932) (lf 8264898035527627112476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 1135026961187029068) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3359007) (lf 8560027917512914272268) (lf 13624254603)) (node (lf 1053944579064422562) (lf 16913031292) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405666967751) (lf 8855274917277769089064) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803301) (lf 1044957718224109576) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013756563) (lf 3342673) (lf 7231889370199221420052) (lf 12013756563)) (node (lf 12550856883) (lf 9297915697060171284496) (lf 12550856883) (lf 12550856883)) (node (lf 7852433429) (lf 1008901980485681198) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991999184976) (lf 860285396368900132) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8043618171440365453450) (lf 837759150552727568) (lf 7748524313849688014884) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 92369177608216) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 7896161332227578953792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130743) (lf 1044940128856637490) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074183301) (lf 8658067569) (lf 6051162634893771505672) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 1008901980485607470) (lf 8707800054874742849596) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 9297996768450533867548) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 8265123246295321624660) (lf 1990851) (lf 1990851))) (node (node (lf 702640716170477700) (lf 3457325) (lf 8707628891700623392780) (lf 702640716170477700)) (node (lf 499725) (lf 1117005970372755534) (lf 499725) (lf 499725)) (node (lf 62128917192721) (lf 123156577386536) (lf 62128917192721) (lf 62128917192721)) (node (lf 7181262891) (lf 1004406080392364044) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108525703317) (lf 3375457) (lf 7748542319452104507412) (lf 117108525703317)) (node (lf 16443138197) (lf 7600923328666862616592) (lf 16443138197) (lf 16443138197)) (node (lf 990909030104334484) (lf 7822257256844736544822) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852679251) (lf 1044957720103157796) (lf 7852679251) (lf 7852679251))) (node (node (lf 121508719730843) (lf 1135014318145765392) (lf 6567806593440074252326) (lf 121508719730843)) (node (lf 4362575901) (lf 7822257240352062128152) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057749) (lf 15033172044) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018089) (lf 1062952873400721468) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13355835527) (lf 17248952545) (lf 8560036922513145774088) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 963877535123947578) (lf 8707809066472044118084) (lf 8486285992611741450374)) (node (lf 51132727140427) (lf 954848888547278876) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443580645) (lf 9150666047623862812768) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892968591) (lf 3375425) (lf 8117450174931155845132) (lf 13892968591)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 8265123222106065813544) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389533805) (lf 1062972117002059788) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282159239) (lf 3342697) (lf 7231889378995314442276) (lf 12282159239)) (node (lf 11437512784544503480342) (lf 138548129792016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999917328870719638) (lf 9298023806540972556346) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 1004418176765280294) (lf 2007157) (lf 2007157))) (node (node (lf 221207) (lf 954870333587488792) (lf 8707800042780114944038) (lf 221207)) (node (lf 532543) (lf 963853888912982040) (lf 532543) (lf 532543)) (node (lf 139103322218653) (lf 131955757547606) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 1062972120760156228) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1597573) (lf 139104664527069) (lf 1062960575552520266) (lf 1597573)) (node (lf 2214830097) (lf 981891931620196380) (lf 9003001993354556440618) (lf 2214830097)) (node (lf 1663171) (lf 8265123213309972791320) (lf 1663171) (lf 1663171)) (node (lf 6510321697) (lf 981901273039798348) (lf 6510321697) (lf 6510321697))) (node (node (lf 756688309476966532) (lf 3391763) (lf 8559955859918876213260) (lf 756688309476966532)) (node (lf 11342749833) (lf 14228676692) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114897932) (lf 7822203205952626606120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 1004400582565707784) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 3244363) (lf 6272631656766815633428) (lf 3422724115)) (node (lf 7583834153) (lf 8855139796094808195088) (lf 7583834153) (lf 7583834153)) (node (lf 5704933397) (lf 8265006131814288850990) (lf 5704933397) (lf 5704933397)) (node (lf 16040943823) (lf 990896931314827284) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959660571) (lf 3383707) (lf 8707709969688055742500) (lf 3959660571)) (node (lf 2039977) (lf 702645109854011416) (lf 2039977) (lf 2039977)) (node (lf 51133398212635) (lf 136352327729216) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664461525) (lf 1098983323848310826) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 1099000918718709842) (lf 2483134469)) (node (lf 15100813457) (lf 1080971124227833896) (lf 8707746011679214305340) (lf 15100813457)) (node (lf 56630151012359) (lf 6862972507520915324956) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892581) (lf 1117024657037197388) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3522847) (lf 6936723446222775697420) (lf 13624500363)) (node (lf 352293) (lf 117653516156963) (lf 352293) (lf 352293)) (node (lf 8781650092566125265038) (lf 7600923341861002149928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621465828) (lf 1099000913752653832) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3277139) (lf 7231925398996240449556) (lf 1220629)) (node (lf 102816619585683) (lf 783705505100316688) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 8855392014166615818286) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 882810541331480612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537050976269) (lf 13087408144) (lf 8117477209723059650596) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 8264898033328603856920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 9150539929242110165056) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1098983324385181746) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 8658034785) (lf 6051198663690790535176) (lf 1105927)) (node (lf 1368103) (lf 1135014320159031342) (lf 8560280145480326545468) (lf 1368103)) (node (lf 50033081278475) (lf 8265006121918684200988) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876069) (lf 9150593983432754987092) (lf 1876069) (lf 1876069))) (node (node (lf 85771571798148) (lf 3309875) (lf 7305757406889440149516) (lf 85771571798148)) (node (lf 7315365925) (lf 1117009268907638868) (lf 7315365925) (lf 7315365925)) (node (lf 123709085573265) (lf 927833887450169384) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906726059) (lf 1004411577950584844) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295474325) (lf 3490145) (lf 8707809040083765051412) (lf 14295474325)) (node (lf 1351829) (lf 8265006115321614434320) (lf 1351829) (lf 1351829)) (node (lf 1098999269653250196) (lf 117659958689846) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8255332403) (lf 1062972118612672548) (lf 8255332403) (lf 8255332403))) (node (node (lf 121508719763613) (lf 756688304778575896) (lf 8707628905994274553894) (lf 121508719763613)) (node (lf 12953559227) (lf 8855301930079440338968) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057693) (lf 117661569302606) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1099000917242314812) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7453250292487068925960) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 1080971125435793466) (lf 9003074065242245660740) (lf 2751782949)) (node (lf 59928551710789) (lf 1080949679992700956) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 122605479125012) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957261) (lf 3506497) (lf 7453376395475658784780) (lf 5435957261)) (node (lf 532527) (lf 1117024659922944112) (lf 532527) (lf 532527)) (node (lf 102158438020455122562727954) (lf 9150666016837537234984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104396091627) (lf 1004392886789505044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253401) (lf 3457393) (lf 8117333094534983532580) (lf 1253401)) (node (lf 12282290327) (lf 1116971880478769168) (lf 12282290327) (lf 12282290327)) (node (lf 6510272597) (lf 1135009369000869946) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867093) (lf 1062972118746890278) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319063) (lf 1008913529116033048) (lf 8707664936990316838954) (lf 1319063)) (node (lf 1581247) (lf 1116976278525280280) (lf 1581247) (lf 1581247)) (node (lf 9298167940976811344028) (lf 136354072559706) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732084797) (lf 1004413780866187334) (lf 68727732084797) (lf 68727732084797)))))))
set_option maxRecDepth 524288 in
private def p39484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103a9e1c239081d4f064528988a77f19fc21b53bd8dfe1c0432e52df83664b7a9ddc85105e208629dcc07d0d46114a9dbc0f301e200c2215c41308554ed600f864501bd4ece2f98628a7630c4c18a8b60a75f147429b8533229d4eb63f585f1105514462108510a757101407692e0a753093402693890c7e037a9d3c24d0d324cc400b8278a74b06cc0748218a74719d436253a18446258c0e488b5920622d29cfc7ed0781472e8e591a9224614948d54435809e10d29cec6990d894e6e2c7858b0b02306a9ccc7190e2e19729abc6990d8149e63439356a2ab455428f92789aeb104c022814b26b210aa288c7730a21318e210841b0ab531566ba8c63079631529cbcf2d207e14a47fd4511827614429cac41f0dd219729c9c64d004e09e21e1c40107854e460268071013108ee11d8628a71f016c21b538da70a4e229c5c34500620ac40d883c4a71301c413c53878c26185428653858d421a74428433384960cca6bac3d107ae35d29c1c7ed0785472e8e591290a4244aa8e5c53b0a52472a9c0c4210a214dfe34680630d5a02249bec9751133255444c537b849e1a6413a43c588020f129bcc1a903dd4dde37480bf05750be620282f8a6eb4dcc86382c521d54dce16c82c121ad4aae16b92aaa6e31994356536f8e4a1c8432e45958ac61652213c413084d4dae9b5936f1ba6032c5b6536f8b1231c40668ddaa6d72f840658b0ca20f16242c38e04a1ef441c9b590f708fe44529b5d10726d611f487d536d8cca10aa9b5c483220f4424883849521e139067198e410b8a38e29b4d079050e42529b3c85710114d960b88578a6c71214240927aa6c301049ae535f83fa081c0cb535d8cd610b2486c955121922964aa88a4a6b7104c24b81c125ea4c5c9acc90f114f23d4453535780b6037a3fcc6490c961fe2881c6a322054d5633a86990fcd4d4e437882ca6a321ec120840ea69f03b408b534d87de4d2e437840ea693216c2045347847a103a9a2c413091619ac21453438cf619d48d753418fce21a4428533f883a185c30a845284bb08fc12e462d90f618b299ec7d10fae214299dc1870a6e052a46ec98f11b9046e37b86f91c79045608d820102290c26184831f167518b630882410c594ce609d851486eb0fec1ba5337807610a499ac0852667225448353318cf6037a997c03b08514cb633d932b80a6037a994c0b708d94ade0d581a708d949d630a8177115f00c40d282188fd3265c45747e78fd21f9c32e526d847a0976076811881bf093412e40db81b6006406f4277849e09da887c0b708dd440e12792b6a1e7440c93a90f324d9440e881848108fe443a881d2870932440a993c1a10b5143ce243847f21e512f630b80f709794c9605b8470a6471fbc28385b8a64323fc4afc96112bd04ae028812b00614c7e3f281a3075d4c7620087f50e2e214298dc6110bea18a298cc61308021fdc428443380b210ca0f9c0ed047a04420f8c1f103fa07ca98bc53f023e053212bc66704ad4c56348806b08894c4e0d68030a623021c461889593222252987c71d0e994c3612288c104ad4c2e2788554a6131fb44285307848a095a982c88112094c0e4128172a603191431f844e9147200429e87889117242c44588a302994bfe06a81d103b2086297ec06f00da005c97c83b504314bee08580d892f3262c4bc52f983b6042406a52f790061e2248dc91b131e24120c8c02d003210ca0c6c191031a086297ac66f008a14fc21652f38e7e1ce442852f18a5604840a652ef8f8205ec2bc52ed829a4bae46292e992f6228a3e7c7cf0fa62142973c05508654b9638d874ca5c71b7c32e802d05754b8638e82f8a5bf1fac2dc505da5be0b54169905ca5bf415c16d906e814702d406a40a18146005c05052dd8c2218b296dc47900114b6620f92d88ea31a6414d837f00f209e23a5c74b10721d4296cc6e9017e11ba096c7f5078104ae096812b04314b5e33c867f23a1249646e898f1305232e49288caa5ab106c33f8432897b1c9c25e52d3880a0bda963c6170e4e1302004c00900064b1a469c6170979224644888d2922f255448b4911931e246a440c8811221001e00380010d1e099a968c911124b263c4b748b19162260449252c388364b0a48ec91312394b3e0b88218927f222c49f52cd801200044b8c68d088522164428970a5971ab431b87809227221448952c988361a1c21952c78d9a118a962c7cb0d5923364c888cca5871a0c2a98436a583106c33c843285e7101417952bf883610ca384c709215619e485b52bd931e232a386c68f0d591c2633d868721f105de0ba8179006105ce38686410e1105b60bb8173006105ae0b6816b0061103e1ff840ea5771fac0d585b8a5731d3433a874ea56f01f413c52b587c208cc20752b391da267c4c952b18122025401852af85aa0b4c15f90d6a55b475416d90baa5570b6c161920a983b16342c5857f18394aa65ff8e3b0b0e38b2953c1a7035611c2952d2a521d6125c93052a58932125487352a3849e192c1a0827aa54320f441a81a907854a7e398873524c54a7694f929d1bae135c5b3529f9bb2380c2698b72a53b13442638de0a53720f441d929980ea01e410c529780aa10da8aec51b0a5a457282fc4130a6a109a82ad29720aa00d401c9096a0ab4a5c82f803f20a94a5e01b803d0086415a94ac22d0811) (ReplayFast.packedGroup 6 0x50fe22b943d8e2a12baa1dc7f107861db63b68850a87308cca1bc879081d50d63569433910a230aa18c83905f150be3f585e9105950b60cf83cd039550ae2ef88590c1150a643793c2a84f21041e25425833e508e3f083b0a8431b7c15b50cf85a6433a967c615259d507e43c874ea83b261c47c541b80aa10c2a0cc2f305f21c8415d54179192243aa0ac7e508ae16a2a01c7f70b79266e2de85bb0a021812491c097116b08dc088446780a2035a1a1c7f1035a0d0c1e3443f8dea215c2f281a10fbe115c40594030b5107e6405819d916a266a0cdc8590446177c3048959130e248c3f489571252033437d9411093e072c0e7849d101e20c43ee87df0fb607e40cd819d0a7e1e1c4c18911117e21fc233843f0961504e0388276a82321642ed86fb27774eec304540f8d3209daa06c67f085d502e11a85f70c55502611a92dca80f06ac2dd54058d461142a01c8f513315006410855ea7ff08bc0ab81eaa7fb06d43fb85baa7f703b496953f98bee4fa29fbc8d711f94fd607693e4a6434c8430453f3833e072a9f8c0b701b94fbe45981caa7db21fc48253eb847e4b729f4c2350c514f9e9d2809ca7cb1c7496953e38e4e4b4a9f0c69927114f7e49f890aa7bb1f7c2d353bb9016261c4ac53b3898618229d8c90d11754e96036806f04314e3644688baa71719d4360537383f625aa9b6c71b097d4d8e06a802101314d8633793cca6bb1f7c4b8535b808a4f329aac71d05e94d264798962a677261c407533784a64e2a997c66f26194c9e20293baa5ff014497f52fd80424bf2965c66325950bde12782f6a62f093c9c652f988264cda8aad3af22a94b8e16b9372a52b00dc99d505f84a24b8a451c6691145269e33892f6934b18449d949a386224ec24d0c6132749267e2439362933b12649b0499780764db2184c32106112656127935487ef0fdc9a4499188264d724c7c413265d262e022935a930321e43a649718c164c9a4b0c41512e1095e122825692ab012497c4621808a4c5a233c41708cd18263048620888310542204445882a11121bbc3fb06ed09a6123826884cf091c1334463882e118a19ac24b06690cc6125833092a30fdc94a440987ee1022214c4130851240e022905e884b104c212442d882610b227ec41909f9110e20a8442888f105422344fb883213ea2d2c60b0b4916a630585a8895f183c25745a38c16168a45bc903116d2406481890091e7240c47948eb920623aa0fdc96103f522ce4b088b2924f2584493492f92c224ba47ac96112a1005647a801491b723d446d48c991ea232244ec8f51139226e47a889a911b2554446494792aa251a4a0c955128125fe4c0897e925b260449648d79302235a094c9970251261e4cb89949297265c4a54923932e248a477c99711dd23564cb88d492cf267c4b3488f933e223a4a4c99f129124a64cf892891db267c47648e1933e23824bdc97b130d25164bd8944926b262c49a491f9316247a46cc98b11b124ce4c88932917f263c45f487f931e21fa49cc98f127120ce4d3883292db2684419496b934a20ca4b4c9a31065259e4ce88328c7b25a431e496592ce18f245fc9650c7922f64b6863c917725ac31e41fb917a07ea45bc8bf03f5227e45d81fa911f22dc0fd4129913e04a200ac88f0029223644680149113222400a4887910e0052441c883002921fe43f8014a77f01642a78436875f0fe41d743b187f20ec22d5c60b0b55169e30585a6895b183c25644b18c1e12c2230c41708c1119620b846489ff106427f515d8a6a45729d4c41b277d4b7e30992dea74f0a549d44297852e4e9a9cfc401273d10d620d8434a7230a549c8423b8c2208ea9c4c24f27114a5e20d9296a71f106c9c753658c2a4d929cac25127294e0e2009382a68719e49a1534f847a4d3a95bc41f256d4ca620f9328a6731dcc99c5325883e4c9297ac41325e94c6e11a931aa60301cc980531f87f24c7a887c41f221d4c5620a93148867106c21952e788364b9a991c61326454b8620292e0825b100409652d78d0e4b5a95dc5f125750bd620282f485f7101417d44c18c2e130215ac25105690ae612882b8856f094415b45b58c2616d2218c41b086110de20d8436885f106c2174473883e11ca236c41f08d911ae20f846a8977185c25d44b98c2e12e225fc617097d0e1620183848a1b108428643c788020f1a1e0c40107810efe20083be84f3093c13c4275849e09d213dc24f04f50aee12882ba8a2b108428a450f8842143a139c24f04e5114620e84508afb18542be457b8c2a15ea2bcc6150af14ad620092b4868b094c1a242bd84a20af2229c41d08a5113e20e844e88971074225444d883a1132237c41f08dd11c620f84708a27108428945758c2a15d22bbc6150aed18a630886288b7b184c2de45b98c2616e22dbc6130b6d16ee30985baa54f107c95346278c22189a315c6110c554ee620e93b8a7271a04995538788424e1a9bbc25126ed196e32d9392a69b08cc9a652ef8c2a4bba960c05525811d461278750a587016496153db80ea09da4c6c9830f0d22ae4ad898d11550bde13982790d3a0bda9ecc2f301e603b404c48b9917207ea9ebc04508554f560a693d3a6b210aa472c98d11c924964928332a7934f243c353d18e3a1d229e7c23702314f363c393cb88564f264868988a78f047c6ba53c58466)) (q (ReplayFast.packedGroup 6 0x32661c38399047a0e6c0cd949101da175405a94df072e52e41ff8bc517822e6c06983eb177205cc20785db0dea49c40d481d517660f4c9304c978ce610aa5ffc71312d91b1e0cf83d50d8d07e61ea81f8833752442c894d5045217541cb82a901862ffc0cd8c9907ba52cc18a8d8c83372ffc71f94910b2253541148619047a03b42ea80b529be0e5ca5c83df070e325c0cd8c99a98e32620cdc859016a030c1ee8d85002e00cc024805300aa09e40b9926d233e48fc34c9263211a130c122867308260a3c0cd8ce69b0b196c11e840f04a203b41ff9271033206b40e580310fd201c44ac93b324d92ffe71f94910b225354114817f047a03b42ea80b529be0e5ca5c83ff01a60fac0b9840f070e20d441d927129c206ac0d481d524da361415d84c30c824caca718bff29cb171471a54e38bb6504416891ce9c7f52442c894d50dee1bec71f46c78d8e50926c6cc991b1a177ca12819f0d8d52ce42c8cb9187633fc2ef86f703f152462ea80b52965516e1ea9490a4e3196c41d88352536086413c945b24e15356a5c839b29a9538632d825100e24e240188649034a0aeca2d8218a9bf0be441c840f07be5062a6ec1770af5536e15d864929b309e4a6bc01701b953562c88e0c825702d4128812aa9a702d406e4e618ba6173473054d18b2216142ba8be68bab0e5c2ea54c182ca1eb41bb54bb85b60b5485b5487a3a20b4c88c411b823639e437d8e3899c738e418a8ce28bab17540f994c110ea21e4076883905f221ec41a8837047a52eca5c840d290d516e12882b128b60f0aa57c5890b1e394aa43c3872712192431f910307320564038809f0032012c02682bb0e0a52bca67857b040e0f0c1a6948729a61f2c7038c6d29a2380aa69ccfb062a39daa68c3dd0dee498aa67cbeb299b441c6fa54bda97a2fbaa38c7df28e1532e0bd857c975b17145d654c58fbe4eeaa43d2ad05aa0b449335337a54a37e42c88be6a54b16142c38beea4e3192415d4c8ba1ee267c9388499251904e62c892a8826b04e409a82188bab530420685d498631f84a084bd7809e027a2eac5d503e603b4a60883905f201c443d8879107620d441b823d29764d3ca5c83ff07320e1c9c491030c92322c5eb88ab254a30c25ebc60117ad322e64581b504320f0c099817d0a0215d2645d377057600a405d89a1290e16f25ebc0ed05f24e2432586492206196c0388c8b01da0ac45eb8219078604cc1a5834d266e013c2af4bd7836a11c45eb52a5835222aa645d37717af130427248ab82be07a22ead4c110f252e49a781f310ea03b441c82f910f620ec41a8853047a52ec04084c307fe17541f58399070e4e9c9c48649191616fc2fd81ab03d2086409f834b02c60f0c4558d7d254a2f5c1e98c2f062a2f125ebc58b17ad4a960b992a526f230bca61c6f918014de637d86f717f94a9687582d3233d35f66168315178522ae11486091156062a5ffce3f1afa2ffc72186f70fc20f4c11493ba991707bc9bc8c31834e0aea2eac1f328c6530443c94b902e621d443d80ed29761814645937707be0e64a6194c50baa4a9461894c98b1a37ba618cbab07ba30c2a61c591297b162c5f252a5a54a48ea645c1f328c6530443d887910ea52e464594b9298221ec302887902e60e64a5e4c8b8c0a05cca618e3f062a339a2eac5db0bba175464554c1847a03b40f994bb081e0f7c1cc838729820be403893890c920aec00c809ea98b38942c68bfea98743dca6194c5298f0c5461d54c5819a43daa61c0cd193152f62c894bd21ee530c18a80cd1751530e0668b9aa98303b41769419297f0064010809ea97b162c5fa54bba5a60bcc3928397070e4e22a59c0ed10f2513c97083df0576192432086df296552e61f6934aa96f0e1c17b94b5802e008406e54b3a7a20a6c36254b18d721d2aa57c1a907ca07a2a56c40103520862a55c5eb0c5552a60d483c4a94f20d43f887f525721972a52c157032d518615c871f28c12dfe5bf8e76a9471c9c07b84bea90305a4a4054a1816a527e36f82b8a8eb0ae405c80b5022d393626284d316d11b263648b7f9c7e131472646c989a2376a26ac4d5172a2e5c2688b7e89ab135426984d71c7d135673b84d51c751b1ea3a81ca82b31b1c31f86c882a305440ac8030a93b012406a549b8a0215e2134c06104d152163939484a93321ec31454978dce0aeaa4ac7df1015524ea3a81c8a9231bd40fc4c97a922325c2f28e3aa923177c2ed8c8092bb24b44ae548f91da4c7aa46c17b0af5522e4758832a77721649dd5489a76e0be22dbc421083e16daa43c50102f9521607b82f8a90706a40f654818f5e0dd2a3fc4bd26ee4f8aa3ec9570c1124c645b8930a8f706bc10c547990f618aa6c2c7e10fbe3612a3bc19d039551d645988f083f3067c3f081f9039551ce3328428a8e306842d3546f910a25929f1c0f727c551b64428906a8d701549d4543b880250eaa34d3a50061519e9d28098a8cb082408c5463809e10c2a30c6e911a5517e34f8450a8bb1fa40e5545b826600c2a2cc94b12b1515ea0b842aa81721b4a05545590ee4b72a29c61502e208dc10c545184e20cfc018544f90f24d1a9fcc86d27f151360d281a72561512e0699274a847067ca115449834a069c0185447835a0862a22c1710af5508e1ea9422a69708f49a55443929624aaa20c7b910a1) (q (ReplayFast.packedGroup 6 0x3a52a7bc60f01ce07ea44bc11f0112225c974814aa9e70ad47c1509587523ec63ce87d89f23061c044488d823e4252062d4f10802100c20280170032006c0198059009e016c02a827304f609f4324864b0d161a6415e8345111a03147c682c91e853bb646388a5030e052a062c401080a0af40628efd05923c0a062c401080a0af40628e9505923a6a770c7592965031620a840108060d1420282bd00c603142388ee1090a02ac776824500c610542008403068a3e44440887f088a048408f85610a2a3ec2776c211107a080c4258f551ea215343ec8f61032e2fba062c517042220f4101884b29e6065c3ec8eed018a3d545f78f609ddb20f442587d91f6e3efc5f7c1870f962fba062c245023e031412b93070ce24132062c8c1118e21fc45280c5029922362008405057a3bb476e8e8d1d8a2234031846f04ae1284460888112c153d63b088be9f23224c06580869dc33e441648f46911b3bb47608edd1da23b847468ec51d9a1054125811f00c602bc12b888d118d39367268de109922dc2a79c8450416151c2a685b8a9e3100c20294ef8d4601f413d54ed88061014235846d0c92008413d54eb8dba4c92a74c291260d539e1469306a9c7243421554e18cf24efaa6fc4b325b1536e2d69324a9b301cc22854d583ce0fcaa63c68319ed530e0f3840107fe208c1f954b38f9614dc3c34f6b8f961e1a7b2c1b90ff60fca797c683296535f67b58f2f1eca3dac79793b326f235f2a2ac05528a952de67b8196a967153494b54918b1213f209dc401080604ec3b98344a8f319e467b4f65857e3d92a2ac675257d50f62708118a767100420292b49efb1a1c21b4f6b86b23dac7be937905823d929bcc401080a50827becf6b05b23df29b6d3c102954bae37482bca56b02d415a52718382053284ac14b25d6095a764c68d00c6111271fc14b25d64c1a6c6c68d26e136263b0812709f936164bd88c49afb3df41708ec899ef013c95f4ce38eb21e1a64cc403080a01c41394c2f89c24db2610c3f90fc2259a5ffc8e111ed2f66128824f05e91dc643886bd0e911db63b8876c97631f844054ba990ee08fc271862a94771e3c3cf936e947308fc271945493bf039ca1e49dd92be23d430481f50b5123be07480eb0061069e43993e8834b069c0d288bd8126023c01843af833e1f841d74857848251e23eec8590b8a18223edc4e925b905a63d7816906ed175617c941910724ad20cdc3dd055650920ccc23d07fe03b42ea819925a60bcc41c840f07d60e5ca5b41998332066c1cd949129721f7408d4199873206640cd839b29220e5c3ee87db19f11f7611e80ed0baa02d4a6f839717511f6ea5c85d5047a0e6ca48819b033203b405a94df04be0e5c15480c307fe39dc73c8c27070e35a4a6088e311aa1f6c1ef840f107630bc0b987dd07ba277464a47dd85ca0a3493147db816a0aa406182bb1b122ffc1e9828d05c9127e8cf828b211906661cc823d01da175405a94df072e0e1c0cc8bd926a106660cd83970736066418a8cfa833308f407685d5016a537c1cb88bd1762215c1c3819b0736524412f80c329720ffc4ef840f1076308451c8a3b1956530447488e31166249c4778987193249b426181731afa30bc6c282790c7e1a2c995819924e200cc0698ce3186e17941ee880b093e203c8cf92630fb61f7433288bf265d06660cc81a9036a30dc67b821d07ba174c0e54d859076005c03c94ad01b935f615482bb196a19243f083d304f20ec40cc929a9933196c05a8251009201c49c49271006219240d682ba984308f44ef840f072e03b42ea80b529be0e1c32d839b292209441ff86a717fe0aec610804900e24c4c9384c218baa08f41cd80b5072e03b4a6f9491117a0e1c4ef840f10761a9c5ff82bb185e52e40b98c20985f03b411e8751295a3262610c6a7212a36341af818722c52ffe32486410dbe30824efc23d01da175405a94df072e277a5ecc3eb07be536a5ddc8ef12d92ec60cd85d5016a52e41c38bb105760f7c9a88e069763066c11e839b292203b42ea80b529be0e5ca5c86490c821b7c13c938926564d5c00b80dd07d64d4473d8cfd0d4e363245ec19b047a03b42ea80b529be0e5ca5c88bd18562ea69a889df87d60f7c1c394da93bb034c0d49270917b0c5442b819b047a03b42ea80b529be0bb41cb82a907362f0c5df935107920fac1ef838717364ddc5d99103176213041fc87e1284a1eb45dd88ef0c1e2ffa0cdc23d0736524407685d5016a537c1cb80c32972066c1cc8387175206e41118bd9178a2f044ef89dd10b2177c61781f917660f7c64c83dd1b0a005c019805300aa09e45dc8173247e1a2c268941124c6467c33287db0fba095c46488bc985f1bd45dc4bd987320e6c0cd94b917b230bc37b94c2985f0e641cd9491033652e49bc8c2e97b32ea411181b9070e0e6411e839b0336524407685d5016a537c1cb80c329720c546168c2f10be177c0fc8bd907be32641ee8d850092014c0b98d8d051a467a64cc69929b130869c4932b26ae36325d4c387073208f41cd819b292203b42ea80b529be0e5ca5c8c991842103c1f58ba8984310346108315185d308611e83ff18422ea618a8ba8984320ec41a80b501da034c0b9927129c206ac0d481d5057635f4320932b26ae4de46c686a717b230841e985c524c1363684a828b23a1) (ReplayFast.packedGroup 6 0x14fc9e34459808e1bcc983432f80c60222196c32d2a2a3cfa196c32f29e21bc41968f4329e20b54807432d92c20cb47ad84591d711bce46188851b191166023868d0eb2092c2098063051e51bca7c8881117e10ac21484430a72149c2508459208640dc80f85ad29d90cb64b0868d0eb2092c20984010806101416a8ddb1d2a018c01d86f304fa09cc13a80210c920af479986cf065a22ec7a389171ffa11ba379c68d0496104c5f08f4725d63ccc367950d11751bc619786f11eaa3edc023813b1b4a40cc13e8fbe8de3104ca7886f11e863ea48078245008e04ec6d2900304fa1d5c29393071182231c462890d12f6265c4c887891aca1bcc45f46f19f7604ec6d2827d0de23d6c81b80471f7f149c44bd457260d1bc66d2827d02761a342098401080610143788f4d0eae149c44b827b0c92192c1a28029025e0af477e8f33008a092436793b10855225e20984010806101402f8021004601c41a28e950ca2265c15e89051e66092444b4da58802100c202827304ea008c6d246f1808e09143468413260e4cbc46388c3121a221421584291b1a1aac3bd86f1117d0cbea7884010806101419790491f763efc0118071068a192c3b482751ff2404c75e8f6120a209f401d90229f7f3eeca8e84010806101413d864b068a04bc139827d027653c4a8f8fbf1e86400ca798f10aa3f3d6c81b8f2729e7011c12b852928ad3efe2008403080a09ec3258345025e1a2c139827d027653cc7a68efd0a5201142158fbf120d53ce0239023a046095a7ddd4f1080610147d28fa91e6e3eec02394f304e609f412b827d204553cea7986490802101401082bd05963e0aa79c4010806101413d8021059653caa8ecff91e7e3fd47d282df06a63f0a824cf55209a41247db835305be3f4a197c32f12c1546e05a82bc92c325847aa4ffd8942110a4b0c2d520910cbe1978ffd12c1545616a8ff49ffb0b5475cceb91bb70a6464c4d7b910a1aaa6b2d4f108061014345868d04f601c47544d55918e24342144961909e20f420283ff1e7e3d6c3a4872f12c23d1c23f8dab05fe34e24b0d2eb058a3cca197c24b29e2100420184051aca09f4147827304ea3cfc7a18f611eb6017c01086490c961a2c209803b057a3ccc367832d1e8e11bc25089611102244c4828965131e1d84a8a8f4c865b1b3c209824b0802100c23f80af0852241445f887f065e0cb46aa4d65a9e2376c6b28fe11e86403c023951b1ffa11fc6bd8428aa3753c497582cb1f1935966b28f3f1eb62f84a8d8f4697c300ec346806308fe10a4482890f120e220444d8be0aa3700ec3468063082a092c9758f330d9e54344ba88bb0d5a1d4c3b08f4d2a2a10a4482890f1102226ca8cc4452a2f162404455158806101424a84991ea23b142a185ad016e144c23880232a27192413d550d80761a3403189171132243422280890b0610aa6b2c68d00c600e46b28256a9f300e46bd50238d1a408aa37c0391182095a975c401080a1ba405f82bca047230c7dfc8851d6b1cbc3554ddb880210147fc8f6120a2011c1658f9f1af6263c24c847f1df2408c05b92ea9af754344874d659182231c461888111322f86442844501122abe2c486ac912f1a3420a8aae818b35f4062865f0d0e19e4341867f080a100c31f827504f601c420086410042190c011834500be005c44b8430955f220445f89610dae1b3c250846f203d225e2008405057a09f4a7888971d7a3ae47548eb51d2a3a6c74e86cf082a1a343e582450eb251bc3564897a9e22f8442582110af6145c2008405057a09f46ed8897155e1f2c7b082bf1f3d2abe7aa904905963e6244bc83d10961f6428b8401080637e45578d7b1aca158c7df8f5520663edc01c85491e46061c44b4fbf882a100420282bd0d1a1ab44b7888112c2128423794f91f7e41447cf832b29ff1b3c45f54f98d1a1ab44b9897b29f23d347a38f5b1e6e15242a084831dc23c7aa7cc68d20171ab44bb88c929fd376e8058f431f52404c01c87590f961e1c6c2825697c320f442587d9042215eca898be1201653e48094be1907a080c6e98ddb17c216142a786291bad544e41e884b0fb23af475a94f98f96376a062cd7d0806101406292e7257e005c027827329f23a32a88d5091c5604e45fb550faa122fdc446c5911c55062636b8462818b03146be888d031154364648256aa17006c21b488da9e21004201840508664afc2178017003600cc02d851704e609ec13e864b0d320d145f0900b1e223d0c7d4818711192f8610180810422065c41e856317c2161c0c38dd71e36150431455098ac24aa42c2858917f5541e2cd8c7aa9f7128c5bc41899afa100c20281890d3209ec84ac017257d359e1478256831302046b381889b4b192c1a24d678422080c0cb805929f610da0c4c403018a212c6be94f1042215ec2028bf70312359c21b8e1d002e163c6d282729acf212c6be94f1042215ec5fb90951ace36961cf8e2c9acf100c4258d7d29e208442bd8d6707fe369441e820310c253042c888e11c5623dc4d2931b081238bc1ed8c78818b35f421780c5257d54162c88e649dc3198c7705503823e052aa80c44509fa24fc48a54358cce50d412b54ff8072095aa7ec5871ce153ee1088203172b056c0cb4b8d8b1216445c64b8f971e2c542c38b94a12b20f4201884b07fe4252a7cc29305a6)))) (q (q (ReplayFast.packedGroup 6 0x25062948941121a13fc97a859908fe4c947a3489788b6225c33783491e7d225e22d834d06923d8222dc45b0ce619c47c6445b9b4a0d2c6a0889708b63b9c1a68ef89dcf35041a58da5112e116c760813b1dce011c803900288b7116c062827f0a6a1bca78ad007260d3a46014801b01b1269e01080d888b7011c209813b018a091c20084031e463c6c1a68f2b0a4e1d5c80583450036047401183471e12403c809827d054a4c1c74888c1118e2314030893910fe24344bd84ff085a269c2cc845b1e4e53ac78a501388060ffc1d48211040602740cb500f8f8a4f32805c6511f760afc7814ebd904a1c2a44bcd41069636948038047201e404c75e853f112d3af61a680f90276031481e8ebd0a52402a809d00f008e04ec1a690132066400c8265013854a156c8095003a0064c1a809c53519a5403e09d8f231e360d347958527201e3a44152855b19a5403e09d8f1b069a3cac29380f9018a402e0308710824719d4091500784fe03126a0cd411db1400e3ab852b0242230446388c5127222944bd84fd029616243c34fe18a561d5c97b4d41a76635027e4c27f260d3eee20084052a3536961a58da502763eec78d851b008e03141418fbfa8ae095a7ddcda5008e031414182571f6f231c4868f438a6a10aa6d2ced9018a0a0c7a1825700863c349d983511b493d0e76c88c512f63edc7a18ff49f6f35047d4c401080a1b7ca8d4f439e863e361a68ff89e8704ec7f48757068e0d2c7e18f0d0a56269a788c59b08c93b763468eb09d73021c9be86aa9d631cd4355491d89464b6c48e92cc9d5325bc3554e9586020c5c6904e8d8d1a1aaa743c4a31705376e3a781170e6a03fc5c14d7d861e0c8c5e34d658f8a0ea26aac121029509d66aa9306818b35f413a80c492c3078406e48eb823e048479b813b1e99227e29f842a8f8f078c06b477b8e821c1a388c03b08564ccc04346f3808e225a13ac403080a0a6c9bd41238e821afa062cd7d018a100c20281230c7e096c13a43f58c921c2a091c29308061014139801701bd03160628123065b0cb433386651e7d0cb67f886731ea9048e0628d7d065a1bcc09183f48dab239444f43f5a6f20afc7cc41239afa0314379832d07ea048a22cc6490e050fd66be80c50f8a100c2028ddb073e09d434583f51d4a0a3c80543f5808e3a3498388c3066322149b841239afa03143798245065a258474a8413008e3a3498388c1118e230c44088dd113224344428459132e145c29f85391aca4dc435587c70f921dec45f87110246018ca8c41239afa53c41fa8e8726f23c447c6834b06b61b547d48fc910660eb447583350662048c1bb4d65a9e2100c202868b0d1a09d413d8f11200e0e7400b805f0046058404380fb03c63b7222cc32d0de6011c74693071186221420184051aca1164038827b0c7e192474ec6ab0e561c1a22cd4f11d521f2c22c4e8d8806101413e828f04e609d464c8017004218fc3248401080a0af474d82c71d420b243858e8d07e2037274ac0c526f2350615f8f8892c335f406286f3065a100c20289610a2e3504023842b121e2324983827d051e09d464c863f0c923af43d1870a9a8303146be8ff90cfa1e8c6a0827d051e32647524d419afa53c40628fe10d1a350446188850d561cac0b94d418806101498380391d4a1c2c038951292c335f406286f3065a35044b0897711924c1c02380431ff23c349bc83691b4b3e241638fc29a83100c20283ff04fa0a3c13a8c991b4a3af431f864b1d4a3a741b183a90f4a3a440bf881f023e3ac429d8d7492c335f406294f112c23f8434686ab1afa0314379832d1ff219f43958d4110423f0c38386df1b7f0b1c7c44d418cfa1e94328870292c335f406286f3065a53c40239307118e24342158961202635041b18f109a8319f4294853b2006401c3b38eb892c335f406286f3008e4c1c463890d085614d46be80c50de61a340239307118e24342158899118222044b08d411bb63a426a0cddb06c63af25f0c401080604bc1a2496180c60cbc2c184448de70cb479f86f31eaa2f847dd94f11e861a3420283ff201e3bf40228fbf121e226c6a08f510a76258413e86ab1bb63a54031808706460c3c68c4d41865a3cfc3798f5517c23eeca788f430d1a100c2028d411ec219f440f87a50c96194413a870304fa1cac3554d41a01e3bf41968f3f0de63d545f08fbb29e23d0c29f87cb1a812586201840504ea2584325817f1f6d350620283ff1b1a36fc1828d40a01f3cfc3798f5517c23cfc7aa83631ec214cc3e58dee9ffb1b748874fbb9eaa25d44868fbf1dfa3eec1b18f609f77104c29989971f753efe022842b0a5214fc29d8f4d1ec23d443b3867d1d73207c3d24be1a9e23d0c75c827d17c23eee6ed8e949f6f10042018d75023a047c1a28f369d73145c6d289611e6e05fc0ad93c71df92f8634680630a2e104c4cb8905110211144838885121e226c01d95171b19258620183ff07511bcea788f431eaa100c20287c50742376c1cf8e9504e609d46d2803b002e008401186490c963cdc37985170f3a10ac7b0890b0eb225ec3c346f38802101415e8f330496018c34684130de624144408443088a12842b0846f27023d1c7a686d729e91bce2098997131e1bcc7b083630a6a3bf2379c5390a4e14fc7a88f4d1dfa144c0b085ad03c63d1c2408ec48de3) (ReplayFast.packedGroup 6 0x115c80e4d838f8a184430a859129990cb66c1836306593d2e28b851b1f1a3ba2196cd831dde199477d85330f963f249e680471e963b1c1968ed69f93185430987530eae3ba46c7c1310a290cb6332832c9b073bbc3328ec3008a14d4215890f1216229c4bd8d831df63b8476987cb1f760d1c3c5814d07ba3b5a6c1cec3008a3bbc33285350856243c4538fbb0c22081410686131b060d743cc879d029a3b5c0f485ff03863baa6c1cec3008a199429a842b121e229c6c18fbb008a210c106835d069a053476b83c303863bac1ee83d1103e363a6c1cec3008a199429a842b121e229c7dd88430c221854106835d069a052c0a68ed7078616442c483d11b053eee30a8613023a048408f8ee91da61dcc28a4fb7903e17ea7c6c6150c263e327d4c5170a7e14a477d8ee91f4b1d9c9c34f9f83d217f27c6c1310a1d0cb61af836106923b0c77d8ed3008a14fc3ac811f08562414487890b11ba229c1964f839dd23b4c7b2c42126713d860f285fe9eab0dbc19948458d5621140434f51920e2214487889b0d1a018c355831b010d3d3676f93b91d953d2e02380451d8e0d947614f478c26185c79bc6dd08d53cae3088613104a17ea793c07308991d7e3af87e106693c8e03e94049e3f0f9c9c14bad974a2eb45d34f1b8a8e10d278ac86b26113ad6a3686aa971f0a4475a4b8d971a2e3a788c66329653c361d582ba9e1301ac1334f038d32314a77ec0ab090a3c4277cc697089d3bce27e8eed801a1112760c4f10b7e3b02773c8251b7d3b463f585b49d8316d42cd84851c3d3a962cd8e1e9b7f1b7c3854da587ce0aea6c5c6df0e0d361e36e846e9b031e0437a86a89aef1f2c3544d6f8c9209da6abc6e908e1029e05381fa9a83124c5be4d0d8bf606ac3024c4f81561b346274d05918a25eca594c578d1a018c2214c5386f209e2466ceed260d220e4668882989f121c2314be1914e052a475c7a1105102f605e80bf078923663e094ca919f2364467489780520372386c8cd118518ce1528196865b25ec19a862107aa1e22091cc530c66145c05681231f4a3b64786832d023e03141ae8ff90eb209fc627432d9e1a010c7e1832d1e2a19b44758ff4865b3f0c7d28f0d023e010c28b88c1118e230c49c88a5110a05340a581c302fe3fb444b836d04fa047c28b80c50a863fa43b084fd030e162475282a5065a1c347f8489788060ffc1d4879d06d918ce056863318a6225a527c6710eb24c1c19988dd1181225e76c93b31f12048c7d28f0d023e341462b8be1112e0d747fc8671080a293c2008d0d0086031462782af055a099244bd3b3112e3e22627c0430ce2313c9834be1a7662f847c44c579e1a14dc62b4d058eb2315e1ae8ff898a718cc056812318ae3b0429a8c5306ba3be2629c1231da2047c339804718a60312132c24704c609949c64c5798ae14b462b85351e3e530c2998f2a98af4ecc15f8f0327663e0c08f8673008e03141ae8f9f18a71d647e48c4f88020ffc46388c5114a25ec0a68f650f112f862008403080a355c1558d049283049c3b084fe8c6702b43198fc31e12011c3398fb71e2918ce0568633058e0b7c76693791de518ce056863311d60b7c7fa48eb9f5236fa319c6330a6a0b1c9d98f02912f0ba40624845861e099a319c673008e0314a2b8fc8815b048c79f8ec5015a18ca31ecd871b16171c62b46339e6e18cc77e863d06c63d8429987590cde3cec4228401107a0eb444b8005024e3d34475878913122434216894103c6057c4158d8092833cec1d68363108a100441e8203128215147a8882b0c52315c2ee8d8a92830314200840505d23432475c40107fe20147a881e30a8a314c1ed8d6e912f0eb43ac833511ba260c3c487fb100a3d440f188968c673cec79b813f06da23ac0dc8045023e14d40a688a125d2237448593b31e660eb419a8633085523ae29a8f3b08020ffc9d98f33075a225c3d18c5307ae35ba44bc40107fe225c62b83d9189d225e20083ff07ae0f746bb40ad82463cfc79b889708020ffc1ad835d1dfa3d8408f80450eb223ac4c488a5029a06e405683f291d719bc022840107fe1e243fd83f303724f52056cf610eb219bc02287fb27961e22032c247015a019400a489786b60d7477e853f1ec1116ea7188de8247116c1a48123069a3d82091c45b06923b14091863da7663cca09dc90d25e9048e22d813b06923d343ab88971d8a3cfc29388eb17c23bf42008403068a006c08e8029008a00bc12981230c7a3d6ca75859909fe250c45389408c7b116c09d83491e9a1d5c44b8ec51e7e149c4758be11dfa10042018345003604740148da50f121fec1ff8fe111463502091cf4d0a4e1d5c6d287870f8a0aa420980c5048e21144278f470dae3c6c485863d1dce4bd4345868f0dd611d47aa81231e953c6e02292e9127e52440a54ee788260314123890b0c7a4bd4345868f08fe19747aa86751eb536960228527131222944a0c14d03720372475c13b1e9a149c3ab86510c863eec79989411eb623ac6d28789130624e427f8599264a3d1c2cd8f510e1620941608f3a9b4b194432187fb0e1523ae475834b1df925063288fbb1e6625044758da4928319447dd8f331282369677e8351059a3cea4a0c65102763d342938757128226243c487fb1b4925063ab89409b4b10041ff88031002350679d94d51ea1)) (q (ReplayFast.packedGroup 6 0x145c30a86131e4a51b42109339278e3ee2a36d3c120824cbc2ad8de887eb18fc1fa532fa09653c499753c193163bbc82593c11fe6501633f92e6a78316fc6f48c1f203a0514211847d02b63fcc82785170c2a184c792855d008a4bd42109339121e3ee445395029bd3262c777904b0c2a184c6f4903508424ce47c6850f270e3e947dc8f25003604743a98643209e3edc820853d086e3fcc3378d749f6f1844309946b28da17ec2fe8ff30ff606e43378789278218826f4c98b1dde412c30886131bd2413c3ab8fb7208251ac2fd85fd1fe61fec0dc81e30cde149c792804520a2053a7dbcde9209e307c80e90070b36148ca664de9a096307c80e86131ec241042cd85191bd13d8630886131f6d262e8258c1f203a184c4c58f6120821214a028ff3296e3e9481a859b0a42387aa5bd4051fe6010460f901d1ec2410424286150c26145ca79903508424ce42a58fb91e4a047c0e094b7028d53ce0a28f61280a056c2788556a80b051480382130c2a081430b94050a8e154c81a819729c7158c793900ca80b3d8433e8c1f203a410424280c30c2a08141068613086e4b0c00d8f2503d6143c0e0950720693d863088613103e3d847f9854d0bf53d867b08f25007a501440f92db0a2e150c81a81212997052ca5bd2e91216109a7b0c81f0c22184c2a885fa9317412c827898b208252dca658f8d206a53c47f98527183e4074a718f570ce200fc7b094eca9e319fc9df54ed890210b27b0c6711f1a40d43ab86110c26242c4bd878905ba1fec7b08fd4a9c73e3481a8757183e40740a286110c26015c9d48ff3090201043378527085a242c4bd87890ff653560aa85fea99b18443098e57107621243ec85851cb1532ea5b94c382b60512a5bd04f0c2a184c792803d280a51b4a4894b708424ce42a08fb91fe6047c5f092f4a96f52442ad932f828a084c102932ea923030ca37c611040a083430985fd1e5607a2a36c6150c26145c29f852b1fe640d49d4801b0a1d501660f901d028a084c10284811fe64cbe33f94b69317262c01e80411e4a4cbc7f9498ba09e05144c5932f280a40d4a2bc15b1f1950162df84f10aaa307c80e904f1fe614e4a02532f983e407424290070a9240d42cd932ea80b210c760532f9076184442486130fb238c430985851c6915262a48f8c93173c944c58ff3265e4f561698f56931714f40e08c1f203a12144c592f51f72243c97588a7206a04840a3532f828a0e7493c4c1f983e40d4984c6150c26185c236846b0052194428a4be197c2243a97bc6110c26180296dc6110c2617ea826c6130c2e02fc3748472a017208c2ff4d659e8e412a60fd0070ac64b6c8064c0b8c22184c5f9c7fb0c012e867c69034828b2fcc3fd8145200e184430985fb0c02145c0dc8c0b174215342a885431fe63c9481a80451206048481b4c0b8c2605143088bf30ff617ec8038c0b1e8e407460f879d185718443098c0908ae4132604c6110c2e302260fd007107618444248617183d302e5f986fb20952fd602d92c897e7184430b8c0b20962fcc8158bf517fa3fcc272900b09cd2fd65fa8c0b200e210c41d8611180230ac41487972a1130ae0a28c01200e208c5d04bf59816051480388431076184430985fd0bf630ac5fc8bf509e640d49c3876707e220a2615c6110c2617ec2fe904b108620ec5fe8ff3180e40742438eef03ce3cbc4144c078c26185c236846b00323016320843697fb400c23f901c97e7213441d861109861d1c5f98bfd17f6131c6134bfd898a132c5fe4bf38c22185c6028bf309a2301a612c0e301ca21fa60bc97b0f01302e30986171e8e407460b8c251816115c6004c179e8e40740a2881f200e20ec30888490c2e305c60fc7d9183e115c604cc050b0a302260fc6110c26307c803883b10921f646154c17a00e2e8641d861110921f64a844145828a4104308861317422eb4102820d182e0d8c0f64c1786ba05160a28f25209e4104308861317422eb40af835b1f1a3f5481a88050a46305a0a2d04f208218443098ba1175a06e4102820d027e14f40f6834706b20fac7dc8f57023e1d640218671028a228497488a511ba23144c48333260e1e1c1b7827d1ac94bae30a86131ec94b6e30a86130c2e112c2268649004211ca95fc4970859413660f8c2b8b0a308a5d2cba718562e925d0d041108620ec102820d209a4afc415836303da2e8295fc7fb068e20841ad83591f72413c7928f57023e1d6429e86710086052c828d3c10f114136421883b105a0d744134bab840a08343098c230b8e17045d58c1507e2057c0f64c2b8b862e7a607c5c50b8630025d6cbad181e307c2ef8c24981f171c2e98c2a9743184430987a30f224e1c81a8519181e30442e38ba09fe30fc44154fe1a0064072723c6150c26184473286171c8e38ac9948fe09fdb18543098e290b8a38ba7f4cfe91fda3fc2824c84310764efc0f292c30cfe20a2821c5c31c3940f622b8e1ca06f4d640a35007a00e40ce30a8dd2a047403c3a45007a00e407a805d00f2015407e30b86151bbd401e803901d2027185430984571be5403e10b82050cfe33dc9738110a017213441d8748a00f184c30b846b08da400c3208019257e3fca801c6130c2e4ca47a38eef0932412a7fcc53f0a52413c7d290349fe318546fb4fed8c2a185c2658dde9fd3184430a8df49fc3) (q (ReplayFast.packedGroup 6 0x60477780031e4a0dac9ea4003957e228c0c080030c221854102820d0c2604fc6b28c1f1fe6004421d867306c23d5a55fc1811dde2afc9ea443b9146307c7f981811dde010421d85170022000c30886130a8640d4090842b120a24e427d85871bf535960f58c8d0b0e324255fc011157e0dac7924abf83023bbc00881bf06ce3f52451c1811dde10ec0088abf2082154479288a3037e0d747ea48a38876004455f90410aa23c942a190350242307c7f981811dde010428b88a309022ff64458426957f307c7f981811dde010421d851711461204213890f114e004430a86130b3640d421093390a963ee4792811f24e1228e0c08eef203a41347cd8f47059e412a2d0c6130c2e4ca20c0cc1f1fe610ec00880030c22184c30b8d652082154479281871d6e4ca480e818108ea2f848154181887635948208bfd1f6e391c30b8613265240742fc8c1f1fe600442a88f25008a150c81a851700063a2c30a8607114638a47178abf1c2224142d081809f6f10ec6b29041000600442a88f25030e3adc2a193c697fb35948208c1f1fe610ec008800302fe18447cf904b1f6e1e5c5fe950902713ede6b292f720813e7e30886131ce7207c3004d659ce63594451890f114e16fc60f8ff30876145c30a86131e4a155c022842126723ee408f8f9f1faa070c0a64f9f86ba0042739c3630021228e60f8ff30876145c00884271206228a6b2cc1f1fe611f47f04c1f8876004400185531e4a061ca638eb6980f2e8430886151caa161c72f4ba18c2218544b1c591295d24f67978611040a083430992c31f3d10ee008843b1fe624f49618f24927b004421d8ff30d06000c0c384351d6d247e41185fa887700447d290350a3610ea451c0471e4a0dac7ab44a580d61a4422141818fbe21642c3822912721064090818109fa30943ad88b712c620cc25287dc8877000c3088615028b379c2c38dea8023184430a8613209e05140088ff3200619bc5fe901d209611f424090411dde10ec5d085fd0bf606e40f187fb1e4a0114451903508424ce49c38fb90ea63eda451c75720a24bc221dc00308763adc45180111fe610ec75b803b0a2e0514801901d09023bbc23e9041209e19bc00186110c2615140f190350c021d5c3fd842b121625ec3c085890b22391a21dc0111fe60514801901d08ea40ac30b861109022f847774011828a18443098617002240ac21d8eef2652407449e904b0906410472d891f1d6e2f8608584e6927b185c0a2861308763bbc994901d0cfe51ac67b8eb7127a247c820443b800610ec80e8487090a412c82094f10cfe3c9467b81871d6d10ee3098617180e3d1c235904b0c82126c67b9041123e3ada008c14500223bbc23d8493087500460a280031076185442486130c2e4ca480e847908ee412c820946b0a82247c3ec8011206a3adc22b8de9201a158c72385911c91262e273902309c904e60bf86110c2a04e2444c93f111124f60018011030e166c79285492069247e001854f1147061c792488d8222139a3afc1b917e505160a2875e827304e471541458006184430a81448ebf000c0bf883b0c22185442487d9255110ee6b2901c828b162444640658eb2229c33784130c42047c3c48787043a06843af83350666174c2d383d502ca25344a988e511e622dca60806528490046001883b0c22185442486130fb20024a7e8e668013184430a86130b125412001cc1f203a262c36680091fe611fc21d9041028a40d42cd85210006228c827875709fe0044002846512362642451c145206a10ec8208c1f203a166c0048ff30a42262c00189411f72228c1ab8f24800711fc366893d127e247c485846500062642451c0091fe610ec8208145206a148460f901d131611fc02281211145051621d90411316307c80e80091fe611fc30a861308424ce47dc81451e4a011429d811f11472f844c84145a8ae051221dc145042608148248f25114640d421d8196914700247f980451ce6243c45388a30a2e185430984212672540c7dc443b8876401a824d4c311453fe6039933e9ce7228c28b898b00123fcc3358c1f203a11fc2124ba18a7e149c5d08f249147262c60f901d00123fcc23f86ed200e210c41d86110c2617ec2fe81b911463bbc0f181e71e4a20a40228ff91f4a264470f9035121e13e4453814691470b6c4c540098c22184c73980090bf617f482488a29cb7210c41d86110c2617ec2fe81e7105100267398009206a4cbc827898b0dda307c80e88431076184c82088270a46166c4008e5a9ce7002481a932f209e262c3768c1f203a401c421883b0c22212430987d91146153c82088270b36200473a85851ce5228e0049035028a401c1098205032e10ee2b18de9201900264c5932f209e19a420d8c1f203a1b3420b8145200e084c30a82050c264ce42a48fb91e4a092c3ac811f28da145c2a09041032e120c4518de9130626248068911117e229421d8009029551b630986150a1e4e1c321950aa65f4cbc81a93c18a8e3e92997c145200e084c1028563201a37a496181969bd3185430b8f269317412c4c58eef265e19f46f492e71fe537a69978de90a2e307c80e8145200e084c30a82050c264f047928197008a4f1c21093390a863ee4820811f08fa532a9e3c6150c2e538c81a53c1a98637a2997cde9028a056c82793c120824cbc7f9866f1bd2) (ReplayFast.packedGroup 6 0x308a291c003015618443098665008212042148905122211943668f29015239cc79640a9800620ec42486130eee1f2c3ec8dfe80b3030c102820d015201647908f1703d6148a498c3591dfd228e30a86170d1e1a3478093b91e25148e2428f2d000620ec30888490fb21f2c4988c810b8e38ea098cc710b8e381202cc0a900b204c429188a3090a152441d88490c261f644c68c090b36146472c4c09a07e14bc712498d8c22185449892a91c76055c2e38c809263184c71a48a380b202a40988523090a152400187cb0c22184c81f859b1c62185430985851c51148e001902511461f2c29148a3907621243ec4523a04a152480c85230c3f184430a86131bfe38146fc8def254a171c0ab8c708c3b185430b868f0d1a3dcc9dc8ffe8b3f24c4257459d8c7218d4779452d8c2a185c347868d09f33dbc9dc8fe2826301640548003107621243ec84f91fca3fec3e581310b3a3dbc29686110c2a184c7338e710b0e064c611452d8d1e091c3e5852f0cc6105c2cd8feb1f1a267460487530a5916767fd87cb1d06185430b93b909523f8a296c8bf131912a630886150c0e184c30b84a88263000c7fd87cb0a5e3a0c424883b0fb2184430a86070c26185c753803502623dbc9dc8fe3095337947028dff1bf212ac254861f0c3a167c2ce856b0ad24dca098cffb0f96198c347828900c21ab44ba8973113225ec0448c070262155227cc849015220ec3ec8059000614b43e584f884af0a0c12b44f9982e13e2296c0030a5a1a3c3468abe8a5b000c02086650a5a4afc4828911204a228c487889b1102104c424883b0fb2185430984f9190a26743258c8708424ce47e0824b117e35947c0835f1ec6360c70e8ebf051e0cba70ec04b03260a646c7c071013d35963088613262a12942c2845d1bf5321e30a861708964052642c6110c2a184c2aa903f0b36395c2c28e50982f010433286110c2618dc347868d157e321429c8555257e396472f890b0b8a305a642c0411f1a145c9e492be957f185430b8f812772405227cc4970082199420986150c2613e4812852d257e241448888a3157e108499c8f8d1f82092c45f8e351813184430a861708ba392c72485c70b0e32140ab8c08957f184c2aa903f0b3639624cec6150c26363a451c6150c2618e43a98efd1b1e40fa27cc0410cca18443098539257e242c4bd84f90aaa396472f85c50f1513e629c86650263185430981310a2a1d4c3c340598152000c30a86132036411c055866300b2145c45184f91fde2674818842126723ed43ac87cb2799267680d80a9015601640019047114613e4985494181f21cac27544f98006411c331883b1092152481887d90f9613dc20b86110c2a184c30b89210ac640249dc8de91ef23acc123806105121ab44b7897510fe226427c94fd0111248630a86130c2e399c72484571c59228e28b84f70002001402080351fde3acc2a48de9206240243ab85632a01016602c8033008200fc7f78f7d1ea501668238f8d20621d5c0018663203602ac4a088a300b23fbc29384810c2a184c30b8e1d1c3e383c21684f908ba2484482405980b24ea24a0cf8d206241142439047000620ec42487d90a3a1f2c71248a3848a092c7a983551f6913de30a86170d1e1a340c0cf7927724022054c0030152228c9618941030213dc7f7493f80be185430b844c9243244420b892108c513de2408041000619947d290310156105c30a86130c2e173470e8e1f1c1e2aec21684f709f21174482892190fe22fc02f843d127d17367d2851b206106064a08843133a199455f852d030110ee30886130b9a10ea0c0c4851f4a030c0c0892120712afe2908ec0933b12147d280c310861844102820d0c263fac2cd8ec11c62175c2ec8e3718f607bc4108ff706d60b847a049419f4a030c80c901b1fca125c2908abf204224863088205041a184c70f8e210b8a171c7138c77104207ba451cfa50186081410686131e423c5c0f58f1d0b36228c28c8c8691473c5c7908fa51e3a166c24288431d821844309843b8bb238c2054c0a90875154e1618f04887710ec16b8f0a88770d9c1698efe8303126c020842d120a244445140a98006145c2a9854b030210ec0548249124240c480d8fef08321b5c3328041090210b4482890f12720d5c7da81270ec213f400a88bf0ac6017c49fc68b267e4022490c0030a2e154c2a58181087602a4124892120323f943328041092e10b4482890f127224fc31c894106ae3eb24a0c54b2032106428b86150c2e049c27e80150ac6017c2268ffe927f24e420c80a904920d5c7d681270ec213f400a88bf0ac6017c345933f1ffd248636b893f1fd6166c490493f8dae12143328041085a24144888efd06d60afc7a7443b9f163e4c7ca8f970cca01042cd94ed120a24e44a083571f0906062a585530a2e060421d899d1fd63f947f7859b0d9a248677e8921127e25041ab8fa6933b26741708c1f86d63d4a4cec413133a241448888a3157f0b841b58f4891471b3477e82e106d63d3a21dc0032042411481c8ff70902166c3328041085a241449c894106ae3ef20c0c54b0aa6145c001818106d63d047a98f4f1e92199402092bf0b36241449c894106ae3ce20c0c0030a2e154c2a5803f0cce0b740c08fc51fa23f3c7e6859b257e241449c894106ae3e8a0c0c67d002320846df40038022))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3434786a51f4a39c428f851900b213dc7978e4e9d3b011c7df4e8b808e4f3273fcfab27723da2739d36d296539c630a86171eee4ee48024e678c2a185c75593b91d31393e30a86171e99392617c94a09c8f0a649c44e25a57a224a708c283051e3a623d4c6150c2e1ea2707c0b505710cb61988059065a3baa6edc8811dd9315644d89188a43148423e8ea495d30d8c19847838a963e32198c1ef00b2000c7618eff06623ca43c1866715d23c3c0238ddb120e221433e8c55057e3c126edc61329d63c5c214842b08fa145c7b08f2095d319f497347839e5a016476183311e52000c0f78eff0cce376c787804715d2190c70787830855383e28b8527270e3c72574ceff008e3cb4574861329d63c5c33386151c1e10a4215847d0a2e149c7908f1d1e56108499c836c9c1f184ca758f17082e199c12288a3120a241c45f88850dae31547824ddb80b23b0c19894051e513596333828d1d61315633388a30dbe0a3474e4783921e2324a73436b8c26185c05b8472866307bc16a8efe83df0d841af836b00a607bc0018843041a1e0c794939306b20e5c1a4829f073e3c2c1e18e9306624b24787433184fa3cb401d87cb15d2198c3088613279a315428b83310bf51e0e376835f0c2e0dac3098f2d26523c5c001883b10921f643e583590f052ba630a86130eae1d644c2cf1d1eca3c1a3c1cf291e5a210c41d86130c2e3c2c41488031c9e39d422b8e428663198c45187fb0bf21e0ca35898506623c3a31ec4a31bc50dae0f78059000620ec4248ec3065a3bdc330863d1dbe0dac77d8fc91aca1f643e5872f15d135961b58efb000618f476f85451dd220ec30a88490fb21f2c2b1851d1ca918f61968ef7000618f430b861527723b2c6ed86610a8a3ba420c8fc90a3a35944c18e0f0f961e02707c6110c261fec40185ff03ca3b5a6edc68f0cc2151477484190a2e153c2a88edb1df61f2c7e48d65120a25bc4c18d810849359634782470cc222fc64386cd1d9e41347714ae98d1a151477484190c2a145c2b186a915d225bc44089390b3a22fa196c32d29e23b6a643c2490cc253fa31ec36b1df507be1b0835900b20d7c7968ec300a63c844218205041a07b478580dd016a3c141e283491e0e210c41d8611040a083430983c9100a0eb40f6882b0c79016602c8f4703dd3026299842a8ddf150c7d241ef83de1bbc02c904d059e3c12377c1ef05a60164826835f0ddd247e82686ef859e3cd21aac6ef0d5107be16980590186000c7948f5f06aa19940f78ff686ab000c02c8f2905a63d7c9849039209a3e7448f80c30c26185c23586cb03de3fdc0208355120a10ac293894086ab092460441ef8c26185c2358641209a4efc8228f9d108620ec3088205041a184c1b59053104e0d941aa83c51fba07bc7de83ad100a18f248fc6150c2e1a3c346891e9813106445f87610eae3ef41ab905285930b841648f9c9317139478c405985a60162054c4e51fcd016602c80a913160104604804100660b6c6ed8f5e93170164054854500060b6c4c58c8720723d7c3ab80570a3a35946edcff70a9e3df26b2c7cb0cc64f32643c98b0eee016405485450c22184c64382d71e7a07944128600990f210c106884900ae0d9434080df06aa0f0c3ba8c8705ae0b0c7c34c87909a085c36f82b720be09bc17c4c8589ca405a60bc1270669129625184a4981353c41af8f409317016405482d7131622ec1b58f3c93173d8c1b28fde92830dac829493d83721fec2ff49318d1e01841448266923f40449dc8f7e9177079430886130aa2402a44ec6df057515162a28f8c8f531a3c34684b19e624ee47a240cf890210a2054c0591e2e02a40678f1909463c640618003109a085c41d82050c2e376a067c4b11e1e01040018665090210a44848979121e227405580c30c22184c30b87a90bfa17eca3781b90ff63ca406786cd12821bf23d4c4b11e1e000c24086150f521f2c79685431e3a158c6e947a99e1e010400186650852241c44288a326e213d618a86a8896313d425845238c22184c2a6891f127913d6426883b0c22185c4c544b19e3211ec25186110c2a185c7088e150ac63c742bf85411c1d02a678980a91e1e12c4794867f0c2a185c84a844c89630b845fa8efe8153016478b80a90c2e185478993b91e02091c20b80031146030c3088205041a184c3328041090212c4214890d29223ca4366852311761fec3a985ff270e07a478e84f50f5112c60018f131e2e1204020866500b2185c30a93b91e02228c28b842d120e221425887fb0a463ca440f8287258a3cb2291c90912f2120433286cd0e5e1bf2258c05901861844102820d0c2612c40f4860089633c5c24080410006199428b842d120e2214487889d120a24444868f1300b202a430b861527723c0412380ab082e228c73f86110c0e184c29188bb08c61f8c49886010d5a1aac0dc885d0e26033c26784b08f533c5c00186170c2a3c4c9dc8f01048e228c24080410cca10b44868417117624244bc8907110a1cbc37e86a90ef23022258c907110a241495e86ad0f5225ac49784b101ca039c1334931850624c2291cf130d9a1b5c7828f290c2a185c773863f089502a6102820d0186148c0f480a918130d7479645239e26000c109883b0c22185410288490c26148c7878de9032e17f42a68f2d0fb21f2c7388e670b0e) (ReplayFast.packedGroup 6 0x1e0c7b4855f023e35d43ce9106912b011402381ef1e611e0e30a86130d4a108499c8f8d1f4a3da43c183308f533da43c1cee11f0117fea358e5a8953061c5d24131809e10d409f883b0c221854102820d1092184c35285ff1ef212a47b985a11d9607ac0e08c6718d231b463585850b8a04c463987970fb117fe02d883b0c2a212435285ff0fb213e46f78df90a82158c7bb45ff8d06153421b44a980b63a0409f8615040a08347bc84a91f021a0c2ff8f1b1d9607ac7bb81c10ac631a2254c83b10921a943bb87cb0fb212a22ffc5a11ee618543098f2f0d063de478d8f770ac6166c6f94531823e1d644928ee089f31f2c7c04435886a13e429a85371ff513e628f84350a2e3e9429a8fea89631a144c6443580b610d434385170c864e1c34185310cfe396ca3185fe886b145c21a851700b6185430984b109f24a5c2ff950b0a1d17fe2ff8eaf0a56148c75f45ff827e41542ff851f1e9d17fe333828f030e0cbc44a88c329d114c629890470a5640c2298c53d0a4a40fa27cc51709f23e942988537208d13e6298851f206112c628b938e883307a441485fe80b7233425887830cca13e402d865f086e1e0c3318abf0cca13e435288cd096207bc09f84191cce084c30a82050c2e15340cb8181030e153409f8a4e8f07267420d8bad157e228c3c185170d4a233425881ef0f5210647338037030e39ca5d6c8cd096226743c184191cce1a940f7813f0426185410286170a9a065c0c38bad27724024527c611040a08343098a4e975b106473386a5119a12c40f78783133a061c09f82050426065c2a68611041a184c7bc8a4f86ce1e8c0f68bac933b13e43c185170832399c35288cd096207bc3d481871ae91e0e35288cd096226743c181ee933b1a9446684b103de04fc20c8e67042608140cb818717c912c630a86170961233620c8e670072199ca7488cd157e1064733828f0cce13dc4618885258923363528ae90f061064733828f0f5200e433388cc89f3185430b84f88f53048408f899d1ce21dcc3d447838a2e14dc28f8782883337a45278f4508324004308861705a62f847274a4f9bd2308a20ccde90832293c1b08f44949f37a452782d11f95293e6f4841906ce3d1427b86a506d20cc40218c0e933b1854309811d02421454738461d83c2119a20cc61d0c9a2afc4518de90831228e30a86130eae1d6473893390f5110666118f45048a3dc40388abf0cc61874327864d0c96192427b86a51146324c02c83311c9e012c4ce836b1ce23ffc20c88bf0dae3e3c05a8031023a04bc52787a89927308c7a28abf0086198c1468d05260d228e33189832966228a611cf710c3a18fc4c6c295009a037a30ec61d131a1ea2527d04d1ffe105c05a88dd049622fc19a86cb1e1918767fc8f711c8e228c5278f4506c22afc3318f710eb2187446e89832965293e451811f06de3dc414c80710c2a184c3338043051a4c1c52788c1118e2afc46e88a50c3a1d4c3b08e711f4a145428b801b029605fc04f4c0f8cce0a346b28baba8664c1a451cf710d4a387419847a98c2a185c73f4783957e3e94738461d86de0de47d5811f066514be022842b120a237408f8333298235d2296cd85260d13de346868f0d4a14bc3c18abf09ee14b44518e8b03de1ea227bc61d0d1a1a3c3c18abf0f962124352883b0fb214bc5d581ef06621ea427b839d02b6064c677828f1ccd13de60a854f09ed2eae30e868d0d1e1e0c55f87cb10921a9441d87d90a5e1a2c09f8c931cc213dc2a08c1489ef184c6118611185213dc5d58c0e9cc3084c1028197073a0e2c6f493891ee1324e30e868d0d1e1e0c55f87cb0a5e18bc31b8787131222947388121252a39ec0a58e670f5200f4343829f2656393a30ec68d0d1e1a2c30e81871cc2399c4c6cde91ee20a640388c528c3b1a3c3468ec11ce22124352883b0f061f642978c07157e1f2c421861300b207bc1988e4f0f520d6c0af8e8b0a5a153c2d084f7105618742cd898d1926179473a4e8b8f9618bc31b8e8a9d831a343478783157e1f2c297862f0c6e185430986a508424ce473081ef06621ea42a48e8b0a593986346868f0f062afc3e5852f0c5e18dc3c3898311ba1a2c0c38e671bd23dc47d58e47023e3d52451c7cb0c5e18dc9ad47838a5e1a34347862f0c6e1a2c30a86131cc239c421093390f063e942a38767114614b428a8045023a008c2158d75267e24140c38f711d563eac46e8ec09cf7010c0a54e619cc213c4297868d0d1e18bc31b868b042608341b08363069a0d743d488a3027a010c0908e7b0296228497488dd118a4c1c1478e671bd23dc47d58ec19eaa391a73dc41b109a085c0c38e671bd2013c7b88fcb049e0a64038941305ba00c472780b525a53986297868d0d1e18bc31b86110c2a185c2968e611d8215444518121008a35d42158905121e24e445384fd029a161c2c4835d0f3a1e8c73d83dd1f964ee47b64ec19cc213c475bc3630aad3986296852f0d1a1a3c31786a51d6e13dc574862f0c6e184409080451aea10ac6038905121e24e445384fd09fe05342c387991cc13ade30886131d6e04840228d750856301c48788a7029a06e43cc85fe9d6f184430980590662393c752c1e30bf914be346868f0a2e14bc55f8fa51d4a39c428d852c8a5f1a3434786a50a3a14bc29b8e7109ee15141984ea58a2e)) (q (ReplayFast.packedGroup 6 0x265a4a8c86712a122f602688bc985f03bc6174c698c264aea034c0691ef5319e1cb83f29857011c2144c2985a20afc9044c2583fa082408b4c2385a20afc9034c1d85fe0bf45184c1b85fa26ba60cc665131d300e02a93f097f7191c322863f009201cc06e80d908a60424081927497ef19bc21545ad8b5a11c2036c0b500da01c497e8bf1a8320ad25f4c7c129192eb6349869510a12ba62f78ae8974b1eb41ba4ba3816a02c49694ae98a0216e60d585b8957f08bca524aa1908e21043ba9398949f01ec22649fb8dc211ca4fcc2a50141268634d844e933b213c423861502f215ec4c6c0770431249611880eb043124863478266919b0d2c1a381ec917b0a8c99848958c2e03bc10c4869849e107435187e68fc727e44fd865c8f9b1f14a6747a98f8a543a3c1c783092a11fc9274783a476120c91a4769983a30a460e85831cd91d7637480bf0be211c238fc71f0cb91d6e12094988c3f1da43d2459d816a0aea2cac8391082209a2a5c8690fb1152611b89a1117a184ca3d4547847e138c08b44fb8a3e14dc29a8ffb1f4a3faa258c1a10953088c0e5445d844250b20c2c4790263128c70b4085a04a41347d0403d8eb20cca007c00f2782061401e8523206100f60c2805b0262003c27b86a50ac61a0c1098615040a083429192c3066207ac042803d19ee065c75981871745021619882130c2a081467b81971d66061c5fb403d9dd600f4064808519ee3aca042c063030e111462a8084830b016c098800f0c221854102820d0c2616fc0c28563258607ac21b84391c56174473244398c2a184c2ee85c71c5110de30886150c2631e464685c3191d06162df8131001e4f043418205041a1a947748059027e07ac09f81c104261844102861319ee065c2548eae8263003c3418cf70d4a003c34193c100b63cbc9618185087211741988055086e084c30882050c26065c757818702622fe4a848bfb0f2e171460041318d4a003c02d93c11e5e4b0c19884391d5e00dc0c382050426065c341818508ba168480c8c2b0f8a0d847a781310cce4dfa22ec3310426184430a82050c2633dc0cb845d1d5d10e634193c11e5e4b0c0c2833100aa10dc2d0856319ee4b0c10986110c2a0814309819708723ab422ec18717ee30642e18c1a8873184430a86130b3639947148c190bb6002473487971241061619885a10426185410286130c2e40c480d856319ee065c759818717ee306422b8c02801f1a940078ae8828b158c6c4400f869a003c25884350cca35d408e81450242047c7d941458c2a184c09cc7670a29003e034814500e212c421a805b0cca01142158907110a1854309800f0ece145400d817f1b06027c13e8d8c80cf0d847af400f896210d402d8665008a10ac4838885001e16242b18d8d06c204c2007c43900d2051403884b1086a016c30886151bea04fc33280450856241c4428185120a220427b8441088a019c27d8557001e05fc20a86150c2616446c686a904fa1c4c26588630c12255c4ac8929130e12bc04f8df300921ddc3088615040a0834309845d08ae22fc3f181390f2e38bc3009367079207a227dc66509ee184430a86131742394472986a90996218c389860912ae24a481e84ae887312c421a805b0cca01142158907110a242c4a2813f0c2a184c2df8557174236341b084390b26410c728443980b6158c0984145896210d433280450856243c453813f0c22185427d84390b7e151c2ab81448a8f184c3b386150a2a04740c3814d03860d74751443989f610e437781871d6510e627d813f040a084c0cb805b096210d433280450856241c4428905127222043088615030e3abc2b181211bea08a421c84f70c0e2124a6881870b0e1aa47578e7d088213f438984cb10c61d6c3ae896728f913ee09f82050426065c21a86110c2a2f9c5f28beb0f3a4a92258c05b0426184430a82050c2613ec09f843509623a9c0cb818717ce2f945f48beb0ac64a947f587970dde2fc42e28fee896313ec30a861309623fac3b385150a8e0d847a04547823a006c21a86670086151c034807102fe0a6404f44b189f601a409084b11e82010c333805b0ac610d430a8de70f3a37e46c18547851a38fa27dc6a515d113e602192ed260d09169948fe4828f0b2c7674131851a3d3a034c05b042620ec3088615040a212435280691ede051c09f843502623a640cb818717d62f945f38563254a3ddc2a387d8828f1854309861700b20cc476585490b423ddc7b985631bbe37cc22b8dd280d3016c27b883b10921a94332889500d207bc1988f31048a051c7bb8f8d0a8a152c28b8f790fb213e430f4147882a158c28d842b120a220449c859d117e1d5c3b08f8106ae3da2034c6a5112a199402d8e81082a13dc30886150c0e185c21a842b120a243c4858907110224e4453897b128a22143c18f79124a1ea47bb856309fa13ec5508ddf1bea11143ad87e3184a01a446681470b2a1f340d0822303f6223c4b58957094e18223d4c6150c26108499c86ef0f51249630a86130242047c7bb8f651ed1233602d84f70c22185430b86a51b061aa439588cd1bbe37d426584e51ee9233641d86111092158c8838f770dde1f623c1c6110c2a184c3c18df31bea170c6e948a382fe026a3c1c5bf0d4a225402d8665086a10ac485897b027e108c30886150c26158c7bb84212672) (q (ReplayFast.packedGroup 6 0x4f1411e80da998b20e46628e5b1a020c446e74e5b9072331437d8dab06223bf26dcd3b125e936be0398ef89b5b0c5c1898cc8998b0c6418d86f7062a2cdc9a38ccc97f7021c999898e93f70c6437b86f91b591a1e33d86870c820d7c16d82d9058a43a4932923d229248242ce8349075648a44fd8759023e494419a847f027520160d483c28a2302f428886770d0a4742288c0bd17f6210441c88290a22096c8ea8397100a0c641ec8e0a900b36745fd82c12306190476092d7235e4744152831b1b4202d415c872710820f7440291cf16a631642ce80d303c64b6476784e5225e470c2fa85eb0a7e36e46d184571b5d237e07682f28a23210441c8829017a2fec32286410582237c76091d5230602d42ce8e61057245c439382ef0a223bbc1dc833b1cb63bb41888cc49cb70b048c18ec1016a4f140cc949d20de0a147454cc5909e213466489a3050a41bc024810928d1144616091831d8202d44278841109a20e418c831b062a3a049e281a9197a4b645938ccd197e0f0c8e180d30462201422b8219239e33140bb85bd0bde144246fc2c105ae190433d8e5b2232488418a8e7f0b3904ee09d88de97f7498c33d919e8f5f0c641818d22817b1a94320884f017a1ebc39782d9058a3c1c7609175016a0ae439382ed25b20a9c8ca8e5117f6465c0c291929e0f096c05e4f05a1c211fc86e4ecf86f602d406c80dd05723aa60768e9d84620462739ce6d234a121c8554e6d893211fc8574e698916124c85547af817a1a94320884f0f5e1a148cf8ec10582460c05a82b90e4e0bb496c82a7238639445fd91c723721cd431e47af817a1a9432286411082213412d919f1d821a2416080552306167405a87af01b203741538103256204240d494ad02660f0a729c48121d5329e05a80d88fff008404d47af90820154734837a8a5f07f4104811086f70f14a5481b101b902f6297837b0e5e02f414382d9058a459c7309174817b190442088391dfa33944148ec105b20b14341919122ea11fc245859d232a02f48cb437b8a5e19044208839233e1ffc3d7873519ca3b04160837b230620a405a8683057246bc393847525b2470a3ffd19f050e45c473082c123051ebe29791c7233e190432f884110723b0416091831cc202d48b882b90d1e0b9c1bd88290d0646bc728906f12621ccc95e831b1d511cce01d806112623894043437b8a5e3b04320919f0582460c2ce837b0e660d347774733908220e474081a9069a0f0a1bdc52f233e0b048c186411d8202d415c82ef0b3a3d747ac86a50c8a210442688390e1e1a248ea805501ba03649e281a904623bb41e194ad06321ccc193837b02ee33346538cc30ffe1ebca4594809ca3042c25ac04901b102f642084b5017a11ba6bdc23103d114be42088390d0e1a144148e510e6a14bc77e82870522394c16c8d7a9ca70c441898dab268e2df26bdc6410c7e122c2498479210e479486e8e73246914be7288735108220e4342882906be1a1c320852f1cb60a1c14882d705820d247778e9d0582190431f8e6125c6420c9088ecf282611d4393910f242d14be39a835f0d0a1a1c32f923f24ce452c022853f0a5e10ac8f689070d1e0a1c6bd4e519ca60b64729872f108220e4342882905b60b1477e8287052239448f49075217e476402680b525f539467308e5126ea39b483d4efd99ca1bec6804e6d9082213441c8e6c9ce7504c393910e9ca7210441c86851052190472982d70582396c18a828705220d247778e731d3b43142ce91de9ce70b04420884d1072398472892e31cda420a72dc8391cb639cc73fc3491ddd39ce42088391d0206a473f4e5b9cb634041e98cb69cb70c6474093c5199a0f4c6584e5386be1a14343865f0c7e495c91f92672296011429f842b120a241c95e88dd110a39cc29791ed0d1e3a7418186aa8a5f1a1c91f835f2296011432f868524ce14fc215890b12f6241446e8fdb1fae1c3c12f8e5b1ca648ac3ac811f0a5d3bce022853f0eb24d823e4c073089d001e34786ab12de25d495e890d000e10a2297d361066a0ccc3c487c90f5a14bc3f0948a9ddf210441c83c303fa06a42078eed0622373c1ee8c609ddb34041ec8cc89d9f44f4911921123fe4bd43ac811f120a243c46e88a7066a0f443104e5b8c820d2472d4e7386be452c420884d10720a1c1488e7323d93b2e75a84289d833b0416c82d721713b0685482db233d3a764988921211a01ac9248e99896e4c02730c6410c7e3982745cd0107ba30e2740c319063630cc207823d166e0f7458b4c33999a0f746194e7f86920f0a73ac231022139ce84680711932314c1b7922b1ce3047c01e4e6d9932042c1c593909cd30bb4707484580c224144878907257a226c44288449ccb0c3c35549fb908202f41e083c3057206d439389fa9cc30bb413b80210571396e42083c107860bb405d82b89ca7190c31f837918a6008c1a24e519ca20b64160921a9ca3495c16292069c9f2104a534e3f84a65142717c6651d39033e02080ce971f19845c74e2b8b8a531270bd4bb290d326664c931698370c0460d4df38a662fda3b4d39b0ed112c62e384b09ba7010c9834d858cca4f5a6c1c4011e2934161fe94f699df1644a644c9381ce50fa647c1a3282930ae3398c2a89f7145c27d443b8bc610ea1d7c3d5075d323611a94aa98f3088ca1549978826) (ReplayFast.packedGroup 6 0x213c42688470d061c240c7808f112a074c0598c03006212ec09a936508a11c26024809f00e60fac60184ba8d0702f41ac904289ab0e9c04f8f55274901b6076840b1eb23d32003c641017a10c41ac8f3d1b5a1c2481182e70cbe39a40368e17240e001c34192ad0c5a1f2c26a52079e7a36b4420884d10720e1c64c406d8816213c42680491d9e3c54036818f0432412e07880d89d9f21044268839193201c41c880988e133b3c8258709016a0f84a4e4e6985ce3cf432f8841109a20e44238393074e1f6464c806d0d06385c3848007800e39a48d7848d2171001e90382db2156001c8515207a35e45c4003c287000d1c268e382db216110c638491e9086241b61cb8e8ba0da267618c83031a2510c605e8e8b0e1210c491191e905361aec13e839711be3c5407680f90c8218fc427923b249e380c11f8e5b133a37642ce92070df60f9c705524f9c12401c2c28bed28a637da91dc0f90c7e0c647ed823f133a364437c9206a44747a414d88df01da1c9c35d86411e0e045493681190b3a08dc1f38e810632366c6c98da109961bdc8e352078cee197c9a1906f23aa46e42998f2a9fc33f8418c8303062a326a8f4d02b20a3410466c82fd1a6141061818315193940ae0cc8efc9f0f49b477ecefd2445398e6fb8e030b0e2fb2288c315197510c63848e8b017a10c42884c2d982630b4731858d1ced10c67c386410c7e10c43948fd51a62380c17f8d9d07460e948038bec886318fc153902b096e3e1c0768431108e396c49181ff047e2fb42bd90511c0510c6153826d04d603b4393863f205612dc427884d1072211c08684e50c52079c1ae868900aa3d5421880dd04321504014839d0aea05f2815cf87054e190431f902b20821ca40778119047a41b669882ff1b3941462c38df6a0833c1c3938de31c0613146ec4f8786060c6415386410c7e213c82087291a26102c1c78f871cb5410679e82a70632190439382ed22b64144272910f23860e5c3938641221e0bb44208d931b22115c6cc904103ce17a41f98347209f06d41e35041998a16ec02a8f548a231c2474580bd0c8247a42888fe10816396c707904e8a2347a43848e8b017a190483681f319b24104730859d07c6144470586fb1bb141b68f4920723d23362662ccc5238646bc23e91ce8a2314448e8504f99b241068208291209e47427f0cfe119920bfc651427780fa09da831d063050e41b2911ccd9240f0c446ce51e9a3d21c228ffd333011947a618a8303193a066477e4f5780f23d5a77ec315063232ea72ec0cd21711c2605e8e8b1dfa47a472e83170e120e5c6ce4e8197da39b670485911c051c2618986a51cba19046d690230e4e47fc3ad8ce51d02032c38490b91cda0b1496c90a4a3ff0c4c811872719d636b467c84cd09d60f7c8254efd9d163bf48f4ce5d16e546fe2c88b129dfb02f47458efd072e3a2c18b8e5d1b39410e1ae86889dfb0c4c72e88471b5a408c3938ceb208613ac3ad8ce51d02032c70b90b91dfa208c2a592ad0f9633fa821c313060218b467c84cd2085458e74093e901b539768b19095062a0c0c18d83190cbe3cf433c829b16a62cf43168727253a39728b1c30306363db459e515b9c2e1cbc8acd183058642e284ac31506362ca282fc31b06322d4a828c72f209f0b148c0504ba38e3b3c16d859d21613c360788f0ca0930fac06d50438c82197c83491c5205645b414888cb8d1e24c446586aaa08341bc81ec2c520c940d616d82c5214940ae8e38ecf05b60bb470790b097ff21841138bfe9d9f471c162917c9cbb41a48e391a722da018437c8bfa984f210441c8ece98273974613858b182539762c8858f1cb93c561048f1505e5408e8118b3305fa2d1a811c3010626328a80ecb73060234c2806ccd906262dca805cb73062e3672803c5911c11400e67794bc9fe7371c17f8d4a9d2b3a545b082ff168d3f8618882fd1a4136b66d689a316653f7628085549f93224c0434fbf9f923efa7edc72709c93f5e39384e90c592676393899c9fab137c7834fc98e6a1cc48b14fbfa2b61cbc8ac4fb981da1c9c1188fb789ca04627cec23f09c901b6427884d0092026403693d89f371eb40b293729f1f1d4410c4f8d87660e127c3c27b002e01e47aa88949eff036c0f3875a9efb074c06a4f7b88fe263a7bac4df0c5926764d0844b004203cc4ce9419076a0bca7b6c72709d13d36427884d11be3d7404f818f043202ec7a64f5d909e21340108f4d27493d66420884d107232640388391013d3d367a688de9eaf0dfc13c4f3d9eae1cc479e4f57a3a21cd48e344b7896e01f42274f558166074c06e4f4d876a506279ec72f23891ffe00c87fe9e57018c3884bffa9822ffc2044f07847e190431f825d1e0d3c9608087109e37234448b93149e2b0ed405d94189e1b02d41794e5b9cb63c2e10781109e0f0464777c0ef0e513bb69be80869d9f17cc4134e8b86b202f2740c1e701b539fe09a85148d0f115c94646859072211c3ec451185224da205ec0bd0a221a1c33b868505b2467272dc6410c7e213c2978111112a03b4394468785b21a1a662ccc52356120c8d24cc588fe12548df49fb869607a2343c687108220e441486410cbe467433c9191058a3b048ba80b505720bb48b38cc504fa0a941cb906700c227ec70586fb1b560c5c5fdc03b17f5331641c8cc5081e)))) (q (q (ReplayFast.packedGroup 6 0xf5c5ff8e08817b1a0433a82a705e209ac12f87271f7202f45f68e091ac6380c63794c107ae238447b895097773674493d05f000e19d433e8839108e1f641ce80070d0219d474582a70e4e0bc418c8bbb1cc6367c3408675054e097c37684e5047e396c0b980c317b6130c41c94c111d2364c6c889270c5216fc2f4849d1d33115c6cc4e639d16001c3408675054e09ac18c8d5897773c1c9e786bb9b3e366c2c88bda8d4b17dc7f844b787ee5074a4a442d97da01b618c8bda800f191c03683970c8e01b4003842d073a2fb2216c319073a2f6a003c64700da0e5c0034255808e10b2003c6471f3a1a94076872705ce12dc0bf800705a60afc16a82d100da09f432f863f04aa0a9414c87c911be1aec8628f5d22311aee04a86470c8a1904427884d1072042c08480b50b3a4ac40d68e630431095639380f904fa095432f86bb054e097c13682ed1dde26849108039242a25f603187299dda3a3235dc0ed0e4e3b3c35d872710721ca4261810d1b3a378c70482270b222184701840911fe3764493858f0c5237b42df85e7093a115c6fe47298d7605fc7838e808d4b191c836806c896f191c036839f0c8e01b41cb904306320c0c323800705a60b54168806d04fa09547ce86450cbe18fc35284b7054e0244745872701da237c3e4897d02123efc39480430e6a4c1c8fc8f15250925f686290eb22020d6c1b98bbb257a010c98647298c8a197c08581091f7e47dc94180431ef912de18c83030c8e001c15f82d51f3a03e4036827d04aa197c31f825f05321ca474c82ed1dde12dc01c8fb68d4b1a9433b82a50e521c9c824838910721c3c6cd8d9f1ab2364c11f862910ba163c1fd87ad0c1e1cdc6ca897d184e179c4b38da10fbe3662824c4c31e0e366a821c64700da0e7c323806d072e40d618c90238b22367a7eac4df27d53ede90a8fb7260d1ca6320863f0e523f5468f45e18bc2203a09bc1370431402e99d88f89f7f213c426810b02563efa7dbc06326212eae5d58e8c9f3b3db40364f7d86e61c349834f5da202410c95e896f1d193c5638683729e13011c9834ef58f421a22777d08305da41e274cc2a705da486c39a92209cc32c5c06d48cf8072011c83e43738d223c22036c00706e601b477e8ef505a60b549578e61218a09fc11e8eef1cb63a64880806b0d2220e4207840701f2190446782e707be0ada467c8cf04cd3bd60cc90409de308841ed83f69d9f04447ce811483eb252c47c406d86e6001c16a82bf1dfa3b3c13f828b03ea01b4320863f1c1e504c8ef4ecf99b23bf41b983030332327274ac1a128ee52520fad0831cc241e2036c839047a103c024806c839b07340fa81ce91d7210441c88ea86e7001c74a837304fe0b5495782d31cc24312656c5bf0eb52eee84f872f21412c5e1f593c486e73b3c78a84bb0e4e023c387839b070e0f7c1f6834706e633ac61c8d0119fe32b465b82bf0c1e2154a1183fb0f5a2eea1b9c70f162e0b5415f92af05a60c6c26a8ef51de2398486d8b37164a2c8c42e90c506e6508c5ddc7e117753c6e0cf87e11f353c5676783eb011d3b3e16882d505a643aa74ac08f2092023c41c93c501b52c5e18a831b162d397613b807d0e4e2682705cd9f06323822490c69100d63c6c133491986320c6c5ac489186320c6c5b14709835a4ac2341c0492096012465382f289ab2cd418d8cfe888f3a5418c831b06062cea218c07904f102f611b8fb6800f02f4320843106b2001c33c82a5088e102c26a8aaf1cc224847778e99020e05643848393074e41441ac8683155e102c427884d05ce01b47ae8f150032006c0258219057617540be83e30ac201ac348931512322204448890504ce402c18a8e0b18de1bec72e492186b20a945578e6108161904427884d09760bbc78a8219031e248400c83df05752abe81a91589243102c427884d1d9e026478a93a489ab02f42238431000e012420582a5109e213426a8158888f10c400382a51df9001e05e843106b2001c13e82991efa03e404880972046385c3418aaf080e102c1c78eef1d32041c384806b088e2484173906c92432484467c8cf0649111e341806b1c2e1a3c05e86410c7e213c426830322b61cbc49088d1122e42e439482b9094200a405d8447043215840be50b9909e213478a8219088a15842b1817d026a4732777c6410c7e4d3c7778116955f02f42188359000e0a6481186831c2e3df4048827d0cbe42e405e843106b2001c14c90230d0647a474c870900d6385c3478f7d012e09f432f83190606248446892bd122e25bc5ed8aaf088947a605e843106b2001c14c90230d06385c7be809104fa197c79e90b98d1e367474586ab05fe1c9c4b789a1257a1c24821c06b1241408e00384311efa025c05e8359107204240858f3d20460e9496e8e80a04702f421883591efa042c79e81030212001c04a809705323a2c322884f109a20e478a88df043202d4731c17725ba398a805d00b05b642ac4819096a01746bc481912e9efb001c7b6c3971eb3417c8054f4d81663df2734cb97062e37324d1c9a3235d001e8f480069b5b46bc85c84812385300e2c48df693470b6c8554709a15a0b6c8dc4007800e3db425d4683a2e20b6c85144bba0460c6c18183151641023e6d689a306320c6c59340078c8202f421880071dfa0664205863f0e5203bc08b80490c8a) (q (ReplayFast.packedGroup 6 0xf9498b43c1a62e0f049adc1b105714d0e1078118a677083c08b53398bf2143a999c327255d4cbe41c83df262e4c860fe840ea62f1c5c42083c3078a094c19e82b9005a4e62986c841107217e43c78826a6171b643824c278f46309a97ec6e31c1d4bde420883925ed25b64a5896ca5f70ebc1ea819f29254bde41492ed8db21c1a971c72b0e47412c223471f8e461c7a8afc33d0785394e9298e53247d454e8af851b22a54b5e00f802d01b916e628385b8915f05ac45752c987ca0f0a961ca3b184d4aee0d48f1ea55f210442385030f261dd2954c5070ee915d628181798af215d40bc844ea52f108420e8574a51b05ec1c292ef0ee7094c21087730cb9488e0ea80dca3eb012404f434186820f0a85cc251049e237a805c5030ae93c6e38e87211a9b05043834cc18a064bba65accb505fe2f3a1fbc3f705fa0bfc6604a57a30a0c0468f414182820e74003871d14ae485265acbcf06022d4a5e7cd13062e2cf252bc39902811e7e3cf831305fa2d223cfcca506022cd20a0c141179e4afc003871d1792050685c80070e36210441c8bcf02821c0465a86b90e96130c2718a5705fe35343cf8829104e0f242df85ed0bf23c6c6d48db11b86317c649821d019a0684a2e892a9e371e7c41c88470fb2408a6a6ca5705fe001c85c81410e0232d435c874b09c62f3c6ca858d1b35295e00390b902821c0465a86b90e96138c2618bcf0e3a210441c8d131a5e3494113886714ae1e7c4148827079216fc2f685f90c1234b46218959019a1fa42584a57a172001c0a08701196a1ae452b874a99d302e415c4cb5800e2f3c655c71d242905060a08bcf000e1c7464fcd3505fe36825e7d0b929722f3a61bcc8f2886324a5e7cbcf02820bf41cb8cdc979f001c85c81410e3a52e469a4a578e3a138c697858d1a51050685c800714720502479c7df034220240cec19d039122a642a83d9044e402c13243f79a320c4464f414182820fdc95f800702824aa21fbc39707ed20ce5df82fd179d0fde00381410e3a07ee5e482fd176d05068fa80071072211c0fd8140865308c406e41418282001c38e8329257634ba195c32b05fa488a195cd1f06223282194c141252d0abe2628d9284cb0f641fb4141a3ea001c41c8847028207ee35b874b0cfa1f620a0d0b9000e513c38d870f251a050417e839703170ff46748cfb0c1e2154618838707be30dc6558f1b19690506a27871b0e3a197c3878d4d1a76295c42a860f18620e1c1cb83df1896341c6508d0f043a067c1fd81650f5a1f84610896912d620cc45488e503f623cca608ba501c6508c142832b06520abc0c5814104c94a36946839705fa49c62c88cdaa3eb47d493892af257f0bfc5ed52afa3ea001c954c71d179147d68fa839f255249c495792bb85fe366a957d2a9000e1c7469752a9a4e24a5e941928d800e1c74942c5911a654a0e17f9022a4e30e5c8fa523ba4760c4417e8bc6a4772ebc17f8bb4a3eb001c8fa871d2476493e17e8bc8a47747d45db522385fe331a8fac0070e3a47d490a521ba4360c4417e8d22a437329417f8ccaa42b485418882fd1a25485664e82ff197547d685c800709861c74a2783c923ea0bf46978d25045250443f083df1a1547d61e48cd7199e08a4a0887e107be32ca83bc28d04fe41da8b6d16d238a09fc8fa4f1b81ce087478d4f9b833e3e6a8b6c28d050e45b28f4c291050a0a2c8b750b9800e1c748f490b905fe2cf285cd0b923d22d4a903c2bf2105178642a877f0bc147de2c78b58839b03341ee8143039947a600390b9062e0c048f44aafa55e2aba8f4c71d1a2546165af82ff1689456e58482ff161545662f89406901f1eb461041cd8df617940e6819d101d42e61cb90b8a23344648ac831105fa2cea8acd11916420bfc593511986260c5c1808c9aa173001c38e90b921b72cf417e8b28a173001c38e830121270c4c64e4c3187d650e205ec4c51861001e05e83992126001c05e90b903320e5c862cbd105fa2f0285ccb1306260e5c5e05093817a0e6400380bd21260e5c824509383320e5c82fc31506062eba824c31506362c1a7cecf0d28313df668083131731001e0038173017a3e749a88f7d000d3e7682480bd1f3a417c7f8cff120f30e5c67c505f817a0e5c82480bd07363e742c88fb8a0970e5c25d5049817a0e6c7ce9049072e0c5476450499f3a02f41cb859109a9410e9d08608a06b461416190ba9fe30c4c5c94fbf86362cb2764c31b1661135618a84d499eb161c67a4c5580c63b2462a80869f7333fc1898b969f6f0b0c8554f9d800e02f4a5c817290af4c0c42b4f7d904a1d6a7aed34d02e5144618d8b74817b02f477e42f196260c5c5ef40bd817a0bc42888f59012e2fb2288c0070cea19f441c88470fb2144418b82f1000e20e47368f1516e608fc31485f302e53c5670486858b1e37b2288cd9d05e30c642888f5905e202f40038173063219d433e8685012e2f6c11f88391b3e163c3148f078be63652178cf590632366c05e800705e2025c18c903517b50cde19b8f1e9cb7396c148828d20d13bbe0b28ba49d9f0c9c5d24e6384460f449f94e5ba38a0a2c84940bd817a3bf24a8c867264225425ddcdcd17be249e2c88dc6817b001c05e82f18cea19f434240bd9eb23a2c00386810cea0a9c493826b04be2eec05e8173073a358c9fc8bed18de) (ReplayFast.packedGroup 6 0x209455748b191622d2418b8d2291630c0417f8b62901f01b4407879f872e1e7a407ce6d0a211ff6036851120961c5c9a8814110722c5c9978359093a1c2c06d8aae8e331c6438d88470b1e16244df89bd16d64da45b647cda1262cf2288c18b297214420bcc7190e36211c2c787cd02f22aa46f58aa70a064e62288c51106020bf42c8880e8317144417e870f0b221ff438d88b1289e0e5c0c58cfc91630c0417e880f872e2cc23fec5910a220bf40e690788b2b2c5c1cb8c388a2301b42ca94b9072e164428847218e42447a3d7c46f0b691c86162912e8b2b20e42ca823d081e0734036814109aa0d1c2c88a5514b24e642c78d3d255e16246a2462da7322a8495784f10a0e1624a388d428b2b073403688390b2a18b42c88c31189518b658b8c4c8b2b0e1c0a0870f043a135438d932f0b222d146a78d3b1a0e343c42a87e10c1e03841fd8f9a8a232d141898ca089ab16446a541cd839a01b44ce41cd839a01b4a5c92e2839b01b41818315039a32941cb87ae839b01b418183191a26073403692e306064d441e4858f0eb618b469a8d290bea179c26f8c431a5a349421f8d26893b1b8c15b41cd80da0c0c18c81cd0b22347a0e6c303062a16441cb8ca080db0734036871d17d901b60e684d500d9073638e8141039a127439090b90a224bb42ca8aad2585165638e81cd1e291446390849d039a1354288871d0282371c38e8e7710c2089c85c871d15f24dbc3fe8a3b25ee0f2420488ff11664bb471c930d0b2a32542df85ed019a072c0d08e6e8ffb1c7460947218e3a073426a8e69093a14442ba871d147e27440a08b230e3a1c8418b858f17111c8638e86858b1e36f22bacdc7062e2e4a24ec1cd0e3a38240a081cd093a42e4342871d0e4a1c9c4238aad26de15d460146858e3a0734342449d893a050438e930b039a135441c8e690e420c5c5cc822704ca23fc45983d90b1e2e2498d80db163e2df42f280cd03961bec0d091150bce2e42390c71d09aa07347348141147e27449b7849d0e422d841128dcf10aa20e498d8c611b56179406686fb03f235cc2c4833d255e3702390c71d039a13546de858f1cd112760e684d50a221c740a08e7715f22bdc73c8dc710aa4dbc1ec8227081223ec4728c130b1239ac6608d690f5a05949998374839b20e40e68721093a08fc4d287fc893b1c8485c81cd06321354288871d0e4e05045488db126de3c6c4078a3b261a4bdc2ca8c5f079216fc2f6821d1b8636a40d084570df2131c06681cb11621272407c31909aa14444074721839a0c6c18c84d50a221c740a089d1147e2d7c3908b23a5da4b0a390c4d511220c6418d91f68953050497641cd863213542888141039a12a439087fd12d320e498d4721a1721c7498587210e4e21045488db11b964dbc37b880f1b52131c2dc8dc308ae11ac2729286901f37243c9c58f1b7512a60e6831b06321354288883916be4c6c42084d506320c6c0e68b6502821c7451f89d126de12a43c98b5489530f4c2548b508f270c6418d8b5916ca1bdc3938b570c1e050438e8a3f13a24dbc448885d011e210438785e113260e242548b4b101e2d420e6c319062a13542888141039a42e43fe89690632368485c81410e3a4c2c18c87271082211c542936f18b21bdc1ee8b2307e61e4c19e87750a0e364c6c8843f1b312c8e6c98d910bca10fc93085e71b3125a63938841108e372462f8a91198e36c46e5885d07ba4dbc30786f70f260e246ad816512d21f843ef8d712092370a4b4c7ad07f62104387884712ce25a44c988e510162e942e983272552370a3fec31909aa367c26a83190b1e36520e6c1410e3a4c2c18d831909aa14443938891011e274451f8b5716be2d9458c885d26de183c37b83dd039a24643c983891696059459187fd07e60cf4957858916b51ff693387fd24c12c8e2f38b5d087e2d523fec7ad07f6210438788470ba61ff45ae89690a0e23947678774839b21743bf81cd16a9135638e8b2303320e5c26a4b2383322c8c38e8fd696472c8c2888199195939b61f69350995b1c747f84c2185aa0b4c8504bbb8be61d6a591c19916452c963bf81cc96470e5c42e831b062a144438e87270e1e3efc764860f26a20f241c38b2307da0f7c3d68f7d164a308437b8993195a2ec2288c5110e3a2fb45dd851100d92eee0cc8bba8a231c7430c8e6d0632408c28890b90b221c9c3928141108e2acc9b7900b1fb649b2805c7c920064a948058df88a2316442884fdb8c321c747ed52ab80a6028a8dfc2c522e944f69559374900b0b5415f913c89530f9440241f7844618244ad895911ca1fa41bb81f70951201619e88048b7317bc2dc50498a0e0cf43ba4fb98b0a330a5ddc71d1f724f1c5dd83971cd12eee9e3871d209246fc30c871d062e2eea9e3cfb9278e0e5c44853c786360c648248591161541261cb8fb98e3a135482485911f71412638e84d50b2241227dccb1306262f0251fca3f139a0c5c5494a3f86320c6c4dc49d1947e2a5418b89d0947f0c6418d89ba936326c418d8a3e89ab13547dc4f7d9efa0c5418d8b36a7831a4c36153b9804a113a9d0c81f0e154e3e2fb937f87e220b29b9c73b0c4d0f061f383c0a6db183c64787e512d90f0638b8841067a0f029b4c57527314c7e22b81a30fca4c7c2d584f1064e2a829b3d32b01be013408a53178352))) (q (ReplayFast.packedGroup 6 0x1b8e5ee821d18bd1b866cf85911b351a1e559868595521614551462b8b0a34aa2f2c5e50ba638c22f0c47f0b7319ac5fd41cd909e2104426883903991656370846e8a23175406d4507a12a403226ac399223101de03b844e893b1f3418090da88bb02cc91143c1a40e41ba1d8c1991b8d07e637182b8838b0a148b882c522c901b60e281f900da0e6477e41f9838a01b41cc8caa83a302ec10c41cda70a09ea0e3d4451c1216146fb41c5873a01b20bcc58516b5059e0e880dc80db01b40bc8167038a417c862416782ce28e40368179038a07340b3883303f2071a132c5851819071e42f923b289e30c41ef94b9038e162c5e541f9a476513c1ef94b9068e48ec618814110be071c4f189e527324abc2c28bcc839b2f4c17e8bc2838f0bf45cd8bb30d4a2f120e2c06d02f20e5c0cdd2bf179105e60b3806d107207340e282fd02f2066c7f08cff047a103c2ca83df29720f2410e8cb71a0221540fc85e519c9066e0cd8179038a0bfc0e683971b9a071c4b48926838f0e5c3428dcc833705e40e282ff039a059c1cb8dcd00da066c0e341cf83fa51920e3c2ff124d066e17f8839072e318410e8141108208fc0cd92ed1b56309c0668dcf10aa0f742f286fb1d2a07e46e28d730bce06d431591150b76137c370910e83370bfc41c839718c2087454a8a9307fa05044208dbd0286066c6e792ed1b5603342f181cf105a20a42f487911b8a1c7c30581a11b66071c07387e9117205941c48d5c839f0bfc6308dbd1b56178c0668143043a0f241f381cf093a35cc45682ab033e23b44ce83b107821f9489d85e91b89066e26a8daa82f301b40bc819b04ca30c490d419b82f21c6c0e2816700da066c132c1c505fe059c1cb8179250628e46e4419b85fa486c61d8ced289e52e41ef821d070e340c65c8caf0336067c0b28d0511e1062e6778e0482f3059c0c582650e3205040bc42af9b360abc6c843c180a203740148160844b308c8cb82c122f9062e0a08167038a0bfc0c5826507823164112817887f34b9c2ae41798b2205e21e0c3c102cd09960b383c102ce28e40e282ff0b221e4a0c5c1671472062a0fcc19b033e0fe447882db27dd062e10e81b90e2e1c6c0e282ff028221040c5870b04ca16446e58a8f152236a442a85e52732033437d81f91ae2117428381b50b7a4b6488783c5078e0d3c557445d9b5236c43008dc308d61a1a132c18b038a0bfc2c88dcb1b7613546d441c5839a01b40a08841107207146a8845d189a4bb4132934d0b224e3c7f9426580da07140e68d3908ba31346a888391aa62c5c37d8d21044e0f6413288f9130e178469f859126363fca22ec1cd00da07146a8816708ba354c2dc870f17761442387c8390b223fcc11f89a48b7307140e6806d1aa2163c69f445d843a073403681c51aa2059c41c885508ba08fc69c86fb0bca03340fc8d1109aa34fc2dc8d210cb30f7c9a845b987ba215410e826511f2261ca4a86290bce352226ac855164911760e6806d038a13546a842258bea2ea20e2c22502ce07141e0ca390a2107160368d33038a059c036814108ba1c3c2c883c1079616e431693171a1d16e63cf85b887831ebc11388610282102447f88f711ea23b43fe862d14aa29649cc86590cae1c6c69d88390782343c1f88791275a4c7c6a347fd8f5e1c6c0a08c47189616e45d485bf0bd23124647879e8f5f31143168d368f3f0f0461f470f88ba31042c88d1f0c5b17dc5d4445d82820874316886107ae102447f88b30b221c3c38c8a5514b211749cc47198be62ea222ec7170e36210469b80cd0e3211741e08d0e8e3334dc2df85d11a8e141c96f87ae8e1f28e42c78d3c8c5b164451c8d1e8b7328245059398838b01b40e28d32895f07fc99d41c580da34d438b81410e16071438d816700da20e442a8591095e089c1ec826511f2261c3168a39108234dc6258a5514b21bec9cc85b91a8e173ca4a462d87b2059c0368a391a6e34f437d85e0895f345c68f8d15188208fc2718ba90df63234a3a846b1a3a115c90b82c10586494c0f39108838b059c0368591147208740a08d1f14aa353c52c886104ca4e6447f88f50b1e34f469b86fb019a17940fc88a91a1e1ddc19e862c82cf12bc0b3830105fa2c1c036839703891a962ef819b07f223c416d88b31cc512be0368167161207141898397175d07168ad8301062e2f1a0b3c06d02ce07143fe879e87f30f740cd92b3176108960368d32838b050422388b1179e0c0438c416780da05044078447116226ec4d9831702ce164452b4167948629149cc871b1a2e0384112884110721e4468a84c90196059c3528c4082cf290c5229399078234241fc87911a2a1c6c68b860f10821c3c0dc83d1033e036c4de8d190286071445688ed12522524447931f095e059c68e84551a3617a428585b4937b345441c85f3184e1cec315910d03fa17449918d1c936726ec036880f1162111c0a08b3b136616448c249b390c2089c4d989b527321c6c5a0884110721e441e08b39167e0f2c20488ff11ee23d4476931f168617a49b98826937701b440788b1088e0504420883906020bfc4dc89bb273216445af879107822d4424e82ab137a1a9458c49bd828226e44dd939916aa20e40dc83d101b60334863899d16b217cc61390d30e7617443158b5d03fa4c8a4cec0cd0286178c84c90d306ca) (q (ReplayFast.packedGroup 6 0x1972286c6510a1933fe36e865c99fb21c46264cfb816202dc4694937810e226c49b462790ee189a67ac7b526c933ce0808b1e99e31d8419949bd8d9a11924a8c035010d08ee439823a8f6f08b44a8478d937a39346eb84cd1ba11c7e3c687950e3d151e20187b710a10dde3d3884706ee097c17c447990ee4fd42718547261e4ae412e8ba308f236fa677c0bf1aad33b60b88549279d339627080ed25c2332603e8cc899c31adc359865c99b740d416982bf21b1334694c827a99931a8c2274c8d90f21c7464693d126a20e1c1cb83ed07be0fd4656889d195d32369a883df191932de1db9496994b1c749708ca505e9323638e839b072e330465b863f0d32323465292e09983192432086c499733e3c9704cb7a6a21c741c383df195a0aec657c2f525a603cc13c4cad804203c413c92e099574b64655846e8ed71dbc3b588508a7314e429f912a995703c49694521a216445c87e85212225329607882ba99473be434b807700fa4b8264dc8791cc1325634c8278991b0bd496980750536322e34c8c5f072609e2634c935121131863b2876310a1317e14d939c98bb1fb41e3415d82a605749db4c5190e24c3a3d9c6750d7d1ec63d987b10cb931363da87d896670fbca2747a1846213840778117189a13840778c2f0e36234c30b886b0c5a08c406192b90e9a1d3c97386ff29d61a5c45e92a718d21faca6c8b3315d2086409181e1275a1e840a480971485313627080ef1d39312e0f580c302452cce2b7807b08a102363da857a81170234000808a8a8f03b42a3430d861a328c599830b1991312636e8472988f1a7c4284b21975a1afa186cc4706460c345904c4799360c3c593479f9e460be4393879e988b2f6401893b700e20be217dc24f05f5009600e8025013904e62af81390aad2e2632586be92332e2418b891897132e245ac4b97862e2e5a5c4c3191711246648c8dbc988322446e64c3f8c9e4ee222cc63f08b130ee039809c98731b6c3824c27908220d43a6414f8d6a1ae43f3400f801e000a0a4c6bd10e21d3a002c14f000a0522394c0630e5e19841488728984708049704c1598ba35b41ea8db4982705ac2a44c11806e3d0a067c665019d2e6639d8b98969719cc5a547fd8fda1ff259cc03b1be517fe79785fe96471fac8ac42778d4609da2cfc60f0b3d0b361668b391c0a15fc6fc44798092042c23c47a18f422c8a34ec69d1cb911e6a0580dc85c743cc171848b092611e48784c0d82161d2a601c01b0046027a5d3c04d1789258e4b18e5e96730b342c58b388d271a4c33c86c2859b37ac6f785851bcd0b2e16682ca85c70b8c23d848d24e50b8e87d847522110b3617182cd05be4292165cba721520b2c8634ba785c22e9a3c5c7cb0f152f7600e8025013d2f4e03989a0977f33ec6788589177d2f3e8aa93af0a6a146c8b04bcd8cea1c1a5e5c67f19ed17462e885dd1cad2f1e8cc8527234109d6339804704e91e2e33780450a7e4f2c3c54bc58d02037a5e1c73b02292ef62c38dc097772eec5e1858517792eee2c88cf497732f042c38cf297670b7486b4bb18cce2ea60318b18974f0b3c1719174898f131c7254b9d8abe290a0c4c0af03112e6e8c8848123292e6633f92ec972701ac9c64b8d85d21cca5b2d1e920ee418a5aecce10b0e2ee25adc1210a5235d25a8c37906d92d2e335866523a119b6333866d0ce649f25a4c28328692d1601d93608e670a243994b1f85022c7a44bc01b112d2d0e3ab878896832d048459067050641d25a0cb41233a0a248b34b4185020a3c8f54b3f9236118a003ca55297232ac0034b238f321b12003cb230d26295400386c2967b0d8c0cb4b23908e2c8c0364b3b99a2131466b4b398b0237d2558c70f039e046444a807691d737d42c18bea8f23210441c882911d61e449cc49ed99b6335c2c28cd491632ac445889ec964b336c66b8591176d2c8e3cc854a963f018458cc03926224c1a584c98f007647fa57fcaff24fe147493b4aff8a3614cc947413784a604da553c0450a7e4d82550d08d24c6467c91f803b1832505c6b34a9584b63bd2371ca9518b20f446b54227844e1b8a4aec95d13bd2a5e2e38e1e952b0f5c1e58c509523093412c80308ffb0f9c1e246e38ffa1b8a52dc01d005603723d6ca6515a2288c5628a7b15de1eb42e8936c94af2acc2c88aa894ab0e7c03649eb952e16444f5418b8316400c5ee49639caa161c60a426592c64e6c1328c10948b4e7c9ad93829487400c0c58bea844f1ff41138221174d202e3f0819f033b06744054a3f98f24d24a114a3ba9361802505c6010abd28262f68826933f43dc645899f0936125c93949fb8f220db24f1c9bb054d27462c889a8826f04dc01849bd9c9a2d9a4ddc049013526964d289bd064626ea4d2c9a5172526f66e3830b1a9526ce4d98d7d16160c3458449bb861e347a4d9cbdf16260c2c5e849a5968a0c345af418b82fe400c0c5858f1bd526760bf8b8c930f28e404b871892d30f6c74a4927835227ec1e14137909e213409981368e1306c438448f9847e03bc26f811691631644553486195fe2a5c1868a5a90672184204482d8f461e4428640eb8b221624735407f81d601fa407c73103091ff6116822304522e723e6c57b0e311ebe5f487188f3f1a6c225479383fe3c2a38bc7170e334cdca674717a52e5372387c1ff2685) (ReplayFast.packedGroup 6 0x46b26a3c28d04fe47c26a2cd45051a09fc8f94d45a3820a1c8b54b618cde1bc25a3c287216d05e60bc8b5e86130c245b08b469a872a4c19089b89a43080417c4b61860e0c145b04b47968e0c7469043b199f20bf418883b11a952f465e082fd06222f440cc8bde9a830a347174d3f8b222c1a69ec74b00da1c2c69dc86b0e9d34e65d180dc9a6b227415b80b905f134b618a82748de719cc3794d2781da0be2691c0ef0e3613844694d1b8f6a15e238fc2230b8e18222a5c71f0a951e5636f859c8e3f1c7c3ca934092cb05bc2184913a7a60012372c219021e0654050447188e2244c6b745af8dca16bc238493b8966332248ac6b70f61244e67793e308d922e628e922e86ab01c402594131b1e0274076818c825304a445c40138ac61a3420a87cb0a3a1d5c49d8013001a111448a8881122625ec4b7896506aa1e020c0c2e9030124ee3ab868d0cd2158c3e584fd127624e444289831b01346649c84fe99e3128462b4c8784d60be236ac1650daa3bba0cfc19f07aa072a60fc61528812e4632586430d890d163b68344971f157c2d6855a9577319c20749f387e227c611881ec84d3018c1428691010e389413449cf8c1251642d449cb8fe2457a0e8c2b5017207424b0c019056925464f989f1006124fe0938cf091071954323870a901f0f641e58d7e8e6319ac332866f25251b0628d85332225193e33a87030b9b192432086c08927193c32386c088bf194c322870285f7094417d43ab880a21dc38e885086d74e643a441819106099a040c0811fea06049d982db1db106060408ff5058a3e22040c08126f20b047c440819f864de47c482bf06b23cfa035c697054619ec36186c510e21d3202bd1530a6a147c93b401181023acc0088f53053e0eac0c0904500d6015c0018735109a20ec261874f01023acc0088f530c2e4cac31f86411ff20dac804818520350eae0088f5301023acc0268bc501023acc008829f1ea50606822806b00ae000c39a884d1076130c3a78217040a3bac08b80ff1a8102060088f5300ae07bc01b81810102346400184f700d6130c42682171076081430986170e9e046439a829102022e0c4e589cf010e2e44449889b10fe25dc22f8b8f0756406a02bc4931fde015c035848d12c23baa02bc0111ea6349c2498fef00d6060402b8f210202173202bc4931fde015c33790470022307a2e6c03b1206061c99a405789263fbc0c08731208a01ac0088f53131e243c44d85cd1dd603f44a892f904fa061c7908057266117360c084931fde01ac0088f53272609f42e68f248e63124c7f780111ea601ac33587311dd6014c99888bd04fa3acc2e681811e491cc603584931fde122c06186ed00d6130c426821710760814398449380d6130c42682171076081440785a11e8e3bac82284930e63045c3a680ff0e622df2407d01b127e41140d9900900d6130c426883b0c2e1d34407493fa80a06cc804806b0946081410b806b0986045c775861701fe2da2035d0291576348c7f780111ea634b40f78045000613dc3328413085624fc482806b1ef2003c8238d1b052634d480d904d1e8e3e5c64390449a6b00447a9848108fe3bac9c9904480d7348c7f7884d042e184c30b825f00d60294236901b090211fc0578eeb208a39247cb4abb80223d4c69681ef1a463fbc28b85330a5234d4823493fa052348c7f78d2d000619940088f5303de011421489051a763acc69c901b127e3bac0858abb1f2e02bc69e4abb80223d4c026835f040a0834051835903d924fe6918fef1a5a000c33280111ea607bc0228429120a34e480d804d09ee0d7c20980ab00d63de40078295208e346c5e290450d9a22fc2af8aba80d7348c7f780111ea634b40f780451a32104c123887f127e01ac8044d3d9a463fbc0088f531a5a07bc0228d19000613dc332841304921b5c43f88bf127e346c804904700d6003a69dc1812052348c7f78d2d000619940088f5303de01142148907110a241495e84f71a76003c14482671cca2fea69dd0471a36242c4bd80111ea634b40f78f11000534e682685a11f2e3bac7a382cf208934d67d290309a5b00447a9836100223d4c1ac884310763f444158d2d05b24112696c74102e5349e45e8eb29727091c5c94d2380222fd47a941b38c2a185c0d949618c26185c23a89609a3f184430b810b09d52586994901a8b9b145c29985cd208d0eae7a390448303185430b806100c60602008cd2312c20eac33e82d100223f425f0c0b51ca12cfe308861717c10eae1d58961857e3e5a460c475167e30aa1d5c3ab05a63baa1d5d04712c2346468f8d1b016a349c69a8fb51182237419a83ab1a592306021867111824c1c14682d5000651548224d35816a34d2693c0b51a3e3fbc6938fb51a6b0ecc696c89d1a45349e4b090471a32346c691853f008619c444e83ab08b60cd24b0cd1f1e420b4c4b0452d8ce214b45a149619dd602d402889609a470b548224d1f85a23f4268cc121023e346268dc7590eae34667da92eb2061345e426883b25aa1d2268ac75709fd344e2738c8d09d1344643c87489a1f09dc07b8cc89a1306ac11a85eb03d9112e9cc874e83671a5c22541af836606ba683c6770d7d11a63f7865d08d216ea67fc41f0cfa33fa0d7c1af0061340e67b81149a0308242de47f3836a500a3f7c7ef0fe619723dcc6950f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4039809f0066013c1ae845b05a60c4420645319bd201ac20281d71a3611c45d387c909425214881836f03e24f8c36f80f708d20aec28583b3076a0d540bd86e50432065405080f900e6027c019804f06ba116c9d1912d05a6427a22dc72b051a116c2a186630a62449c891848d17b9150e8e491b1091a2efa298c72b0a62462c8c4848d168e4bd222dd0a7212e42ac85d811f0cca14fc22d803c83e3521488193e301ee11c46f48073083a47d402481f0881b1b7c15d910302f612cc3e480f72746346c39584051bd201cc1da83b704320d543728851075610340ca8955213e234c04f804f06ba43e488d853f0f1e33f2285c06b0f92521488184b308e203dc0eb8d1b17b205ec5d3841d1c3a15e43b38b5088e33c8ca428f2683af075c0ac806b1b5e52141c693e088d337a420e8019297e07c61fb8c3a83af01cc0358469014203b41d89103071a47d466481f103ae2984050446980d611a4a42838b220511a6035807319920ec40768399011d0fde0bd854925dd07c66f48073083a013461d809f01da1e7c0b883b103e233221d8d48513420be20f8d3e30e4e440c2a484b30af1075e1fb87c103ae0c5420e8de900d610141278cc90d46440c259854b014201cc8fa88f90762401c5e841d7862a206c1fb8f23220605ec259857919921f04050807323ea23e404f804f00961a743518d0f00d610146f4841d03e211a449d810f043238e44cf8d0d0c0a150c0eb8b5088d302848fa809f009e300ca5f8469022d07c640d83f70f82028403991f5013e013c0258c03297e01ac791910302f612cc2bc8cc911f21a743518d0f080a37a4039841d033211a410c8117098624ec23881ab03e2075c686854316a107c64cf81f11b5639041e487b688e318144cf8dd888d306642bc88f9049e10140fe810f0462234c23886052936142c23485b10d121e6c43e45b190a216c413b481b80d60fdc88184b30d3a10146f48ca102e6204e40d881310a1181651d86049943107403583f7049e343c3518f23220605ec25985790ece1f04050807323ea027c027804b071a157c66488f914851d9e3b38c698cfa33fa5eecd51168f31a426c47c187ee3c8c881817b096601ac66493e30d3a343c6f4841d0af215241c8808e8a93101411b8093043204d405d8c4487ef01ac2028de900e652144d082f90412080407693e70092013c3b78d4709d20fda26ad19d050e459a225d35109dd0fde8b680ff091a2d9a035c06b0657135405042778ed6144a05bc4e10e9501ae1958619016e0fdc5928073016e027c02694bf23ea01ac13b844b0edd12ce34f87c129b1112e16982c305b62d1c6a7432b80e602dc04f804d009e2f74a5f91f500d60fdc13b8de9083a01b42a48d470656113c31f86490c961a7c15c84b3089635cc1ff887b26a22144557881508b112ce17e8d2e865709dc3b780ef11f212cc08b823d065512ce2598d4509020bf469b454987ee01b403980b723ea01ac65088f90a920cac270941e99430fdc0368073016e027c02694bf23ea37a422786490d3e0ae46508549065621e4a2783ff155e214440a83f4994302dca5f8073089e192415c864b0c7e0fdc04f804d17ba47d40358277083a112c6b994b918271c14557444b89c621dc2254a6191f22c9205bca61062a02dc69882fd14c302dc3fcd04119b1152667c8303194106360c681ea816f01ac6f48073083a346c05b810709c24c0461f8f27089e1a7c90a864b07fe21e49e188510a9220541b5454982e2024c11b8851259e15243fc8a61262502de68d8cf5046e01ac20e874b0e9e507c41e8d9901de348c08b80b729d62a0c6094d999a3601ac3a78877283e33d413b8cbb055e1d2c5d3916c99eb101c90a4ced81de138408b4c138126304a035c3f700e610740ac86971b5e33049d18d1b29b21b140778d2309c201ac32392b9107a33d48fa8ced264933d60778117046e52fca308aae989b177c11193ba807f00fc8578041234900fe01f804721e128ce34f87b529b10fde1fb8a32968f527c8b2828723010fde1cd83f68edf1dbc13f8b468edf430c14690a287ef1dbc27084e307420fda530d2cf10a206c43fc43f790e236bc79383f70f3a31321fbc32b247616341fb476f8ede28ce1cd8fe08edf09dc6f48073083a21c468d874f25721d3434b8daf29b203bc69187b50dba4a343b7823719ea045ca7594db0a1616c42d9846925e629845198a4704c2031268dc71b17a51dbe43891f517ba12bc08b8ce11a36080c3b78c1e8db31b6436d88509ae735cc7f04d81862e331a6bfd34b289e05ca690cd21081d35f60ff820f2862103a6b9c08f00da349a69dc71d1a7535c61759447113933fe9b7865d0dbe4b4a3c7c6dd171e19f467f878f0e152d8e5b18311166935bea2482310432045c068816c9adb1b6436f93fa9ad30c4418c8cf88b2b52142ca8d689ad732dc2068850977b2f7c5de8dc69ad34b6417a4d6790e650225a5c5350de519b63368b4b235e19848d64c41974652725cbc23f022d22466208891172d35766ae91430a6645326aec5350a6e49025dfc4d90cca31a46a84bbb97762efa6adc51b2221355e2d783c29aa71a3c6074d51891a01042144d4f9a9e0a1c14691709a9f474413f91f89a9721c42254cfd97ca36ec0c58dbd0b0e33f46db4d4982824c2a69ac6df1a69351e6a39169050e) (ReplayFast.packedGroup 6 0x23de2c78abc91c34a5c20e84210aee1e9c259816311720dd447088f711d2081c20f883f0b7a083c42388f9083a107c260802f004e00b400f895115862ae410e81a1119a3414525481b8be6206a47cd297106e1074210857703fe4b7426187a70966058c45c837511c223dc474892f11ea083c20f88470982081c41f85bd0b7e246c4fe8a0511f227d248dc41d083e130421085bd043a233448d89551de24d44542495595b2324c57a491b94be293452988f988ae4d7245cc41d0842236453146d5917210742108577041e107c94b88470982081c41f85bd11b216445118a6515de2b4410e81a107f63bbc30586d511c2039c47b8a59119b031c1eb8832917310742108577041e107c94b88470982058c259854311b200bc013802d003e279c50189f513b627fc4a884c50446217c304895b11ca2e9240dc4b3153e27bc40bc5430fd3163c559435386b60d746318a9f08421fa428d8535102e0da41a99140902f1fa4299851b083610845e7835124611fa620d84210fd22f3c1a8841b084222e491647e9883610841b48353227e147c91647c78ce63c223e0c4a31aa2246c627479f82b6156a3cdc1a9077d1dfe02385270a591d6e210841b0e37056c2ab469d805a007c3e3465b818e0ae2307ca9d09ce115c2d88aa48bd319ac7bd457d8b8630da290c41d083e1c6c26e84b888f31c7423c41cb8d3a1f0451641b78bd2206a063c0c703322a12063ca85018e072c0db43f781aa2aba0e5c1cb1862285a0e5c75b07ee072c3ad83eb073605fc1b780270c9a10742109351278a0e5c41b82791afa15f4290860f0b222c02307c321146e161452043f78eb60e645008397064227820e5c31b144d06de0638a850eb60e1c507823307d60e5c5178321286e299a0cfc38104f1031e54283f7036e031a0b8c41d0842183430789f502e22b32063c1cb191a1d6c2a58aa9153a087c55b83dd018e16fc2668c7912b21fa40cf84b10cb3107c2108a6d0fe62a920e5c75b037200b400f80d50b7e152c32c838f063619143298705018e06e420f842115aa2c0c533865b07ba072c57887f30efe29fc57c87e1189a0b1451f41cb87f60384307821f0342072c456888f02ca0e8c5004659837200b400f80d50cb1196e2648ac68cb34ed432286530e0a00b420f8421155e0aec3f98659037218020dbca8507ee1d6c0dc81b7072e1e7a0dbc39710de00b4329841f0842196c20783e3102e0aec0db8d0127c9196e38e8405040208143cd92e110a20e0432d475b8eb6272443d8c8d119a2c5c4d648cda6a223341f689d6919b00b400f81b901aa4d4432286530ff61c141ef877f90f60904016865315760aec9da8aae8ecf0d64557475b87361d9c4e943f7950a0fdc3bf875b13920e9c4d4858d11e6270a3bfc9d30eb627243b3c585138a12cc4e843f7950a0fdc3b345d58baa2bec4318b008bab217442f8af88a432bec4ff858915c90fde1fb8471883610840af855687ef4d342908471004e19342ea827907260fda2eac02d0baa08241198653162e0fac466883925420aec17a452188e24d341d283f78cae19143d2802d0ca6106c00f841f0842036438583f7133e2b0c5658ac90b961dfc94882db0a411d9e542802d003e035c3b347c18f822bf2479c41b08421e742aa47c18b8e2bd23cfc31313611e6e016865310821fb415d92d28ecf1e7c1cb86450ca61f0440d870710de009c326879b036e0f8c3b3943718a6308a0dbc02f004e00b4329864d194a0aec0db827927ca080410b820f07024c9a3cdc02d0ca61fb440a82bb0f3650da40dc41f08423b423e0c6450ca61c2a3cfc3970836107c4cf831314691e6e10093e48ecf21bc1f1932127051b965778a7b07aa23ca34ec69d0ba6177c577469d9446171450f45b78192067a2d8c5eb08e1152e393841d083e03dc2604549840e07fc0f645438f6a4a5a259c41d084205c60b8857688e306ac2db43f78836107c4cf8abc877b08b41e78e2a876316442c383b115be1ed456d43b18b0e4a5c56d4355845e05540f641d789022af209dc23307d607b2035cde900d610140eb8d1b076204ec438885106aa4eac1d080a087631a7c25987c92206521209dc13b00d6075c68d83bd080a37a403983f7290a0ec49d5844f040203c434f84710a1514c66c08b308a172ca418b8cba88e335aca1b43f783ae01ac6f4910309660d541d5813b07162c921c8c22f295904ee0eb8d1b0276343c03584051bd2440c259835510a221c443c83ab08e20ef420e839107ee0c4435d439181420e44234c31306222d4a1aacd1b077a1b9c1aa445b9ce636b209dc13b00d6075ca4293ab1b5e10363a593d103e321dc273413b80d6075c68d83bd080a37a4039813b0dbe28cc438885106aa521469a81f1089d0d5668d83bd08e22f642028de9083a0d521ded3551a1e4b4a1aacd0f0d46440c0bd84690576393c1de86e4827701ac0eb8d1b1bd204ec324869f0d4632940f8cd8307e904ee5d3806b08e2075c68d84051bd201cc3e493a30942521407b93e322061b7c1b7817b08d20aec0f8850b07660ed410c83550dca0654050809f01f200cc027835d08b614c420690b7231a47148d691d3023e123409d803c881b37a4035840503ae346c2388ba70f921284a42910306de07c49f186df01ee2f6423482bb0a160ecc1da835502f61b9410c81950142)) (q (ReplayFast.packedGroup 6 0x106c21082c721ba43d41b4851f2139009e1ba80271545039e37a8afe804f039c1a981d7033a0ebc0138a190bf22b2a013c0e706a6075c0ce83af004e07a451181250b0a28aa0f4c35301ce075c0ce83af004e07a43fd851702ae1184631879d1591009e0178027005a007c562858712a107a61d78a190b7e08bc2f78157158a2b0c63181e910b21f7c3bb81a9101229c4a478992875f2b142bf8abc8483090456e858713ed09062bf858313fd06761a980e703ae107c210819d07fa090428b857f0b0616042fd8afb15fa27fc3f983a7079e29ea120c3fd06a6039c0eb819d075e11842568587087a2b841208ade887b0d4c07381d7033a0ebc1fe8461095a161c27f8a03160a055c11781e9035210f454044ff86a6039c0eb84ab075d12b657d8add0957057c232c79d18c511862c4858513fe2b7457e8157045e07a40d48a7b087b0e641e7c3cf15090ff61a980e703ae0ebc2fc8a9f0afe2aa21d7ca230afe16142c38a1b145604944ed41d783ae4fe450b41d7956e246c0eb82dd8b022a7a0ebc91b037a075c47c83a11591075e48d81bd0cae191420d842103ae28ac56f87a5140605545e741d7833a246c0de85bf083e10840eb89db0c060e9c3f98a85079e284a0ebc19d0836107c21085b11ace2a943ef81d71472148412084f313de183c88285a324de0e9c4a484990a662a144c9885b100d09064fb83a707b22a120ebca9f00af117c20d842113de2ab437a815500ad04a620e841f084204a20dec583153d04a694485632501049620d84210f3a1e7a073c0e7024a16042c481bd153e27bc2f98129156e0f6c1cc8a848253039c092858106a6159c2568041033a109c48788a7037a16242df802f004e00b400f85f30bce25445658ac310aa06840ad8128837b039c1ba8684833b0ff42b38481095904a63ef8c63037a1ddc4048999029623d409085a6824b0dd455140e786ea0d4c20f80e7033a2bac439812515b617cc2f38ac115da2b8c09481d7159a115c21f90e115ce032451c89c483af152c7ea852114a227141878ae682530f6c40d4125824a0f5c40d4125883610840928129247248948a1851d06ae49020cec19d03ae09041eb8a84858f106c21086c121ea147487e424187362b7c1cc85831405075e0ce80e706a617cc0eb80c7150a21ec120839b14ba50dc9a38b01061e274a0ebc3db156d0676073835307fa159c256848103ae2b243ce819c837b107421081bc833b179c2f9841b0842156c09f881b1586068456587df0b7e088442d82db0339075e256812903ae0ff20ded1450ac6451a094c4210379039e1ba83530842039c551812907fa159c2568481157a06f6092851b0a66489c8a3835724b904a60dc841f084206f456f8add076227dc1d38a85079a04a453a41bd8372107c210857f0b062bec4ff83a7150a0f3453d81298fe617f2092c41b0842147c29a923881cf0dd42df841f0842039c0928ae515c6088c3f985ed14ee2bb43f083af10b20f5497d88ed027e264c63187771011049607383530b5204942b3802d0ca61084094856321660f5c16380c705724342094c02d0ca6107485682c707ae196c8654125824a04a416e81bc839349bc2b19268837b107420f84212366158c8de4129837e10740948563037a154416e9124837b158c28b841b083a06f416e91a2837b02ac20e80410902109c482891108ca18e49b082dd237504a628b841d084207242a8812905ba46da094c1bf037a088c2b583dd0836108409482dd235104a6055860d082210840208481084e2414485891112f6119423086310c7218ec21e84ab0f0221fc81d8128839306fc21082dd2251049611185170b7e107421083fd015612b40208481084e24144858911127225ec23289bd08c218c431c86d10da6049492284a327761e0492e8ac90f2e2b2a092c2230c1a145c2df85630aca13fc7e38121024a07248a288ad0aa2259c92588590f0112b620d841d084212b22d4c41b083a107c2108aef0fe617b453d8ac515fa0f541fe8567090212b691c85632465039e554837501ce12b417f8a9d0a9629222b3c41d0842437c2b190e4895b2a1455185870d0e0e9c4f740e78b3206e41ba83530b7e18040738afb15ca2b1440d845707ae0ff620e841f0842490c2b1924c81cf068420d842104461f741fe80e70b522b22073c223034213142568a850ace0e9c0738aea895b131422b82230342219c30489571292238449484ac91c3106c2108aeb0b531e5c3cf4567818e2a141d38a5c895b16a42d288310ac612b21fec657005e009c322802d0ca6193400f87e312a2115c26280e713ca031c4338609139e255c4188929129212b42b185a481cf115c1fe8c930e2a039c495859f1296159c2d247dd883610842c38aeb15821e5c2ad813f0fba206e1cd8a848fbb131411181a110ce0f5c821437586ea150c55946d58b1a08a41d885f915922c1426287dc86eb0d4c20e8421096615dc0ff820706ea206c2c8858b13ee1b5445589da8dab16fc0dc86d490370d4c1ba841d084212cc2bb81ff040e16fc4ff858f15ba22ac36a4375a52e1e9c20e8421096615dc0ff816311720dd447488f5041e107c42384c1040e20fc2de85bf1036238447b891b0c0624bc4fe89f5191e249c4f4492f8b1e2a7a48dc5f5142d23de25988f911ee17d450c48f9805e009c016801f12a1) (q (ReplayFast.packedGroup 6 0x17d49fc87a5179e2a7a0b8c057018e2a8c55285e701cf0b7455940579536031c5518015005a007c43980570be6179c2fa80d71faa2a74552845f01ce2ab20b1c22110ca25a2073c457043e04a202bca9f018e2a8c02b8a1701ca0054016801f1536035c1d38a85044221cc7ea80c30b7e2a74556886501ce2a9432c81b728b62ada073c0c71546166422b86030f32072202bc0c7154606f454d80150372078c2d88aa5153e015c064c41f084213cc22b81710a6a455a063c0c703720d4c259854314ae27ba063d2d7002b005406386190d0e039c06381250192038e2c389ee81932a8c00ad297107e107c210841d0aee081c2de80c7019207fc0738619002a106c45586010f46038a073c0c701ce06740b184b303ae088e2c683ae83af0ec44fb419d8afe161456f416395b6162c57540e7818e150c551857f153d038630c86570c8a194c326824115b616343f140c9818e005420d842106ce0d946318bcf076227dc25980c915b5031e06380150836108407080e386be156a070c3610029031e55480c7153d03263228653157a3af407040c78192160455980c90742031a064c0c909662a8a064c0c90a862a8a064ca9f0192075c57540c98b1e27ba00ac01501922aa200ac0151536038437680c90ac2106c210857f0b0e1a1c4f78a9f0956038c40f879e81c7285c11185bf156e180442c80e30b321964405813f08c9038e1ed83a7150900fe43184cb0e2600fa070c41b083a108407180e102e2121c0ce90f481c7107421081630252120488885632201032654d80150192039c07180e102e22ab4163821f8dea2ada071c0e3002a03240738421043e0b1c22f8163153e12046ad42c790da06dc5528457137e3f5454e421f81c6005406480e70c8a194c0948703103e06dc5528a9f039305c420f842109e614cc94540e3802a0324073841b083e17cc2f3845f05c6188c4df8fd5154a2adc55680e3153906762b190ee82e3106c20e841f08420722070c49908fe03820b1c41b083a108493b856324d5039e51c89be80af07a450b8a9d27f2148402b8ab68193032454e854b0a4229241878aac819300542df80e70b32179c0db85b1142e087c06480e10cb22a7c55b83d50fc216dc163819d11661ddc23f89991019039e00a8aa508ae032c07040c7818e039454d85e70a2e28e42908aa503d22a744df845701920382063c0c7156621cc07285f30bce117c54d8aa5156e2ab437a812908ae2a742a58fd514920c3c4df40e5837a27ba071c4570dea04a2070c41d083e108487f85632209031e2c489ee802b005454d403f92d6257c38f402787622b7200ac41d15464a5c423841f084215dc10784c1040e20fc2de88b907f6058c259854311b2009c2df84110836038406385d501c60dd40b881b9043a18040728afb15e62b5c58084d10e3e115c4ab803f12920052072c1b9083e10842de83270b222b4457c87131e3e1eb2071c4b30a860f3a063c0e1154612cc2a186570c8a106c21080c701c6117c07289db140228142fa86f513ee1e9457f40e58a8607a422f86570c8a106c21085170b1e1e9458280e71601038e25993f90be6276c40b8a1a818f2a8c0708027064e038c40b84611546009c19380e101c6205c94b8837083a10842bb81ff25ba058c45c85430b7e039421e821d09860fec208841b083e115c01f8015129e254c496890113be031c4668a48818f2c1452e8b01087e0f6c06340e38372107494b8847083e10842bb820f0982081c41f85bd11720fec3d384b30a8616fc017841b003e280c4fe89f514022174389936d13d20f0c1e4843f140a17cc41189f702c22f3a070c41d15464a5c423841f084215dc10784c1040e20fc2de88b907f607fc0b188370966150c01385bf07fa038c96e8a390986075c25689fd13ea26a410f80e0895b2a8c20e84210aee07fc07181d7252e20dc96e84c31472009c1fe88b907f6058c2a185bf043a0394070843c88c317cc54f443d883a10842bb8207083e4a5c41f85bd1549038620d841f08ae00fc07040e5883a4a5c423841f084215dc10784c1153903860d0860b082200544a78953125a240445b89df01c226d446689d281c7009c55183fd0372107494b8847083e10842bb820f0982081c41f85bd11720fec0b184b30a8616fc208841b0bfa145c0b8821d01c62bec5798ad7098a115c01f8015129e2524496895713be182452e8867018d038e0b1841b083e16445778ad108ae00fc07184c3099212bc4e440e38342182c10e83fb082200544a6894f12a6239449688b72982277c070825f14b24eac4e440158342092c4b885a51062049c6c4859f1286038c072801482e3092c208841b083e27fc50189fd13ea05c442f82230342131422b871f007e255c4a4888f0b4a038c0728127111236221fec4b30a860d4c1ba83cf902e27fc1d7c58b14050dd620e9297108e107c2108577041e1304103883f0b7a22e41fd81630f4e12cc2a185bf06ea27fc4ed89f7140627f44fa817110be17e42628457140a1f7c4ee88e912d61c541bb89e486eb10742108577064e16fc1ba859114462b742fc8afd03fe081c455815f07d6318c54287770df622a21bac41d252e211c20f84210aee083c2608207107e16f42a185bf15f628ac5798ad70daa255c4a48c8f25922a021a9c1d703d3246c54f41d78a861fa425989ee833b) (ReplayFast.packedGroup 6 0x4ef21aac01527310d4e00a8994864300549a0431f802a49d218ec0150fcd05b600a816c82d700540b54177802a05da187c015256100c600a8030861b005432e430b86160afc867430ba2fa0b0c85842fb85f64ab2183c015080a2e8c457949c85fb0b4c16a90fa85f70b4c16a911c85e7104c6a8804127d90b2e33592f8855703140348218851f19ac3e0424d8fd62822120c71d190d08ee43c930e844718441d541e9816a32da06bc01505ce087c9db40658c16019206ac8590d4900b62f185d080570a3c5d840258a6a244a00ec21f01aa009400e823b0056195418082ff269a26e41658a8f0f422a1c2378a89164600b45464025804a094410f80d5055609348ba86470caa1c1c18740d584a6094411d939f0639009600e825304a208ec9cf80250446130ca0580d5079607a43d0824081ab0354012801d0476088c261940b01ae2a3c54387a1098a2a22120ca7914e6131453740d581aa0092111c2fb004a094c128823b273e09049a582228483009400e825304a208ec9cf802b0caa18b43d08b3308de2c8c535821f07962a1c5478a890afa2a32077c0ef11a507a653e8a6f09a229e206bca93150e1344547402583d20c2c12082f301ae009451882cb151e0e741cf89ea859708ec435801d043e00ac32a940b09ba2a1c261846f15122c8c5468c370b924c6c545424183d20c1c10f41e985e6035c1e589b881af094c128823b273e26dc06b830b14d1035e01294390039009600e823b269a007411d821f05ce4fe44d280d7073a0e7c4d9859110c1007617e825304a208ec9cf801d1422087c12686470caa00940f48a15289e296c38382cb05560c820f4c25304a208ec9cf8240804b094c128823b273e007401282411429009600e89ab04a6094411d939f1422087c127838707320e5c0128a0d13b20c34503401d8476296c00e825304a24e7c18f8a69048207a2185c30b043d0c8e436942e803b4d4400e430d84c2020c18683ad20e50c3610f824f04a20984041907085fb296c0f4401d803a0b0415f82fc858f307410f401d84a6094411d939f063a0944126801d07a245d452d81ca81ab4d2c11d401d803a087c06a83031449035610f944f05fe285200ec02b003a0354186831f142a28841cc839b058d0c8612682511766460a18fc3d103d10c3617f821e8613087c17f8301137108ee10f8309055608ec1288883061a482a184c309063b0bcc10f82ff14d10c36128824d0476087c15582d522e90c261868308861f0b54905430d84a609441df81a914b50c260f4823b956a0bcc129825107b20f7411d879b14290bf610f824d049e09448ba82e922cd0bce17d839705e6513c10f82fd14790bee181821e85e70e5c60d821f948e093c12888df043d0b1e4ec859114510886126802b04a200741fb421f858e291c110821f05f613aa163c2c7148e0bcc127825121724d544d789cd072e0c644dc42f3861203e41638a47049e09445ec935505e620e4100830d1462103c126864700561954128801d162e0fb406a8c12861b0c241cb8a828613291c1918aab05f7093c1289354858f291c127825126aa0b1a16ec3f106a90b1e523822121720b7417d82c7139a133456942fb849e09f4126916d09260e6c52390b905f6273418e8a9285f7291c85c831f1a850b7652390b9043e2bdc19089c6858f087c523822105ba0b1c4e342dd843e291c11084d7099e2b3a163c4cb138109061e583d7142108ee54c83d314d1088e54983cb14f9088607b872705f5087e52390b917b2093ca42825126aa0bcc10088390fb507fe8df919e83d3093412881cb03af42a4161917483970afc16990c6839308d42fa81ea837b0fbc9a941b79c7638642658b7e834f2cd45978585166106763398b1e82e31a6414e938882c70f0c1df86e71c1d0586077943c82871cec3a18c608253381c2f28c6c824b1a3c33382830d59039e022903708550396027809c81c700543f887f519c103863488b9281af0c2418640c98f3217ea063c9110311015e3be87791b7100be3c19253247e11f4930402d898a15f2013c6651b0a1a349d8401f87ca520a00ac41b0842005400f84b3004e00b401781d6805b009c00f84b30a86088a013c41d0842007c2bb81ff002a4a5c41b86290966150c20d89ff15f6163c0138555005a1e8c57e402d802a108420d801f096610742bb81ff252e20dc31489ff0a862bec2c780270aaa155c1ab813f0eee107c41f85b5040e1fec42a84710396288c1b4821d07861b9200fc02d002a007c02b823b1551015e551801f01ce00543ad402d9546007c00a841b084215fc2c2802d0e362b7a016caa30afe032400fc0150cae1914329864d005a015c3f18ae5003e069c2388aeb0b1e2b6a00fc0150836108400f802f9d6e155200fc057143a194c32686450cae1f8c00a802f0836007c2108adb02c2050c8ae91510a32453a02bc01500ae23cc072405793de1624559402d802a038455188f3005900560638aa3002a038c02b4015818e00543438aa300ae15fc064c125153d015e00a8aa8805b16142c38a02802b005402b8a390a42031c551802d003e1a7406b81b90b622a9454d81e901922a7202bca9b018e2a8c02b80e70be6117c28b802d002a007c0ce80d702e2030c2df8aad156e07a437a812902c6115c5428f751539067602b80150cae191420d842103c6)))) (q (q (ReplayFast.packedGroup 6 0x4e608d80a9005a04e40ad8b9e827302a43088c7d0b0e10da08dc0a90b7e0814106811b03d604e421c819118fe06f42c38b9e837b02a421c831918b60e9c2c28c80832316fc1068205023607ac30980a90272171c719813b005a210c18c84b31b4d04e62df820d040a046c0f5813b027202a43088e3918fa070c0e08ed707da11da09dc0a90c22184c09d8e3d1c62174c63e413b8876320c2e28c7a8273046c7618331027219d438386df0aa504e616d8f288237064408d81bd02760cc42df86150c26225c01692c1027106f6421883b0b7e4dfa08dc19102763ca405482130c22184c30b8e4102363fb421d86f71c6e386c64185c10996389c78c84eb02162afc2c38c008277064430980a90b7e184410681bd06ce39042368e3d1c62174c63e813b08ef0c646d4446d8b7e06440de836701523fb42c2858708da171472183a1180111b63098e3507422fe221dc5c70bbe38da1b3c84310761854309882d104d06f60c886130c2e4ca42df8843107606f421d902108da184c30b93290152084c308811b1c821bdc71b8e1b0b8e132c641901709d6042c55f83671d5910ee0c881bd087602a410986110c2a184c30b859b1c5238cc7188e13099611dc71b85df0dee31ec81684eb02162afc242c58717f111de2df8843107611b221dc5bf108620ec81c843b08db1e8c413446b908616fc259443b8152084c30886130c2e046c72086f71c6e386c26590270b8e13ac0858c83157e3abc1b3c187180106f60c880a90b7e08141068613005a07b40de846b20720d9c81c80a90b7e210c41d8827207e200429e8e2686cf184c054846b06ce0b547a741bd805a184c30b9329015216fc42186112032149470f8e211c46171471381bd0632368a0c8c5bf108620ec0b9819110560fc421d446b8b36149470f443b86d606442df86150c26225c28a8559005b02a4309802d0876176454b443b98f6170463b436b8ca2190c383419182e6184c2df8615040a083433e88210e0e07b432486510dbe225ca5a8515267e16fc102820d03da184c30b9329015206441b58f131f9640140e1950686d716fc102820d03da10ec251836a887702a430886130c2e384c70a85c718e90dae3088617131616fc102820d03da10ec1b58438887702a430886131c6231f42cd81c31f9d0dae30886170ac6139481341919f9a0b047c940a983220dac3088617087611dc23e80a908d6064421d836b0c22185c272848508ee13fa235c19106d6184430b84e508d9064630986171e8e0644235443b86d6184430b843b1fca1224642443b86d6184430b84e508da405ca0284911dc50fa633f870686d7213441d843b0e9210ec426883b0e9e0fa430b861306d611ac308848f09e63f92247c3e90c2e184c1b5846b0876000c27b872b0c22125c3328ee309ce03e40858ead00760a4435589751132021c241c06100c6016a21dc3e90c2e184c1b5846b08764b042478fe5204212243a09016887710ec77187410922405a1f4c6170c260dac2358477090a120c23e83e90a321d0421d92c11fed1466426883b0a321d321f4c47d090a11dc1b585bf109a20ec3a480030c22185c28f8edb1fce139c0858ea70a423d040f7835f0d02014c9c9829101f2105c106870b072e0fa47c587fd049202bc4f980370c2a185ca5a844d1fc6018c04386e311263f1443f834f023e3e9a1f4c795016a0fa406e452182163a9c14880f909ee1cac3338039057e3e2ca508ce51fc6018c75c451f8c22185ca0284f31dc914667f384ffa80a3b921b5c36b0c92194432a835709fe184c2ed85c31c0113fe1b586490caa19441ab86110c2637ec2e78e0689e7403c273449b8eae1d6424acfeb25d63e9a1b5c83b032210ec1b5848f204211f47fb448f892a120c7f2446d88da123c241901688db408423b902c86d7190432a865125820daa21dc43b1dee1214810443b8936120c77141918c82184c30b932908da064421d8ff709363b6a21dc495092e3bda016c6110c2600b46448c7d0b923242016c6110c2610ec0168e20887310e421b44dd970e4fa458e443d8802184443687ed0879135e294852b247e3cbc93344d18092519a267c5db0f6d13361ff88790ed513266ef858717c51316090852909f90c26485890712f622149654221803a088426289d507da0c22262c301043d088600e822107d60c22110c7fb11060882105c20b0406312a132c2650ed2258a25bc07b131912ce43787a307da20aa256c0bf0dd20ae21f4c1a907d227c2255c3c704320bac9ed4407880e485418b80ed165107d642d86fb07b212da0d0c1a127ba07d47784499897a3322249c28d0cce00e4243c06302023bb476e4001800200340a54471907620e412f80c504324a6c0b7816b174609ea0b3c0b302cd11be88787f288cb1a6412786770fa61f3c63086e70619118634c829d0d85117e358862f0d5d10fe01b8f90887b1a6c6234015802a352a210c01519fd107e00a8d6e883b0054634441b802a5222208c01512290ff600a87ee87ef00543dc436b802a0daa0d7c015035d0fbe00a8c4487b70054a2543d5802a51220a7c015029d0f3e00a87b082bb00540ae4137802a04da1e5c0150f210efe00a8a908763005438443af802a51320d2c01503490eb600a88ee82a300540a8412b802a04aa1d5c01526dd0dd600a8e4e86d3005471f4357802a) (q (ReplayFast.packedGroup 6 0xf343f280a90f6d13ae30883a11c09095e0218113087d032634888be808703240bf802d00221bbc2758feb01060d840c98f411e1e048427d80431cf64ba4462825709d6020c06481931e1e13ec1b08f4102fe00b400886ef1fd6048473d88a11272185c6d78fe3028a0d347d340c98c22185438c802d00221844309879d0191095e0018257001d13ce01680110c22184c3cc94d4894f070455343d38dde4012109cb611e71057e28b86f2827700b40088b5b204e1bbc975902f16c23eba08dcd2d015f0c4c26c40838106046c75f815f042602bc74b87c50faa000c007854b09ee50d409d80471d26129c75342138426184430a8205167a099208dc15f02363a4c29b843e82371ddc0af802d0022151475787570a3a046c1e984a7815e3a5c01680110bfe53c474782e11d750f4e0578e971d4e011c290411b8f8a046a0afc0af1d2e00b40088517094e19c40af8ea7008e325c482890b11ba25ec27985451d5e1d5c5a1835b06963a8c74f83d3182d13ce0578e970a2e1ddc0af8ea7008e325c485897b120a23744878e7d1d26156c27885190eb22d8429081b380ca00220afc0af1d2e19c428b802d0022153c2a08e931d5e010c3ab812109e613f42b18eab1cce06cc00184f70f96057ca1a44f38a2e00b400886110c26250c49c88a713064bc43af8b42894f145c01680111d7e15442a68e931d4e129c0578e97005a004475f86ef1d5e048464b8905121e237445384f30299152e057800302be003a279c02d00221bbc757835d069a3a8c74f83d187a21d8419a44cb8c2a184c4c244c9805a00442a2834b1f65120e01680111e9e151477f42459f9e4bac7d14113805a004427d81131ff63cb428d8545207d044e27d802d002214cc28e8f0f0a8a3faa041c83b109203f421f80831f62120a07ec6110c2a145c16683a111d615fc2c68be68107085c102843f090603f406181110c22044c5b883a1073e2fac0418cd6822703ec089418187420e6c6cb858717b5044e30a8b6d0b0e0e8458640fd887e120c26480fd042e184410286170996060426184a3048a044c3c64181815e13cc308861703024b047f384e50e820b547fb41819db6060477242458c26185c96082448993184430a86171bc20e8426444f39d8e4b047a044cb887e120c3ea87c5015e00ec0cb8f6303824d82241c2130c2218541028b950e3110fe3088615059a37ac6f383858742161c5f240fd836602bc7a280fd1fc6065c0d986110c2a145c29982cd0faa40520cbc28b0de503f60d9867903024b9c800802d0022085c10986110c2a081476f811301fa2dc45b6857f0b0e2dac586854f032d060610b8611040a185c960888c8273226c21f40af86c20e1413e82a103de0a4c034818100061994022842309ee085c42682f906be154c2a5848309e614fc09c939709964e1c7d493090ca2383c81280af1f41152e75f853f0a963afc33285190eb21bc45d08aa68aa70e1415081ef052601a40c080030cca011421184f706be145c2798ebf0ab613c43e58ef30a31152e3ab81210cca01142158d75154e241449c8589098906065fa83850542000c27b829300d207bc13e835f109a210c10686130c2e129c753848306b20d247d383c3023e152c79b8fe5015e34d47c540af882e091c05781808a973f1416c8ff68a8700b496d8010883300b4008884310761844102820d0c261062292cbf316850e161c2883b10920d843ec8213040a0d7c0cb86110c2a1c62291c11f08750e161ac820506be148c1a4867b1076103c10982051092065c1d48c5f0709148e10b820507360e349968111109a085c14b82f92231148675393611d7d147e9758f8489e70a1c27945198c2a184c74f8f651d5d143e0168c0b00210a06038850e811300e403082810111143e14d8f0289ff4bac7e044f3908a265a275c02d0a460042265c0fb00c219945c68bfb09020212259cb11161e161458a44a7894e011401d8e92894f3c3c01b8ea689233d3c6aa8efe88a7185430b869708a5123e7b29004890b2e8c018447784be003c33b87d518bd11b630d8b7088d713dc6bb443b808a2ff221cc563262907063ab875903823d3a21bc6cd0d9e3d248268f3486cf18543098fad1eca406216ec6150c263ef47b2903885130954a0b87c683834bac79c41bd823e3f020c8cfdf19c63e8a0afc25f1c220a2474b41579f5a3ebc2518faa82ab0164774413b80862d2209cc6150c260474090850f207d046e3088615059902a62b184a30ad2129c4b685aa805b00b405486111bad00b608d802d027206f405485bf040a083430981c10276057c3ce81eb107621242af92c10fb104e6054802d0c2a18443d4402d815216fc1068613023604e408d802d02aa213441d86110c2e055c04b84e7054a1d3a0abc213157d055608d85bf040a08340ab81ed27fe00b41098155157e213441d819102161d3c3a694792801064602489a70139055630980a91fda16141d0813ba9ca390a09cc2dd0321046e08d80a918c9046e05486130b8e3752016c11b027206e4016815b015218440aa8e3908ee04e40dc813b08d600b20aac139037202a430984390b8e121209cc11b027205540af81c18152184430981911c6238f42e58e2082ab04e408d8155027206f605485bf108620ec308861507e220ac3cc9510832306442eb85c11c6d064671385c51c3d) (ReplayFast.packedGroup 6 0x3f403987d51ec501ce09d808280cb020c039806502770a8c6674113917a020a064cf73209a3d9a032c07301fa241c44280650012001433789050826020c0e081131ebe10dc09d829d1e62091c064413b800a03f40e08aa70f8a19bc3bb890b12f6243c45386110c2a006c7a78bbb25d605fc109411381fa220400980830c26185c79b8f4909461294798829d19bd01ce483888500ca0024002866f00263b740014065800a19bc0418ff900e6114c34592c50005002674280050a7e19bc3bb890b12f6243c453890511ba011400d900525d63eac3ac8b6100ca002455340fd800a1f1c463890d0ce6011400993451aa209d407e8ef708ea168481040fd8c2e184c01680111e6e001400986f304ea145c29f84751ec24092054c2a3272500fe00285270cca3614487890b114e25ec00dc0050a7e011409f8423005a0044308861309e24bc45a1855b1279004e041884d042e006c0098563007e04ec0a6815b02260a94054839b01fa0be490a4113800a108c01680110dde044c04186110c2a184c88382a502b22e443a08515023a35d4335866f20a5056e0028423005a00440a686ef022615140c28083109a085c30886151d863cb426580410eb24d843e2858501520a940b88d6113da3c0413082f91a5d05360c280050846184430a8ee90082053478e815b0a2e044c2bf8583059a13cc5f5415b800a00b400881910aa240fc0ad87c526c21d64264415b8c2218540ad8718829b020c00284230c22185427d814d03221e74152847706c227b47bb827f1e9d06463088615059a0e146f5414d800a108c27d813f0ab610fa09dc01b0026158c813801b0026001401680110dde1514975902f1f5e3c643ac8b6100871624553403f8036004c0028423005a00440018043007e1bbc2a28113066236144838885029a00b4008803f0a8a0cc441d88490dde1f6400280030cca006c009861102750536041802d00221854309810b0346036c7489338807f010c01f80050006199400d80130ac6108c041802d002220ec30886151092409c7a7810b008e036c0dc81e3066213ec489814d02fe1f642ad82648087006c0098563005a0044021833100b215147744043800a006c0098563007e010c0a680031b0a242c4bd822d05a63d8c3e584a6829b000c01680110dde003c1068f4e807f000c00d80130ad2158c002842303de13ec6c2890f1216241c453897b110a06dc1168361000a108c0f784fb008a0d7c0018665107621243ec803f207e4bac7e0811f029605342c48190807f001421184fb008a199430886070c26185c3e58aa708d61d543a981bf0ab63a246038e451cbe396401f8912837f001421184fb008a185430992eb0a2a04740a68191837e0d640c8422d805a004477486ef25d63bec7708ed2836f001421181ef09f6000c00d8d85120e221433280130106210c41d861110920d8414f87d927260d6441481a30277441c09d41a3800a108c27d80450cca13dc041802d002218443098d1f0c021cac0dc86a90b12244a00dc0050106068c001866500b606dc116900100363b7c1068f451a3e07bc39580450856241c442846b06c24052116cde9010506de0d180831bd2000c02d80c3008608340db8f44841b001414186f2836f000c00286650082030c021842b121625ec02c8361202a3b841a48faa8347020c30b8daf2002185c0418daf030a3b7c30884e50e820b6c8084185967e020a00dc005084600b400881130a360f4a009c6110c2a37d430a861100261c640c28083054a213410b8615015233541cc81711b2e0c1400d418582fe020c001818503260cc20c2c0050cca13dc21184fb1b0a35d46ed890482ab01c414e940e81fb020c41d884904be05c400787d88027185400980fd1bcd004e1c6901f0026020c41d861510921e743ec8171030200b442682170c2a219c116860912ae0be449489df1a55010e0028423005a0044089851b09f61bbc0aa4013a02640ca002c00501062f2c00281a3010637a4021883b0c2a2124a3c80030fb206148179001205a06dc81387cb0cc6158c0098e2c836f0014021802d0022184430985450a8217fc2fd85fd07e210620c2c005010651e441d804310921f6442681a30e8e000c3088617030a1cb482987cb036e1b242634185800a020ca3c883b008621243ec884d03461d1c0018de90c22185c5bf87cb202a414c0c2902526123fa42b1903e8347020c02786110c2e51e468b84e4834303fc5bc40a98c2218541c6838b0e31001602180831076184430a88490c26185c7938fe3000a1c643ec82a513f2300c1c681711ede068c0548be717aa2edc2b182611fd606845e441a39076010c42486150c22001438c87d901060e340b88f6f054a300c4fc86171e4e3f8c3098df51ac2335c2b182611fd634bc0d0c5152756192c32186c281530e3442682170c2a161c66a8d5f04c2006e17c8d2a800b0e2c0218ffb000a020c3e58003054a095c0c9855b0c2618543e28b910a2a006c011809d0c2227b40ac81711ede4eac0548d6104c234ba054c5850c5609846af400584ae010c04181930ab613c424a8f0f09d605fc30b86151e4e3f8c0898ffb09363a0c0168205041a184c1d0839d073237946ff8df91b3e00143c387850ce219a40d08f411fee31c41ac939311550016433811f005a181c4c1898911ba229419a80050346))) (q (ReplayFast.packedGroup 6 0x168400082c9028e3bda000c001001616847a3904d1e6a3d7c1678ec680030d8400585a108aa0024000808301fa3bec17088bd1ec5002e00280090c2e020c0008daf0026003c812901508ea002a007c00f024200142948001008a004c041802d0022006c245848d08ea408477180a91f3e05340dc888b192d006e002800f0a52185c04180011b5e01142138905110224e400d8fff087205147b982811f59006e0028045001e04842948427120a237421d8617010600046d7800b06ba0d347e583d11f55002e002800f0a52011421389051272244444080130ac6128c00584c4801f002430b8083000236bc0028045002600b4008803d001e4d1448288811222006c01f86ef200a406425184a500163ddc021817106f23eca01fc01b000a0114009800f268a2414004803d204a40fc01f84fe8037002422a85a1003602141618efa80371684826802d00221bbc7ca82c31dd1003e004802d0022006c07e800f0dde3d1c81c401b801200f4002801b207e4bac7e0803f120a240a01fc11f0026002430b8083000236bc80a84a31102237448884a500163e0401f83328037002401e8617010600046d78013005a004437790052072128c02b890511022444005801b00863eca005c6390c6e002a02bc02d0022207c004803d000a011421385170a85010e08f8617010600046d790050026220446e84a506663ddc01fc36f02e1003e016800f002100f60098005005a004424584750276003e07e86ef203100260098005007e002423a813b007a0d9a004c009000a19bc022853f0856241c49989051222220430b8083000236bc032827d0026130c309801b007a0b747d58f370cea0d9c0218157094a003c7b482510dbe1a641868753154e1f149ab872b015d006e48888810c2e020c0008daf002618543098253064e3d9416e90051e6e19d41b38043094a003c7bb86df02e21a6419c830c8013001433780450a7e10ac48289110c2e020c0008daf0c2a184c00d803f001200f402185a11f05010e00984c30c2a184c1b3818902ae128c247403d800a19bc022853f0856242c4bd890511ba243c3ac8b61023e00f455383fb0365002600d80050cde011429f842b121625ec48788a7120a237401680090eb22d8408f8621066a1e2410e86c6801300fc002866f008a14fc215890b12f6241448888810c2e020c0008daf0026003c82683670d9a010c3c486370012128c005c4630016110a021c03f0036001429f802d0022200c122850f0372079c7dd843a8037000417082cf0036010c02d803f00ad016e002866f008a14fc215890b12f600040418789117a070202bc617010636bc00980051006091402b904d06ce0a3c45e8f4480af3cd41a78f848087091c002866f008a14fc215890b12f6243c453890511ba019400986070eb22d8408f803d0c420dc419a8789043a0fec13181bb28460bcc05388f0807f001433780450a7e10ac48289390eae2d6c02184c480370b3c002866f008a14fc215890b12f6243c453890511ba1ddc30b8083000236bc009801b00120a3c064817106de39c41b3904d001f147c7ca400180ca001402280030cca01cca39890f1216229c4bd800108aa41347a385a1001e0a0c01f87770036015a01fc03f00b60b3c033905280b73b1c1b08efa807f02141b08f34801f00042d08f4708aa003c01f90531df60b3c042403f8006003c01f80578f9600047a38013000a0114001807328e6241c442866509ee1aa4553872d0eb20b72000c013000a0114001807328e6241c442866509ee052c00090210e5a1aa402b800f0f96409202bc003050e0192000c84d1076004c261814b0e8e0014022800300e651cc4848979120e221448788a70cca13dc032813f0846104c01680110c221854000815b0d5204c402d824705063d7c21b86fd00ae3d8c27d80eb0dde1242098c14b0002056c426883b0026130c3a380730c2e04c20adc013000a0114001807328e6241c4428905110213dc032872d0d4e3d7c092805b001e128c8298443154e002c31c88c08003004c0028045000601cca3989071266243c4538905110213dc03280830e6a0a1c02d8069086a128c22184d9000203e40bf93908297019413e8083174e052c0018065050e0014022800300e651cc485897b001e3d8c0e08f108297000c0098005008a01cca398907110a13dc6b24073800a000c33284f700ca09f402280130916123423a80730856241c442813b20423b8c9c98d65029904ee0028013091a122c7a385a11ded03f6309861720a63cdc8124073800a108c27d4065800a0114009802d002218443098065268a01cc001866528e6354421584751f52145c29f85fb0b42408440f902480e7019407e8005120601cc041406581fa020c483888500ca04ec3e2814b000601ce0a682a300e50536009800508ea122c30986171ebe3cdc7a4414b829a001209dc0730026020c30886150c2e1c6404b8e4c80e7004c30886171675019648788a70106019403987c502b604ec1518005008a108c308861509f62eec0bf814b06c20d240de415b920e22140098005000613dc3328eb080e7241c442800500e6000c0a6c4f726e101ce032808300e604ec1518ce68277243c4538905110203f40028045027e00b40088f630dde3d3c294849102fe185c0418daf1e8a184430a8bbb08720a74798407380ca) (q (ReplayFast.packedGroup 6 0x129468d90de870b1a3c16881cb05aa0b4c87584ad21c235944b78881094a437c1fa87c8848b091464f4375a1c6485419a809d06e3416c0808b2886cf036ca1c8f5c86c7232c35583011dd90d5603983f4868b0afc1688225241241ec2499202868305cc905433f89760ce6a1c80da85070b54168806b06720424a278103081e20e425f833f095a5284141925324ae49246a784a3253e33aa19fc2d5057e0b4490582252412480c7fe8735051a48142518cea8673012425d9437287208e49b14335847a045a199c67316310cc61c494ee865b2e6c193cd9105fe3492190cba924910c1e39c8288860b19d46c542f39fc2027c3a082e1846e045a16fc7c721b90b7634c801d293e1b7c33a802101760adc18692a30fe20f0a167c049194d0a0e024807105050b3687090df0946438a141ce0f016a192414182b4818f464c61780c71ffa4652063c4750cca3b7425180c712dd0b261ba83c4857b199423a84a3259a10a2151c04306190a3e00e884102820d541a081cc8513007435a86750e7e01641864283803a00c413d81ad067e058a140c815010509de1018215022d0996099817c84c70b54162917e84c319c46e94257a5c21a4c17c425599aa335c2c38bb684a71b14660808308020af2071c40101c60042128d44f074e0562122c5df0b8a31aa116c88508bd0876a5c87fd0dc508662b9945e842f0214a5a421384b61c2a106c20d0e964b04a3c8114841b501433f8d02840b138497241ef92ba31e2005c23101da002c088416f880605bc00741e3846e03b400741d1856206c4a1392d2838319fc21041bf8e8612ba0dec07900ea003a0ddc663113d06de332868d09ea36320d1c121008a10ac48288dd1aea05fc0d1836f06f224fc91541b3a4ce14fc37941a382e2498c14c807103462f5c91f41a3a33e14d46a041a185221a3c42241938a7e18849ac8bf683231a640b8873f06ea0c343dd8010831b1c7443c83ff047a513c07693ab031a003c0758f571a2218fc3248043102a1c2a0c6d3f5289e1c7443c83ff076a02ec097889d05764f443e88cc083130ffc1c0837f025e02ec0074185821a01920adc67506a630e20abc7a502ae1d8c3b2873d0e8a00420abcb890f49000600084aa82ab0004266414d800213420a5c00108c9050e0008142828f00041834145800235c209fc001031904ee00086d8826b000413b41318002204a097c0011ad504ae000841e823700040e8411380020d1207ec001164103ae0008cb8819300043b540af80023182054c00119a1029e00093e6814700042a3408580022492041c001175901ce0008d8280d300043b64067800252b2032c0010255016e000813480b30004a1d405780024e92025c00125fd010e0009384807f000464c403d80024cf2016c0010641006e00092f28027000498e401180022142007c0010431002e00080d301a205ac117840501da08641c883d504da3e72004c0010ed639fa002c4a300c624dc26c4003800212dc22740018c2e020c00280130002000c02c8daf001600240078f45051e247c7a4400f8106000400188bd00b10026005800f00120d7c7af40098016185c0418001000601646d780050026123402086131e6e00440048f4509063d2421385630156128c48288811222110431a84628023020c000800300b2003c02582a31789003e30b80830002000c02c8daf000a004c24680c30986085c10286131e263ca479b81171e2e128c0d0400b85a6000e00080050006002c7a58ec28017000400980050106185c2d0800f1b5e004478b8f1308ea128c00d8275001630aa00dc001010622f477f4011805a004430986110a2e3a92007c517000200b400886110c263a9419840098002001428d84828007020c00485a10036003c0c9803d0006006c002820d0de609f403480830092363a01ec617010636bc01680110b42006c0078545000a011c024884d0de6325c48288dd007a401413f8f71049e01c40b8815506de24fc01f8faa807b006c0028047192e241446e8881005a00442d0800f0a8a00f480c804308723dca021c02d002215142d0901901060124426824f00e205c40aa836f127e3eb401fc12f090900f600d8005008e325c4828911110200b400885a1001e078c0418049002611d425184a5031200f4a698f66807b004c00284750036011c64b84a3120e24cc2d0800f0106213410b815525a6020c016801103c601240098005014603e469684d8801f001433980010026020c30b83311e2e36bc23a800f1e25006e00080050106006c332866b0cde000c01e8eff01523ca201ec083005a00440f1803d05464e4c4a0403d805a00447af8f9f1ec5006e002801b000600040f7814d084a242c4bd848306620d8c7b187571ed5006e30b80831b5e1684024800100260014426801b02e205541b7803d029a3d147a48eff09061094251890511ba244449f81891e723cd409780b507dd00f6041829d2659006e30b80831b5e00f400d81131e8900f60898f308037168404188bd002600140a68f49084a4c14252400980023b0c004835f1d8d00260008013000a020c01686130c2e19cc0048ef71e6e0cb47718daf08ea3b7c007c28904aa128c005c9071266046a004c005008e19cc016801100023b0c2a28ee900261844309848b1322242c16f897b1dae22ec0f285251df50006005904d1e8e) (ReplayFast.packedGroup 6 0x46e2209c3fb059d0f7607a80c71d823cec8ce919f0e5e0b148ba84ad25fa383c05a82b50c920f746888233021603bc8cb87c9033a378a119c049097652741d182330352015c04d43dd81ea031c76083dd07f7303474543dd81ea031c760919f058a0b3c8ba437b87120dea1bec2a7071e0dee13d80a9066306a4a5a41959eb60de4054827b0462535a0c7c0f5018e3cf43a5844709760a9c1d2838f00da53bc0c782c105b2460c83791c7237212b408091c309723a1a0c7c0c701ea4674833919f232e464c08082c50e5245d448e83fa82930b0416c9182818f06546bf814901ea063ca50940507a2030c056819501f2031c160918120ca1994148803b1d16485439582a706621384664897d22f10cc607a82c120ca0a4411281cf090e45e435194ef15620de411881630dc5031e0a480f5031e5284a0283d1032a03e48ce906722ea1994148803b171a3a2c90a91670e56031c2708cc9065b25f48c940c781ea0524833818f294250141e8919d032a03e48ba8b8d22ce0a441128331018d05260ca8d7f031e52840ca810b044a03d4a0283d1018602b40a482c123021cd43328e8b242a09f414c91650d1e1aac4b78881065a30bc8bc8ffd068b12948bd432da42a024474580490206042408594a1003a346c3a78835002a0dec22784510dc633ec1ed4149831e52840ca810b044a03d4a0283d1233a45d4745921504fa0a6404b80c722ce346c17481490e9e34cc5e488770b2234ba00ac63f0c92192c00a8d3c833b46542519192831f065407a83cd03ae12b4a4f86df003200a405c80bb056e063c08a811125aa08f40ce82d720ae42bc85582911d16485439587430e761384153805919920d14856419d81ea075ca4f80b9031e044411e801925aa12b419690a8831f03d40eb949f017602e49bc83dd021e003c0c794bf072e03d40ce82d703ae527c9bc80b901760f74087800f031e52fc14c90a304fa006496a90ab0cca1b7c15b802900423a2c39587430e76138402c837d07ea113c8568e8d25a2104a1bec6df056e527c0148021003a2914039835706fa1ef40be441387ea0e24227817d215a158498a43dd81ea075c256819d05ae527c05c8335022e2e5c85882310826348c15783d705fe310a122c3dd1b41067607a81d7293e02ec05c801926f212b4854819d021e4b540078b9b2322063ca5f827d0532459c347906d21520104395820d8cca3b2a0cec0f503ae42a4a4f80b9022e08dca5f827d0532459c347841301ea465c39a819d041a4642094c2450251104e07a81d7293e02e419a8e8a83af075c16082d72149100e25190ae87f712b48ca433f871e53ba0caccb506ce32d407a83cd032a0fec16b905705220cfa1fdc0f5079a32d49a890a920ce0a4407d828316e20e941d18b750b222c321e9d2d52155065607a83d305820b5c8528ec503290f4e07a8f3b21520b0c8ba8195a93e02e405d87ff032a063c00743d1a3220b048bb43cda33a0b5c85b436380c21a3c148803b0cca0d8a1a2c68d00c600ec3328e8d12de25d44408899121a110c22280871832265c2b083170602115c28b8d1d27021fca199c39b00d906763328eb51aa103d616882bf05aa0b4c07a834501f206749058fd921d64bf470786490c821b9c01e8c5f0d8a47b413e82a5211a01849608333247d0e46960923e833b0d1407a8675033a08f4a278385a696103c22c87d70d7d06761a280f901ea0afc1688385294250149009215054a0a6c83d819d23b10e1633a82d10396527c36f82dd0032008405c82f306821c1a179c2f31fc21d0408a434581ea0b4c16a82bf05a20d149058fd921d64bf470786490c821b9c01e86c506eb0e5c65a434581ea32d41b382d305a2072c16e90bf04fe412c14183418e72527c36f8d3501760a2207ac2d505a203d41a0834502160dd424f8385289e0e5c3fc438585a20b541ba926301ea0d041a2810b211a00e4333849f01f23a2c90a872b09c20a9c664897d24910dd61a28d7f057e0b441a094a12412501407a8345021641ec333828d119e03e474592150e5613841538cc912fa480a1a2c34101ea0b5415f82d1068a482c97e8cb526a23444277434586ce32d21a0c2d305aa0b4476a81cb21d6527c00c8021017202ec1a08345047a0444007818f072e027a1a2c34105a20b4c07a82d521d6072ca4f801925aa4374874828d1d161cac2708375242a0d14153868d1992437a1bac2d103960b5416990eb293e3a2c395801925aa43741469215053242fc34783458cce1aac4bb88c90f8d0d0616882d321d20a3465a833f872e0a0e5948301193903d616a82bf05a20dd41a283ff01ea08f4a27934b06825284707925724c619241468667050642345588039090e4922141c375068a0e5c14140f5868a4d441ba82d505a20cfc1d2838f074601b4a0f8385095a528405a9257253a518425c80f529de278a1c2c34506ea0cfc1d2806d283e0afc168822524121cd480e434586ea0d14a50874b1d150d161ba82d5057e0b449058225241250149009215070a0a9c1988344870b011c14c8d5323b10dd616982d505a2072c87590e921c612b4a4f828d0032008405c8375070a4d4419a83a500da507c469929c870b0b4416982d521d643a414681cb293e006401080b906ea12b487090e3196a045414c90bf0d1e3a2c6918d65070a25bc43588810e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4374a70909a826319d436f86990e8205c414e81910d8a0aec1ca94be813b056c39580c70dbe0b4c1688013080a0074874828d013a04c467290df05461c0407290ed0cce3a344bb88c904c2426c21982de8547199c146872b045a43740238baa8263027408a8299013a045416882d321c6004c0ad8d3b21d2199c14680c70dbe01aca5190df1dba25bc4ba8881121a1c2c96c867f21c20af486e409d85a20b4c874828d0026056c38e80c70dbe101400e809d0ff621ac3808d3b01ca43b4098826f06ae0c74064882b21ca0a8c3bf90dc854733dc9df90550706426a0a1cc1f06ad04c616882d3003a004c20280c70dbe056c380828d0e3a2ca4667831719763234a1c942919ae30d45db85dd21ce04c41e7927081cb1c04435814310220a8a04ec2d105a643a414680c702b61cac36f809d045a4374072905b0e1619f410390ec81cb004c0ad84c305320a3412f80e4845b19fc38540e585a60b541688b2919ba0c5c65d8c8d2872335c61a8859189a177c41781f7070e32a204ec2d105a643a414680c700260bac12f815b0e3a1cac3a790e3283e21c443b809d0482039482d810116a62dd45a68bff073a2c32072c01305a20b4c0ad872b051a0a6404ed0e306e2438c038806b013a0394a5190df00664374726868d0419081e59c87cb045a241a0adc0c70dbe004c00e815b01da0d3410386750397072c382420786de501406387950026056c07680f90dbe0b44202834b021605cc086870703fa18fc33e820704da06141a0908724820df48a143838a5614b21bec261118e22640c3808a86830b441a043319bda0c646ca42078662081c218838327050d2e1b79405018e02d43ca801302b603b436f82d1003a0df413e826f02e61fec1c281cf02324e0c118836b0e0e037420e834b0cbe00cc98388c512f635743799237247a490460786370f110e1605a8795080a007408483b1061e0514099938286fb0bb405a8405003a3e1c024810900e247d41f7816b02890dee076810900e247d49c483ef035a05ba1b7c0c70dbe2f341b741cb880a0bb434c81ca86df004c0ad80ed018e1b7c1a682d105a643a4146801302b603b400e836f04de0dec82d81730ff60dac0e0841d21ba094c876437b85320dbe0ad817326963bf21a6cd4d05f10d168a18261118e2c64452800d25290d0613e8268866302d4009840500ce003c06e83b905e701441b641fd851a0a2c84541cb8d7e0f3c016415b82b60d9c7ac415b85a20b4c009815b290a08cc87181a183fa13b20adc0c705a60b44009840505da072c874867502b61a640d041cb818e1b7c16982d103960b4c1688f5926a20bcc27790e286131c14434830d10de307a179c28d0e6a2dcc70184d304e90b7640c80ae84d3357437942538f9614cc1848b3883970fa486e40c7857e0b4400993e303963ff490280c727ea4f949aa8201199250dc901825318521d0411284a316d20c5c6c942538e56501490080470ce60a345d540c78026031c00993e309d20894119d29d03fb4d447ac418f81ea4bb45d140f580aa0362063cd6d1a9a4fea009c0f5018e08cc00983ff10f207f4760818f25fa383c05a86410dce00f41cb825283fb08cc009943703fa21e4063801d0cea1ce40c786df056e099e02c830d0d2a01cc385418f8466004ca27943901ea036c0eb40138466031c07a82671d820b7416082d923063d6c25692fd1c1e02d415a91c30dce00f465a8d2305e6192432086c5054a41bc01d80f918be45c4030827d0ca23d6c04388931102063c3a2810d0026000c8dc8269262a0dbc2b087c280073be41988002831f03e483791c7039e063c0b142f3a58246ba16ec0f504ce3b040638f3b233e0b148ba84ad25fa383c8ca86490c821b9c01e86c518be09f4152916720ce018465a80f90bc20b26960919084cf08cc06380f50e820b7406194a1280a08941e880ad04ce0b0465a80f905e6073c832803b242a09f414d86b522ca0184043889311020b24371823101a205845588d87068a45e2164c01d0591099e07a82dd0186501405694a107a2031c119874122ea32d407c834120ce00ec90a827d05361ad435e916700c20ba40438893257a0dcc13391930c5e2ac43888237047e145c5214341818e0bce152921485bb08cc06380f503ae527c36f82dd19d20d0400c802105e64462119c0c704660cfe74587230cea08f41c24233818e03d4760833f05820b648c18f5b04650cfe07a8ec1018e3cec8cf82c522ea08ce97e8e0f0c92190437381a1807a1afa0cac6751b16075a0c7c475069a2fec33791d481df015465340c781ea031c76080ef03420b0416c91831eb641bc8e892fd1c1e02d415a82910c92063c0ca810d046634441be87f88467043490a837b054d065697e8cb51a22412a0c7c0f5018e3b040d082c105b2460c707864923a203bc8378291016a0ad43a58f3d031e073c0b18cd9032a0a9a0d0c0ef01ea031c760919d20ce467c330872f05220b148ba84ad25fa383c8ca86410466344482580f925ce464423f803b18321ca40d08cd923260cfc8b3423381ea031c760919f058a45d47078641095a46548ce866101de419c65a80f925ce464423f803b18321ca40d08e8b2326459c05b8cc881df03d40638ec107ba0b0416c91831eb612b497e8e0f016a0ad48e1864908263444119810b01de3cf48e387c90c7a) (ReplayFast.packedGroup 6 0x2214499845f0b22136a025c0031d82012c065cbcb2321022633f807d8e0e34ec385404b800646740eb801305da0bac8548ec10dbe0104025919700fa02648c9868d018e130405f8cef01122d9c06684971636466c2f7815f0b5a2f1c5b540c78082108c0d0872b041a027696c8b9a81330a6403540898636032c106407d84fa0c44189831516a62dcc05088792785012e332873501fe12346a88907110a24cc26c84a100963a3466491928097128413e806b000b4b640ce400380260b4415f82d505a60014875920b013a022402591ed04fe000a023c841003a01240848091076204dc1e14003872203b417c8725016a2fc48f6948501f210141738673008e01f4846806117f6021c4498595257a494c1b984752492495c086800280fb042c6d7925724920dcc4688917094a031a025c0130112027416a82d1057e001490582d321d60e4407c86730132423424f812506421a6417680ed080a339403e81850096052c68341258132127c0768119046202d411740c7a5b2494a04cc67305da03b405a8405009201c408483ef00ca016c8a5925b0a52068a044c09d05aa0b4415f800524160b4c875801305ce0264a4291ed04fe031c960923f008e0b3c84681a1194649241b9892111a2226448680890b06325a063d257024a47b413f80b50ce60b3c846806102022fec23a859524a5026605a8405003a0bac17686990132127c06392c1247e1bcc28b80db1d2200e48a5804b0a7614a40a5867702ae498492d86bf10d617c409a40c7803a02d417582ed0132127c2029257018e0496077923e818f09d405a84750912036c929926100721ba49929377254e16bc3ae804b0bde0f0c0a586770c3d0266024829d00e252740a38098813b0b54168800500260b9c931828d013a52148f680c701da0be403687c503664af44b78124836724c41b9908d17a64922063c00505aa0b4404e91ed0026498c15f920b05a643ac17380ef247e031c846811d86c60c6c39940c785aa0b4400282d321d60afc905801305ce02748f68be105a20b549318667051a0afc90582d321d6495c39a88cb059e423204ec0c705aa0b4415f80052416004c17592630cce0a3416990eb016a101400e81d9013a48fc02a81b3021a03740dc92e72836190428b859d035206f40c280312296047427c41b380aa0ca408c409d85d6498c1468405013a06ca130c05104c1027608680b5045e034c04e8261830a059c0de422f81ba014404e41b383b20bac931828d016a495c08c8231045e11d424480dd24a6498402886e929b6452c0d9925a845f108c55041d985da0bac9318667051a02d4202801d009201c41f78109023a019402d914b24b603740dc83d503da135c27c41b38a521bca0adc9bb028f08bc0a340c785aa0b4400282d321d60afc90580ef247e004c1759263051a101406d8039013b2d2c8a5404b8366452a01cc0b50096076403c8064800b004c00e80c70dbe056c38e809d0f2a001433a873f00724b840fec20904cd04ae2348407197500e63a0873f0cea1e5438e86df080a007434c8191061a01640e781a901b50016063809d016a056c36f82d100260b9c0028e5103fa501401c93ab25c2036c6538209040201440f6815f0256479491e90872482450c498870d04c104ae36f92e1041208040f6812b02bf19f49d0412b85a207f41344039803a004c20280c70dbe056c002809d05120b4405a8e5103fa04ac91e9241016a394484380390cce1cac0af80f919ca25f4919415f994e01440af9142851319f4072870a82bf098446188850f96117a095c2d1018e027405a80051ca207f40ad87430f2a004c38e86df080a0074095870b01ca01cc3f6882b0d420c340348059257606d406d847902be17f2095c12b0cfa031c04e80b50f2a0a241dc81a905e60372144c09d000a0434009867d018e0bac16880b51ca207f420281bd030a09a2095c67d018e0b4404e80b5000a39440fe82cc81eb365418b8b6a800b031c04e80b50026056c39586df05a20b9c69d8005275603d43858ca70cbe19f40248b4102560b348f288cb210d04ae84591eb19e64952002c15b00261c743a78d3b018e027405a87950e561b7c1688405003a0bac00a870b0cbe19f433f828902560af4845923d24aa499401c8101000a53ac2cc82750912497ca6d92590a4e1d5c2158f25120a003468c4005a11600e492a923d24a2126423a8005248d0af669d86df0e1619fc20287950e3a1d3c175801d002a04ac05a82890cfa197c43882bd246e421c920810105be046411880dd00a20d1216fc7cb16e90af669d86df0e1619fc20287950e3a1d3c175801d002a04ac05a82890cfa0b3408c8231057a0372166cca7057b014413442a3845e4b3a095c0b5003a01240388ca70062037408481ad07b604ac950806708e20992144c27d03fa01240388c532542037204ec01302b61c7406386df05a60b4400e809d275632949709485217e0ac4104820104fe50dc15186750e7e1d041448059061a1a5434b931918920b345968317197d0a8e16882d3013a42fc13f801302b6521406386df194a1c7417390e90cce1a3c39586ab119625bc82d92bd06e6437c3e4869f06a90276009815b0e3a031c36f82d305a2101400e809d0cea1cfc34c830d015e032487690e50e161fec1a9801b10561eec0b8905b00720a2c29685270a56)) (q (ReplayFast.packedGroup 6 0x22404c81d70dbe027438587fb002601043a083cd179642ac00e840527560a2485d8e1d0f16425a04ec003002600d404480991d824eac038801d080a075c36f82890c7e09e470e8b508083000c0448ec101321d041e6801d002610140eb86df006a4eac1448ce50e5603e416b91932342198c02092d5179600cc833829112f9010600180891d8202643a083cd002600d467282d723261a34270944f0e56075c8c8809d00823644188820c8133004c01a80ed0006101404c90a9017e07cc3c9852f0222078c118823f01f73bf406580e586322f6c6cd8591073e367a05fc01300063b0401a80ed017e05cc9a580cf85323bf204cc0031d82075c36f83e9003a004c01a80ed017e012c1e680f905ae026483382912322033c8c980350026000c76081d70dbe03b404480bf013207cc16b94df0e0e19fc5cd80c79bb20c646c840bf89520be204cc00303ae004c1768089006a043c0768ec1080a007404c80c7098205cc05f937719de4d2c0da8efd112a4e0c099830e818f022414c8efd26a21392044c0350006075c7608013080a007408a8089018e1c7409893aa818f000c7608195011300d400980ed022e08c46128115066a000c00e83cd011242a485887350dc6032c0e8871d1a761d3c9d5883510e20f0c19d830f018d032e63783d71b39022607280130e3a1d3c4388835006a4eac00182d7232e0f340768117046e309408a833501f23b040eb80cb0e6a19942468d51120e221449984d9094233248c9808904fa3b72072c003079a0b5c8cb8035002603b408a833501f23b04065873505ae000c3328041091a354477e890704fa2214499820d1dba1364345919309421f22063c0c718660f5c1ec8c3c818f000c01a811500d642b485890a90026528c0768117046e08c4612833503ae0c441d4837907864ddc2018c14811319942468d51120e24cc1d484d906f206741e19376806b000c76081d70dbe022433a877b0112000c76080e50e7e004c38e803505ae42c406390ab28f2415c080867503ae1b7c202801d01f6051c18686b50d32052c12b4147815e01a41b640fba16253c4313846d2169031e001803505ae3b04044867503ae1b7c0098405018e415c072871d0e7e051c07d92e0828f007434c830d0ea602bc06490bb2166149c5a287c518bd031e001803505ae42c40448ec103ae1b7c0098405003a051c38e873f02620be40638d34828f00740258137a90a08ca072c0031d820654044c01300063b040eb803505ae022409b86df028e42ac33f8b9925aa08b438380190e86227407282a705f2052e690812a81cb1b7c33f801d00e60f3c3f68743085e10cc20282eb01ca010c41581c10be6016460f935f0e31051e0098003006a0b5c85b8089026e415c0a39485214606843958362828f000c01a82d7216e00740098ec103ae022409b905705221b7c20281270e560a2410390ba8157101405541378112000c01a82d7216e3b040eb86df00260b9c5e590ab0cca04dca4290a30ede0684347872b194a1aac4b792bd06e642b498087c909ce10f43854137800600d416b90b71d8202245e590ab0cca075c36f8013080a007404c90ad024e1cac3a181371d1a25bc4ba8881121a0a2485d814709424b346044147800600d416b801d0026101476081d70dbe022404c8127051242ec39590b7179642ac33290ad0e8604dc7468975128e243403884e70c32199429987cb0856165c01988a2826f09f423493c30141049e2258f588113000c01a82d7216e42c439a80130112415c0808b730e3a34eca0f812596ee0f645a940ff968e3062044c003006a0b5c858801301fe528c04440ff800600d416b90b10026007404c94850f92005411940ab8cfa107416e8704806b02ac00180350026521476080ff0e82068207fc0ab002600d4a4280031d82075c36f919704661c74970873f01f73294063c2091a420c1c09540ab800600d48b3919d0d1e1354009948521523b040eb80ab018e06848c8871d25c21d0c96a8d21009e0336153812a815752148cb808984661c743a788770f19012e33a86df039500d600181d71d821b7c02586750ef6000c04490671d82075c36f804b0cea007434c830d00260bb4202803519923c8ca3f83f70fe2006c1848f58806b000c8cb90a9006a03ec0eb80132326528c03180cd010e224c440891101fe18d496c9195033a02ac23d846281ff464c0028442819b000c8c98063082a42a401a80fb1d82075c36f8675003a1a64186801305da101413e8315019a01a4064918723324b641258127232a0674055847b09b224d444340cd8cea1f5c39f93568113000c760804b0cea02243a084608113012c14e806b02e2000c76081d70dbe19d400e8699061a004c17680032152465c07f80132946464c0eb8be925b206745968311062a2e0c5c08b570ac605548cc404b8006075c00982ed05d642a476086df080a00748ce804b20ce0a4407d8035019a464433f8089045a1c1c395874305124684331897d23261a8c4348f23183e0702066d06701f6467414880cf019a464a067c665084600d4031808717f6224c5cd888119e24b62066c2e7019a465c332842301f60a4412f86df29be46545cd80cf1612243c48388db110a2cac1358b4f024a1cac38381730cfa1fec12991a0824b0c945ff845e819b199407d82910e6a12346a88b09120e) (q (ReplayFast.packedGroup 6 0x2d4076810927563e7417c8839008e103c77e4041806a0014024804b029202d4009801d05d60bb4038804102b65272020c04b0292004c1768035000a012405a80410e96314434c829d06f601f666082ba808300d400280490096000c0208319062a3cf414e8d8f04a232ea020c035021201240679351081e0a64701883710ea01ac0e38d8e800b03ec01a804b029202d40018013000a521403e80ff0e3a4b843a58c270e9a08ec0958ca310d652c435a80b10082419c0ce810116d103fe09b801281f7012c001919705b2471a03ec013000a00d400e80ed039e3e7417c88410282457c1d5400580960524001801305da01f43a5874d047621ac00284690162419c8cb810105362ca2058c2d920de471c0808124800b004c754804b029203e403e82ed0e9a21ac11d874b0e5600d4001819520ce467c8cb8005059219ac2458b47131d0016025814900061284664800480fb01f405880cd8536141a058c07d0096000c79e808b8a0e3d649a883a507463a0203ec01324da01f4044c29b1df901f6025814900260bac08c821b1d524f3c936825d0e1e00d406180031e7a01de12f8efd1c06032c6ce8bed18de09ac4338d630812059447d88ff0b1a23944598ded02d20ddc2588df7293637f2025c0350026012c786807d0d0601dc1b380890e820334970407da756051a03bc013009600d400e80770cea01f438e873f26aa4b8436f81fd0f2901f603b86750096004c18292ed05e901de0258013054e01dc38e941f275604ac97040778096004c0a38506809700d4009801d00ee012c03e80490216394465380b117464f94254404b8cea1d0402592ed27c64fec274407d806a01dca028003002601f438e8ba30116419c8c8919d0076199414880fb01b2036c02881b9001a448207dc72b01f23394196408b806a01dc009800300fa022c06d81b90e3a2e8c06c805106ce0b04a02846901f60f448329181223e199400640fb806a01dc06d874300261c7400e87950352016407d80730d420d5a07dc0350f2a01dc3a180130e3a036c0d48059003a101436f828905d62e8c06c8051002e0d9c748940507ea0db45a883bb04f20e7c00887c301fe139c09081dd00ce08642b884c10f1e03ea090c077006a004c20294050e3a1d0c748836701b62e8c06c805105d61e5400e86df05120db41dd8011035201641fa8b51002e09e41cf87c301fe139c1ce81210982068ca754121806a036c7488003127615b48e5855d02aa0c5c6ca40ff9a124c6c09a80fb979e37c41ec8d9481171c745d18743080a007407693f5289e35b408680e70f2a0a2404580d30352019c0de817702d605b4132836c81171c74202801d032a1c0403986a1084201a44fd407d806a01dca0286ed0186000c0098405095205cc5d187fb011203e40768d6d27f6039c9a5807d0e0e0aa489090672322467432f867d05ca011414891a111ae14fc5fb88fd0e22243c485890700c6226c4bd88852326022c9658cc90b22060c41984df1b3502260b984ef09d2036406d82350bee4f8c07b80510a92019c3ca407d806a004c2548ba300ee05cc00e8d6d27f604349a587070f2a19f43f680bf1dfa032c18c839f073a367c5ed85911b3621b42c78f07105501de01a801300ee01f438e8ba3096a4fd4084808880fb01dc01a801309522e8c25a8ba300920fbc202810927f61e540a281ad02664e0c0b94077802600d403e86750d3203ec39f814b280a000c06d815f01ee0bac03b8ffd044a05c41e840fb80fa004c00e804b09524f8c11293fb046501f601a94050006004c07d872b0e3a2e8c0d390672322465c8ce803b02021994148848723263324250947f097a4f8c07f82b329d6122403e81570b32466c33e805129b6468489091990a7e2fdc09093df1a29069e0018035280a03ec009871d0e9e21dc4388835174634eca0f801d032a3aa42348157002a005c0198051034e528c3c68225234e41a48e291b5224e1b7c3328f5100fa06ec33e91c8834f10142288cc928fe12f407b81a929d60a8c0d1cae9148506560ca824518b106561ec83d718e503ee01a86ed0186000c00984a901f6419c8cb919d02021cd45b980ed27f6097493681190552380c6ce821b05ca219c9fb840881f700d40b980fb01b64d347ac40fb806a004c2548ba302ae03b412e926d01a64f3c07d417982f20c5c1898cc71f72332a0bccb63034e0c440bc40418dd211cc02085b30dd24ddc020877307850526001814903fd04c633691af026241ba0b8c00302e20b048bd906522f211d408094fa82e3419c8ca819d020211d45bc415f8e3a00749f284210f2a06a402c414b803a03b40a5842082af036475480dc82ab06a40dc81ed27fa157c10d8513179e13745c28b5916f62e2c2ed81f482971c749fa81cf00b21e520a3c0ed1ada0d3209ccd6d07d104c68e882910019039e0868260817f03b420280d303524aec0338369037a05dc0b58264801b14d40c38c1101ce243c0068138813b000c89782d9224102665be831916a900e605a803908cd022638e8ba300920fbc202801d0f2a05140d6816d026605c41e188350e9d010605a86e926ee11bc23940358006004c202801d1d82075c36f803501f2022404c872b19ca4eac3a08289079a010485690bb0cc6027482b829112fa00cc01d83d2813b0264009803527560a640018ec1006a) (ReplayFast.packedGroup 6 0x290a01dc00f01020aaa00ac015053e000a01cc99b0e31005604c94a1039e0e5ca02800b1d160074001825b073e01b43a78835078a20f438780f904b209f4149835f06c20d2401c81b90462021400980151a7a0584227811d05d21b2c36e8027055a342a01cd4051d1601b43a7883d039e1c3c07c94a1003a4fc469180dd002a34f410b80a50d96113c013400b801600de04c837480170e5c09380990006096c0058e8b00c630349738195022603441a4811e801703e409382c10132000c12c801d280a5284099810b020a04341cb8349073e0e74745809d019a05843a184e301ba3ff4005871902ee048403f83d48017000c12c80dd0372026409383971d161cac1ce839f06920d841af82c104b609f409b805f00f604840ea8073001644dc83e920f006e021c9be80b080170b040a2812d008200e400580e70076064c8fe4145803a20ac18e84490e3104de0018259003a0efc1ea844d02ea0482099c003053e0264a50800304b200740e7839706920e7c1ce8e8b013a058c03686e30e9e08c400a8837107a21dc5588716826300ec332897c825b203c6c8409d8166034410e81948133295404e8127290a349c098800317ea000c093812d14aa349c1cb82f905ea02e4a42809d09d202642ca82e282631d2c0f88748825b007452a8d2704b23a4420d409d824e0074001825b14aa0be417a82091a6a096420d833b0dbe0272093c293000502261a4839b00da0be417a8d210412022469a40df803a03b417c81410756037c00c804d283214bc4e5412582a60eb208ed209023a41ea009d07523ca478c899801323dd02060408ea101ce3f4a090c00f055602047cc80e71d35047e06781a905690476073920082270b0416c91df2442420c073921082034234162907a81ff4804162923e81f70b0416b90bd21aa416486480e7823a0c0c1b1409981320c5c18d8daa81c3476416291ec819f02d40b182b4819b4e7c09682128197476416190be81631a3c1b186ab0cc6484a039d1db20e244c48f091d723ba00ec039409d9e3e1c2a045d07b0586416a013c0b10196091c0459087211e4184842908b004e4222045c09d011645245c69142819747648f291eb226647bc8f191e70492009e29f8759004d02760308037013a3f22058c415082e490a04ed2bd006e0184123808b10fe0ba408f89312451022e89a91fb240648349048037023e1d6433180e0811320d41e1400d978a005c00640799ea2265a039c1c30325019e350819e80c7007443583cb0e910166a4f86df056e008405d870b051e1bfca4f82b7004202ec03983370d4209ea025c04b06320bc2025cb0b06362f7a020d07f210211f483e4039a26e44ec23e9138806b394c16d8f04802700ec0c9400d870e09ca005d213243211f490f400580a603b412f80c5265618fc320814117464fec06e82bb008e01e4033400380260034a428035000a012c0a4800b01de02d400182e703424b84100943708d2019472882a7194600e416c91672322419c8c9837311a224342f492d9232900e6005800500260034a4281a125c20804a1b8065006a012c0a480b51ca20a9c651871d0ee211a4077800305ce45c48d7906f007601848dc892106e6234444c832f010e0c5c2c48d9e801b00d400580630672000c0208013006a012c0a4800b05da003403180050e8a1a648cf80ef2322019435c80db00e211fc8ca86e926ee4a9c02c9394801b018c0258013080a00d4005814905d600e404e8003000a03bc0209191233e19ac17680b51a2211a406d81b91ca20034833407196ce0c5c6c840638006012c020919f001603348ce872f0115010601a800b00820ce40258003003a004c01a814905d6002c17680ef080a00e404e804100c60a6c032c4690a15018e16c93d11a2221ac0ca8063009201c40ad4063837204c2020c00b024e0012005c035000a004c076800b05f2043441c840f00da4eac1cf8efc8017012c0098405006a001407681490016039c04e84e125b2339408580f900060104833919f2326465401b80630e524674960919108fe061c16540418096004c2028035000a03b40a4800b01ce027427092d919ca513c39582ed021a042c07c80b50006007416c906f237200dc020869925821d1414d806501a60654371807305661fb420888290cee4e72032d1af080a03740dc8047004601e413881bd00ce075408991cf198a463c29d8522808f09e41ea816d001d01068e8829112fa197c973866c801700d4002810d00160224207829b10ea0562005c035000a0434085801301da03e40258149016a000c202801d0016419c8cf919d05221cbc66c826d00ca027401b8729232624ec791919507b603746ec805508fe4642005c013033200d4002810d0216004c076804b0292101400e8efd04de09b403280410016015406981950dc60acc54a830d067a27ea005c40501da09b4032826b05da02d400e80dd00160f541ed800f03da3c8c13284c11aae4dda020c035000a042c025800305b241bc0a48013080a04340768efd04da019404e803723a20a4407c8cc92372018c62a80871126226c440890f18ae139402092d900aa034c8e1866d235e0654065898f06460c6474c40418096052401a8013080a001408680ed016a000c00e803100b6158c8e64005806a012c0a480b5000a012406c80130082001401a804b0292)))) (q (q (ReplayFast.packedGroup 6 0xe5c1ad82e7043e1014121855f0ab6209402d8c67056200c2073c0cf073a0e7c1cb80e581ca0c5c5ed8d950b1e367a072cb0d16ea163c5b540e1902a0edc63340d981b6033e001835d073a0e7c1ad82a705d6001406793d110d6319c15983b501b2037e70b807320ba2fbc17d40d9800a4f4441a88370e9611e4001835d073a0e7c1a382a704da09ac137871d05ce087c202810d1a72225c007805502fa1a2418687750a06290a067c00508f2000c1ae839d073e0e5c1a3835b054e0bac136826b04de1c74173821f080a033c3c981150e86036433f81c1085e3b9c064855881b3000c006871d05ce087c202805d148603641f98357104a03242ae40d985ce087c20282b1076e00c4008813d0a0a14243e140cf80060e741ae839f06b650143ca83e7019e001423c855f0ab618042808718819f00141ce8479019b0e7c52140cb86860f1c3fa830c800b0014063c359000502c61da80b0817f016c1fc40b183a60fca055d09d058644da052c7bf0f760c3204ec2e7043e101415883b502d6003a04cc99d096500161cb8004811741ac15f908081130ff40d785ba810f20143904005800a3d62005c5750632002a040c2fd134500161cf800500da349c03fc26f04d6391a002c199000900ae320859c800b295407680050056385c82e892300060e7c1ad835d05f62fbc039cc21212e0b6c897402b97464fec01582a704da0b9c10f80550062000c1ae835b01da1014039810d112e016c1f281e70b3a1564602407380aa055a015c39d00060e7c06193fb05520a9c135825f01f2001413e83c91c1610b4063807f06321be442e85911ab201cca60825d09be238c47384c31992364c46a897f0e26163c17287370de600aa03fcd6317fe367203dc42d0b2201ca015d091005649aa03cc66d23a246e48378079235d01de29f853d24f5018e69a82f4800b018c00283a51eb100160028299028d01ce6cd83191c05018e036800505320e5c6938f5880c31014175800d113a003c014817c80a70afc16986f3219101368c082c3216d00be8b787cb22e5002e18d8b5e800b002c00283a502723d62002c00b000a0a9c036804d27f600bc969404d8cfe362a005c00b1ed900be7ac80f705d613a4001830b10ae4a72006c3b501762272005c00501da044411f81f3124635b4383867d00064c0c1ad839f0abe062c18c8c2c800b001433f8139031d00161cb84a91eb235b407682a704da09bc173821f080a000c5d193fb015607a43ca83b5000a05cc981810d030a207405f836b112e003c008855f06622f3c2b89380800b3d6415380ed01861c3c12e8ea9279e089c07280768007000c005800d000a00bc33d93312656006489e81f905720ad43738cc1080200f2017c005001a002c0178041a42a0ccc68840359a224852017c061000b000c00580050cf64cac020871d005e037c17c8201286e0192017c67b00c50016006800b000a01049e892e1275621e40954005805e0034001800b24f201049e88879000a44f403280b725b200d400ecccf06223642002c00300160104006871d0e9600740298ba301b20434002402f801a00bca4280410e964f449d581f0805f002c001802f009a4e9c1c58d8e805f010400693d110d621e40058003003a01940ca80ed1cea08c4002400d8006002c3409393178a2e9c00b8019001a00bca4f940f00e61d049b3807f011601ec065407f8016000c340800d00e61d049b38bc5002e00bca078019293e2e9c9c982c105ae416485e807b850a0a0a039c02f067e0032031d39d071a0a5a006c00300162f1400c8ba7272649e4017949f242a0184a27800d050603ec065828501150186005905080b32ddc5b88e2b16dd00be001800b0d02010438e8405178a006400b8349005e01940448879286e019c100813b00224f9415d87ed0e1500be38e8bc500322e9c9c986811ada00bc3854041801640ac2834037a90a139a017d3fb0a5e4e0c44e4027880a05ac0f1400b80060a84005401f8406085408c400b80060a7c005401582761c2a005c037001602640018259072e009c00a913d095a000c7458063032a2fd401a8326802b002c08a800304b24b5401383970a5e03e404c827d1d16007c3958bc309c20054045804100b2039c09880cb199200ba02cd0dd05864802020d0e905864822017d0df0586480a00ac25b00b234d436f80150e15009e297801d1cea04946bd401f80160e5c2978003032a1b8c00ac3491e3d004e41e884f0e91002e01b801301320e5c1fd839701f2004c00580990006096412d827d003a3a2c3a58063016e130c973810d09c60054059816708ba037400f92b707aa06ac15a802f00be375408080ff1b2235e46eb8ddd0b720ef200ac00304b64b9c009800b013209f4001829306be0d841a480cf1aba040407f80e100c21cc4388401381320dd400a810b072e0264a5094050016000c12c8e8b09c6009c059816701ba0e740dc80128077365417f8d2880270264001829306c20d241cf8013023a0ba46998d2f0b222f22013c39f002a042c086839701323a2c0b08ffd09c61cac08280f929425014005800304b2096c13e801d05260d7c1b08349073a357401d80410e3205dc05280270c6218d431c86cb0e161fec03992350dae4802039c073248e3cac84540738d5625d44b9890d12f6265c3c4908e80835014527856f0ab6) (q (ReplayFast.packedGroup 6 0x2f60368d110a0d01161ad818700e500ae20581888053009401380db07d6000a013c199004b01c405f8029017a009c1c58024804f4f4443b8871106e00149d58026804b02f40028029017e01c49e8887710e220dc1759389274e18fc012802780d600aa012c0bd02fe00a401380bf00e24f44435874b05ce087c20280030126043c67b809d010219b41f981b9034a04fc0f28073008a009205ec005005201c405f93d110e20ea403588770f5d00a6002802900c900aea2281788053009c05f807127a221dc438874b000a03b467288b50f5e0ea2013c0290716000c05a8071017e4f4443580b1005202f406193d110d621dc43888530e96130c002840500060f2407693ab021a009c12f92cf13da0c446cb8d9b1ab2367c62c8da10f56177c0fb4029800602fc03893d110d602c405a887710e220dc3a5871d000a394406580cd0056036c0ed80cf290a0be45b28029041e3e32067c0bf00e24f4443b8871000a1014175800f02f605e2066c74b080a03b49d5810d06fe003a065c0bf00e2032a015d2ab26560f9401540cb800a4f4443883a8804f0b9c10f81d301a6009a05fc0051df902ae1c6837f10fa08fc0074077960e0c6c5e0407180061b7c002807707ce207440a83ed113a008403880ab011d01c6173821f080a1c743808071194902ae00183e7113a008440a881d080a001c69a8067002101fe6b48cc680ef0014001817307ea01fc1ef889d070e32b2014c003079201dc29880ab197a2c9c6588029197d01fe03f80bd800a0192055c3171a7e2d8a03fc3f502e6000c0068005080a4eac03f896503c501fe0768005000601fc1f28231113a1e5404dd4bf022101fe0b9809b0e8611e49d5871d0006001420283f3076e004403f831107020ea43da81811b3501fe002817308f2335c00183c9000a05cc38e847901361d0c1f983b719ba101400884c3197601fc3da84cf16b9026e0768003001a0b9c10f809b01560fcc15880bd0126009a05ec173000a026c03593ab07ea4e2438e874f10e211e43d740ab87ca08c43ca8116813705cc38e874f10e211e407686df0e1619f434080d91d524f3c08a80b51a72014404d83111cb60abc6918b8f1485026e07693cf00ff00145924079808609e203bcccd062e2cda038c0110086029413c40699b3e366c2c58d94800b0e5c0024061857e0b4c86690d308fa432201bcfb722ed002685682c322f10016002800927ea4f8c01b840c80bb098c03c82bf2439014e029853d0a7649fc16a91b080a7098c03b9290806f0014004935504d609bc723800500124d5413793e500ea03c4107820927ea1c74173821f080a000c1a3803710d62094410835707e2036c064835b027a035c1df805d0ab2503201bc00500124d5414982e7043e001400493e50006014c1f9815d073a4d54107820127ea4f8c38e839f06ba33240668743006e336c273931b281a03d42998537015500de0f3803680a70014004935504de4f94104871d05ce087c202805310d631749e8806906ad014e002800927ca082402993d1106a0f1c1a3800280a70014004935504d609bc723839d000a00249aa826f27ca01d4078820905ce087c001806100060f9400493e3000a4d5466493e5041e08249fa827d06b60d1c1cf835d078e20fc36d857b045a036c0728cdb0a2e4dac029909720ae2fbc85b40618d020d3c06583be805f1b6c3f8830c80130b9c10f8005005e21ac9e887010dbe1c742028003102a0044052800900e20184652407180060f9c01740378c52139a017c009000a1c7401783a3071e344436f8071194a227413780370ffd01c601783df000500de72393aa805f00240178295000a4eaca42825b1b7e1032017c005005e4f4443b874b017a00dc03f8008805f0e741cf80bd001200140018389017e018497080f3013600cc10794850e3a1ffc44e83e5188232dc28b86df080a0b9c1fa870b01b2197c321867d0b2a1f24066874309ce004430c87c30ac209f4038802f019e0b4c860892121dd033e8d1892122d100be379842b120a242c95e89450b2600bc1b991b3090242b2066c74f106e21dc3e640bf873a0e7c07280bd800a03b41208009275601861378e4680b3145c09a8bce805308ac05e4009818e002200cc5ef1fb9002615382eb04da001438e800306b60e7c1ce835d00120f9400c802900c20164001835b06ba00240148019073a0e7c2af81e701bd0186173821f080a39d411880d31746079c2ce80310c8202fa02cc0ef01bd00a6002801927a221dc1ce80cc8033000c00483f10dbe08b4004800307ca1e541ad800d054e0bac1cb839f073a0d741f89377113a006401480cf039239d4376826d04d610141e4855f0ab6077c2f78061001e15bc963878d00b20c5c35d4059961a01641148b7081b319fc6df40cf9cea001438e84052752290c43b823503d617ac09a805b979e03d2004c00306ba0e741cf835b019e002406d80de8013033c001835d073a0e5c1ad82a705d609bc002871d05ce087c20280090382503402d824310ee1d3c06486250ab1016e13782e7043e0bac0e0867f0006038436f839d04da09ac002871d080a016c1cf8d3d0009016e3a1822d183e0f9c03040098006038406c800d019e0d741ad82a705d609b4002871d080a0174073805b10ee088c3a7855f0ab6179c31280090ae2003a02dc35d073a) (ReplayFast.packedGroup 6 0x40c084809100260fc4052400f800a1af451c8719000a1ad400b80090d7a01b40098741012a037467d87c9001e212c108857a801f005c04a800900264fc452d80050d7a01b414e8d272942000c7aa810302121cfc51c92c10d721ad4007801b18ce053c0a1401b800a000c01783e700360f1c4cd857106a218042ab8a42802f001400987411472002496086bd0d721ad4001801f0e1e073c10b80170462034c06881e703c205845588d87011600c4044802307e20d1c1ae870b027a157c2864023816615da00bc0050d7a01b414d8d2729421d040e7801f0e7e4b0435c86b50006296c1a3835d06b6008c41283570abe03245e7803a802728e400280092582031c35e806d0006004c38c8a43002e079c0f0801986ba157a00bc29b1a4e4ad496080c30d72296c633835d06b6053c435824d0246081400893290dd60fda009ca39000a002496086bd00da000c1f383e505360d1c1ae835b1a4e004c0f480b1095a2e7401c8600802701845058a4280130014004829b275500260048115000a1d0400180c720ba01140cd4009854a00160018005002600640048049002e028488c8f4d07fe08e40534017803200148288033002600240858017074e01b4a0f4033800600240098049003247d4084801707fe3d5402b4021976e335c2c68cd2802f0064021400980260064002832b002e002400c8013000a000ca5f80c7155e0ad401083df1fc100860098019297e001400480c7155e07e401a40098012005e002801907324852004c01900262e9c0358005297e527c8288a390042005c019804f006e002459287af04e600fa004c0410cca001400c801300d6485400487c5072606dc1398975007e24345db8cd70b1a10aa010c013003201ac6c7809f007e01bc592808d04a900661cb802100f2004c04b839f00da28e400c810b283e014a00cc07914720e7c0368013012a025c001801910d61d244108825102a4b5402c8a430e321554281809900221ef4458835680b30e7c0368079003221ac3a48013012a4b540018825104228e404b83651739006603c8019073e01b46888a390026025c029401980f228e41cf8013012e006443c8053800a01c437082ff250a34ba00cc00300f20064633840114720e7c0368013012a024404b80050e9e130c087810709c24b5444183b1001e01640548177015a19f402984ad009a266c00886010ae215545214053800a030402984551c0a34cc6388e0d03de379202cc3f511061a046df802f00b1006603c8a39073e004c04a8097046233b400c88370e8606fc08b80a90af615e461f83ad01671414521401980f208c46768a39073e004c04b83f50f92006442582110f99006603c823119da004c1cf806d0e9e220c1d7809525aa041c51c8091012e001400180a9063e02b433e801907ca508200cc0c11486006479b40ad8e1636fc36e80c08153004c03c839f130d0296068888307b502669bc8099057e0b0c05640999e660b4c766408b843e0bfc5414071800a066a026c6e7009901863fb904e8013002415f82d32195017e0248f4d029901661a783c7036206b41df403f80821dbc146828705864592009c03f0026001424e405380821f2c66d403f872e00fa01bc037057e0b4c864404d876e0ada020c04d057e0b4c86a403f802600860028cb4802702640108231000a000c1f28041002602fc04c80410e96138c0098021000630c406880d303a601c40028003242a00fc127839d073e05dc38c40418042000c1f88099186208c4029852f07ea0014020800280a7000c01083f107ea074c04c8c3104620014020d215007e097c1c480c5015100860108099000a0104001835900420014001805307da4852029c05900ba026408a84e30a5e0084002800307ea014c11e83df070e02a45b28cb319ba30d464e80d519ad01761018215022101660108099000a4e4ca50805307fe0e1c1cc839b00da507c2718105296a0bdc5b28b2480a70084021c0052429008e63383f5005e0f1a010c003000a02641ad803f04be093c02980c518ce0fb443580070e9e1d2427088251042205438086ff0086004418680a5019209ec00b8021004652d496a8d870a5e15742dd80590075014e001803f013203e402981150f2614bc27084e31992017404c839d073e01b43a488370f99017600183e7007e00141fa80cb00060f9c1fa803f07be1004127835b068e09f404c8005002e017c01092d5293e361c1e383270fea1fdc017821305121804094865f19b6018404591ab0a721c42029c003007e001404c94b5019a1d2c05b84e319920e240018005296a033444b83df07ce00fc1ad834704fa026413d81cd0c7e19243a492e71c1e20d41e380b31eaa06d41df80330c0204a4043805d06ba014a066c3e7007e0fd4065c38904f502fe3c9811b0ecd026603c800520a101e61cb80051d1501d61e082d5207901c60868105001d00fe1ac82a680532eec1898098804b21ac0148815007d001601293e3000a01c438e93f500ca3234273941e80e300142838199017d00a638e82e7043e101437f886b0e0220540528010804f000c013886f102a101417a92d300ea01e2013c4591a9232ba012c02500520e9c03680711a220014013850680ef01dc1898315162500a600280250052066405040bda90a03dc0154029804a00a40f98071000a02f443a93d10a0d))) (q (ReplayFast.packedGroup 6 0x1940088005002a000c00280090022002c39c829b00c60f9c06c400b8002019400880050016005614d93548017001400082210012004435a86750dbe0c3439f84050e720324057801700b5002600483990015002600480150002141a00ac00b00360064202801500120014001871d0d660d645578393195a32dc01e401b818e005400480010006007400d8076803b00540638aaf00da002c00c8009000a000c646801d003e0f7c66082bb194a1a64656401f817a328c5f4401d800200a200dc35b00e6061c050905c8033005400c80c7155d006600280010012446400180190006002400080150142417402281fa80334cc41ef8960802b0024000800500064cb400a8019080a0d6c00d80870016102c1c9805f00ea061c03b93e526aa03cc64a401b800600040028405016a07a401e871d05da0bbc288808e803300540028009265a0004001911901421f441ad8393006a021c9bd80750042061c0008baf06022c1a00ac06d000a002499680010006002c1ff840b00be00545d1861d003601dc00c8075030e021a00cc0050b9a000400180190b39006e0008c9b0015005600580090002326c25d400b80020194004c39f0012000400583a31eb1002e1cb800b0012000400280030096031c152804520b9002e0018001001600247bf800f80023d62005c06d002a0024000800505360be4100820f01e203cc00783a31122002c004800104420014319858b02a22462007c397001d00661f080da801f00240074015800200241cb844680130014152839d000a0a8400a8009003641740018c8d0031006e43b80030002458a004c015000a0004004823b053652146894009873a002400280030542417400cc0450035002600a80050d7a01b4000800317461874004829b25c2080410786328013001400a800300021af40368ba30c3a00240f392c100060064521401b80022f6c18b8b0c802b00041ba4011800232d2004c0db00030014001800900220004003801b002a3f8200dc3ff10ea1f4401b40078cea193c9ab881d1ae60ffc0034001803e03b4002801d00360024008803105f21a649c483950036002400e8005003e03b4008803105f21a649c48393000222f4557806b000652fc65b80a310e600e200fc001000a007445e8aaf0036004400480031fc201341ff803100790076000801d03e600440048efc803b000402e801b0022002400280031fc208f408883590fa203a455781f9025d006e008800902b20012008c001001200140018011080a03b485c93ab0e3a006c33a87411ada4d3c08a81170322009411883f28037001400893ab0d3203b400080090036007445a83952711007600d8871000a00449d586990e3a4fd40048003003a4e24a5f8cb701450076008801b001200140c688710d6e1c7485c80ed080a00040018e750fa200ba00dc00500224eac34c93f501da101400080090006006c11b88b512ca330404981e3013a02ec15d401b802211e4004818d00360ea403587ae803700040088479000a4eac34c80090d8a19ec52185170cf20204660818d0e3a045482e84e1195600740cb845a80230044004839b24290046000800500221d0400482770e7e007a008c0090022006c1d392148037004443880050d6e0004004800300361cf401183ff06b200f40268aae803704543a69367297e07e4557401180020024002800300da00ac11b8cc11722006c3a2802d117a041c557804d056e0ed4200801101064b3c0b787c2805b08dc0008003022233a43b3401b8002001408a82e1117a006a015c001001200140018cc1242a08f41ac8aaf057233a404d4007805a193a000c00707320002010c28b038900060038237000a002400180211fc20e84202806d0b9a35cc9fd859d0d321d440f483b507660002010c007046e002400280030046101407693f50e3a03ac05a803f076a01f200acd6d1799001e001800500120054019802b004200ec003803e80732fa401c8311062a2ef201cc03900fd00fe20293fb03d200f201dc06d0b9a4fec5d18da4806742e40768405006500ae00a8199296a008400a80ed000a0024001802b071a325401882f8807300e418c8bb880732ed42c38cc2805703b4202806d1ae60ea49fd838103d202c405580108043000c0048015080a03b485c93ab27ea02d400286990ea200ac0f4871d296a0084033886b002100ae11881d301a6021402340218006002400a8405000a1c749fa81e9007a03b49d58699296a09e4015835d00ce02d406e805500a21d4423c80210c0a1c62010c55f00420c44034403782762f3201ac3ff016a4bf4097402d85024e2a00ac00920a200140048003006a00dca0287d10d661ce439f8675265a030c1cd835b058e048c0168014806f008c1ff8005006a1cfc004801f803e000a01ac0230736001401b8009265a00d408584e300060d6c0438075164a061c927403780460ccc4c040358012001400181e92766383c97e803d198100ce11880d103a6034c01982f9275600c2019c699037a011a018c141278100be35980e3005a0fca011c0092429007e33a8cc10d8a0a043854009872e0e74004401b99d22aba00bc0af0192156a009c6750f66116440e881501f900261cf800900da349c14d800480130024745400f80f6382a004c0050d7a28e438c800f018e001400492c1000607840f3820b002e) (q (ReplayFast.packedGroup 2 0x4bb4013400f800a002c004800f00060ffc1d28012801f002c007400d80120014182800b8022002c002800d001219d400a93e526aa03cc645401580021272008c397001500360048005001619d400183ff002a003420580eb0172004444e40158012000c00580050cea5084008c3e31b7d002e001835b0002) (ReplayFast.packedGroup 0 0xc0028001001219d4005800f0976023c003800d0726)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39484 : (runProg 6 (evenMask 217) (s39484,get4 s39484 0) p39484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h86 h88 h90 h92 h100 h102 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3194,Z6576,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4112,Z7434,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5028 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2398 u102 102),(R (R Z5782 u36 36) u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z141,Z3318,Z6789,Z141⟩,⟨Z973,Z4508,Z7774,Z973⟩,⟨Z1931,(R Z5163 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2574 113),Z5890,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3619,Z7007,(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4724,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2110,Z5311,Z2110,Z2110⟩,⟨Z2790,Z6108,Z2790,Z2790⟩⟩,⟨⟨(R u44 Z569 44),Z3830,Z7199,(R u44 Z569 44)⟩,⟨(R u92 Z1376 92),Z4877,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u44 Z2245 44),Z5692,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2986,Z6292,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3221,Z6624,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4174,Z7486,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5048,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2478,(R Z5798 u102 102),Z2478,Z2478⟩⟩,⟨⟨(R Z192 u100 100),Z3412,Z6899,(R Z192 u100 100)⟩,⟨(R u92 Z1011 92),(R (R Z4565 u36 36) u100 100),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z1977,Z5218,Z1977,Z1977⟩,⟨(R u113 Z2635 113),Z5986,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3666,Z7042,(R u1 Z415 1)⟩,⟨(R u24 Z1201 24),Z4769,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2141,Z5461,Z2141,Z2141⟩,⟨(R u127 Z2847 127),Z6156,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3882,Z7247,(R u15 Z622 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4914,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2313,(R (R Z5716 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u90 Z3009 90),Z6348,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),Z6692,(R u1 Z42 1)⟩,⟨(R u79 Z794 79),Z4248,Z7696,(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),Z5091,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2526 113),(R Z5815 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z244,Z3488,Z6922,Z244⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z4600 u102 102),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2029,Z5261,Z2029,Z2029⟩,⟨Z2695,Z6030,Z2695,Z2695⟩⟩,⟨⟨Z470,Z3704,Z7101,Z470⟩,⟨Z1274,Z4805,Z1274,Z1274⟩,⟨Z2167,Z5492,Z2167,Z2167⟩,⟨Z2897,Z6196,Z2897,Z2897⟩⟩,⟨⟨Z689,Z4018,Z7269,Z689⟩,⟨Z1495,Z4934,Z1495,Z1495⟩,⟨Z2349,Z5740,Z2349,Z2349⟩,⟨(R u127 Z3063 127),Z6448,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3271 63),Z6737,(R u1 Z91 1)⟩,⟨Z922,(R (R Z4430 u36 36) u100 100),Z7728,Z922⟩,⟨Z1893,Z5145,Z1893,Z1893⟩,⟨(R u49 Z2542 49),Z5849,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3572,Z6984,(R u15 Z309 15)⟩,⟨(R u22 Z1095 22),Z4672,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2066,(R Z5279 u102 102),Z2066,Z2066⟩,⟨(R u113 Z2738 113),Z6070,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z507,Z3763,Z7162,Z507⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4856,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2189,(R (R Z5613 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u49 Z2932 49),Z6230,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z714,Z4056,Z7306,Z714⟩,⟨Z1529,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1529,Z1529⟩,⟨Z2365,(R (R Z5764 u36 36) u100 100),Z2365,Z2365⟩,⟨(R u63 Z3128 63),Z6534,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3200,Z6588,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4130,Z7441,(R u79 Z748 79)⟩,⟨(R Z1629 u28 28),Z5034,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5786 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z165 u36 36),Z3323,Z6830,(R Z165 u36 36)⟩,⟨Z980,Z4522,Z7806,Z980⟩,⟨Z1935,Z5174,Z1935,Z1935⟩,⟨Z2593,Z5930,Z2593,Z2593⟩⟩,⟨⟨Z390,Z3635,Z7014,Z390⟩,⟨(R u24 Z1189 24),Z4736,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2119,Z5443,Z2119,Z2119⟩,⟨(R (R Z2803 u86 86) u102 102),Z6126,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u44 Z583 44),Z3848,Z7217,(R u44 Z583 44)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4886,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u44 Z2252 44),Z5702,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z2990 u26 26),Z6310,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3225,Z6640,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4182,Z7585,(R u15 Z765 15)⟩,⟨(R Z1735 u36 36),Z5052,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2503 u108 108),(R Z5802 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3432,Z6906,(R u1 Z200 1)⟩,⟨Z1023,(R (R Z4576 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1989,(R (R Z5237 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2668 u36 36),Z5994,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z429,Z3680,Z7047,Z429⟩,⟨Z1247,(R (R Z4774 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2145,(R (R Z5466 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2855,Z6164,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z647 79),Z3976,Z7251,(R u79 Z647 79)⟩,⟨(R u92 Z1445 92),Z4918,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2319,(R Z5721 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3019 63),Z6414,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3258 127),Z6702,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4332 u36 36) u100 100),Z7703,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1811,Z5097,Z1811,Z1811⟩,⟨(R u113 Z2530 113),Z5826,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z262,Z3496,Z6936,Z262⟩,⟨(R u22 Z1082 22),(R Z4616 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2034,Z5265,Z2034,Z2034⟩,⟨(R Z2699 u100 100),Z6038,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z482 u26 26),Z3733,Z7125,(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4811,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2171,Z5500,Z2171,Z2171⟩,⟨(R Z2907 u88 88),Z6204,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z694,Z4036,Z7277,Z694⟩,⟨Z1500,(R (R Z4956 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2353,Z5748,Z2353,Z2353⟩,⟨Z3082,Z6498,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3291 127),Z6757,(R u1 Z103 1)⟩,⟨Z941,Z4470,Z7733,Z941⟩,⟨Z1911,(R (R Z5151 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2546 49),Z5856,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3578,Z6989,(R u79 Z328 79)⟩,⟨(R u24 Z1130 24),Z4685,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5288,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6080,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3771,Z7178,(R u15 Z531 15)⟩,⟨(R u90 Z1333 90),(R (R Z4860 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2197 44),Z5647,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2947 113),Z6244,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z718,Z4076,Z7346,Z718⟩,⟨Z1536,(R (R Z5016 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2377,(R (R Z5769 u36 36) u100 100),Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z6546,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3208,Z6596,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4142,Z7451,(R u79 Z752 79)⟩,⟨Z1659,Z5038,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z173,Z3328,Z6846,Z173⟩,⟨(R u24 Z989 24),Z4540,Z7851,(R u24 Z989 24)⟩,⟨Z1939,Z5183,Z1939,Z1939⟩,⟨(R u49 Z2610 49),Z5958,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3642,Z7025,(R Z400 u88 88)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4747,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2133,Z5451,Z2133,Z2133⟩,⟨(R u63 Z2808 63),Z6134,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z602,Z3868,Z7238,Z602⟩,⟨(R u92 Z1426 92),Z4895,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u44 Z2261 44),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u90 Z2998 90),Z6318,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3238 63),Z6660,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4210,Z7622,(R u79 Z786 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5056,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),(R Z5807 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3455,Z6910,(R u65 Z221 65)⟩,⟨Z1063,(R (R Z4582 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2002,Z5247,Z2002,Z2002⟩,⟨(R Z2673 u36 36),Z6014,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,Z7053,(R u65 Z441 65)⟩,⟨(R Z1257 u26 26),Z4780,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2149 44),(R (R Z5470 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u24 Z2875 24),Z6172,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z658 79),Z3984,Z7256,(R u79 Z658 79)⟩,⟨Z1471,Z4924,Z1471,Z1471⟩,⟨Z2338,Z5728,Z2338,Z2338⟩,⟨(R u127 Z3045 127),Z6426,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3263 127),Z6710,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4348,Z7709,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5128 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2534 113),Z5838,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z275,Z3505,Z6940,Z275⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4636,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2044,(R (R Z5269 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u49 Z2712 49),Z6050,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z489,Z3739,Z7133,Z489⟩,⟨(R u90 Z1320 90),Z4838,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2181,Z5506,Z2181,Z2181⟩,⟨(R Z2911 u88 88),Z6218,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z702,Z4040,Z7290,Z702⟩,⟨(R u22 Z1508 22),Z4963,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2357,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2357,Z2357⟩,⟨(R u92 Z3106 92),Z6520,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3295 127),Z6764,(R u65 Z117 65)⟩,⟨Z960,(R Z4480 u102 102),Z7744,Z960⟩,⟨(R Z1922 u102 102),(R (R Z5155 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2550 49),Z5864,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3595,Z6993,(R u79 Z340 79)⟩,⟨Z1174,Z4700,Z1174,Z1174⟩,⟨Z2083,Z5299,Z2083,Z2083⟩,⟨Z2756,Z6093,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z545 79),Z3794,Z7186,(R u79 Z545 79)⟩,⟨Z1355,(R (R Z4864 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2231,Z5659,Z2231,Z2231⟩,⟨(R u113 Z2956 113),Z6260,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z722,(R Z4086 u102 102),Z7359,Z722⟩,⟨(R u90 Z1545 90),(R (R Z5020 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2384,(R (R Z5773 u36 36) u100 100),Z2384,Z2384⟩,⟨(R u127 Z3163 127),Z6558,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3214,Z6608,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4156 u102 102),Z7467,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5042,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R Z5794 u102 102),Z2454,Z2454⟩⟩,⟨⟨Z188,Z3357,Z6886,Z188⟩,⟨(R u92 Z1004 92),Z4550,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1943,Z5190,Z1943,Z1943⟩,⟨(R u113 Z2624 113),Z5968,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3651,Z7034,(R Z404 u88 88)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z4757,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u44 Z2137 44),Z5457,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z2837 127),Z6144,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z618,Z3878,Z7242,Z618⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4902,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2295,(R (R Z5712 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u90 Z3004 90),Z6338,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6668,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4237,Z7691,(R u79 Z790 79)⟩,⟨Z1765,Z5070,Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z5811 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3462,Z6915,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z4592 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2024,Z5256,Z2024,Z2024⟩,⟨Z2686,Z6022,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z450 65),Z3697,Z7074,(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),Z4801,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,(R Z5478 u102 102),Z2153,Z2153⟩,⟨Z2886,Z6184,Z2886,Z2886⟩⟩,⟨⟨Z671,Z4006,Z7263,Z671⟩,⟨Z1490,(R Z4928 u102 102),Z1490,Z1490⟩,⟨Z2344,Z5733,Z2344,Z2344⟩,⟨(R u127 Z3056 127),Z6440,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3267 63),Z6716,(R u65 Z70 65)⟩,⟨(R u90 Z904 90),Z4356,Z7720,(R u90 Z904 90)⟩,⟨Z1874,(R (R Z5138 u36 36) u100 100),Z1874,Z1874⟩,⟨(R u113 Z2538 113),Z5845,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3547,Z6945,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4648,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R Z2053 u36 36),(R (R Z5274 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2727 113),Z6062,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z500,Z3759,Z7155,Z500⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4852,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2185 u108 108),(R (R Z5598 u36 36) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2921 49),Z6225,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z708,Z4050,Z7296,Z708⟩,⟨(R u22 Z1515 22),Z4999,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2361,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2361,Z2361⟩,⟨(R Z3118 u108 108),Z6526,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3299 127),Z6777,(R u65 Z128 65)⟩,⟨Z967,Z4498,Z7758,Z967⟩,⟨Z1927,(R Z5159 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2570 113),Z5870,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z353,Z3615,Z6998,Z353⟩,⟨(R Z1180 u88 88),Z4712,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,Z5307,Z2096,Z2096⟩,⟨(R u22 Z2769 22),Z6098,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z556 79),Z3813,Z7193,(R u79 Z556 79)⟩,⟨(R u92 Z1369 92),(R Z4868 u102 102),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2238 u108 108),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2966,Z6280,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z732 15),Z4098,Z7395,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5024 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2393,(R (R Z5777 u36 36) u100 100),Z2393,Z2393⟩,⟨Z3175,Z6566,Z3175,Z3175⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3195,Z6578,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4116,Z7435,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u102 102),(R (R Z5783 u36 36) u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z158,Z3319,Z6791,Z158⟩,⟨Z974,(R (R Z4514 u36 36) u100 100),Z7780,Z974⟩,⟨Z1932,(R Z5164 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2575 113),Z5914,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z380,Z3620,Z7009,Z380⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4728,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2112,Z5312,Z2112,Z2112⟩,⟨(R Z2800 u102 102),Z6110,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z576,Z3842,Z7200,Z576⟩,⟨Z1381,Z4880,Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z5694,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z2987 u26 26),Z6298,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3222,Z6626,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4176,Z7488,(R u15 Z762 15)⟩,⟨Z1712,Z5049,Z1712,Z1712⟩,⟨Z2494,(R Z5799 u102 102),Z2494,Z2494⟩⟩,⟨⟨(R Z193 u100 100),Z3417,Z6901,(R Z193 u100 100)⟩,⟨Z1012,(R (R Z4568 u36 36) u100 100),Z1012,Z1012⟩,⟨Z1978,Z5219,Z1978,Z1978⟩,⟨(R u113 Z2636 113),Z5988,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3672,Z7043,(R u1 Z420 1)⟩,⟨(R u24 Z1202 24),Z4771,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,Z5462,Z2142,Z2142⟩,⟨(R u127 Z2849 127),Z6158,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3883,Z7248,(R u15 Z634 15)⟩,⟨(R u92 Z1437 92),Z4915,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2316,(R Z5718 u102 102),Z2316,Z2316⟩,⟨(R u90 Z3010 90),Z6408,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z6694,(R u1 Z43 1)⟩,⟨Z810,Z4326,Z7697,Z810⟩,⟨(R Z1788 u36 36),(R (R Z5092 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2527 113),(R Z5816 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z247,Z3489,Z6929,Z247⟩,⟨(R u24 (R u22 Z1079 22) 24),(R Z4604 u102 102),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2030,Z5262,Z2030,Z2030⟩,⟨(R Z2696 u100 100),Z6032,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z472,Z3706,Z7118,Z472⟩,⟨Z1280,Z4808,Z1280,Z1280⟩,⟨Z2168,Z5494,Z2168,Z2168⟩,⟨Z2899,Z6198,Z2899,Z2899⟩⟩,⟨⟨Z690,Z4024,Z7270,Z690⟩,⟨Z1496,Z4935,Z1496,Z1496⟩,⟨Z2350,Z5743,Z2350,Z2350⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3272 63),Z6748,(R u1 Z92 1)⟩,⟨Z925,(R (R Z4432 u36 36) u100 100),Z7730,Z925⟩,⟨Z1894,Z5146,Z1894,Z1894⟩,⟨(R u49 Z2543 49),Z5850,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3574,Z6985,(R u15 Z315 15)⟩,⟨(R u22 Z1096 22),Z4676,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2076,(R Z5281 u102 102),Z2076,Z2076⟩,⟨(R u113 Z2739 113),Z6072,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z512,Z3764,Z7170,Z512⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4857,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u44 Z2191 44),(R (R Z5614 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2940 113),Z6232,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z715,Z4062,Z7321,Z715⟩,⟨Z1530,(R (R Z5013 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2366,(R (R Z5765 u36 36) u100 100),Z2366,Z2366⟩,⟨(R u63 Z3136 63),Z6536,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3201,Z6590,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4132,Z7442,(R u79 Z749 79)⟩,⟨(R u92 Z1644 92),Z5035,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z166 u36 36),Z3324,Z6836,(R Z166 u36 36)⟩,⟨(R u24 Z982 24),Z4526,Z7807,(R u24 Z982 24)⟩,⟨Z1936,Z5177,Z1936,Z1936⟩,⟨Z2594,Z5942,Z2594,Z2594⟩⟩,⟨⟨Z392,Z3637,Z7015,Z392⟩,⟨(R u24 Z1190 24),Z4740,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2121,(R (R Z5444 u36 36) u100 100),Z2121,Z2121⟩,⟨(R (R Z2804 u86 86) u102 102),Z6128,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z586 u28 28),Z3854,Z7220,(R Z586 u28 28)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4888,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u44 Z2254 44),Z5704,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z2991 u26 26),Z6312,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3226,Z6644,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4184,Z7586,(R u15 Z767 15)⟩,⟨(R Z1736 u36 36),Z5053,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2504,(R Z5803 u102 102),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z201 1),Z3434,Z6907,(R u1 Z201 1)⟩,⟨(R u22 Z1025 22),(R (R Z4578 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1990,Z5243,Z1990,Z1990⟩,⟨(R Z2670 u36 36),Z5996,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,Z7049,(R u65 Z434 65)⟩,⟨Z1248,(R Z4775 u102 102),Z1248,Z1248⟩,⟨Z2146,(R (R Z5467 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2859,Z6166,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z648 79),Z3978,Z7253,(R u79 Z648 79)⟩,⟨Z1447,Z4919,Z1447,Z1447⟩,⟨Z2321,(R Z5722 u102 102),Z2321,Z2321⟩,⟨(R u63 Z3024 63),Z6416,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3259 127),Z6704,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4336 u102 102),Z7704,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z5098,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2531 113),Z5833,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3498,Z6937,(R u22 Z263 22)⟩,⟨(R u22 Z1083 22),(R Z4620 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2038,Z5266,Z2038,Z2038⟩,⟨Z2700,Z6040,Z2700,Z2700⟩⟩,⟨⟨(R Z483 u26 26),Z3735,Z7126,(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4827,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2172,Z5503,Z2172,Z2172⟩,⟨(R Z2908 u88 88),Z6206,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z695,Z4037,Z7279,Z695⟩,⟨(R u22 Z1502 22),Z4959,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2354,Z5749,Z2354,Z2354⟩,⟨(R u44 Z3085 44),Z6500,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3292 127),Z6760,(R u1 Z104 1)⟩,⟨Z948,(R (R Z4474 u36 36) u100 100),Z7739,Z948⟩,⟨(R Z1918 u102 102),(R (R Z5152 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2547 49),Z5857,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3579,Z6990,(R u79 Z331 79)⟩,⟨Z1167,Z4688,Z1167,Z1167⟩,⟨(R Z2080 u102 102),Z5289,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2750,Z6088,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z539 79),Z3773,Z7180,(R u79 Z539 79)⟩,⟨(R u90 Z1334 90),(R (R Z4861 u36 36) u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2198 44),(R (R Z5653 u36 36) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2952 113),Z6250,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z719,Z4078,Z7350,Z719⟩,⟨(R u90 Z1538 90),(R (R Z5017 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2378,(R (R Z5770 u36 36) u100 100),Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3211,Z6598,(R u1 Z15 1)⟩,⟨(R u79 Z753 79),Z4144,Z7452,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5039,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z178,Z3351,Z6866,Z178⟩,⟨(R u92 Z998 92),Z4542,Z7852,(R u92 Z998 92)⟩,⟨Z1940,Z5185,Z1940,Z1940⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z401,Z3644,Z7026,Z401⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4748,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2134,(R (R Z5454 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u63 Z2814 63),Z6136,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u92 Z605 92),Z3873,Z7239,(R u92 Z605 92)⟩,⟨(R u92 Z1427 92),Z4898,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5709 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u90 Z3001 90),Z6320,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z6662,Z35⟩,⟨(R u79 Z787 79),(R (R Z4214 u36 36) u100 100),Z7688,(R u79 Z787 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5062,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),(R Z5808 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3456,Z6911,(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4584 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2004,(R (R Z5248 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2678,Z6016,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z3690,Z7057,(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),Z4781,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2150 44),(R (R Z5471 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u24 Z2877 24),Z6174,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z659 79),Z3990,Z7257,(R u79 Z659 79)⟩,⟨Z1478,Z4925,Z1478,Z1478⟩,⟨Z2339,Z5729,Z2339,Z2339⟩,⟨(R u127 Z3049 127),Z6428,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3264,Z6712,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4352,Z7710,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5131,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z5839,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z284,Z3506,Z6942,Z284⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4638,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2045,(R (R Z5270 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u49 Z2717 49),Z6052,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3741,Z7135,(R u90 Z491 90)⟩,⟨(R u90 Z1321 90),(R (R Z4849 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2182,Z5507,Z2182,Z2182⟩,⟨Z2912,Z6220,Z2912,Z2912⟩⟩,⟨⟨Z705,Z4044,Z7291,Z705⟩,⟨(R u22 Z1509 22),Z4964,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2358,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2358,Z2358⟩,⟨Z3108,Z6522,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3296 127),Z6766,(R u65 Z118 65)⟩,⟨Z964,Z4482,Z7746,Z964⟩,⟨Z1923,(R (R Z5156 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2551 49),Z5865,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3596,Z6994,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z4704,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,Z5300,Z2084,Z2084⟩,⟨Z2761,Z6094,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z550 79),Z3797,Z7187,(R u79 Z550 79)⟩,⟨Z1356,(R (R Z4865 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2235,Z5660,Z2235,Z2235⟩,⟨(R u113 Z2958 113),Z6264,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z723,(R Z4088 u102 102),Z7374,Z723⟩,⟨(R Z1550 u86 86),(R Z5021 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2386,(R (R Z5774 u36 36) u100 100),Z2386,Z2386⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3217,Z6616,(R u65 Z21 65)⟩,⟨Z758,Z4164,Z7472,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5043,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u44 Z2465 44),(R Z5795 u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R Z189 u100 100),Z3359,Z6890,(R Z189 u100 100)⟩,⟨(R u92 Z1005 92),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z1944,Z5211,Z1944,Z1944⟩,⟨(R u113 Z2632 113),Z5970,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3661,Z7035,(R Z405 u88 88)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R (R Z4758 u36 36) u100 100),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u44 Z2138 44),Z5458,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z2840 127),Z6146,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3879,Z7244,(R u15 Z619 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4904,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2300,(R (R Z5713 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u90 Z3006 90),Z6340,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3251 127),Z6669,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4239,Z7693,(R u79 Z791 79)⟩,⟨Z1782,Z5071,Z1782,Z1782⟩,⟨(R u49 Z2520 49),(R Z5812 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3463,Z6916,(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R Z4593 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2025,(R (R Z5258 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2688,Z6024,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z452 65),Z3699,Z7078,(R u65 Z452 65)⟩,⟨(R u90 Z1267 90),Z4802,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,Z5484,Z2154,Z2154⟩,⟨Z2888,Z6190,Z2888,Z2888⟩⟩,⟨⟨Z676,Z4008,Z7264,Z676⟩,⟨Z1491,Z4929,Z1491,Z1491⟩,⟨Z2345,Z5734,Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6442,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3268 63),Z6720,(R u65 Z71 65)⟩,⟨(R u90 Z905 90),Z4362,Z7721,(R u90 Z905 90)⟩,⟨Z1880,(R Z5139 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2539 113),Z5846,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3551,Z6969,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4652,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2056 u36 36),(R (R Z5275 u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2731 113),Z6064,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3760,Z7156,(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4853,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R Z2186 u108 108),Z5604,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2926 49),Z6226,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z711,Z4052,Z7297,Z711⟩,⟨Z1516,(R (R Z5002 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2362,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2362,Z2362⟩,⟨(R u63 Z3125 63),Z6527,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3300 127),Z6782,(R u65 Z129 65)⟩,⟨Z969,Z4500,Z7764,Z969⟩,⟨Z1928,(R Z5160 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2571 113),Z5871,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3616,Z6999,(R u24 Z365 24)⟩,⟨Z1181,Z4716,Z1181,Z1181⟩,⟨Z2105,Z5308,Z2105,Z2105⟩,⟨(R u22 Z2773 22),Z6100,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z557 79),Z3823,Z7194,(R u79 Z557 79)⟩,⟨(R u92 Z1370 92),(R Z4869 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2240 u108 108),(R (R Z5670 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2968,Z6284,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z741 15),Z4100,Z7412,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5025 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2395 u102 102),(R (R Z5779 u36 36) u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3196,Z6580,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4120,Z7436,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5032,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2400 u102 102),(R (R Z5784 u36 36) u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R Z163 u36 36),Z3320,Z6807,(R Z163 u36 36)⟩,⟨(R u24 Z976 24),(R (R Z4516 u36 36) u100 100),Z7794,(R u24 Z976 24)⟩,⟨Z1933,Z5170,Z1933,Z1933⟩,⟨(R u113 Z2576 113),Z5918,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z383,Z3632,Z7010,Z383⟩,⟨(R u24 Z1187 24),Z4732,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2113,Z5436,Z2113,Z2113⟩,⟨(R Z2801 u86 86),Z6112,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u44 Z578 44),Z3843,Z7201,(R u44 Z578 44)⟩,⟨Z1393,Z4884,Z1393,Z1393⟩,⟨(R u44 Z2248 44),Z5700,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2988 u26 26),Z6300,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3223,Z6628,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4178,Z7578,(R u15 Z763 15)⟩,⟨(R Z1733 u36 36),Z5050,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2495,(R Z5800 u102 102),Z2495,Z2495⟩⟩,⟨⟨Z194,Z3418,Z6902,Z194⟩,⟨(R u92 Z1016 92),(R (R Z4572 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z1980,Z5220,Z1980,Z1980⟩,⟨Z2647,Z5990,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z424 1),Z3675,Z7044,(R u1 Z424 1)⟩,⟨(R u24 Z1207 24),Z4772,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2143,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2143,Z2143⟩,⟨(R u127 Z2850 127),Z6160,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3885,Z7249,(R u79 Z645 79)⟩,⟨(R u92 Z1438 92),Z4916,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2317,(R Z5719 u102 102),Z2317,Z2317⟩,⟨Z3012,Z6410,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),Z6696,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4328,Z7699,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5093 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2528 113),Z5821,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z256,Z3493,Z6930,Z256⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z4608 u102 102),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2032,Z5263,Z2032,Z2032⟩,⟨(R Z2697 u100 100),Z6034,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z480 u26 26),Z3729,Z7119,(R Z480 u26 26)⟩,⟨Z1287,Z4809,Z1287,Z1287⟩,⟨Z2169,Z5495,Z2169,Z2169⟩,⟨Z2902,Z6200,Z2902,Z2902⟩⟩,⟨⟨Z692,Z4028,Z7275,Z692⟩,⟨Z1497,Z4936,Z1497,Z1497⟩,⟨Z2351,Z5744,Z2351,Z2351⟩,⟨Z3071,Z6496,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3273 63),Z6749,(R u1 Z100 1)⟩,⟨Z926,Z4456,Z7731,Z926⟩,⟨Z1896,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1896,Z1896⟩,⟨(R u49 Z2544 49),Z5853,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3575,Z6986,(R u15 Z318 15)⟩,⟨(R u22 Z1101 22),Z4680,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5282 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6076,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3765,Z7173,(R u15 Z518 15)⟩,⟨(R u90 Z1331 90),Z4858,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2192 44),(R (R Z5615 u36 36) u100 100),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2943 113),Z6234,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z716,Z4064,Z7343,Z716⟩,⟨(R u90 Z1532 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,(R (R Z5766 u36 36) u100 100),Z2368,Z2368⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3202,Z6592,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4138,Z7443,(R u79 Z750 79)⟩,⟨(R u92 Z1645 92),Z5036,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5788 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z167 u36 36),Z3325,Z6837,(R Z167 u36 36)⟩,⟨(R u24 Z983 24),Z4534,Z7813,(R u24 Z983 24)⟩,⟨Z1937,Z5178,Z1937,Z1937⟩,⟨(R u49 Z2597 49),Z5954,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z394,Z3639,Z7018,Z394⟩,⟨(R u24 Z1191 24),(R (R Z4741 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨(R (R Z2805 u86 86) u102 102),Z6130,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z593,Z3861,Z7224,Z593⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4890,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u44 Z2255 44),Z5705,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z2992,Z6314,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3227,Z6648,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4188,Z7591,(R u15 Z768 15)⟩,⟨Z1737,Z5054,Z1737,Z1737⟩,⟨(R Z2505 u108 108),(R Z5805 u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3451,Z6908,(R u1 Z206 1)⟩,⟨(R u22 Z1031 22),(R (R Z4580 u36 36) u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1998,Z5244,Z1998,Z1998⟩,⟨(R Z2671 u36 36),Z6000,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3684,Z7050,(R u65 Z437 65)⟩,⟨Z1251,Z4776,Z1251,Z1251⟩,⟨(R u44 Z2147 44),(R (R Z5468 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2871,Z6168,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z656 79),Z3980,Z7254,(R u79 Z656 79)⟩,⟨Z1452,Z4920,Z1452,Z1452⟩,⟨Z2326,(R Z5724 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3025 63),Z6420,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3260 127),Z6706,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4340,Z7706,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1813 u100 100),Z5099,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2532 113),Z5835,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3500,Z6938,(R u22 Z267 22)⟩,⟨(R u22 Z1085 22),Z4628,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2039,Z5267,Z2039,Z2039⟩,⟨(R u49 Z2706 49),Z6042,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3737,Z7127,(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4828 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2179,Z5504,Z2179,Z2179⟩,⟨(R Z2909 u88 88),Z6210,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z696,Z4038,Z7281,Z696⟩,⟨Z1503,Z4960,Z1503,Z1503⟩,⟨Z2355,Z5750,Z2355,Z2355⟩,⟨(R u44 Z3088 44),Z6504,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3293 127),Z6761,(R u65 Z115 65)⟩,⟨Z949,(R (R Z4476 u36 36) u100 100),Z7741,Z949⟩,⟨(R Z1919 u102 102),(R (R Z5153 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2548 49),Z5858,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3589,Z6991,(R u79 Z334 79)⟩,⟨Z1168,Z4692,Z1168,Z1168⟩,⟨(R Z2081 u100 100),Z5290,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2753,Z6090,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z543 79),Z3774,Z7181,(R u79 Z543 79)⟩,⟨(R u90 Z1339 90),(R (R Z4862 u36 36) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2229,Z5655,Z2229,Z2229⟩,⟨(R u113 Z2953 113),Z6252,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z720,(R (R Z4082 u36 36) u100 100),Z7351,Z720⟩,⟨(R u90 Z1539 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2380,(R (R Z5771 u36 36) u100 100),Z2380,Z2380⟩,⟨(R u127 Z3154 127),Z6554,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3212,Z6600,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4146,Z7459,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z179,Z3352,Z6881,Z179⟩,⟨Z999,Z4544,Z999,Z999⟩,⟨Z1941,Z5187,Z1941,Z1941⟩,⟨(R u113 Z2622 113),Z5962,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3647,Z7032,(R Z402 u88 88)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4749,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2135,(R Z5455 u102 102),Z2135,Z2135⟩,⟨(R u63 Z2826 63),Z6138,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u92 Z608 92),Z3874,Z7240,(R u92 Z608 92)⟩,⟨(R u92 Z1430 92),Z4899,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5710 u36 36) u100 100),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3002,Z6328,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6664,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4220 u102 102),Z7689,(R u79 Z788 79)⟩,⟨(R Z1762 u100 100),(R (R Z5063 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2514 49),(R Z5809 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3458,Z6913,(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R (R Z4586 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2006,Z5254,Z2006,Z2006⟩,⟨Z2680,Z6018,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z447 65),Z3691,Z7071,(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),Z4782,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2151 44),(R (R Z5472 u36 36) u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u24 Z2878 24),Z6176,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z660 79),Z3992,Z7258,(R u79 Z660 79)⟩,⟨Z1481,Z4926,Z1481,Z1481⟩,⟨Z2342,Z5731,Z2342,Z2342⟩,⟨(R u127 Z3050 127),Z6436,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3265 63),Z6713,(R u65 Z68 65)⟩,⟨Z864,Z4354,Z7715,Z864⟩,⟨Z1871,Z5136,Z1871,Z1871⟩,⟨(R u113 Z2536 113),Z5841,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3528,Z6943,(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4640,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2046,(R (R Z5271 u36 36) u100 100),Z2046,Z2046⟩,⟨(R u49 Z2718 49),Z6058,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3756,Z7136,(R u90 Z497 90)⟩,⟨(R u90 Z1322 90),(R Z4850 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2183 u108 108),(R Z5589 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2917 49),Z6222,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z706,Z4046,Z7292,Z706⟩,⟨Z1510,(R (R Z4981 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2359,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2359,Z2359⟩,⟨(R u92 Z3112 92),Z6524,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3297 127),Z6768,(R u65 Z126 65)⟩,⟨Z965,Z4488,Z7752,Z965⟩,⟨Z1925,(R Z5157 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2568 113),Z5868,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3613,Z6995,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z4708,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2089,Z5301,Z2089,Z2089⟩,⟨Z2767,Z6095,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z551 79),Z3799,Z7191,(R u79 Z551 79)⟩,⟨(R Z1364 u28 28),(R (R Z4866 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),Z5661,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2961,Z6268,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z726 15),Z4092,Z7380,(R u15 Z726 15)⟩,⟨Z1553,(R Z5022 u102 102),Z1553,Z1553⟩,⟨Z2387,(R (R Z5775 u36 36) u100 100),Z2387,Z2387⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3218,Z6620,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4168,Z7484,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5045,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2466 44),(R Z5796 u102 102),(R u44 Z2466 44),(R u44 Z2466 44)⟩⟩,⟨⟨(R Z190 u100 100),Z3380,Z6891,(R Z190 u100 100)⟩,⟨Z1006,(R (R Z4560 u36 36) u100 100),Z1006,Z1006⟩,⟨Z1948,(R (R Z5212 u36 36) u100 100),Z1948,Z1948⟩,⟨(R u113 Z2633 113),Z5978,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z406,Z3663,Z7036,Z406⟩,⟨(R u24 Z1199 24),Z4761,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2139 44),Z5459,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z2841 127),Z6148,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z620 15),Z3880,Z7245,(R u15 Z620 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4910,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2303,(R (R Z5714 u36 36) u100 100),Z2303,Z2303⟩,⟨(R u90 Z3007 90),Z6344,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),Z6670,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4242,Z7694,(R u79 Z792 79)⟩,⟨Z1783,Z5072,Z1783,Z1783⟩,⟨(R u49 Z2524 49),(R Z5813 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3465,Z6917,(R u65 Z238 65)⟩,⟨Z1075,(R Z4596 u102 102),Z1075,Z1075⟩,⟨Z2027,(R Z5259 u102 102),Z2027,Z2027⟩,⟨Z2691,Z6026,Z2691,Z2691⟩⟩,⟨⟨Z455,Z3701,Z7080,Z455⟩,⟨(R u90 Z1268 90),(R (R Z4803 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,Z5490,Z2155,Z2155⟩,⟨Z2891,Z6192,Z2891,Z2891⟩⟩,⟨⟨Z679,(R (R Z4010 u36 36) u100 100),Z7266,Z679⟩,⟨Z1493,Z4931,Z1493,Z1493⟩,⟨Z2347,Z5735,Z2347,Z2347⟩,⟨(R u127 Z3061 127),Z6444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3269 63),Z6729,Z87⟩,⟨(R Z913 u86 86),Z4364,Z7722,(R Z913 u86 86)⟩,⟨Z1885,Z5140,Z1885,Z1885⟩,⟨(R u113 Z2540 113),Z5847,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3553,Z6982,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1093 22),Z4660,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2064,(R (R Z5276 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u113 Z2732 113),Z6066,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3761,Z7159,(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4854,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2187,Z5605,Z2187,Z2187⟩,⟨(R u49 Z2929 49),Z6227,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z712,Z4053,Z7303,Z712⟩,⟨(R u22 Z1520 22),Z5008,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2363,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2363,Z2363⟩,⟨(R u63 Z3126 63),Z6528,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3316,Z6783,(R u65 Z130 65)⟩,⟨Z970,Z4502,Z7766,Z970⟩,⟨Z1929,(R Z5161 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2572 113),Z5874,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z366,Z3617,Z7000,Z366⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4720,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2107,Z5309,Z2107,Z2107⟩,⟨Z2774,Z6102,Z2774,Z2774⟩⟩,⟨⟨Z562,Z3826,Z7195,Z562⟩,⟨(R u92 Z1371 92),(R Z4873 u102 102),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2241,(R Z5678 u102 102),Z2241,Z2241⟩,⟨Z2976,Z6286,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z742 79),Z4104,Z7420,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5026 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2396 u102 102),(R (R Z5780 u36 36) u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3183,Z6570,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3198,Z6586,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4122,Z7437,(R u79 Z747 79)⟩,⟨Z1606,Z5033,Z1606,Z1606⟩,⟨Z2401,(R (R Z5785 u36 36) u100 100),Z2401,Z2401⟩⟩,⟨⟨(R Z164 u36 36),Z3321,Z6829,(R Z164 u36 36)⟩,⟨(R u24 Z977 24),(R Z4518 u102 102),Z7801,(R u24 Z977 24)⟩,⟨Z1934,Z5173,Z1934,Z1934⟩,⟨(R u113 Z2577 113),Z5919,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z386,Z3633,Z7012,Z386⟩,⟨(R u24 Z1188 24),Z4734,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2115,Z5439,Z2115,Z2115⟩,⟨(R (R Z2802 u86 86) u102 102),Z6120,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u44 Z580 44),Z3847,Z7216,(R u44 Z580 44)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4885,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u44 Z2249 44),Z5701,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z2989 u26 26),Z6308,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3224,Z6632,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4180,Z7582,(R u15 Z764 15)⟩,⟨(R Z1734 u36 36),Z5051,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2501 u108 108),(R Z5801 u102 102),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3420,Z6904,(R u1 Z195 1)⟩,⟨(R Z1019 u88 88),(R (R Z4574 u36 36) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1983,Z5236,Z1983,Z1983⟩,⟨Z2665,Z5992,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z426 1),Z3677,Z7046,(R u1 Z426 1)⟩,⟨Z1235,Z4773,Z1235,Z1235⟩,⟨Z2144,(R (R Z5465 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u127 Z2852 127),Z6162,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3886,Z7250,(R u79 Z646 79)⟩,⟨(R u92 Z1439 92),Z4917,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2318,(R Z5720 u102 102),Z2318,Z2318⟩,⟨Z3018,Z6412,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),Z6700,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4330 u36 36) u100 100),Z7702,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5094,Z1791,Z1791⟩,⟨(R u113 Z2529 113),Z5824,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3495,Z6935,(R u22 Z261 22)⟩,⟨(R u22 Z1081 22),(R Z4612 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2033,Z5264,Z2033,Z2033⟩,⟨(R Z2698 u100 100),Z6036,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z481,Z3730,Z7122,Z481⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4810,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2170,Z5499,Z2170,Z2170⟩,⟨Z2906,Z6202,Z2906,Z2906⟩⟩,⟨⟨Z693,Z4034,Z7276,Z693⟩,⟨Z1499,Z4955,Z1499,Z1499⟩,⟨Z2352,Z5747,Z2352,Z2352⟩,⟨Z3073,Z6497,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3274 63),Z6753,(R u1 Z101 1)⟩,⟨Z940,Z4460,Z7732,Z940⟩,⟨Z1897,(R (R Z5150 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2545 49),Z5855,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3577,Z6988,(R u15 Z320 15)⟩,⟨Z1129,Z4684,Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5283 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6078,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3767,Z7177,(R u15 Z519 15)⟩,⟨(R u90 Z1332 90),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2193 44),(R Z5619 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2946 113),Z6236,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z717,Z4072,Z7344,Z717⟩,⟨(R u90 Z1533 90),(R (R Z5015 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2375,(R (R Z5768 u36 36) u100 100),Z2375,Z2375⟩,⟨(R u127 Z3151 127),Z6544,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3203,Z6594,(R u1 Z10 1)⟩,⟨(R u79 Z751 79),Z4140,Z7450,(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),Z5037,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z172,Z3327,Z6838,Z172⟩,⟨Z986,Z4538,Z7842,Z986⟩,⟨Z1938,Z5179,Z1938,Z1938⟩,⟨(R u49 Z2598 49),Z5956,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z397,Z3641,Z7020,Z397⟩,⟨(R u24 Z1192 24),Z4745,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,Z5450,Z2131,Z2131⟩,⟨Z2806,Z6132,Z2806,Z2806⟩⟩,⟨⟨(R u92 Z599 92),Z3866,Z7225,(R u92 Z599 92)⟩,⟨(R u92 Z1425 92),Z4892,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u44 Z2258 44),Z5707,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z2997,Z6316,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3237 63),Z6652,(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4204,Z7596,(R u79 Z785 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5055,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),(R Z5806 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3452,Z6909,(R u1 Z213 1)⟩,⟨(R u22 Z1032 22),(R (R Z4581 u36 36) u100 100),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2001,Z5245,Z2001,Z2001⟩,⟨(R Z2672 u36 36),Z6008,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,Z7051,(R u65 Z440 65)⟩,⟨Z1254,Z4778,Z1254,Z1254⟩,⟨(R u44 Z2148 44),(R (R Z5469 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u24 Z2872 24),Z6170,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z657 79),Z3982,Z7255,(R u79 Z657 79)⟩,⟨Z1470,Z4922,Z1470,Z1470⟩,⟨Z2329,Z5725,Z2329,Z2329⟩,⟨(R u63 Z3037 63),Z6424,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3261 127),Z6708,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4343,Z7708,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z5127,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2533 113),Z5837,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z269,Z3501,Z6939,Z269⟩,⟨(R u22 Z1086 22),Z4634,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2040,(R (R (R Z5268 u36 36) u100 100) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2707 49),Z6044,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3738,Z7131,(R Z485 u26 26)⟩,⟨(R u90 Z1319 90),(R Z4829 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2180,Z5505,Z2180,Z2180⟩,⟨(R Z2910 u88 88),Z6212,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z697,Z4039,Z7288,Z697⟩,⟨Z1504,Z4962,Z1504,Z1504⟩,⟨Z2356,Z5751,Z2356,Z2356⟩,⟨Z3099,Z6512,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3294 127),Z6762,(R u65 Z116 65)⟩,⟨Z950,(R Z4478 u102 102),Z7742,Z950⟩,⟨(R Z1920 u102 102),(R (R Z5154 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2549 49),Z5863,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3591,Z6992,(R u79 Z335 79)⟩,⟨Z1171,Z4696,Z1171,Z1171⟩,⟨(R (R Z2082 u100 100) u102 102),Z5296,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2755,Z6092,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z544 79),Z3793,Z7185,(R u79 Z544 79)⟩,⟨Z1341,(R (R Z4863 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2230,Z5656,Z2230,Z2230⟩,⟨(R u113 Z2955 113),Z6256,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z721,(R (R Z4084 u36 36) u100 100),Z7352,Z721⟩,⟨Z1542,(R (R Z5019 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2381,(R (R Z5772 u36 36) u100 100),Z2381,Z2381⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3213,Z6604,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z4152 u36 36) u100 100),Z7466,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5041,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5793 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z184,Z3355,Z6884,Z184⟩,⟨Z1000,Z4546,Z1000,Z1000⟩,⟨Z1942,Z5188,Z1942,Z1942⟩,⟨(R u113 Z2623 113),Z5964,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3649,Z7033,(R Z403 u88 88)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z4751,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2136,Z5456,Z2136,Z2136⟩,⟨(R u127 Z2834 127),Z6140,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z613 u108 108),Z3875,Z7241,(R Z613 u108 108)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4901,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z5711 u36 36) u100 100),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3003,Z6336,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z6666,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z4232,Z7690,(R u79 Z789 79)⟩,⟨(R Z1763 u102 102),Z5069,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2515 49),(R Z5810 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z6914,(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R Z4588 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2009,Z5255,Z2009,Z2009⟩,⟨Z2684,Z6020,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z449 65),Z3696,Z7072,(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),Z4783,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2152 44),(R Z5477 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2880,Z6182,Z2880,Z2880⟩⟩,⟨⟨Z669,Z4002,Z7259,Z669⟩,⟨Z1482,(R (R Z4927 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2343,Z5732,Z2343,Z2343⟩,⟨(R u127 Z3051 127),Z6438,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3266 63),Z6714,(R u65 Z69 65)⟩,⟨(R Z888 u26 26),Z4355,Z7716,(R Z888 u26 26)⟩,⟨Z1873,Z5137,Z1873,Z1873⟩,⟨(R u113 Z2537 113),Z5843,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3531,Z6944,(R Z295 u102 102)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4644,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2050,(R (R Z5273 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u49 Z2719 49),Z6060,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z498,Z3758,Z7146,Z498⟩,⟨(R u90 Z1324 90),Z4851,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2184 u108 108),Z5591,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2920 49),Z6224,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z707,Z4048,Z7294,Z707⟩,⟨(R u22 Z1514 22),Z4995,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2360,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2360,Z2360⟩,⟨(R u92 Z3115 92),Z6525,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3298 127),Z6776,(R u65 Z127 65)⟩,⟨Z966,Z4492,Z7757,Z966⟩,⟨Z1926,(R Z5158 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2569 113),Z5869,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3614,Z6997,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z4710,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,Z5303,Z2095,Z2095⟩,⟨(R u22 Z2768 22),Z6096,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z555 79),Z3800,Z7192,(R u79 Z555 79)⟩,⟨(R Z1366 u28 28),(R (R Z4867 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2237 u108 108),Z5662,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2965,Z6272,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z731 15),Z4096,Z7381,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5023 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2390,(R (R Z5776 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u127 Z3166 127),Z6564,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3220,Z6622,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4172,Z7485,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5047,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2467 44),(R Z5797 u102 102),(R u44 Z2467 44),(R u44 Z2467 44)⟩⟩,⟨⟨(R Z191 u100 100),Z3403,Z6898,(R Z191 u100 100)⟩,⟨(R u92 Z1010 92),(R (R Z4564 u36 36) u100 100),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1950,Z5215,Z1950,Z1950⟩,⟨(R u113 Z2634 113),Z5980,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3665,Z7038,(R u1 Z414 1)⟩,⟨(R u24 Z1200 24),Z4765,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2140 44),Z5460,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z2846 127),Z6154,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3881,Z7246,(R u15 Z621 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4912 u102 102),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2304,(R (R Z5715 u36 36) u100 100),Z2304,Z2304⟩,⟨Z3008,Z6346,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z6672,(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4244,Z7695,(R u79 Z793 79)⟩,⟨Z1784,Z5090,Z1784,Z1784⟩,⟨(R u113 Z2525 113),(R Z5814 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3467,Z6921,(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z4597 u102 102),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2028,Z5260,Z2028,Z2028⟩,⟨(R Z2694 u100 100),Z6028,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z459,Z3703,Z7097,Z459⟩,⟨Z1273,(R Z4804 u102 102),Z1273,Z1273⟩,⟨Z2156,Z5491,Z2156,Z2156⟩,⟨Z2896,Z6194,Z2896,Z2896⟩⟩,⟨⟨Z688,(R (R Z4012 u36 36) u100 100),Z7268,Z688⟩,⟨Z1494,Z4933,Z1494,Z1494⟩,⟨Z2348,Z5736,Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6446,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3270 63),Z6731,Z88⟩,⟨Z917,Z4368,Z7727,Z917⟩,⟨Z1886,Z5144,Z1886,Z1886⟩,⟨Z2541,Z5848,Z2541,Z2541⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3560,Z6983,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1094 22),Z4668,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2065,(R Z5277 u102 102),Z2065,Z2065⟩,⟨(R u113 Z2733 113),Z6068,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3762,Z7161,(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4855,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2188 u108 108),(R (R Z5611 u36 36) u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2930 49),Z6228,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z713,Z4055,Z7305,Z713⟩,⟨(R u90 Z1527 90),Z5009,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2364,(R (R Z5762 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6532,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z139,Z3317,Z6785,Z139⟩,⟨(R u24 Z971 24),Z4504,Z7768,(R u24 Z971 24)⟩,⟨Z1930,(R Z5162 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2573 113),Z5882,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3618,Z7001,(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4722,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2108,Z5310,Z2108,Z2108⟩,⟨Z2781,Z6104,Z2781,Z2781⟩⟩,⟨⟨Z565,Z3829,Z7198,Z565⟩,⟨(R u92 Z1375 92),(R Z4874 u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u44 Z2243 44),(R Z5679 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2977,Z6288,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z743 79),Z4108,Z7421,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5027 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2397,(R (R Z5781 u36 36) u100 100),Z2397,Z2397⟩,⟨Z3184,Z6572,Z3184,Z3184⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39484 ok39484)
