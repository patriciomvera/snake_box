import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1117012562409111624) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 8117306057544056471560) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315731) (lf 134148203675696) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205152082650513412) (lf 864786796167675928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044928033423917192) (lf 860277698713649172) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002017000365523092) (lf 7453250294686092181516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315739) (lf 8707755018878469062716) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 963862685005742120) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 12818251824) (lf 12550824083) (lf 12550824083)) (node (lf 876645) (lf 882786895388868628) (lf 876645) (lf 876645)) (lf 3260675)) (node (node (lf 14698111115) (lf 9150422825756193669166) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 1004411581708681284) (lf 12953559227) (lf 12953559227)) (node (lf 66527500509225) (lf 909818389160394790) (lf 66527500509225) (lf 66527500509225)) (lf 3522875))) (node (node (node (lf 1204363) (lf 105564056256536) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 9298276025712291807322) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285601153036) (lf 74770549178376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980582645) (lf 13556596784) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403029131) (lf 954846689523990552) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 860280998322323492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733439179) (lf 7305712370893166362636) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 111063828348996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822122132367603810436) (lf 1116998271979421736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134153036513444) (lf 134153237332016) (lf 134153036513444) (lf 134153036513444)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 103914386186381) (lf 954868686333313078) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 1062958376529264710) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 909820588183650346) (lf 7315742763) (lf 7315742763)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 107215270035502) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 909832137216704520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361344659) (lf 8707745983091911983112) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 891816085010481208) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771370446980) (lf 105563585839132) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941055082509) (lf 14966620196) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 127558113624156) (lf 1056887) (lf 1056887))) (node (node (lf 7896026202252887867526) (lf 1135007169977434156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 105015977410616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 891802890870849572) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 12885524552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681079912863791333380) (lf 1098993770618060882) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429720636300764741676) (lf 1044928579018096682) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 136352529645688) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 105012756152332) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135043605) (lf 738667308461096972) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284712) (lf 990907372917112888) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 85768350040092) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260774) (lf 860290894329774122) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510666338460) (lf 8707854071681992327180) (lf 121510666338460) (lf 121510666338460)) (lf 1958079)) (node (node (lf 87971199107208) (lf 136347495497772) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916399583387) (lf 129755190755384) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 1318945) (lf 138551351017550) (lf 1318945) (lf 1318945)) (node (lf 117661100425350) (lf 5460866824533992112136) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941737) (lf 8707773023381373927466) (lf 1941737) (lf 1941737)) (lf 3228009)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 10773348923201055662114) (lf 1117009263874179148) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128656485138570) (lf 747672308692598792) (lf 128656485138570) (lf 128656485138570)) (node (lf 2007157) (lf 12616958000) (lf 2007157) (lf 2007157))) (node (node (lf 11342520455) (lf 864791194214252568) (lf 11342520455) (lf 11342520455)) (node (lf 32438747504683) (lf 105013293023252) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248573974) (lf 8707628891700623392780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 8707773033276978577468) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 1134999473395957800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 107764957872176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942183) (lf 846758097833099284) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 15944730714125) (lf 954868685796442158) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 14966882372) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751456828358694338600) (lf 11140530214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 92361929850915) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 860268901815189512) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 1062924286098276360) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 14093533232) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 864783497901178908) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 1004400584444756004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675162) (lf 891789696731381772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 127556503011396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838675991) (lf 1134999473396187176) (lf 5838675991) (lf 5838675991)) (node (lf 134153036398740) (lf 882810542271004722) (lf 134153036398740) (lf 134153036398740)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 121506572181645) (lf 1116998272918945846) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922720) (lf 14966931530) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726091) (lf 1062942977795948586) (lf 15906726091) (lf 15906726091)) (lf 3440975))) (node (node (node (lf 10000375941) (lf 13087801416) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 14966390792) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 129751499767816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 891820483057057848) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171591) (lf 963875883843239964) (lf 1171591) (lf 1171591)) (node (lf 59926672416781) (lf 1062954526426628132) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057741) (lf 8707745985290935238668) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 9003074085033454960744) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 12885524524) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 108864469516344) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 1044925280483147812) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 1564833) (lf 119859653066824) (lf 1564833) (lf 1564833)) (node (lf 116561454579844) (lf 15570821224) (lf 116561454579844) (lf 116561454579844)) (node (lf 16980484331) (lf 7453331375972059414570) (lf 16980484331) (lf 16980484331)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 864776900562878488) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 891817738975625228) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206611) (lf 90169349013516) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477928) (lf 16375513144) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5570207763) (lf 9298113862040845713436) (lf 5570207763) (lf 5570207763)) (node (lf 1369121227842879528) (lf 891817740988891178) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 138553297895580) (lf 90169885884436) (lf 138553297895580) (lf 138553297895580)) (lf 8658067553)) (node (node (lf 3959660571) (lf 117653516156972) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 891817742196850748) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 111061680865316) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 10805813401) (lf 981902379396579414) (lf 10805813401) (lf 10805813401)) (node (lf 57729259987013) (lf 630578718380752904) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990771) (lf 8707908131370195288106) (lf 1990771) (lf 1990771)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 11342749829) (lf 1135026961187029068) (lf 11342749829) (lf 11342749829)) (node (lf 42336231399437) (lf 765686707202113544) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936101522781798484) (lf 909834881834975280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 756688309476966532) (lf 105563317452824) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 32438747488267) (lf 891817739512496148) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553951382) (lf 882782497342357516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 127555966140476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 8043618178033072422952) (lf 10537312403) (lf 10537312403)) (node (lf 12013838485) (lf 115461539381296) (lf 12013838485) (lf 12013838485)) (node (lf 106994141370981130044981282) (lf 1062930883168108564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 51131384569877) (lf 1116998272382074926) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1062972120760156228) (lf 16980091037) (lf 16980091037)) (node (lf 15638257833) (lf 120957419880486) (lf 15638257833) (lf 15638257833)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 92369916067880) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 105012487651336) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 1044909887320424456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 16375513136) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 6862972507520915324956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 882810541331480612) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332555817045) (lf 1062926485121597452) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527037) (lf 8707773038774536716358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893319) (lf 837765192095219756) (lf 10268893319) (lf 10268893319)) (node (lf 65424633258023) (lf 1004418177570586674) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 7305676355290286866468) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 105565599154234) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 1098989372571549770) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 8560090984400371990570) (lf 16846250187) (lf 16846250187)) (lf 3293523))) (node (node (node (lf 13221666949) (lf 13087801422) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1098983321566609416) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045651) (lf 666609714423037964) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 1044942872669356088) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9597722761) (lf 1135012669683630108) (lf 9597722761) (lf 9597722761)) (node (lf 59927477723149) (lf 12819152934) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995575837) (lf 9002902897670079692812) (lf 51132995575837) (lf 51132995575837)) (lf 2056439)) (node (node (lf 10330428900450345598984) (lf 119859653066796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 122609640030264) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 1044925280483213348) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 1564827) (lf 12885540940) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 16376127604) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 9002857878166480322602) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 864783497632743448) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 12818939916) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319253) (lf 6936723446222775697420) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 7305793462074738245692) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 783718697226567720) (lf 12013707411) (lf 12013707411)) (node (lf 63225878470707) (lf 12819185706) (lf 63225878470707) (lf 63225878470707)) (node (lf 778319) (lf 7305676346494193844244) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 85232590957988797898440714) (lf 138546787221548) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 12819333180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047)) (lf 3309875)) (node (node (lf 12953329817) (lf 1135026965750710362) (lf 12953329817) (lf 12953329817)) (node (lf 1477220814650114056) (lf 6051198663690790535176) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986896947) (lf 103358120001584) (lf 7986896947) (lf 7986896947)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 981901273442500692) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 93467615510536) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664576213) (lf 1062957271447273520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2885804043) (lf 105563317600280) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 14966489108) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398278219) (lf 990868890009862156) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 8707854098070271393852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876933) (lf 954868685393788968) (lf 10268876933) (lf 10268876933)) (node (lf 16443220133) (lf 120959097602096) (lf 16443220133) (lf 16443220133)) (node (lf 1876163) (lf 8707709960891962720276) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 864793395250806838) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 13289119814) (lf 516151) (lf 516151)) (node (lf 16712016041) (lf 93462246850602) (lf 16712016041) (lf 16712016041)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 13087801388) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 860290892048072712) (lf 127004935774343) (lf 127004935774343)) (node (lf 133605361361107) (lf 103363220307976) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 11945836594) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797121270128132100) (lf 864791194482688028) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538124898317) (lf 1004413778584485924) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398294605) (lf 7453331359479384997900) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345131196) (lf 129755928952906) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 105565330522156) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 1004423675128807474) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258149) (lf 9002776810074652622884) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 8117414157133615890572) (lf 1116998273187381306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 990907379560972370) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 891806189405798442) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 119859855229018) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1004392886252634124) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 8559955859918876213260) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 1062958370958917688) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1155209) (lf 85767142080540) (lf 1155209) (lf 1155209)) (node (lf 61026184060967) (lf 122606955397162) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510733455517) (lf 120955675049996) (lf 121510733455517) (lf 121510733455517)) (lf 2023663)) (node (node (lf 720660063086346376) (lf 5100863532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665754) (lf 1826872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369543845) (lf 7305793448880598712356) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 1826967) (lf 136352327729228) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 1099000919389798492) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943791) (lf 9002893906963499352106) (lf 16040943791) (lf 16040943791)) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 83567715909656) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447385737) (lf 1044940126306500620) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 765688906225369100) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 8560172059089269456956) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 92363808931880) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 1062954526829281322) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1585320401457348640) (lf 8560054943508725055508) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162371)) (node (node (lf 14698127515) (lf 819750794793762862) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 1062954528037240892) (lf 68723570860077) (lf 68723570860077)) (node (lf 15503777959) (lf 8707628905994274553894) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 352291) (lf 116553870311496) (lf 352291) (lf 352291)) (node (lf 58829174317131) (lf 738665109437841416) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443662547) (lf 458800) (lf 16443662547) (lf 16443662547)) (lf 3195253))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 138546787385416) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 8560027915313891016712) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 882808885621522480) (lf 16846315699) (lf 16846315699))) (node (node (lf 79791760605869319544422404) (lf 783709903146827800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127554691580040) (lf 860280997248581652) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098999269653250196) (lf 93467883945996) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315707) (lf 111063291478076) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074131) (lf 981877083783659560) (lf 46730922074131) (lf 46730922074131)) (node (lf 16308986035) (lf 14965735472) (lf 16308986035) (lf 16308986035)) (node (lf 942181) (lf 9932505108) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 14698373275) (lf 105564793798702) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 1004413780731969604) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196222757368004680) (lf 11140464678) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277117))) (node (node (node (lf 1335435) (lf 107215269855256) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1135043453861691488) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285601103884) (lf 846751500763267080) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712114405) (lf 990902974870536240) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 83569326751768) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 105014366699556) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733373595) (lf 8560090967907697573900) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 8707773037675025088580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 1135012670488936488) (lf 1237015) (lf 1237015)) (node (lf 134153036513428) (lf 134155384815664) (lf 134153036513428) (lf 134153036513428)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 121506572230797) (lf 963875885588070454) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 1098987173548294214) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 11408900138) (lf 7181262891) (lf 7181262891)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 107215270101046) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 945860934235734024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 108860778528776) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 12616958008) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 105563585871900) (lf 3154239495) (lf 3154239495)) (node (lf 59926672416805) (lf 990896932388569124) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332555767885) (lf 107761535320076) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 129757136912476) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 105565598990380) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 122608163455032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 909817289648767012) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 1319067) (lf 12885540936) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 1099000918718709842) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845393964) (lf 1062942977796014122) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 138551351337084) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 860290892316508172) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544200348022960848916) (lf 6936714439023520940044) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284712) (lf 14764703800) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1543675923) (lf 1116978477548535836) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664260750) (lf 1004406082405629994) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1135028616763703452) (lf 8707908114877520871436) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445859000902036996286)) (node (node (lf 87971199090824) (lf 138546787188780) (lf 87971199090824) (lf 87971199090824)) (node (lf 138001394393259) (lf 134153237332024) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719)) (lf 3178801)) (node (node (lf 2214830105) (lf 981901279884951636) (lf 2214830105) (lf 2214830105)) (node (lf 126457193447558) (lf 6051162634893771505672) (lf 126457193447558) (lf 126457193447558)) (node (lf 2105581) (lf 120957688315946) (lf 2105581) (lf 2105581)) (lf 3260777)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1135023662652096588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 91268592222216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867123) (lf 1044938474622779440) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268778629) (lf 864793393237540888) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 860290892853379092) (lf 58827026571307) (lf 58827026571307)) (node (lf 135804116164807) (lf 9002776796880513089548) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 115461338054716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 864786797241417768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685041829) (lf 122608700391472) (lf 12685041829) (lf 12685041829)) (node (lf 942187) (lf 882786895388934164) (lf 942187) (lf 942187)) (lf 3416479)) (node (node (lf 18143888187405) (lf 963875885051199534) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1004423676336767044) (lf 12953559197) (lf 12953559197)) (node (lf 13282196222757367775272) (lf 1044926379994841126) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195205))) (node (node (node (lf 1089541) (lf 92363473387560) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1004384089891045384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 846751500763332616) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549845) (lf 14764703792) (lf 16980549845) (lf 16980549845))) (node (node (lf 11476885643) (lf 819740897712635932) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 105014366765092) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029609626) (lf 909804095509299212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 954855485617061928) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 1004410480989077554) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 765702099828031524) (lf 1990851) (lf 1990851)) (lf 3277079)) (node (node (lf 121508719730837) (lf 1135012671428460598) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 1004423676739420234) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 6936777505910978658346) (lf 15906726059) (lf 15906726059)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 12886237260) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 990896930509520904) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 8707908112678497615880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 909834881834975288) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433743) (lf 981890282352754716) (lf 1433743) (lf 1433743)) (node (lf 33538124849165) (lf 1098983323445657636) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332555702301) (lf 9002893890470824935436) (lf 53332555702301) (lf 53332555702301)) (lf 2105583)) (node (node (lf 10330320810210796666888) (lf 12885540908) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 111063492804664) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241477) (lf 1062939679261065252) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 1826977) (lf 12885688392) (lf 1826977) (lf 1826977)) (node (lf 125357547602052) (lf 15571083368) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980484325) (lf 103365502009386) (lf 16980484325) (lf 16980484325)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 702645109854011416) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 909832137485139980) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785941) (lf 8560027917512914272268) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461544) (lf 1098999263142838328) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5570453523) (lf 8043744272225569259548) (lf 5570453523) (lf 5570453523)) (node (lf 167129056116776) (lf 1004413778987139114) (lf 167129056116776) (lf 167129056116776)) (node (lf 794719) (lf 8117306064141126238228) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 6107144219) (lf 119852807847980) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 1004411581171810364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 8707773020082839044132) (lf 16577798375) (lf 16577798375)) (lf 3195187)) (node (node (lf 1319069) (lf 1117010368217940054) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 6936606350433440595976) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255348851) (lf 9003056036550084984874) (lf 8255348851) (lf 8255348851)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 136347495694412) (lf 15369314469) (lf 15369314469)) (node (lf 59929625469003) (lf 6936741458422261956616) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724936103172250566740) (lf 13153894448) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1138699) (lf 954868684320047128) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 909832138022010900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568553853078) (lf 891789696731316236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 129754989428796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295408787) (lf 105564391145512) (lf 14295408787) (lf 14295408787)) (node (lf 16443138213) (lf 122609640030256) (lf 16443138213) (lf 16443138213)) (node (lf 1892581) (lf 1098959680723943444) (lf 1892581) (lf 1892581)) (lf 3260681)) (node (node (lf 51131384569869) (lf 1135012670891589678) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 1098986074036666436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016101) (lf 127554489745446) (lf 16712016101) (lf 16712016101)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 12885262371) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 860285394489851912) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 1062924286098341896) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 1062970465587003440) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 864786796436111388) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 1004410480049553444) (lf 33538124898341) (lf 33538124898341)) (node (lf 53332555817037) (lf 1098955282677432332) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664395965) (lf 127556637229126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282175639) (lf 105564793585708) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 12819251250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 93469494558756) (lf 7315726437) (lf 7315726437)) (lf 3490073)) (node (node (lf 8117414157133615939732) (lf 954868686601748538) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 1099000918181838922) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 8707664936990316838954) (lf 16846250155) (lf 16846250155)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 116561320345684) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 1099000913752653832) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995624981) (lf 7231790286609372577804) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122617) (lf 1062957271447273528) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171597) (lf 954848888547246108) (lf 1171597) (lf 1171597)) (node (lf 1433647) (lf 14966636582) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 111060070252556) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 10330428900450345582600) (lf 12885688364) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 516152) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676901) (lf 1062939679261130788) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 1826971) (lf 116561118134348) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 16376389748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958123) (lf 107763548586026) (lf 1958123) (lf 1958123)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 783709901133545496) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 14966423564) (lf 92919941079177) (lf 92919941079177)) (node (lf 134705007206597) (lf 7231871351402665394188) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 7453367414664683094076) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 819747494782402600) (lf 14161191059) (lf 14161191059)) (node (lf 11289668611578869858322) (lf 14966669354) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827035) (lf 7453250299084138692628) (lf 1827035) (lf 1827035)) (lf 2105593)) (node (node (lf 10537361555) (lf 138546787237932) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 14966816828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 8707908128071660404772) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 1581217) (lf 136352327729248) (lf 1581217) (lf 1581217)) (node (lf 1477237857281687560) (lf 6125057697579801018376) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7718199347) (lf 107756703383600) (lf 7718199347) (lf 7718199347)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 25841275035655) (lf 9150566961834990714964) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132458639373) (lf 8117333079141820743688) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980549875) (lf 1098986069003108400) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033385995) (lf 1116998270905679896) (lf 5033385995) (lf 5033385995)) (node (lf 102816082649227) (lf 990896931314827284) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072694859) (lf 1044912086343614476) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 8707908141265799938108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295441557) (lf 963875884648546344) (lf 14295441557) (lf 14295441557)) (node (lf 16443220117) (lf 127556167467056) (lf 16443220117) (lf 16443220117)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 85837127663780156267462668) (lf 7822257256844736544822) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 14966898758) (lf 516143) (lf 516143)) (node (lf 1117020816129425576) (lf 846770192460939306) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 10939334700) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 882810539452432392) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 8560136001704948105224) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 7231970451485188653106) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136196747268) (lf 819740899189112860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723179) (lf 945860936114782244) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605909) (lf 103363488743436) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 8707854105766852788298) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 100060390408236) (lf 12282159239) (lf 12282159239)) (node (lf 855784546461073558) (lf 1044940128856637490) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852630117) (lf 90163711967268) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 270363) (lf 1135012671696896058) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1004423677276291154) (lf 1613893) (lf 1613893)) (node (lf 68726792429645) (lf 909820588183715882) (lf 68726792429645) (lf 68726792429645)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 12886237280) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 860280996711710732) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045637) (lf 8707529812508821061644) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 13556596792) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319053) (lf 954848888547278876) (lf 1319053) (lf 1319053)) (node (lf 91277957943849737030778894) (lf 860285396771553322) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 139103053766813) (lf 127552744914956) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 720660063086346376) (lf 116553870278700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 120959097602104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041038983332) (lf 107763145932836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195179)) (node (node (lf 1564815) (lf 138551351017548) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 1062977068226936936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 108863060230186) (lf 16040911023) (lf 16040911023)) (lf 3342691))) (node (node (node (lf 40133852209157) (lf 83568118562840) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919873962120) (lf 1062954524816015372) (lf 92919873962120) (lf 92919873962120)) (node (lf 1098999269653364932) (lf 6936741460621285212172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599019) (lf 8707746011679214305340) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 92364077367336) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1098983323848310826) (lf 12550856883) (lf 12550856883)) (node (lf 12987084341976450695200) (lf 8707628896098669903892) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 12550627475) (lf 7822239238048180518958) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1098983325056270396) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 91263223595046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277113)) (node (node (lf 417827) (lf 136347495530568) (lf 417827) (lf 417827)) (node (lf 58829979623499) (lf 7231862342004387381256) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443662515) (lf 120952453529648) (lf 16443662515) (lf 16443662515)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 981901273039798348) (lf 1351717) (lf 1351717)) (node (lf 128657491845314) (lf 8707601867903835865096) (lf 128657491845314) (lf 128657491845314)) (node (lf 16309182643) (lf 891816085010481200) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740205152083657170948) (lf 7895990173451506008088) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 127554691563656) (lf 105013292957716) (lf 127554691563656) (lf 127554691563656)) (node (lf 1761367) (lf 8117333081340843999244) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 8117477222917199183932) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 92365419544616) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619585683) (lf 105015977410608) (lf 102816619585683) (lf 102816619585683)) (node (lf 827427) (lf 990873288056373268) (lf 827427) (lf 827427)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 105564793831470) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 1004418178778546244) (lf 12685107357) (lf 12685107357)) (node (lf 13282196222757368004648) (lf 1062940778772693030) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3350935))) (node (node (node (lf 1597579) (lf 105564056289308) (lf 1597579) (lf 1597579)) (node (lf 56628003266567) (lf 1564767) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339945998) (lf 9127198728) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114389) (lf 1044946171204288560) (lf 16712114389) (lf 16712114389))) (node (node (lf 13624254603) (lf 1134990677303197720) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 122606552743972) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675210) (lf 846753699786588172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 115461874925636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910023) (lf 92364077596712) (lf 1677910023) (lf 1677910023)) (node (lf 134152365310100) (lf 105015306289202) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990891) (lf 747687701855387684) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 121508719730843) (lf 981890284097585206) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115624304800) (lf 1004418179181199434) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040960235) (lf 990885382684278826) (lf 16040960235) (lf 16040960235)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 105565599850554) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 1004418174752014344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 8707773004689676255240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 1044938474622779448) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 105563585888284) (lf 5301985295) (lf 5301985295)) (node (lf 33538393350157) (lf 1004423674189283364) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 134155183489116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759301653) (lf 954865381221548076) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 107764957872184) (lf 31339772715033) (lf 31339772715033)) (node (lf 6778560549) (lf 11006246948) (lf 6778560549) (lf 6778560549)) (lf 3408159)) (node (node (lf 1319063) (lf 116561118134344) (lf 1319063) (lf 1319063)) (node (lf 97926681115943859833552900) (lf 14765514844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824868412175078228012) (lf 7231970447087142141994) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 138551552901244) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 882810539720867852) (lf 31338833158153) (lf 31338833158153)) (node (lf 12544308438262509764628) (lf 7231862344203410636812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140754200477940) (lf 15570108472) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 1134992876326453276) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 882810541734133802) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 9003056020057410568204) (lf 138553297944732) (lf 138553297944732)) (lf 2105473)) (node (node (lf 1269787) (lf 5235114028) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 882810542942093372) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798631) (lf 8560181053094384680996) (lf 7986798631) (lf 7986798631)) (lf 3211569)) (node (node (lf 6509830173) (lf 116561118232660) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 6272523563778688778248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2105577) (lf 129753781469226) (lf 2105577) (lf 2105577)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 119853210615884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688581) (lf 8560036922513145774088) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867093) (lf 1062952873400696880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11342520453) (lf 105563317403672) (lf 11342520453) (lf 11342520453)) (node (lf 32438613270539) (lf 882810540257738772) (lf 32438613270539) (lf 32438613270539)) (node (lf 118211661586583) (lf 76969572433932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 8560235109484052758588) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 864791195287994408) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685041813) (lf 108864469516336) (lf 12685041813) (lf 12685041813)) (node (lf 942147) (lf 9932570644) (lf 942147) (lf 942147)) (lf 3383707)) (node (node (lf 33537050976269) (lf 981890283560714286) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 1044942878508122180) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757233557544) (lf 8707709970787567370278) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227973))) (node (node (node (lf 872488965) (lf 105564391890984) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 860277697908342792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 882780298319167496) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547861) (lf 15570108464) (lf 16443547861) (lf 16443547861))) (node (node (lf 13624369291) (lf 837755296490553372) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350187) (lf 860290893927120932) (lf 33538393350187) (lf 33538393350187)) (node (lf 9224371956382669815962) (lf 9395699724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 134153572876356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84023517546404981246148614) (lf 963862685006020648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 891817741525762098) (lf 31339772796967) (lf 31339772796967)) (node (lf 1597603) (lf 765702100364902436) (lf 1597603) (lf 1597603)) (lf 3375385)) (node (node (lf 121508719730829) (lf 105565599105082) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 1062960575552520266) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 7231925411090868355114) (lf 16040943819) (lf 16040943819)) (lf 3162451))) (node (node (node (lf 13221601413) (lf 13087801420) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 1044940126038065160) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 9003074032256896827400) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 13153894456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 105563586035740) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723173) (lf 1099000915631702052) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 10330428900450345598996) (lf 116561118134316) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1405189058262908968) (lf 122609103093816) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15638241445) (lf 1098968476816900132) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 1269911) (lf 136352327729224) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 15839256684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 8560136020396645777450) (lf 138554371817700) (lf 138554371817700)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 9297861658262689251352) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1004413776973873164) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319301) (lf 8707601870102859120652) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 1062977062656868408) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 963856088607408156) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 945860936517435434) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 6936741465019331723284) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 6107127827) (lf 6443073580) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 1004413780195098684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 120957285662756) (lf 15638257863) (lf 15638257863)) (lf 3227955)) (node (node (lf 12953329821) (lf 1135024766727454806) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 76974940848136) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679251) (lf 97860293378096) (lf 7852679251) (lf 7852679251)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 138546787385420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458688525) (lf 7231889363602151653384) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 990899676335603760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885787659) (lf 963875883574804504) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267570048622626) (lf 945860935041040404) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9076798001593970114710) (lf 909804095509233676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 134153036005436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 105564391178280) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443138197) (lf 1564720) (lf 16443138197) (lf 16443138197)) (node (lf 1925349) (lf 7231970434992514236436) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 85837127537679366701088780) (lf 95663954657326) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 1099000917779185732) (lf 1564735) (lf 1564735)) (node (lf 15638241449) (lf 129753513033766) (lf 15638241449) (lf 15638241449)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 12886237228) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 1004400582565707784) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092925651) (lf 7231970428395444469768) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 1098999263142838320) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 783712102170083356) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 891817740586237988) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057755) (lf 7231970430594467725324) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 129755660517446) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429659287) (lf 954858784151683116) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407757334) (lf 14966734898) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 8560054952304818077732) (lf 7852597349) (lf 7852597349)) (lf 3522841)) (node (node (lf 8117414157133615939724) (lf 963875885856505914) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 14094426194) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 846770192461004842) (lf 15772246187) (lf 15772246187)) (lf 3359063))) (node (node (node (lf 1105927) (lf 117660629778499) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 860268902083624972) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 7305577262904345001996) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 1098986069003108408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171593) (lf 981870486714122268) (lf 1171593) (lf 1171593)) (node (lf 26941189349415) (lf 1004423674323501094) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718491165) (lf 8117477196528920117260) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 84122774184073) (lf 136352327729196) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 1564728) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547845) (lf 103365099356196) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 1237135) (lf 119859653066828) (lf 1237135) (lf 1237135)) (node (lf 56630151028807) (lf 1062972122370768988) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958119) (lf 8560172049193664806954) (lf 1958119) (lf 1958119)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 819738698689380376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 990896930777956364) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330671253) (lf 91268860657676) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332443) (lf 107764756545596) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 837761893560320040) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357227327522) (lf 1004423674591936554) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1827031) (lf 93468420816916) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 10537361547) (lf 1135024762163740716) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 1004423675799896124) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 6936741474914936373286) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 303139) (lf 138551351017568) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 111055640920112) (lf 16577896691) (lf 16577896691)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 30239321546759) (lf 1117009263874277460) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 8707628889501600137224) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662549) (lf 13288128560) (lf 16443662549) (lf 16443662549))) (node (node (lf 5033517067) (lf 1135012669415194648) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 1044940126843371540) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357961242) (lf 1062926485121531916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 108864805060676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312389) (lf 981890283158061096) (lf 10537312389) (lf 10537312389)) (node (lf 16443023509) (lf 129755190755376) (lf 16443023509) (lf 16443023509)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 85837127663781805736230924) (lf 105565330669622) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 990900782491205702) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 882798990016774186) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 13086818348) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 1004410478170505224) (lf 127005875364007) (lf 127005875364007)) (node (lf 133604958691475) (lf 8707709954294892953608) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130791) (lf 120958225186866) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 9297978754052024352796) (lf 10537246859) (lf 10537246859)) (node (lf 59926403964941) (lf 1004418176631062564) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 8560136003903971360780) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 129756465823826) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642887) (lf 954863182198259756) (lf 14429642887) (lf 14429642887)) (node (lf 1107989974220161190) (lf 1062954527366152242) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 846766893926055972) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 270359) (lf 1116994970222952506) (lf 270359) (lf 270359)) (node (lf 46734412161093) (lf 1044950575089516626) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 11408965674) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 13087801440) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 105012756086796) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 6272631652368769122316) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554793) (lf 1062960569982206008) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319049) (lf 963856087936237596) (lf 1319049) (lf 1319049)) (node (lf 96218744414351) (lf 1004400584847409194) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053717661) (lf 129751768203276) (lf 139103053717661) (lf 139103053717661)) (lf 2023615)) (node (node (lf 87971199107220) (lf 117653516124204) (lf 87971199107220) (lf 87971199107220)) (node (lf 103916399648939) (lf 122610311200824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 8117450188125295378468) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 1826959) (lf 12885688398) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 1099005865245966440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 8707755008982864412714) (lf 1958125) (lf 1958125)) (lf 3178857))) (node (node (node (lf 40134926082057) (lf 963853888912719896) (lf 40134926082057) (lf 40134926082057)) (node (lf 127554691580068) (lf 1062972117002059788) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098999269653364884) (lf 7231889365801174908940) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599003) (lf 9002893916859104002108) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 92364211585064) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 1099000916034355242) (lf 12282388627) (lf 12282388627)) (node (lf 1585337444088922144) (lf 81367618945044) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3219847)) (node (node (lf 14698111123) (lf 864793394713935918) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1099000917242314812) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 846767993437683750) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1351843) (lf 1135023662652096584) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 7305649318299359805448) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 127550328602672) (lf 16577880275) (lf 16577880275)) (lf 3309941))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 116554675683404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119860392116362) (lf 747672308155727880) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224480056519836713138) (lf 909830483788398640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268778631) (lf 9297942723055982067736) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 860285395295158292) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 8560054939110678544396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 8560199080687033729084) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 1116985074618040360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 133603213631667) (lf 122608163455024) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 1098959680723877908) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 1286173) (lf 105564793847854) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 13154902084) (lf 16980091067) (lf 16980091067)) (node (lf 13282128667113555558440) (lf 882796790993584166) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567))) (node (node (node (lf 1597587) (lf 107215269888028) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 860264503768612872) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339913230) (lf 1044909887320358920) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 1062960569982206000) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476787339) (lf 9150539907251877609496) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 860285396368900132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191345281055680184474) (lf 882782497342423052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 1116985074618269736) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675118133396) (lf 1004406082942500914) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 103914386137229) (lf 105565330866230) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 13557555274) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 1044928579018031146) (lf 16846266603) (lf 16846266603)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 107215270133818) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 12818907144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 127552476479496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 1062952873400696888) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171595) (lf 954868684588482588) (lf 1171595) (lf 1171595)) (node (lf 59927477755949) (lf 1044940127917113380) (lf 59927477755949) (lf 59927477755949)) (node (lf 53332555767837) (lf 8560172032700990390284) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 129757942218856) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188949) (lf 12885491756) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136297) (lf 122608700391480) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906709733) (lf 990882084149395492) (lf 15906709733) (lf 15906709733)) (lf 3490079)) (node (node (lf 1319055) (lf 117660629778504) (lf 1319055) (lf 1319055)) (node (lf 125358554259650) (lf 14967079004) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788191944442740780) (lf 7305757423382114566186) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10939367496) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 1004410478438940684) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510330785989) (lf 7305649320498383061004) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437736) (lf 15838576696) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422724115) (lf 954848889352650780) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365801) (lf 1004410480452206634) (lf 26941189365801) (lf 26941189365801)) (node (lf 1135028616763703452) (lf 9003074034455920082956) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067577)) (node (node (lf 1946378259) (lf 116553870311468) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 1004410481660166204) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 8707755005684329529380) (lf 6912794663) (lf 6912794663)) (lf 3244337)) (node (node (lf 6509830169) (lf 1117009268706312276) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 630578717843881992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753462198504) (lf 134151828045866) (lf 140753462198504) (lf 140753462198504)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1117012562409111628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710789) (lf 765686706665242632) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724918087124272316500) (lf 1098981670956531760) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11342651529) (lf 105563317436440) (lf 11342651529) (lf 11342651529)) (node (lf 58827831877675) (lf 1004410478975811604) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553951430) (lf 846753699786522636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 120958896275516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876947) (lf 864793394311282728) (lf 10268876947) (lf 10268876947)) (node (lf 16443220147) (lf 122609103093808) (lf 16443220147) (lf 16443220147)) (node (lf 942115) (lf 990873288056438804) (lf 942115) (lf 942115)) (lf 3178761)) (node (node (lf 51129237020685) (lf 105564793995310) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 1062957277017636932) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712016103) (lf 108862791794726) (lf 16712016103) (lf 16712016103)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 107215269986344) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 860280996443275272) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 9127264264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513108) (lf 15838576688) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624500363) (lf 105563585609756) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 1004406082002976804) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810525) (lf 1044912086343680012) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8707854102468317904964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893331) (lf 981877083783938088) (lf 10268893331) (lf 10268893331)) (node (lf 31339772698647) (lf 909832140035276850) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929278100447367282850) (lf 6936741473815424745508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408153)) (node (node (lf 6936696433977169445004) (lf 105565599137850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 1062972121162809418) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 7305712387385840779306) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 11074183301) (lf 12886237262) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1062954524547579912) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 6051198665889813790732) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 990899676335603768) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 1116998271174115356) (lf 11745222791) (lf 11745222791)) (node (lf 59926403915789) (lf 1004410480183771174) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718556749) (lf 8707754992490189996044) (lf 68725718556749) (lf 68725718556749)) (lf 2105535)) (node (node (lf 10330428896601853558792) (lf 117660629778476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405189058262794264) (lf 115461539381304) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16443613413) (lf 11006312484) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 1269903) (lf 138551351017544) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 15839518828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 8707709972986590625834) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 756688303235072024) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 945860934504169484) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 9002749775282748817420) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615723) (lf 1099008059235991608) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 981870487116922908) (lf 10403094675) (lf 10403094675)) (node (lf 32439284424723) (lf 1004418177033715754) (lf 32439284424723) (lf 32439284424723)) (node (lf 778327) (lf 7231889370199221420052) (lf 778327) (lf 778327)) (lf 2105597)) (node (node (lf 6107389979) (lf 136347495530540) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 1004418178241675324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 3277107)) (node (node (lf 1319065) (lf 119859653115994) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 8707493781512778776584) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 11945787440) (lf 7852679219) (lf 7852679219)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1135043453861691468) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 7453250292487068925960) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712114419) (lf 1044942872669356080) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033271307) (lf 981890282084319256) (lf 5033271307) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 12819005460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 9395634188) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 8560280145480326545468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537345173) (lf 105564391194664) (lf 10537345173) (lf 10537345173)) (node (lf 12684927125) (lf 1826864) (lf 12684927125) (lf 12684927125)) (node (lf 1990885) (lf 103364025614356) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 1135002771931070510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 945864786217418822) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 8707908129171172032550) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 12885450796) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 105012487716872) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211795902611) (lf 7305757404690416893960) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896951) (lf 1062977062656868400) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887652997285959254020) (lf 9297942725255005323292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 909832139095752740) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555816989) (lf 7305757406889440149516) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 120959835799626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159251) (lf 1135002771930857516) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 990896933328093234) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 8707628904894762926116) (lf 7047258181) (lf 7047258181)) (lf 3277083)) (node (node (lf 8117414155484147122316) (lf 105565599301690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 14966997074) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 882798990016839722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 119859653664858) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 860277698176778252) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 81373255860236) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 13288128568) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805682313) (lf 85768350007324) (lf 10805682313) (lf 10805682313)) (node (lf 26941189316623) (lf 105014769352746) (lf 26941189316623) (lf 26941189316623)) (node (lf 139103053766869) (lf 8707773006888699510796) (lf 139103053766869) (lf 139103053766869)) (lf 2056383)) (node (node (lf 88520954912905) (lf 138551351017516) (lf 88520954912905) (lf 88520954912905)) (node (lf 67623924949035) (lf 778296) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547813) (lf 8707709969688055742500) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 1564823) (lf 12885688396) (lf 1564823) (lf 1564823)) (node (lf 43435608825863) (lf 1098999268176199772) (lf 43435608825863) (lf 43435608825863)) (node (lf 1958063) (lf 8707746001783609655338) (lf 1958063) (lf 1958063)) (lf 3195235))) (node (node (node (lf 1122313) (lf 105563317174296) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 1004423672578670604) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206549) (lf 765688905688498188) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255135803) (lf 8117450201319434911804) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 105564390916136) (lf 14161207443) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 1044940128319766570) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1585337444088922204) (lf 8117333085738890510356) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105537)) (node (node (lf 12550643867) (lf 864791195690647598) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 1044940129527726140) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 7231889380094826070054) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 319523) (lf 1135043458425127032) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 738665108900970504) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332147) (lf 115454224302128) (lf 16846332147) (lf 16846332147)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1117012562409160794) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468941) (lf 9002776794681489833992) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028069) (lf 1062958370958917680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722763) (lf 83567984574488) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 1062954525352886292) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825608357357895706) (lf 7231925394598193938444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 8707755023276515573828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295474325) (lf 105564391342120) (lf 14295474325) (lf 14295474325)) (node (lf 103366039732372) (lf 129757338239024) (lf 103366039732372) (lf 103366039732372)) (node (lf 1990887) (lf 115458653700116) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 86322065875085) (lf 105565330702390) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 1004423676470984774) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 891806189405732906) (lf 7315742795) (lf 7315742795)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 105564794544174) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 891817738707189768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 107761266884616) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 882808885621522488) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 864793393505976348) (lf 10537246853) (lf 10537246853)) (node (lf 33538393350181) (lf 12819136548) (lf 33538393350181) (lf 33538393350181)) (node (lf 51133398229021) (lf 8707709956493916209164) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 134154512400466) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 1116992771199516716) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 1062972119552196658) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 882795691481890852) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 221207) (lf 9298276008120105762874) (lf 221207) (lf 221207)) (node (lf 97926681115943860034904130) (lf 1062972121699680338) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13429788191944845590572) (lf 990885382684344362) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 136352328081528) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061861) (lf 860285394758287372) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327672045589) (lf 738667307924226060) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283625) (lf 14093533240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87970460827784) (lf 981870486714155036) (lf 87970460827784) (lf 87970460827784)) (node (lf 855780147877691534) (lf 105014769418282) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138553297944788) (lf 134149814779916) (lf 138553297944788) (lf 138553297944788)) (lf 1958111)) (node (node (lf 84122707067016) (lf 6443040812) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393267) (lf 127556167467064) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 8191210140627507527822) (lf 136352327729230) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126458200121538) (lf 1099008064269221996) (lf 126458200121538) (lf 126458200121538)) (node (lf 1958121) (lf 9002902914162754109482) (lf 1958121) (lf 1958121)) (lf 3211625))) (node (node (node (lf 9740061028098481635332) (lf 1134990677302935576) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044928033423917192) (lf 1098983321835044876) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098995421161226388) (lf 7305676342096147333132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 108864268189756) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 954855485616783400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 105015306240048) (lf 16308953267) (lf 16308953267)) (node (lf 843877) (lf 846758097833033748) (lf 843877) (lf 843877)) (lf 3252619)) (node (node (lf 12550627467) (lf 7822257252446690033710) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227884572) (lf 891820491177246788) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 66527500755017) (lf 891803990382477350) (lf 66527500755017) (lf 66527500755017)) (lf 3506491)) (node (node (lf 1368227) (lf 119853210615880) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 90169080578056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 129749620293680) (lf 16577880243) (lf 16577880243)) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p28711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cfe0338d8900d2395c79e8e690a3614545aa8b591ea23d5c72683e91ea6353c2a98e671eb636f479f8cad054a0a9c1698f651c8603be6fc825701dd3d96032806301ae0d840ef4f3f9ea2019c6c48f571c9a3d4c6a785531cce01a472b83e90abe0eb479f82c91bf13cfe2a98e67083a07dc79e8e690a3214547b1859f1e7d3d8e29883c10f121bec3ea85531cce14447af85ef0d2a38e47b0c30b1c853d7e1e085c50f1a3d7640087ec9eb73d440338d891eae39347a98d4f0aa6399c0348e5707d23d640338d890036146c28c8edf1bf2095c47c4f59856237e27a9c0671b1207dc2988f529eaf07dc29885591a9e3d4e128820c9ea301a472b805500363d447268f531eab15646a74f5380aa01a472b87490df61d540338d8903ee157c128822b1e9236f416a8df89ea31d4438387910e921bec3ca855f075a3cf473485310a32145c1f483dd078612142268455088e397a7a4c5150a3601a472b855f00ce36243a486fb0eaa01540fb825104560b4c1524f478d2a184279ec54f1cce3d2479e85571a9e1554726803f0a623d1c2ab8d4f0a9e3d3e7338f4d858637e27a5cf4504193d262ab8d4f0aaa393401f83ab0a9e399c2988f431e923bdc1e04f498aae353c2a78e6704161554726803f0a621e4438387511e8f3b4c7a2c2631bf13d0e207841d1e83396c0528cac9e7b1d4438387910aae353c2aa8e4d007e0eac29885190a2a3cf41e0840f1e7f102472d4f3d8aaa39342a48e650a32144c1f483ef1cae30bc03483e29e773cec22f84591cc6128472f4f3b8f5e1fec79386110d26398a79cc2cf041d3cde325813f067d3cc66fc82c901713bde77b8e5b015e02946de8cad1e623cce15e82b51cce154c6a74f319dee396c798878d0dfe1c6c0528cad1e6e3ce277bcf370a623bdc3c887070ea23ccc289802500323c7279cc09301713cde01c80331e6d3bde289802500323bdc73485491cca3c761f48b529def0eac29883c5089a145c012802108aa397c2248ef71cae0fac78e8f37985e3cd606c8cac9e6739942a685471a9e399c0fa820b041d3c7624b83ab01260fa4732854d0a8e353c733820b0b3e02e478e84009e630eac2988517004a00840528cad00720f142268ef71cae0fa473285491cd2116c22a8e631e4b397c791c4a108913bde2898b57804a00641f14b5387c6395a386c5591a9e00dc107420b856e0b3c6de80a31959015e2a88e670ab2353c04980250022015c686820b195a105c167870d07911cbe2248e5e8e1b1544733859f075e1554734853108ea11bc7318e5f0d2612647898ef70801082e2ac8d4f00ae34342a88e670b3e0ebc0fa854b1cca14c404980250022028c06c8dbd185e0f2415b803104d211d4237820b1cc6397c3a4841309321bec3ce840080af1544733859f075e15547348531012600440fa83b316a62d5c01d870d195a028c6de83c9056e113479687490e9a1d3c37d86ff0e061be43ac87ed0e4a1fec14c872f0826398c2338f251cbe05a42f680e90c221a5402b472f8b3e1702386c5511cce167c1678f228e170eac0928d0d004200445aa8b59077e0f0422d80390066398c6568c2f0352027c090815782ae05540ef41258a8200f423083c480af042c084800d03c604940cc87390e761c3438587430e5e070402b81509e5f1164074810a9e5b150c1074f2b8c9604fc2484f2983ca070427d874310361f1a793c4970942397c1d885ed01d210c2792c1f5089a119c72f80e9041e1d16085818b8e9e06263f98724818700dc0fa844d16a62d5c0c7818b0312398c23984671cd2397c1d885ed01d2083c3a4874f0df61c0c37c87590f5a1c943fd800d052e10c40848611024a030c338849f03821efc40987449e4714fc01b81f5082e083c790c74d1e3f1bfc3f685c09e3b1e7440587189e37197432f86e2901301341e547338e661f444044f198b5614bc01282a69e2f175c1724f158732049c31a83350cb21dd440d88029e233c4416182c117dd3c465f182c91809171e1db8f108b87171c28085c29e27167c20985c49e2316d405784089a27342418c8d128fc31a1c1b640ef8a660b1c34a82e90eca1d9c37e86ff0fd61f842df85070b0d03b607780ed03bd3c1e1588f069e1f1da440587f685c70e8c1714f0d8266056277acef50eb13c2e405879c8edf1bec3ca4007800e00143b74eed87663bb2784c80b0eb13c1e00380030b420a5a782c4131c293c0e09a81de9e031c0c3d74eff8abe0f6a77ec5891df71bf43ef4ef98a963bba3b7c3530bde0be23b5c7030edd1d5e3ab880d0ed53bde3ce8ef590161fa2779c75b04553bc640687569ddf0ecc1e54eed8aaa11e41e742df87460b7a3adc757101a1d6a775c80b0ea93ba63b6875d90021d7209cc139027a00a2773c13b026e00a2772c131025e00a21d3c39d074d3b8e03982449dc31df440d880e9dbf022404680289dbb3b6c63b82cf1b513b6e16182c10556322276cc1ff05ba0a8276bcd711a8a0b246344e5d85920abc6e74e4b9dae397420e8e4a9daf105c2088e529dab07fc00f8521048d310e1f483ef18853b4e0fa820a9da31b3c3668c4f80d601bc0ef4bf1809a0f3a5f0ced117c200b40188c4e97c33b445f8803717c13b46017803500762f8a767c2d1058e0aec63b4ecd85760b1c1668d2a9d973b2c66e841b1d853b2e20e841919b1) (q (ReplayFast.packedGroup 6 0x396c207821312491c9601980311eaa393238dc1f504191c2e7ae874c8a1f09bc6fc43e58f6a206c396402d805a03be28c85150811030e230845b08aa34347318e5f01e61d62016c057185e3cf4734853100420294656802d018639341d583ef01de0f941e18f1d0eb2398a077c057185e0294656802d015e36f479985310f221c1c3a880ef1cce154c6a7850d84d23b4a077c78d0dfe1c6c02b8c2f018639340528cad005a024c7a18f308187015c61780a5195a00b40578dbd1e6607e401080191e7a39a429885190a2615642a88d4f1cce09a42d08ed30e921d3437d86ff0faa1fb40618e6301de397c1d885ed0a22157c5a940ef8a32145c2338f2281871a4c20f85c480af030c72685590aa2353c02b8e6681873cf473480c30a1a03bc29883bb1de6398c22d8f1d1dee0efc3c687910dfe1c1c3f687510a1e32b40518dbd0e5e154c7a487248a1f030c2868f3d1cd23bcc731845b0a6203bc78e8ef7077e1e3437f87ed0776143c3858e5b0e5e02bc6de4ef381863bcc7928e5a9e3f3c7c3c64f259e7a39a42f68e5f0942146428a84049de7143c79a47258e4a353a397cf3d1cd2030c2f78e390a1615f4733855b1eb214c4779450f87763cf473480c30bde38e4287850d0a161424077857d08223bdc3858e670e5e156a779c5c50d2a3d82397c0391ec60c2c1688e42818703bc0618e670aa239343978f1d1cc63bcc6de80a3015e3daa78ec41b081a3d02779c5310186399c7a485531a9e37e438687510e0e1e442a88e4d075603bc01080191e7a39a428c85131de6396c3ac8f1c9de7030c733872f0aa239342088f348eb3146428b844d08aa3c92397c0c30e16399a392cdf90e1b098c1558ed28e1714c479e8e6901de15447268ef707ca1e4438387510aa6353c0fa8f491e95030e0778f3d1cd214c402b8d4f0ab239347a18ef707ca1e243c686fb0dfe030c3f68e5b015e02946de8f3f19590f961d583c1077e00e42268cad01421c2a061c59f01de015c6a785591c9a3d0c1d580191e7a39a429887d50b86395c2af83e90a22030c0fc83e51b7a390c34a80a30b8a0b4465645c38a32144c1f143e583f60c2c71c40c38756024c01085310a32145c3f487ed0df61bfc3ce878d08020efc24b844d08aa1cba02bc5b901de3cf42be82050ab6015c0778e5b014a32b401b80af1b7a16842be85b91e7a08142ad820b03ea024c00885310a321c343a6874f0dfe1c0c3f687250b82107c73183c9089a119c23a8e5f1a1a03a4061810a81df3cf473485310a36146428a80ef0b86353c0fa8f271c9a15440238e6700523bcc686803b086e0f946c485611eae1d243a786fb0e061f543ac8f2b875e167c28843e59e7a39a4077851b0a32170c6a78f271c9a011c01484371e8a0f923accf3b1cb510de2f685ef1cbe03f471c43e58b86353c7798d0d00763cf473480ef03ea14c410687490df61f543ac874f0e06146c28c8f271c9a011c01485511cce144c5ac8f691b7a168415b8f6d1cb60ebc04e8511052e157c1698e57048e0f941e484371e553db629885190a2a3cee79d840a9ed303bc2e18d4f1e4e39347798d0d007607d4298820d0e921bec3b4851b0a32011c01480e10a361454153835105f20c0471c4ef38b86353c79e8e6901de146c28c8f271c9a011c01480f11c7217bc07085310aa2399c77980f31cbe3da422683c89de72d545ac8f391de632b279cc1f5006e3ce27b4c3b10e921d3c37d87030f5a1fec21886111e8e125c34686931c86398c23a8f678356139a793cf671e7a39a428c85151ed21d2437d87ad1eda01040218cad1a1a104420d84611cb6398c793840a9edb3da43a887070f22170c6a7803f075603bc79e8e690a62146c28c851300523d4468684611e3b3c741e14f6b995a104472d4f5181c21d4438387910e921bec3d683ab1e7a39a429880f101e638e472f85ef08aa10bc1e184851ea13da62e18d4f007e07d42988f4a9ecf170c6a7803f075607d479e8e690a623da40218d0d1ece04927b4c5c31a9e00fc0fa80ef1e7a39a4298851b0a3200a47a98f678f221c1c3a88f4a9ecb061c0854f5b83ea0acc10745c381de146c28c80450052154c73385591c9a3cf4734853101b232b420e80390b863d4e1d58125078a343422a80f31cbd170e2ac8e4d0aa6399c20e851b0a32011401480e11cd214c428a87890f1a1bec37f87690fda170c1858e3903f617bc17c8351054e36f479fc5a1057a17022e1c5531cce39a47218f3f0d2a170a7a8c5190a260fa41f28e569e7f390c2a98e67058e37e2779c0d701a203b2077cf3f1e92399c0778e431de61564726803d062e3432779cf3f1e92399c0778e430a3614545aa8b591a9e00dc6568ef31b7a3d941534ef39e7e353c0338d8904a23d2473381f700d2395c2af80551bf20b547798f069e93154c2a88d4f007e3932077c0671b1203bc12b8df881df14c479e8e6900aa019c6c480691cae157c00d8f3f01de36f47a88d4f0ab239341f48f490df61f742c34f498576168400181f70a36145c7a44f518576168400181f71e7a39a4298851b0a2e094410487490df63d263aa87590ed208b414c800706560d441848e3881df3cfc0338d8903ee14c40778d4f04a200fc72685511cce3d24166820881df019c6c480691cae3cf4734851b0a2a15642a98e4d1cce0fa415282d301dd) (ReplayFast.packedGroup 6 0x3db21c7c1ed071d3cde1d08f369df3013477c4eed80a23bb20a6c14d1f4f1f2c398c8070e611eee3e887ba8eef201c3bb4fa580d6077a7d1c5d70bcd3e861e187910ff93e7e0f883a69f3b1c9c3fe4f9b8aa20f3a7ccc5c90b9614ba7cbc0730af20f9a7cac2030cfe19e418440cf819e033401443c387560f0a752c0170a320852290c521003e090a68fc3a10c8204cc19f4d1b9a3e116422a8d1a9a3f347c2308ea49f2719f426d86ba9f2322344ce834512253e3e1d180cb1e2d3e360fe80451eae3e2e28982149f1307f42b78d0d001e09127c3c181018e077a7c2c6eb098e3ddc0f28f838fa6065c3a0c7870e813e060f781589eff19fc1b644fd89d613f21e6c04707993df62b7859a9ef717542e9852e9ef31f2c402c80710093dde27581e5098e13ea7bacf7510e20d244864f7586960d1c4444f238ab23c8a7b9c3ab007a042479283c2935326a444d4f7187720ecc23f4f6f919e3d3e7a789549edb148400f824486df0e7c1b74f6b838607340ac49a992420d144d44f6980a60f3a7b1c0f308913d867a98f569eb30c24014829b02fe0dc27abc06704893d5627984f508853d4e2bb85730dc50bde0fd82f69ea307a40ac4f4f86ee26e27a6c2c705a2317a7a5c67f06dd0f2e37783ca888f0ee42234f498aa608522c4c55f00b616240418f458fca1c563e287149e870d04099813b01213d060ff856f04810dc61cf83709e7f0e7c33f83709e7b16d405782a685cb0e8c1724f3b873a07b41d24f359e6a322463d82b1197d322676782ad19113cd663b8c8f0576327272ec2c51cb93a7629b85888bb7176c2ec852e99c307e404a829899ab335475483ed1d3933561f783eb1d653316656814918ad33066608cd5198a103c6704cd5998233542068cc899af0fbc29b83c299ab104c660ccd719aa10646604f338da21b1c3344f31826a1242757c41508223aba793c0391e4d3cae0fc809d05313c9e29e83c48f231f143c847af838607340b047278f8a1c9a106c54303ea1ebc3d687f310161d3c3fb820d0696183a792c7930e531e143944f2380a6085278ec51d0a3e1a2a383c5790e0d0e3e1c78eff8de20e9a77bc1f3074d3bce29d86950b893b8e29f85a103f2025479c82971e121d22734c7250dda1b8a72fc3b509ea0f9a3b4c09d052d058e405876882bf057c0e281629cb703f4225433387320cca71cc0570f1534362a68214925300cc1e049078a9a1fb602582148fbf029420347cf82f205d4203479d89ea04e4014817303bd1d8640d87608eab1f2439dc8130e751cbe09a81608e4b19ec33c852e842b07f410a424383fe090a388c0a508111c1e0ff8ee287530e7437a83a88e0716c4204840500461a0429746ff873a0ea237ec16b093d1bee052840a8c171f443e7457f809203b4014450f873e1a1c1e5c5d30dc506e602883ca836f06dc0e181b8886f1184073810a86a314e4106420b82f600a2077c08101871d2c02bc80d0e2100b6298802d1cca15342a58d4f1c9a07d401f8057041e00b4732854d1a9e151c7a74057805a39942a58e4d0a8e399c077802d1cca152473487510e0e1e441058e4300ae38e42f787490df61e743b4854b1c9a15342a38e670756353c01f81f50a62146c28c85170a2a0f041e28f531dee113422a80c31cbe396c224859f092e1004005809d05f236f41a882a684171d4438387910e9e1c0c3fd874d0dfe1fb40168e650a9639341d5854d1a9e00fc2a48e690a8e399c2988695059a082c1e285c50186167c72d420b805a39942a48e690a9639342a38e670a62146428a840f1e86106472d8e630186102c7a384a10bda397a02bc02d1cca152c72685471cce015c077c40f1cb63d0c0774057805a39942a58e4d0a920eac7348125061a3432016c53100ae30bc392850f1a9e07d4134857f1b1200b4726820d07de1d2c37e87df0e5d00b602b8c2f0a1e353c1348725005a396c79e8e690a621544733859f04163b4c21b874d1c861bfc34a87ed0b7d082e2a88e6700ae30bc2bf8d8900b215842878d4f04d207d4392851b0a2a0adc1058dbd1eae0a943a482d30df61d54115443780ae30bc2bf8d8900b215842be850f0502353c13481f51e7a199c392802d1cb639a4298851b0a2e3b4c3a486fb0eaa1f541168f2b065617bc21b8e3906120e1c483860b12111e560c384e68aff015c617850f1a9e09a439285310f2a15447338f4d1da61d3437f87ed0e921bec3ea802d1cb6167c0fa857d1e7a199c7348285120e16fc3058f2b0afe23e23cac057185e143c6a7826903ea1c94298820d1252015c6178e4d07de3cf4392802d1cb60ebc73485310ea21c1c3c883c107861044206844d08c211543ca8cad1cc6343472f8073009206a47a8848d02422d4e0f781609253015c6178e4d07de3cf4392802d1cb60ebc73485310a32145c3ca807312521d4438387910786113423084551a1a397c7a884469253015c617850f1a9e09a40fa87250a6208323cac057185e143c6a782690e4a14c449386fb0f29249e0fa874904191e5602b8c2f1cae016c2af857d1c9a0fbc2878f3d0ab6353c13481f50cce00b472d83af1cd214c43ca87d51dfe172c14289251252249c1fc860b0a211cbe2b0825d0b0d143e02b8c2f0a1e1cba335c67f0dc5199e33586c90ccd1d660d680c08e5f154c7338057185e156472683ef005a))) (q (q (ReplayFast.packedGroup 6 0x1fd666087f51d963a8276bced720560b3c1618c96a05738bc1608cdc892b04fc24a50298ce23532813c1e702a140963198656a047049c80c502182e606ba07dc0fb01ee077a75cc6731ebd229675c8cdd08223aaa436c047012121ae43684c9099a21aa436c8a5099621b280fc11f035d40767d68133061a057280dc1f30dfd406637585d983ce176280bc1f3202b1bdc37f5013871a3bfa808c00f00320302807c39f02ee077a806c17706e1402e15a8aa2a01334f464782b51b353fde0958ff6a00f028c802c5ab05493cfe1c48f3ea00710cc248500180b208b27ffc5b3054d1f36338869e8f571eac3e64cd7898a079c66b4ffd827e124a66bcfa919ae1a726a6c6e91a993fee06782e4894f0ee41db84a69ff305dc0d94ff78c720cca7e2cfc50f513fd60be81de902f05a4339881703313fce77d85109fe30b940ea83409fdf1c843c94fed80ee085c2be82829f9f0e7c7e74feb9d2a345c2308e749fd3335c7d443c9808e0f227f3c609085211fa7f2c7bf0f913f8e7e183c29fc3028c7efc5d305491ed63da87c709f93f7611d830500513bde37b8ef69fb705cc0ba8ede9fb302fc3ce435b82d20d6a7ebc17302ea00a27eac13509250d6e1bd835a9dff07cc77f47a78f7e1e9a79fc1771e7d326664c8c91081a32527e9c6430dc53f461fb84258ba210927e7c68306de17fe2ff86e29c473bec3a54e119c46106c20a8e109c4738542088e229f9b07a40b04fcb8da60dc27e4c16906b719cc1ad4fc78b560a8a781c4f51e051e6e3c2849c822b1e6c3e6410d822a04340144fc58f7212222ecc4fd1f4e054216fc2df05ca17641534fc38ea61e4a7e0c08f03de3ec47dfc1d502b13ef633b83f7093d3eee06284269f731a242564fb7895a12ac21984e89f6b0f4c31c8fb3825612227d8c08f1f5f07bc06f4fad82660cfa40bc69f0e831d0440b4fab82de127a7c3c13306813d8603382429ebf1ba426485bd1a9b35347d44f5b8ade090a7acc17909551f0e1678f390e16171239ac7350f853d3606582e29e871d540cc4f2d81963aba794c13302b93c9e0b481989e3302940604f158eaa3ea2771c6f90f113abe2eb82e29a9b1a7c66bc7d90f91018e031806503bd3226382872a935307c437f41c183821f52494cd3f0a82353240fc6e9099a3ea240ec5d705c11e063c087d29037080c7ac481989d63ca2409c3ab1ebd20461d08f428b130fb42c4480d83fe3d82405c2c5191113ee37584fa900f080478c480186923c523fdc4f31f0d1fd620b8eae8fe71074793467b8066335a1e5c67b07951f6e1668f4c8fa33dd44d447c5859e3b8a3b4c3ab12511bf62d1876889db13b437e47c180763cb23c3c5431eb50d460fa83508e070edc3814437807a10da386c5390e190bce0fd82f2840f07d4103429583f20a5214cc1f905310a5e0fc829687bb0eb41ee433587320cd2116c1f7045908a60fb8228845707dc11543ff875e0ffa16dc39b05b508260fa8208852707e4149420f83ea083a17cc1fb05f10bd60fd82f487830eac1e043bf87560efa1e2c3ab078910be1d8842e87b70eb41ed449f89da127a212c4f108491e063c387808ef31e1c3bc47358f0e1cd20e0c7d103811cfe3e8873e8f0b1f443e0400d8f0a00323a9c7850ea51c863c287208e2f1e1438b47738f0a1dca382c7c50e091c7e3e2871e8f631f143d847ab8fea1eaa3cdc7f50f351ece40387b28f73201c3dc4799900e1e623ecc81310211efe40987be8f47204c3d1474790361d1a384c81b0e111ef640d87bc8f6b206c3da47a590361e923bec81b0ef91dd640d877482e31fcc0b8412d8fe604b23ebc7f30ff51e0e3f987828ef71fcc3bd476790021d9a3b2c80d0ec91d0e40587428df3202c37c47ad90161eb2362c81d0d891f5640f86c48e8f206436245118fae14423a1c7d50a211cde3ed85108e571f6428841c18e8e0702384c743038105c639b8170825b1cac096400d8e120032382c70500191c06380800c8df31be400644ef80a211d41e74359872e0d621adc39706b51276276849c890f13bc243448989de1222213c4f1084d10061d7840088630ec42184fa989d613ea27bc4eb09ed13e627584f89f370ecc7cd4f8d84e63e327c4c2751f113dfe1cf8f7e879b0ecc1e64f5783fe3d5a5f8c3b317e13da61d98f689e6313d47984f4b873e3d2a7b1c3b91ec53cae2d18f2a8f9f0edc3e747df876e1f7a72dc6051cb51bee1db86fa824b0eac0924f398a7e3ce22e1c0690b851c461db871083730ecc0dc48098766202278bc3a31e2d1f861cf87e085c30e8c17042a184020a82152c20105490a8e10082a2894b13cc25243c987660f221e7c3b3079d0f1e1d983c6880f0edc2034405876e101219ec3a106790d061d0834086870e841a144438772110a1b9c39f06e50db61cf836c86d70e7c1b5424583fe0912120c1ff0481091e0ff8246854f08041534ed9814e3b62225c3b9089511161dc8444847f07fc11f449589ea1252249c4f50925124627a849086770e8419d433f87420cfa184c20306110aa610082a887cf0ed41f343e3876a0f8a1efc3b507bd0f861da83e088130edc204440b876e102a224c3b90891123e27a848e874b0e741d244ad89e612b2254c4f30951129e27984a6895713cc2554f97876a3e5a7b6c5530fd93d561dc8f549e7b080479e452d8a5a) (ReplayFast.packedGroup 6 0x28fa3f3c7170fce42145a28033007a425c5148a37063a429474e826d14612d1638b87e7210a42045ed8b450492424c82f8b4504921c5c3f390b5153a42148408ae9161a28fc0eb81c9073a0c6418e8b691c462a42849c7170f260f0c1cf86cf0dba0e74331907b212642645d1865508b611845ce8a91062e06a47b78b68a1331c5c3f390b4a1271f9c82f507b83b6072406f4bdb87420e8c5ed505f9692157c84d4bdb8a26084c1204b8d8a3a17325a2c3a1074608fc59dc00f04292a761cf83a107460a8c83d82a0949b2d145c6853d17b629348358af6949b2d145c6854117ba42145af8a4d03ae0e7c0e4839d06260c6418e8b3b16ee2a740ac83530292222a5a2c5330a6e14d45c7908514762e4c0eb81c9073a2d14584906b15ca0c6418e905ea10b09cc827505f96ca2a34711c159055a052443b4a7994ae29e4596cb2d0a7214dc5584b2d971a15145634a7997922b4452b8abf212a1b3c36e8a790c9e198c2a78621215a2cb4856908107420e8c01f871b0e963bec82f80771c4615741428240a0bf425c2c24e23807e1c6c82f874b147e3bec1f78e9c94f32b4455f909514f242ac01f8e230e361d443a587151df642141f7858707420e8c2ae824700aa0202842d095157e00fc711871b0e963bec84090970b0a161c32a83e91691388e01f83ab03ea0e7c1d083a3049209a411f8241209e421484b800f0032144c28e8a33055217bc5178e230e921d0c2d190989c470e7c1d182a9145e1e1c1078a39056a1734513839101812cb68408b7f0abe388c8494a7995a2295c53c8b872102427253ccad1157e42541d083a3165a113453c803f07861e4c3a9871b049209a4120904f0a261474528862b0b9929e652b8ad11726153c3158a79049209a48278a3a94f32b448408a5716fe157c53c909387420e8c38d8031147617340339092965b2b4452b8abf212a42b459687e70ea61c6c104803f00762e4c546906b063642de57282b316c942b6124826704d2413c51b4b2d965a42ae52b8b86965b2b4455f9095210200fc38d87510e9e1e443c183c3078242d45d1906b15d242ac5488315063642b45968b69173a0d4c15984d1099e0dfa855c54f08ae11745cb8b9d0bf242aa85ac55f0b0d42ce1cf83a101e20c22858c6970c2142be2d48710a15b153c1d083a30d5e18bc28f8241048e019c14250ab8d5e18ba854c7d70c1d417e01f905f0e35429e02d8082a14b294432a8a36a14300c48504e239c46161282fc74b1df6417a7f1cfe30e3542161cf83a1074608fc120801b2109428e02d8149010529a6534878aa14329e41a8509f81460aa284ec3e91731426e5a483e90b0d42661d083a3047e090482780190a3a10245205097a1020e841d1855d0abe091c0338a3ea12b1b8436785e6a12714741235091873e0e8c847c5b5015e0aa23ddc7bb0fa9295e568908114ae14c42ac854b0aaa15441d183a10a260904124824700ce0e7c28a80190552145c00d8309211e2f245cc839f07460aa45788abf00622f440fc855f075a42441a887490e86168c2d08409175942462f78b32a11f29445278a3f149a28b45178a330b420eb42af81f5056e17bc3a187490411295e52b908da0aa291a52bca5715a1422e00983ce94af01dc840839f07420e8c0dc88091dde003c00880130056014c11f82470492147428f856f05520c2452b8bc917322afc54b8af116660eb402d81f50a72025407389278df2249a844c51d0811421e1a489d8a10b147c184471381061c4c0c481088317039c0c54a798e9629a677d858694af0e7c1d182a9081229e452a8a6914be29ac5138a5714b60eb40fd80e700b602741a890838e0a1d42840c3a1074641fe2bc8073048d030e0a480c2a0fb2d545e88655179141ee28e8019048d41e62d486fa8e1714fc107870b1e2541de25086faa0eb1ad40d6839281fb155407e4ee987420e8c1ce897706922202302c391115d03f62398bf0800b0e7c1d080fd0c0a0c22001c003000a0a6477482f8a0e70d4c1568942a0e30e7c1d1839d111622041448876a0df0e7c1d19066a0db0e744aa506b873e0e8c7e35069812a02ea670c3530b423382833c0a30541062e084818b06a141961f6855f00b60f72831c03b021241860c5871aa0a7152c0eb81c920a5417e1f4855f1d3941762f980eb085d416e36786dd0cc94166107860f20af1f5c3a75055808e3bba829c3cf20a601440ac50538a960f327b1c5f91ec5414608d815ca09f0e841d1904d80ce08fa1cbc3970ce61d1a825cfc31da5412610081ff05c1411e37985990bcd17fe30185fea08b19cc34f50438076081a820c5551011109606284248f0b1b2436c85e68c1718cc0948488893f182c3c28fa90376127a1d2c1f10749030e01882650a86020c061871aa07f031c064802882eb05d40b9903d8116021c014503b82d219cc1ac50398c920d0a7e4c37d05123f2281bc4cd033140d60948633090d40ce1328d48902f0dec40b47d38fa640cc6a882611bf940ce13782691a751f4e6108c3104c62fe23bcc4fd205a1de43e942fd9dce00a417e833e8aff028c100857ea063028c060502f83ca05ac25b8f439e863ea2811c349204540b61a481270c6a0cd2815d02b059e0b246a4502b99360b0c6354ecb9d9632341618c609d970b3c1648d3a9aa732c41608d52998335cc71b82c119c5)) (q (ReplayFast.packedGroup 6 0x3a42f68f2f0212183c308814706920d641bd899886b3182400282ed073e0e841ce8349133226840b48481095e066439c877d06b240ec2f5861080ff01640a4807e87f711642f68f4685030fec8598525061a0a045328b65144e2b941598a2715ca001c1d1839d16120d3e16a89328503001c01f82810ffe1d4c38d828b84960934580428194e20c34859852501e20c5400282ed04060a041a78735144e0a2c5788b710c9e00fc29585170a3e001c0fb878705661d247848b1505aa294437e8b5f1696166c0528ede94a3001c1d1839d05aa3ba408d8988851700fc003828b16f62bec12682b30e361d343b38a791641289e1cf83a3213d1cd60028315069e42cc2f4860f17a10d3e5e8845517690a06024803f2166145c2f4851f01e20c540028a370e360a043a7877b0e6a289c2268a5108aa116c1a78bb894a3289c226803f146e1c6c3a7877b00922f042278bd7069f06a40908143069d289e36786dd0c1e2f743328a268e6b42cc2f482ed05161cd43074a37800e09341278a368503193c85985170a3e0c541028005144e001c10b8bbd17ba2d7c140845514a1289e0038217040a289a528c3a1073a3dd408d8918944f09ec2cd4735800a0bb41458455169d0fee002800704a21584546803f07f60c5485985e906a21d3c3a587d71df61cd406c8a2707de161a513ca4314a2429422a860e8e6b29bc53f8a6108aa13b632a860e87f72a5c546803f0756001c2b08251000a07dc1a887490ea21d3c39387910fae289c23081250cf62ed43d680e90bda3cbc0848743085e10c4307861103c604a41fd8671097e13b432a873502a1289e01f800704a20d443a887910e4e0eac2be8205000a085c1cf83a1152229bc53f80e908ae17ec33d81090612289c0a18013003609f40484a91807e001c12883510ea21e44548906f0756001457684570cf603645174a91807e001c1288351040a00145da87510f221c9c1d580070ac215f41cf83a101d2115c084867b02862a445508308954f03645284aa18036004c003821707460e7413e809114620b544854a918bd217ec1d5800703ee1d243d68743086216842d1849717be41e45d84a8d94ca001c1288a9106a2082401d8a8d20de0c3485b4a9194ca1d343b38a910afa4252548ca6b15ca2c24003825115030aac53cc2d505d129ae1cf83a30b56427a52bc4990801292e0108308945302ec2608f12930302047a285868fcf296c8488a6a8e171a64385428b96c60c54592400795a20e841d18a57000e3d0413a82770fce28a45c3828b007e00cc516428b87420e8c7a0827704ea2604565907b07420e8c7a0827506362ab418a8aa7073e0e7414589af06a62a74550428b83920e841d18f4104ee152413a856f048e006c00781d7149629e423b828a94f30e841d18ed503fe1b5c0e88ac3083210345648ab720f216a425485f90a5d292e0d48ac30832178456449818a8a0e841d18f410492260438d4a3f834e03024c0c7510e2a26041d083a31e8209dc5234981a10226041d083a30ade091c02a8f410492020251dc99d06922732514cb5514522e1a519c0e9147528a61d083a31e8209dc2b7824700aa09245148a97146605245234a3b873e0e8400283090bf62f02519c03f0a8a1c6c3a8871500fe291a514c3a107463d0413a8abe8fcf2d541d083a30ade091c02a8f41049209dc13a90810fce28ec2a08a29156a28b454083eb0066052423090a71c720f0a514ca29148e052454b4a298a8200fc38d87510e2a1c9c03f8a2908c2042407380e9146600145214a3b956228ec54685430062052438d87510e2a01fa3f3cb8707420e8c2b7824700aa3d04124827704ea42042a087e7147e116c5618a4b173a00fc1f58a4f81de1c6a51fc541147e2934019854107d62ad45ce871b0ea21e441e284190bc22e8251fc541145a292c01f871b0ea21e441e284190bc2293a3f3c3a1074615bc123801b00aa003c7a0824904ee09d484087e7147d29360198a4c947f150451f8ab5145a00cc1f58a4d878638e40404a3f8a8200fc38d87510f220f0c523898187d62e623f3c5410c12113422a87e7035628fc01f871b0ea21c545268981148529361908005172e0fac0404a3f9576260600283208fcf075c0e4828b82c20482003ca5715a2001c53c408384e200cc3c9878b0e2e3bec04183491d39001e5e48a4d210a420454e8b4504920a2c5bf8a3b0fce1f743f281630e2a0fb45728e23005e2a3418e8b9306220c5c594800716c91f9e8408b7f210a28ec1f6855f049229342c3428b968a09248429081147e1f9c5ed8033169242048428a3f0fce2d145ed803304922a741458e2315d2021436786dd02922a4418e86631746195418b906d055a2da2288c34912710a2e01983ab073e1b3c36e83a3161a2b5c2af90a703f20524542831d0cc62c8432a8311062e3a748368aff160a3bec2f783530a220a2c4c04b499692388e02d8080968b0e841d1823f001e2d125edca9d210a28bc1cf839d17b628c41898a33063241cc51c4bdba10a1b3c1d086dd0746198c52890a517b6003c108823e97b72f6c54e9085145e425c8408a3f168a092474e8a310fca1e441e1846114520c5c51c82ad20d92f6e54e9085145e425c8408a3f005600f45148b4504923a743ee816306220c5c519800714712d161d083a31f16090251fc3e907de) (ReplayFast.packedGroup 6 0x12bc39e47958d6a12523b9c18d1e5d1d5e33e84a48e7b129424c841514091c9e24c8a048b831a5c47444958b5617321ffc18d0e8a083a1fdc5a908110d562da840a869f137c0bc84e885df025c2cf82ee86631a343ca42f187f606343fe87271e5d0bbe20b83fe852b1ca408442938c521ae2148c64b092908a628a851307c60064204421d81d60be4114820e8007000c28182090e923c240b1821c80070bd4001876b0e9e081a146cef10e95087617a82f30a16002c14c418b957e01fc0c5844d170e00fc2a2821d064e0a3452f8a5514c60a54073820f0e921d443a6875302c61c9c7ae810b03220bc453a82f908d217cc537428d96e200fc2a28a330ea21c9c3a4875316662a5c1d5844d01ce042c0c88bc50c56058c1d1839d08d22ed42f982f905ee0d4c1bd8af10b82264a10ecb8703162afc03f832514e2151401f844d05161d443c883c50522087454d828d081a29e45494291a0de0a44599428b8a8a0a2a148c03f000e2d54196824d01ce001c10f800714a22bc2147c39f073a41d2146ca9b08322a7a0c5c18b170d08a60b18748843f087c3a4871b0a0613fc17b87570451087e7758163069d062e1498abf00fe29c40c5821f08ba2a5a10fc18b152e2f142308bd1043b06b41cf839d0d660e4a0c5c18b20de2b6c56f800707420e7419689a083172ccc3b98545007e0eac00381f705de039c10e82510ac2062c38d87490ea21d3c0b187270f221f5c08583c50cf6078c55385ef0c22183c3a182f909aa1b9c2d08816843b0bbc1ba821d0ee60a441558b20843b039c2a2803f0756001c0fb839f074617bc19887c10e3625ec10e821f043225fc146828f19110cc62f780e70e921d443a781630e4e1e443eb82f705f210dc08483c50c22183c196833106aa078c26a86e703321964402873c85df0a441558a84852325ec003839f0746251449a82ef0522249a3b9c7e70ee62a1c003897b065a2a223b9c545007e001c1cf839d0ee629ec073897b065a2d843588393030e06b40858b5b031210343c783c4924f151401f83ab03ee0864110892692f70e7c1d083a3133625ec144893c94f7151401f8007073e0e7459e86b1072606b45928b37049a103439c871a8ee7151401f82b70ee529061e287930ea6083a3f3c7e70a8a00fc5978a9301ce29ec5d682b7041e1d4439381091696052406c8a4094f7151401f8007073e0e743588393030e29ec5a547e78fce29e459e800707420e8c58e82d512f60cb45b04a7b821609348304a798d6229e23f3c545007e0adc3f38a8714ca1d243a887ad0f220f1420c8a9b035a1acc273849709422a543bec0eb0ef929962a28a27807e083a3f3c2b70a8a00fc10787490ea21eb43c883c508321f9c5134a5b8ada0f7a513c00707420e8c59b8b5b065a25ec16a8b188fcf06b435984e7092e12845da80e916661df62f9843085272dc41498a7085e30d4c3f38a5b01ce0eac1d083a3073a06441bd8a750e6e29ec35789ab13260bc42e04737881e167c2e245c1800e07dc1cf83a30446088439b86f90b3a024c154429585660b3452d906b14f50a4e55f807f170e2ccc01f854514661d347ae874902c63c245328293056641bc541429385262a0c8488a6b144e2a4c54f859d081e1702149c3530efa0a54149850b00160be23bec77d000d29e62a785a90b99299601f854514661d240b18f09000e039c51c82b306a60be42858a61852a294616a8b14947341bc5784a33800e1c6c107824b056641bc56b477d85aa2a123b9c20f081e1ce63a887910789142617c87730e6d0b66003839505ae0b640e0409983ee026402e800c86b30e7c1d0839d13310d3e114850905ed01fe03f8abf0e720c2c1ac83130d9e16e436b86b914e20e74837834f15c22b5c34a82c712ad0d3e00383a3073a17ac58282b1069d17ae2f58b148e730c2c1898a7f16f641bc39c8afa8ecf052451c4359862601fc1ac87668e7317ac59043598efa0d6453d830b16f241bc57c85eb16390d661ac87391465290e775822a94670c2c531906b14b617ac52e4739a0d61824002839f0d9e1b741ce8f6d06220c2c39c8a8315da2b7c570803d08c203a45198f2f0212052451782790cc62bdc32a8f4e946717b423087270ffa183c32a85e115ed1ce600383a3073a28cc5a08739160128ce7b68a4314662c1251cc3ef1ee528ce545800703ae072416a8a5102b228cc51c4a518c121b3c36e83a3073a09e43318b770caa2642521cf6d0c120e7c36786dd073a17ac5428b11007a11842f680e9148609e43318b1b0caa3d3c3078f9d0215290e54281d7039205645188a33829241c23becb8f20d62b941858b65161217ae00383a3073a1ce21acc07f000e0e8c1ce83590a8214ec5588b8f061641ac5848b650e722b921acc07f06b214f42f58767800e0e8c1ce8acb17be0c2c8358b7b16422bec39cc2ad069d17ae1898abe86b32ac41898b9280ff01fc2a28b86851700fc38d828b000d0a0678f83c480ff0a0454b800716aa09345c3803f0502001438d87510e9e1c9c38a87d700fe29c41ac85eb08ae2ed22f5c007007e093438d87510e2a01fc3a687670e4e17aa39ac0e1146517ae003824d007e0e7c1d08a470e6a0c242f580e11ec91cd600385250bf6289c5908a8115f517ae020839f07420c24295c02101810d66002839f07420e7423080d91486)))) (q (q (ReplayFast.packedGroup 6 0x3db418e831104921aec5ec8b3916ba173429a85ef0caa16747f9858494470c7418b86d50d9a1aec510840d11c7154c2e685ab1506238a510ca57062e2f2c36a86cd0db613cc5d58b6d063a1aec5d98663169a1a5c32a8a23096628824dfc2ad1645238e18b81d30daa0dc45e586cd0db62b9c5c58b67063a0c445ca86630d762cac5a3869706a619544df48078572064c05d479f88d229ea23ac5610abe28720dac1b50663295c55741b5979613cc0da8a99100e14e401b879f14520b0456687510e3e11d41988baf11c6138436a86cd012e2a5435c8187017629e455b48e389e62b3a198cbcb03ea14e401b82c1159a0cc45d444758ea21e44509847508ee238a514c1b51532201c3cf8037179614e40fa8b0f163e0b3c79c8331882e167c04b8a130662113423a847714511e7e01b8bcb0a722b4456d8ad90f261d4c531879f160d298e2798a628f3f0b2c3cf4ad9953e2b6256dcbcb159a1d443c88a9f006e14e456cca131542238a568cbcb08ee2a7c01b85391426238c3c98753162e2b3601b85390582098c7694807836a2a644038039155e2a7c5c44aaf8dbe1b342f34aa58ab23da2403cad1179e2b3430481b51532284c2798adb100e2a941628aaf03561ad427248078daa074c36d804f062e154c10a831106de181c4038add058a0ae456c4add960e0abc57148078dbe07742d582a3100e08cc1724adb836a1b34566860915322f2c0e586db15b62b942088ab9062e0e9c5a6866315b92b963668a9f03962acc18b83a70c122f2c36686db0cc62d1c56ec65512a92b6e0da86cd15322a7c0e58adb15ba2aca56dc6cd1532072c56d8ab915bb0c5c5724adb836a1b345e58acd0a6a072c04b8add0d6a2b92566ca99036a1b7c36681cb0bce2a7c5508bb3159a2c8c5ca831715b61044572c3a712912b7627984df09ca11340c383c51fde02ea56dc2c515aa2a4c18e8aae95ab2b3418b8b7c85eb058c17a4ad18dbe1b342dc85e6959f06ac2704a29875e1d243a8879115362e145ca8a290bda1d0a198c4f30ea21d3438f8f5d01760cc42e24ac98ac2016412e822a95870c5c35c4ab788222e42286c5390a192a4e0d584f308ee2a4a041c3ef01052a2629c85370a6a2acc18e8b9494ff2f0c32a8b50944f16ac1534a1388d629d2471cb8917522f4c5db8455153511ee2798473156e29e20dac1b5153111be47184b7142506d60da8bc708f62ea4513846f0d9a1b6c330841509e62edc24c8a0e944f06d45e5842d944e2f4a1ecc42d07b21be2514c4f50ac2157c5678f97170111ee5c486db036a1b343308bc717962f4c23d8a278caa2d6250ec4f515a63e5c5cd4a1b80ce024223dc47b17a51f0627a84f314fd11ee01c853709e6116c544878f0fae1f0423d8a1b143a12d430947c188b614dc27a84f301e6112c2f4860e80a301447cd473d83ea07ec5628311167111e627a85610abe2b547cb8b9e836b11e454c8eed178e289c36a81b50e7a25aa25ec4f3097a1f024b5ca7b176d1cf6227873c836b105453d80b30daa072c0e984f3170a126439e8a0d098a131c50888df036a1ac45c8896b063a0b3c5594a2794f602cc5d28bab1706106c2278a29175e072c0e984f3140a281c25a84b71416289c46d4a2994f62e945d58b83089e106c5688966944f1ac40da47c1898e283223cc47915311e7e29c8037041d11e65e38bcb089a11e42388a2714522ea42d187c1170a12643cf47c18b46105429b8039078a1e243c98f0b0ea61f0418e8abd0e1a2c4a514cae715d62bbc57a85370072126454d87890f5a1df418a8adc944f11c423c844d15862b245138b8517062e2c24c859f0f3f1f043cf8f010efa0c545954a27979628a4513831d1589289e1d587f3059e289a514c3ab0fe61e347ae87930e421e24785841d00722f2c2998a2917512b46167831d157128a604b859f0f82100451482cf063a2af2514c09714512b2e34c82d10e6d2b265e58baf17aa2efc5c88411093214dc01c83c50f121eb43be8315167d2b0e2388479089a2f2c561831d15662b1455e8ab90a6e00e45448aa989321e243d6877d062a2aa2561cbcb089a11e42388ac3171200dc29c8a2715122f1a513c539144d2b0e01b853905962b0c5b38b7516de2db424c8a890f121eb43be8315164d2b0e2a786b109292aee27986af09c929e607e81cb03a613cc7768a78956f1acc26f4ab5888a3d5400d851f1cbd2ac67bc8658955b1b5436684f309be13840d686b888db11b453d4aa78a262e32550c6af09e611dc26f4a9f8aa213ba54dc411078911be2378a74944f3f0c5134295852a1e4a54ac4f309bd0d5627980af06a92a4e35984e295230e4435c4a8d89e6101c20280110a2a0f3a545c4f509e629ba544c41b07892a1e31586d50d9a2a161c886ba950707740e5855120aa202406f4a8187de0fb45c48b9b07c20f7c00785131ddd29fe079844a8fc71f5c3f14a7589ea13cc53a4a7b8bf23d5253cc1af09c129d6079844494df0ee472d4a638d6a3d9a52fc78b1df642d252bc4f314ab16a4202497180d20f824b6c97112da12d44b54a338dd21a8a140c59f0a7a0a024cdce11193125fe26486571ef23ea24a2c1ff03fa09f2493c4eb098a183427d8f790cad23a61c38f4a8ffb1bcc334466b8dde19aa3f3c06104551f0604b841514ad15b62b683e287ff0b2c1ff473d8852) (q (ReplayFast.packedGroup 6 0x2c9c1588d3507da34c25b1cd37055e31b25b0cc0505622fd25afc2c9056231725aecc4d0562307a5adcc47188630fa5a8cc4318812d3e66a8c46969b04cc5a94b4b802200640484b498dce18d409381c084af35bc12b8d2680cb019c0328342968f1bac5a2c1e709f92d0e6b98d6707d235823adc00f167908ae3ad822a96830b544784b3f80e60f8a59ec0a103420302593cd73164e301259cc30f067d2cde1e98fd5129d2cc65ff8d5b07d6358a2cbc6cb0db2188c2cb8662822b045427e4b2f86c20a9a594c8f700fa251a593c3ed1acd2c961a588f6964706b42414b21829a13f258fc1d501bd2c6e1f683ef1d3d2c4e7a2808096230fdc75d4b0f8d961b643304b09956213f2583c6350cb12bf60198afc960b060c2564b0380d215b257ec0811c721da257dc17706dd2bd665c840f19692bbe2088cbe8387070c0e780de95db0dc4806817f01812bae01983ef00b22b244de808095d307ac0d74a6980d20f8a1e0ca6907812b9657282c7058a31b2572cc630592355a571c0cb15bb07ac06f4adb81ce0efa401c7471006195a10ec5f304391d9e29b876695b3080c7ee48138a7a204a276c53509d92b2e29e8aca900f02544034a17807a285a1ffc03707fd249e373892685e314ec1784281881e0a0256ac4b520512b468158cc0959f079481b4acd8dd2335a406d04f10191f8e2a287e288db12dc2364a9b80722a6a335c39f0cd51dce01a87728e6f14f439b4605871a1812562c2bb19c12b0e0628fd0957b05bc7de44fb89d613ea400c6eb10012aee2a28aba956b0af455a4a4182762902286c0310a1912f626884bc903f079440f47f387561fca33dc3ab0cf523b602288ec88df0404237447188e23d8a55dc03f078120b641682e710692ae62a2845d0fc52ade3e9825f04da300a55ac0950b420a5a557c2df05412ab63258ffc8ad315a42b586e29553152c82a43338c6a0cca54ac0a3013e0b8a546cfa90f56109a544c179095129fe03e8345204d29ee36c86d30c0e3dea53cc07107c129de2b883e294c71b8436c84f5027a124c52cc06d03bd290611a8340944709ac138903292d707ac06481de91db09e468648eb800e09441268b5e91bb3d4c12281311f49236646c8419081e3a1246cce77082639ca251c5d5048d102e05684a308151f8e01f8a408f6b028c153478b8d961b4c35b46138dda19822c1c1ef0ff640f42798ff489331bd44d4447b83d23f0404780bf017a3b940ac446d82d6112a0cbc1e5032d112e0f28198877f17bc17b43518dd6079c3da903480af28741d681cb03a613cc2be805708da0d445398bb7036a00d4080847b03622f1c0c783bf08962ea41aa840714ae2bcc0498bcf03f20af420f80bb11be23641ec87188897126420a88de877f13d427988dd11d612cc4764351a082015e50e83ad08ea13cc2be873d171214dc02b81b50b462a641df87e306a229cc5608bcf176e2cd40fa803f0be6112c3a187890782103c3ef8ba8889716742cf861317510d4602b83151531015e5c48537143a1cf402b803d07861e4c3a9858308962a2c189878b01d22af41a8826716a11e2e02b85371ee5112e50e85831712015c39e85371ee6038422580e901ce2cc2225c4f509e617e422545839712015c50e873d0a6e00f41e1878b1df611d42c1858706962d623a2c03b0e8a1c6a081c6eb205d015e02b8103171211845e94103820611344b5410380ae115c5c44057943a040c2ac844d0a2e3d542aa8a630aa22ab41e4805694130cfc1d387d08207040c22683cc8207113450e84f509e6288c52c8bf100ae422c222405780ae291422c847b14a5015e0808be1089a2a34560805b07da0eb429c82690206429c02b874b1411040e134853903ea040c38d87490df22ea404b8a7294c7298c5ec84591775298e22f8453178529662268a5914f62f1c22f8bd294b32f1c2298bb6945300bc8514a23889a3da2510c4f509e62ad250bc4571535283e1718246941309a438d49bfa0ae1c6a4deceeb0e1d25b629285170b991f0601f8fe28dfb07e415682d50df90efe54c85a3036a2f2c27987e30f822af452c90791dda2a8455c8ab3158a14dc206844f15520efa471c0a305491e5e27a89708e2f1c5c3cb47f7889e103439347c18f822a647768b888f831f045e5853915321f8c0da84f3007e29cc38d90790ea21e441e083c315421fdc2278bc68fef2eec2068ba48fc711c453a47c19796098c1338b028df71544404461389e61bea2d1c46f153111e630787e30b0911be23c804b08de08145e586cd0396074c36d84f3142606a43e08a57153e0c5c55d831109c213940608a890cc623a41d3844d0d1a0064051842d1ede2b545b78ae316da17b430983b103f2168c3fb87430aba157c72f8b6a8f8311bc23c81a90daa1b3427984e109ca11dc561473d87d22e2223cc1b514e511be55781b515321b54366831708f21cf418e86bb08de0c5c5e586cd0db6295c5b68bb30d2e198c5a68655142d11be36686db0cc60c5c36a86bb0e7a11e42a98205179613cc47185cd12da14942d587c108de2b544df8afc88df13cc22d846f0caa29fc5a184990d2e2842237c4f3141e11bc08f8a088e7b11e418b8bcb0daa1b340e986db16ea0c7418886bb17b20dbc3318b5d0caa26f44b78379142d11e618b855317961b543668a21075e288c53b84790e7a) (ReplayFast.packedGroup 6 0x4a44a386eb0b9e1b643fd84f70f8e1e947dd83d1166d1fee26489488f6704a423288f70ec71654398c08f1719189e27b87c70f4a3eec1e883d31faa246a30fc4af09861e2c31389188b2f132448a44658252118e36589a88897132427b419b83ca066a0a7c44b09f104a62ee85d708ca053c0948463167d04a6809814f02521b2c80d889c88cb053c094887f202621da175c1e5098e30420cdc2eb09f1053e2eb85970b96053c0cd84638a2a084c51942eb8f9202d439d846c8337165c0a7824917aa175c49985cb0a621b4c365894712960bac4a989490ec6079c0cd894d0c4e1adc25784d716c213e20cdc1e7106e20cc36985cf09860ef427c87cb0f8e1ecc3d28ac31f7610944a883d507ea0fe426d8743115e041423185ed08c9053e3fd814f05ce2f5448b85d714c6165c2e58427122a079c17386d30d96066c48c86270d6e12bc26b84f90e6224720cdc1e705ce130c1de84f90f8e1f243d2873b0f462b0c212891d07ea136c4548105016a108c163819a829f1fec5ea861f0b26165c2e586d30d96152435c86b7095e2554592814f09ae2ca25b0c73112a12ca64aa8b0992a6252c4a4895114ff079c60f87318f562b0a30fc5970d961b6430f8a7e829f254c4a68b2903ce13e43e58731029e04143024a7f97aa2554592802c8ff7175c5ea85970ff6172c28a8a7f0a9a28ca53fc5970d961b6430f85d717aa165c3fd85cb130a109c0f386d30d962c9c60f87c90e7629fc31386b90d6e0dd426b84dd131a22cc05a846c94ff2c9c5318515131228cc1de85591d52160448547fb8bae24ca2cbcbd50252175c49185970bae04a45ea89230426173c5ea81290bae248c2ca85dd12ae29fc4f089f503ce27dc60f87c70f4a3eec1e889cf0a2a1fea53fc5d71325248e4ab899305ce248a519cb6f0cdd1e9e55e87a7158519be3378b6093a3049c53f48158f9202d439d8bbc87cb031409583e48c5b26442adc60d1311109e4c782e7123d09fe2a7866082532f5413f889904fe2f5458485df0bba04a42eb85150b9e1ba4621888d1122223c264842709ed09fe58485970ab62f5458485df0bba04a42eb85150a2609fc4e5455b97aa2c242ef85dd0252175c28a85cf0dd2079c4e884c91886156c4e689df018a2054546455b97aa04a437481e713a213247d487c90fb21e8c58485df0bba175c28a851304fe13242de8515042628cc4e2862d0ab60eec21180b3058202d45af8ae511820e141514c4382522f5458485df0bba175c28a8513130609fe109827f0ff527460f386e917aa2c242ef85dd0252175c28a85cf130a27444e084fd084f03143e387a5084e20561e882130ff5127e1fb86710f9a127c40a4bdf87ee3782584c1290bae2c245ea8b3f90e20b9c4404b098bbe2f7c58443e587a618e41f24b098bbe177409485d717aa2c24593c92105ce2642584ca630b9e2c242c082e7130a16f47634b0994c61b9c0168f751216245c48f8915018a079c2648a8d07a20f4c556891a94c7244c17389828ff73b5c47180d90d872c9c337c2ab05863792094c12917aa196e5f089548a1329a41ef83e3001e01b45318b3d01bd127637485d8886719bc11185088523031c152412997aa04a42ca86e70bae146c28c85130db2251c109827d050a023406e8067048e0bf42eb86e10b9e21dc4a5893312a6252406281e709fa132454687c707a61e944a78ac3027e1fec4a8427f967e29a413f41298dce2f5447b887712a6252c1a581e71652251c0948581129e13f4811901916121f2c3e38939037e1b0c3cc88050f7a0fcc32d83d1129a0a44214843312a212d424e4c4184c235ba5edc4c903ce2f6a61fc0b506fa041461f4b5f9db62d7a267c4cf077a108a519c4c30b7a18345198375057e0ab457288e31a6d136e26d8f58987f16f426a874183361d043514c1f8dd613f2608cf8309f11d563aa84f8980b0bec79b4be18b262f7a30fc61f0cc12f7e3118b0e97bb0e2c79d4bdb9fd228ca5eccd39055e31ba225c75508951c5e02d90650e2e02025ebcbd718c20aac63c4bd785820abc6964bd58d96406a1f2cfc5084d054615f82c518d104a6094848907ca05425e1c3d115591226094848897830bec4744bbf824e0cca5dec1e506ee3c9a244c3d30c6612225a7cc43169d1de60f3877897770dcc4a14b5b99aa2d6a5dcc3ef07da3562589c05b162642d25d9c0ed02812ec61b281de8cb318d41a4865881f303e40ef4bad87a63ad2286ce4b1962329c2078caa81df00c428683ed00b603ba5d5c13f06812e965f28c7f07da321a5d1c03f0e35290e521874897433aac1f48eb49577338c66483e9199d196e306865a837b00fc0de47e7806200fc60a47658ace1f9a3a5c7650e963b4a149cec719b6107475441bda0962aea0ddcc49033b3aac1f58eb48337066c0dd819c82a71b4c3658292829f054c0de814e973f01cc53b4b9d82f63b7a5cbc54d1dad2e3e5c78cb1055e370a5c9ccb3059239ba5c7c2c9056231e25c6c21305092e2e037824496ff335460c4b7d870a03025bbcb630562370460883ef1b6d2d8e7368c3307de394a5afcb5f16c52d0e5be8d6095a32ddc56883e916862df61648c6496f7036476b4b7798ce2dd61648d6696df238c76b4b6d87da319a5b5c18306e52da60398242810b38e40424b6597fe09546934b619ae20ac46994b2796c2))) (q (q (ReplayFast.packedGroup 6 0x29ea081c4cd0dd6040c16487cc9077133478a8ace829b1bac0a644fb8562321a0cac5af054505360f384c709f604147bb814d058a1f240df873b032920762de8bac90332b441608aba9007183461f47fb8ff60b1c1568dc28ff736d41588e468f57397479a47619d96354a398cf5f13b118e61c286388d3b0c2c14244fb829a06fc27d463986062bea30fc4d91039181e36986d9134226944cc84390606181a27dc1051f09123e1a4863888c7307c3198ab088670bfc62643d7907a20ec29741238d96406c2ea80e30ba6123c09186cb0db2185c2ef866282570f4c34e84fc8247118c09581230bae038c30f83d70bbe023c0f786d909f6173c21989468d3b1eac7dd43d78baa1b641eb81350e62124c7bd8677803a0f8a30fc5d508c6048c2eb86d9128e1a7433b861f01163d84408469d8256048c07186d907ae1cc441a8f7a8cef175c2e784328c3f048c099812b03de046c0ac44fb82663eb40ac83110509121e0478b4c886724cc4a5894f07ca24e2197c6af0b9904ae231895508c6254c0918463129a175c071812a821f043c0ac42db83fe07f413d412b8baa174c36c8835107214bc30f893908660d1c47b812b100622ba095c6d9106a17542e988390a5e187c49c86351266252c062839b0dd613ac2e784c71eee1f1c3a382db12ae1b144a181690cee20644a8812b16de253a16dc6350dd6173c275893307363ddc3e387470ec21f2c3dc84c70da6183434e867112862544181818306e60a1c15280af05b612b41978429087e121c4a744338db220d42ea85d3107214bc30f89390c6a24cc1cd894b0dd613ac36986cb0b9e13ec5dd89430ff6255c1c8861b1f261aec4a884af086625223fdc60d0ff513ee36c88350baa174c41c852f0c3e24e431a893307361bac27585cf115e07947bb84fb0f961f1c4ab84650e8e1b144a789430cee25445b7c43f1e61118e2318122961309846054803822e11ea3fdc6e71266250c49c839b0ce618d440146c5870e0cca219c4f1157a19dc362436d929625241fb89508667174c369830306d9059e31a812707361b9c0f187750e121d1c816833302ce10ca091cbd510ee2f544aa8bd512a62f5409187fb0baa174c2eb80e30d962c225b0c5dd101d2c261c88933106a20e4297861b1f262c223fdc12317aa038c3fd865b0dd6079c4578b6f17861f2c4a484cb1f511fee2eb80e30db22a4437586d30db224cc41c88af1ef6186c17f860708521fec4a68f770f963cdc3dc9035129d1fee21c8b0882472f544a98bd501c61b4c0f381230ff614444ab8c4316522d823fdc12317aa038c62586eb03ce255c5e187fb17c1312e0918bd51896255c3698b2903ce038c5b0c6eb09d6173c41a88390ff6250c7bd8fa905fe1f1c21a8b60989b0cfc19e813b0485312e0918bd512ae038c621c6eb03ce1b4c36c8835107222bc7bd84cd05fe18747d484350c0e1f2c4a784290f7240d2091cbd50246196c4ab81e709f52eee0bb8385171913ee4a689270c6a24e2091cbd50dd6079c27580e30da6173c36c812316522a4441c8957129a250c7bd84c505fe13ec79b87c716c32d844a7412397aa1bac0f384eb0bae038c36985cf0db22a444998839129a252c457839b1ef603147bb82ff0c4e1f1c19e8123039a1d8410b870905b605a41438bba86db2e341b68c1182fe0a925f0c7cb1f5118e60f38c1f1ef218e25e1c777106a20e449c8f7b024e1194199894f05da10d25b7c94d16de24e231cc6eb0c712e362e986d306de0dc41018303054a00947bd4b6f824e05325b0c633072d2cde31086648c331b4c36584dd0c321ada594c177070a0bec1b74a9183fe080c19e480f8da61b2c548469d872e19cc1bd880f0d391b163df86c4964b0c2c35c4aef82ca12b255bc60908fd2a26181836e82973e9c0a5487f9d122bbc73d4833802e0094060481d88722a2240ac17711d1119640284650c12409221ac6d30db210d430e86068f670c2c19e477985fe0cf23b1c6cb0db2185c331448f906a20e4297413d8922123c09e83e28e630ee41da848e8cb714444aa46398ef2408c7f68b068c5b068c060462785fe0cfa020c0410121119631c812b0da61b643dc877708c9187e17f8fac860f0c1c1b7414d83ce04140a68f768c0b2f0c4a745979aca0fac6af444b840207fc40e425784ae098c2254465890e3fdc21482ed0c0d112e1258d9287af10d47984197956e09ac3e941438c5a264a094c98905ce2462071c5df01c6119409481970e62050a0cbc0e308ca254a0a1c5d7084d038e07184650bae050c0cb824917c22c9a0cbc1290ec611940718be11241050e07184650cb504b6374844a81c71bac23285d70da61b2c071812d05ce26142ee8143132618a40a986b7070e0e44257897d1166205427b4143825a17742eb80e305ce11944c18581130a144c2de85df049239b4129826b1b2e3d84625412d82521d8c2eb80e30252119409686eb14c624540a189230b96054c30f8387072213dc48788151151050e48b86eb0b9e1b642cb8626825b1d8c48540e38f66175c2328129128e160437584eb02861b4c36585cf1266252c41988370736031443f89570b9618a40a986050d6e0dd41c381e5095e250c27e8a8d02d21f2c3e387c907ae0f4c38488050f4a1cec21281970332038c04b80350e0204b41a38b0690ff11944a585d71266) (ReplayFast.packedGroup 6 0x416375889110d2223444a81e50255040e08281030246175c0718bdd1776218442f89b91ef618e44fb83790ce627cc0f38730820b040c09185d701c61b2c80d88cf10c2217c0f18f7b020a1b144f989d9137202d426587551779041609181430d96406c08189f701c6217c4308f7b13be233c08289f3139a078c2e786e90e7e04ac4dc89eb060610d2082c1030bae038c365901b119e218442f89e7020a3dec0a686c513723dbc0b482eb13e5053608181230d96406c4f388cf13ee134c2ee84e913b216f476141038da61b2c081814d033613743158a848337048c081814d071e174c2eb80e3078e10fc2ee8a33101e13c40fe861b1ef6213442983bd10910536081814d17aa048c0a182e70bae1b4c36585dd0c561adc35c84af09ae0dd40db88a9084e24540cd891c836f048c5ea8103029a038c36585dd0da618ac35b84af09ae1ae41ba81fb0bae10fc2ef8333036e08445c78eef01b22dda0fdc8c1139627040cd89c8836f1b4c36585dd0206053431586b901c6175c21f86b706660c5c18581fd06ea135c25785df17aa048c1a481b7029207ec1398b5d0caa311a0fdc6d9067a11944d3899f033626920a6cbd50baa048c0a182e70bae038c36c81fb105a04a4454882f1ef6109c0a684330fa107ee5ea81030ba6048c2eb80e30bba177c1e38a33042207ec21f81b709e20a4c30380d90182041400c89c514ee2d3a21fc5d305460a941c380ab17190a4e07183c7024606dc21f84f10c0e04144e989c5016a0a4c1f78bec8c0f230c46383bd118113c66e982b11d5510fe0fe812301c61b641398b8f069211940828853087e2682232c6d9104e22e421fc7791ef510e61c382a283f707f418e83110242009c0798a7a836f34841588cf482cf01240608021024104f61588d188207050c07186d3020604f45ea816710ca218c4f088d11ef6187c4fa89f114fe276a0b3cbd5027a040c091814305ce0e6c2eb80e303f62eec0b384f1034a109c48784651229069608f80e3034a06dc404833303fa3dec30e84828667177421f41a58bba038c08f85d30872084418c8eef0905059e2eb80e30246050c1cd82e7020604f45ea81fb177606542e984d90b9a10140b3890f05120cca0b3c12302862f5409e80e30736040c0fd85d7177613c42e985cd032a07ac37386e10dbe173c0d28e5d1e6a02fc06981a3017a077c21f81fd0272059c1bc82891b9513c642e8847109a11960f383791d7106962e9813d01c6048c0a1839b02062f540fd84d9080a17342eb8bbb032a047c0f581ad034a2d7c0fe821106323bbc7b8847f1ef610f481f80b11dbe037a21fc5d30873175c519812285ff202424041fb8dce20944138f7b119a079c0fd82ff0f8e307a17fc827104a3dec30e88c509e2173c1cb8747117e19c418187cd119507ee3198635119222e417f8434827b2f540a180e303f621944318f7b139e27842ea85cf0db227d437581e7025627b460f813d0f8e10fc3d289f11586276a199c917123a20f448a41fb824607ec1bc82c7055a0dd408185d30bae038c1998bbb032a17346f24333904a209c45f83331ef507ee09181430206174c2eb80e308ca17340fd8bbb032a10e414486731bca378c2de869313ae2b344e941fb8dce231c46681fb1185119609181430ba6175c07185cd09d22eec0ca84390512372c6f281ad0592320a21cc6e7135e26dc4d981fb8b7a18345ed4167936e26c44d689b503ce04aa081c1e3030e174c09180e30da62f542e68465020627d442d885d13ae1b9c26a8f7b016a16f440b89b702ce10e40c184ad0b8e1c441b8837306162d7a0b3c9d713ba13944f784051621040e23280e30246175c5ea874103c6040c432886313b63dec05a84cb0336307c4f887c908721cec30e8a7b177a0c0c4dd41038dd6119407181230bae050c5ea874103c61cfc2668fa90f961f243dc87d90206186436981fb0c4e3dec0f186eb099a3ea43e587b90f8e13ac226861d02ce181a30cc6d30c32189e1dc83b710b22c14423461986921b4c0fd844d1ef61874303c6270c0e04fc17f8a7b085210e481a89e888cb2f54091846513ea279430c89d688cb061c27485d301c6173409185d717aa1d042ef8a3305ae132c26689da85af3a3c76083191cc6195476241fb8402080c42b8b6b1089059e2f488050eee173c31a8b07177e40b423286570a6a07ec17682d702ce10d442a4627889a1b6430e86270c0d1d062e985d506ea0ddc1be886510c626ec199852e8c331b9c401414397aa175c4c881430bae186231cc61b16c1186631c88b3131e038c420883f1ef626143a089890bba18623a0c1e7183e1f1c3de80e30986210441f8f7b130e1b2c5dd83910c3625f47c98abd131918e609180e3130a263c05a8841107e3dec0f184cb183e1f2439d86c5177a25f20a1c5d71322175c4c985d7131e1d042eb812301c6050c0f3812301c61b4c41f8841130e26144598f7b099216f430f8c1f131a1f241fb8ad50f460b1421041438da620fc4208143131222cc7bd877f0c7225f23bfc67306f22b323a0c5d7131e175c4c986eb03c6048c07186d306fa13347d487c90f461f64081898d107e21044c28f7b0b7a02d4210874110760fd421c8aee8e7f13347e489430efe0b2439f8bbc92870df47e48ee120891d064c98143131204142698740907b16f45ef47cd8872)) (q (ReplayFast.packedGroup 6 0x10fc79180d520aa0f2408d861e887f17744ce81ef0d96030c043843f0206404c0d28a770a42205c4c946cb8da61b2c36c8fad026640740ae83150d71267621f90130186069436c899d008e024403388110fa200b482a499d834a267421f81030bba404c7178df91c26325c20e898e933b03640614347922a27641a3899e9327244c4e68347133915ce2b985d71ec118a618f86b10649187e28b862906520c941c3861e8a4310fc290498f922a27641a5888e931b3a9c66c84111d6d052e0f3814a927b01147a44935927a086449a401d802a007404848d180d229da128cd451c5a09446c148cb8aa24152448c0671121184e25f84cb14310f5e1eb8d0708b634021ebc45f08ba386a061c1a50db20f5c2ee85df0b7e404c2328b5301860d043e88521820637e2061c6d90b7e175c2ea81ff173e262c2908153189a184c468830d0206204c06145098a12232a488c16b02d224424c5c5730481262600883fa92fb30846fe825d1af5250e29c83ed1253016c1e648d18da61b2c1898b248a13142469982bd18d1232e6f28cdd056a35c2464c46516a5231e5f483ef194d23166fe8df307de308245fccbb1aaa0ad46e5488385aa220a44acee51f01221e1a3893884cb09946034267912a099c6018bf304b62fe2133c88704ce09346064887910e30c244ac89504e209641328d28912b2254692825d1aa12256134824f1b1522462b98242910f094460448859252150c2a28e1a910709745754585849e1612435cda3056e38ba42fce131c6211846814855984e099c5fb452b802614aa419c5ed0c210f5e2ef83d6901f30a45fb82b7181d1fae15b87e28e8330946c1824f1a89186e70e8e1307d630921ebc5dd202606941eb85d70246038c7f0874114c61fb436143d78bba06943a088130fd6175c7f085d50ba618a430d87ed07ae1ef41c888330ef2184a3f5c5dd034a404c3a085d71026203c2ea901104861fac48947418e8229dc1c890109027387461283ed1c591fae6128e2d04ba360a0a7c1e5029d1da66d38e0b056635223aacc2f1a9e093c6c44741876a29dc00e81528c2718a430941538da61b2c35c81530c27186c7bd45bf8c42184a2c2c0590799142615b8edc887f1b2c36c8b36886733a40a48d4e879b00c452740858ed200cc04243c798ca0fac6334333863e1acc19241a58bbe0ccc2ee85d5034a29a42eb87410206174c12483c70c52186c31583cd087e205c7178da3192e0af41eb43c78d1a1b4c36586b9070e06547178da31c5a325c70e85330b420af42af85bf0fd63bec3aa8584866703640d2c5d70e82040c2ea85d30bba142423285df034a0ccc314861b0c561acc21f83c71c1230947178e131c5a3b3c1f783d68667092436986cb0db21ae434e8283050a0cfc5cf84a30426084400c8eef066610ca284c5d70e82040c2e985dd0d1a1c447f085df034a142482086b31c1230947178e211b46384c71682bb0b3e103c01983ef1025142606d85df0ba61c443a081030baa177412486d30d961ae428482850426084477784328e8316643a04433984a384c70e83eb086520f670c8e1f07d630a240bce1d1c260fa471640c3984a38747188d451bf2340c02d80c2886738bc6128e1d1c62384c710805b0a7610ca3dec8170f7906960d282849077103c4e0482f9a92369c15b8e369043350415b8d9e903b23044a383771359205e7668da90566352a401cd9b057a38323e6c2b91d9e36a23decd9b1c1a0adc69e41a58da61b2c0d2465b8cb621da31ac1e50c691e2e25b8a048f0307f410880288eff0e1c1b8444581f611123bcc015004603020dec54503791dde7158e131c421fdc71447559bf21d1e71686551c611d0636586d90c42198a39fcf7f18223d2a30fc61f06110d6e40f878106b510ee0be843a8e6307340ea80b11dc908b6030822c8dc3186c19346c590121372231c6eb08c50dfe34c837e8caf31d416a8c828c731c7c05c463582d2053a316c6e713e9189e72b8e6507d2393230fc6e10dbe03d407c461d9cda32bc20e8e5087e705fc5ce4115822a0fca21dc4ad095610ec274461980b601646c7460783ca079c43445cf94820bf22d6cd9505aa3792278cde305aa364226ece911cea0fbc61c44d38ae20f7a232c1c5163d10d6064813b00e910ce2078afc866716b4204409f8142027c0ef430399be0abc6f3406d80da0f8a0a6c0a10c59040e0a6810301c60ccc10a804503de038c10a87ed009e0b5e7df80de852702ac0ef41fb85ce262a0dbc4570cf5043e772810f0051069635b83190d79066e1858372829b040c243808f03de17542eb85df050a0a0c1088247003204c40ac814d01923ec20a6c6e10dbe034c0ef8105833e0302081c5d702060414365812320362cfa082c1230bae040c5ea889b0ba6038c44c888d0bba177c08283c71466066c27882a3087e2eec0a6419b911e0ef4449414d90d613a476182c705ad04162ee8bd50206175c44c80e3112204145dd819b029a18ac407419b820a05e426c84a70349053644e888f112e222c0a1c4c9025a3f9455e41058bba2f5408185d71132226c3758891020a18ac3c584af09ae13dc44087c70f4a223c5618896820b17740918bd50206175c44c889b111a22442ea85cf02860f7c08288871106207444241438dd6220409180e31046208444e88691ef61cfc21a83031115) (ReplayFast.packedGroup 6 0x2f140c7845d116a22ec54d82211dc500360058bd107460e7c8478ba7000e41bc5388099152e00342078a2503ae076c1ca81c903a2061c4f4832d02da01741678319157d017619680e7012e00e4207859f0a7a0eac0fb80bb0e321c7439081631e161d0c37c81890ef61fc4179840105de19d42f8805f00ba086c083873702de17440a3834d038100361d1839f211e026454b80e720de29c45d3840f000e159c5cc800d044e08940b6400d87460e7c8478ba7012e00e4207859f0a7a0eac00381f7001a1e4c3d083c5142e10042268bb5092e26dc151416d87420e8c4bc40eb873e0e741c9409980160c6c5e8400b873e0e8c0758abf007e002c578908f20de2e9c538840f012e3ce416786390ea1002e0758abf007e026422a8bb5000a2ccc29e80070b420adc10787491e12058c0b683bf0016294414b416d800e075c0ed81c903a203ce19689e881d7026422a8bb5000a2ccc2308a97000e075c0ed81c903a20c5c5b880eb14e241bc578835313d20cb41ac40eb8132118454b8455176a0c5c5b88695000a2ccc29e841d05a203ac5d3909115e2171477a8ac481d702642308a97062e2dc41688039083a1a5404b87370c721fba04cc53d07560e7c1d1809915e2423c5d3859f081e41bc53880390fe6025c3c487930f1e3c2c39487d708020bbc0758a970f5a167c00381f7144a0e540798b33000a2ed42f680e9085e20cc24d83ad0e86183c08486330c161a442b187ba81e7058c0fb85ef01ce1d0c37c8227077d03ae3a9800703ee28941ca8f39157e0c4459985ef0e86159c2b085650ac62e645e48b03148e016400680eb02da183c30886e70d1e1a4c3cd87d4813314f400381d70dba02640798491176a088c20e8a7101b2291c58a805904aa293444183eb1792296c5cc40998b4214f45128007072a2a5c0f1841d0fe61fac04c8abf175a2cca0f1ca970b4214f41dd83ab144a001c1ca8a71031601fc0258b330bde039c04c8125081e10642358ba7176a078c3918437030e3c620f1c1f702c61eb43a182f705f21df482e85670aca0d5c7d587b71f65026607385ef007a0eac0fb87890f261e3c0b187430e5202643eb83bf05f2158c21b81090c1e18440b4835703c62d22235c40f08322e9c5e280a50942101a079c0f30ab61074207841914e22e9c5e284a108d641dc29284488ab71fac55f853d0ab6001a111c7eb157e14f400382230ab71e341e28b1505aa3c1c78487e90ab51e363c68f5d0ab7168458a82b11de60c5c5b842238fd62afc5d68b3301d610a42f785a10c1214f41dd83ab000e07dc1d1839d152e11fc09287890f1e058c3a187d705ee183c41982230ab52eb62d0853d07760eac00381f70622001403f8a97176a00e404a87f301d217b43c486f91e121d0c1128ab49757115422d8bb509422f125cec51f0a2e166a5c7c4f51fa52e362ff830896ef11cc2aa83ce96df0e445b5c1eb03652da602d8255137b159c04089bd200128b60038a2d04aa2a8a5b0c1cd06dd2d762078f0495131a0c5444b598d521b8a5aac3ef14990a4e15080a70525093e126824f184109961328d7a969f18843334b37909a212c0144b2599c619546734b1f9766077a588c5290a361732306c349134218344d54b07870a0a82582c53d0a6e15047644afd955a0f241ec41378b321ff207cc3a1026e03e457dc641067d2bbe7bd85e6869b1b9c1a64837800e07dc1d1839d106e24cc575c2210df12b3e6908eab08ae3af21f2c5d107c92af63108ace8b8b16842e24a3f80a62af2115c2d5045526fe2a189bf1065141e0518049147d140636f86cd13ea179a115c0950a0e140427f822b052d141e7698a430e92141c78482969487290c76947bf8dee179a3dbc7bf0f6d2b560f28f4282fb06040be40a981521022568c31306dd225e44b8349134905f60be8028959f1bb4332468583063ee2340c6810d0a14ba566c54308a21a5c41946438ad6190c29745f3809217ca532c2b714c92af62ac8eee8be7069c78c42f78be60bda17ac44f0fc5081e0438b528107158402c878901063bac8004003849a0cb410380030e92142c17a4abb874219043714ab181963c5c527c073149d2a162c9858f0a5d29fe5ec82c10556322a53dcc4f048d165e6618ccd07d2336a12bc2571772165a527c57907c5095e6018bfb07d22ff2128c25704a129061b18ffe93db175c78b89ed05c128ce28e85150b3527be2a19058819b006406682451e2d18062e389ef081117f630085fd0dc5286622d846119d527d62a88eee93e30fec2e389ef819a0b8a4f6c0cd054d26262a889891ddd17de2b782448beb17dc2fa86e293d32d645aa81de93c318f431d852e8c2b1bcc7cc863b0c2a198a330c63f0cc11bd637a901a93bb07ac57486b5036126ee0d880b30315124e31f8492936f1474292844900360f8a4dacc251c5a0fbc70944d387be134c4d9c5750dc520c65ad8830819f412401480cf00ce0b9233bc5230ced0f5e1eb8e151c6a118468249b18b6210124d7c6d3133b1b1c2f3497f8b22165439241f583ea093c02c9083040d14ce02d853304de157c3bfc3ed13011b2e1a78ae909d118b670b8c9b08223892178c03505e1187e375862c8a4319fc3bf44db8ba23eea21fc67d09b50f663258baa879315e45b443ad875a0f620d2c6e712fd030e2ef85dd018606944ce81ef0d96))))) (q (q (q (ReplayFast.packedGroup 6 0x22e2029c6d706ea1b3c35c8a6b0bd62bc201bc037073e0e841ce899906f224e201bc3a1073a26aa006c0fd062a06ba004c003170e003455f8559006e13bc00381c903a2075c0ed800d157e00dc4f4832d0d9e0c745e8800916e21b5c1d0839d178a1aec34b89aa806f00245b8800703ee1b5c1cf86cf039207441d083a3152e039c0298bc50366064402e8af1211e41ac8378ba7179a1af453883af012e0b4434c8035006e22f445b8aeb0e310176003839f07460172029ca9701ce000c5c3800d157e15640048b71000e014c83780fd17e22bc45e8844d08ce0d4c2f78bb505f21dc43b687b10eba1df402f8497179a41e45d386fd1629014e00482ed00a60c8a02ecb1506a60b544584053952e00245b88a71031a07240e881af00062e1c0068abf00a6001c0eb81db074211cc4f48f9b065a2f3416888aa806f025c0c98415017500360048b7100062e1c1cf83a300160034578906b211e0a8c83782a1179a2e9c2ce8a71002214fc20b80370f861c2c34a8bc516ee2f42006c00916e2002c003839f07460d4c528893080170b341598099179900260018b87000e075c0ed81c903a2002455f800d063627a4196800b179a017416782b7147229c2005c009157e001c0e481d103ae076c00689e9065a0c6c0018b8700ba41ac0058af080bb1b74367866507420e7449f865b20fa046c829400d80062e1c02e8bcd001a0ebc4c48ba6801b00345388009157e01745e6906b15e20ad404a8003170e154454b80e70076001c0fa908c80bb00345388009157e0e7c1d182cf00fe2bc4150801100b901fe0048abf001a29c40038a510f8900360018b87009a0024006805d85da000c5c381d703b607240e883a1073a27a40ae83250cb6155431283ce801b41bc5788009157e002e1558b148013000c5c381d703b61b3c0e481d107421b741ce8319062e27a40ae86650cb60024538906f15e2002c37d8bcc80170ac458a400980fe2bc48358bcd05922c52001c1d703b61b3c0e481d107421b741ce800b179a000c8358af10012003402e831913d20574332865b00ff0abc58a405d80ba2ccc0068a97001202cc0058bcd20d62bc41cf81c903a22dc40d782b9031a0d4c456405d801a2a5c00480b300162f34001906b15e20eec0eb81db0d9e07240e883a10dba0e74189800506162f4423f8d1b13d205743328b71035e279c15c818d0a2221a2006c00b179a000c8358af1062e0032004c00b179a41ac5788009001b17ac5b84009877601fc599800300162f34538906b15e2001c0eb81db0392074418c8317051e2f4454b848313d21184196897a80072afc0058bcd000600fc004800d16660c6c54b80e720d62bc400381d703b607240e88b1504960b54079821e8007002455f800d166600fc2a2800b179a0e7c1d18b7100060b2c02e820f0ea21c7c04982cb041e1d240b18f09012a0d4c14c821d1e56142c5da8ba705f217e423484a101c21122001cabf001a2ccc5b8800b179a00fc00381d703b607240e883a314e2401c57883530566000c4f4405d978a2afc004803f0a8a1b5c0e882cb0836083c17a8ab90ea22ed454b871f08e2201c255909115e1002655f8bd10012017204cd06b15e1024e578908f0b560aa45d38093082202e2004c00d16662f4401f854500162f3400381d703b607240e8906b15e20ad4107874902c627a4196824d077e2c54004822a80bb2afc01f854500162f341dd8a71031601745b8828f0be62f145d3828b08b6103439c405d80162f341d1900715e2003459985ef007e1514159878706a61d243a7821d1e121f5c5da8f2b174e16a483c9077175642c45e2400d800a2ed40068bd10bda11541dd807f007e002c5e6805d061a2dc416589ef0bc241f202ec00d077601fc0058bcd03ae076c36781c903a20e8436e839d20d62bc44f4815d0cca0ad432d400d800a2ed41dd807f0a8a182418a8a970e6a115c18783ff16e1002e1dd800b17a200345998313000a01fc18a8abf176a107454b82cf08ae1f8a006c00b17a20034578805d0ebe1dac04c80eb157d041e16a8ac881d70c645b88353000e075c0ed81c903a20c7454b89e901ce0cb4179409980ba3c243a4800d14ca2bc202ec00d15e2002c5e8805d157e017c18c8b7080bf168400382bb06a6298202ec05d01660034578853d0776081401f82b70316083c3a7878300be061c0d381a916e22f141a9837e80bf003457882b70a7a00fc107874d1eba017405983bb040a062c024800b17a2017c39b8f19174d017e15b831b16e20d4c34c821d1e562f145da8ba7094211c202ec00d15e229c402e8abf057a10742d0853d1e423ce202eca71007210740068af100162f4402e831916e2063418e8a9680bb0af400390690e323c245288ab4801b002c5e8853d073e07240e883a3211e2e9c207800d16e2026402e906f14e2017c0d74099807241bc538405d801a2dc41d1839f211e2e9c207800b17a214f402e906f14e2017e02f831d157d017e04b82d10b3e3ce43e187490ea23c2c38f84010176125c1bd8471043a2ed202ec00d16e20e8c1cf908f174e2a5c073906f081e167c53882d1012e063405d87190e3a1c8478581890fe2100408587371596125c226868d09ce2f12006c3a3073e423c5d3840f00162f4429e83ab000e07dc1d0906f14e200e404b8099152e039c00680eb0d66) (q (ReplayFast.packedGroup 6 0x884107901710ca209c113837d1071089e1078221202e209c42e81e51e5a0a1c4328027003e009400b83b707720d6c423868510b220e43388f5f166d088680b80250a4e0edc1dc822110b21a141538f2c8443083c413885d03ca088442884b709f21f243d185b9109a20e41fb80b5084108861db884d004a005c10780c1104e20e405a885d0996079429383b91f1e3cb43778fa309f20a9c3e486850e762164236805f04ea3a92107d01710a2032c28c80250a4e0edc1dc8839044e088443285d71e5a0034153884d0b9a3a9442e86850b7a083c26486e910b20dd424f42218196088411380250a4e3cb459482a6844f405c41c88510a32009429383b3076a0edc1dc82271f1e3cb429682a7109a1a1442c83f7045621942e685bd041e3ac4751884904e60fac622422ba02e032c42683b9076e00942938f2d054e1a1442c885107ee05dc11381eb0766088440a88490456178412a80d9203e214c1de8ea084ab0ecc1da8b5a84573e3c29686ef202e175c42e821710863e8c82386b90afa09dc43083151002057c411420f9072009429383b7077209541078d571d120aac1158dce841f0edc1dc82bf06f235ac107884684ab20e40128527076e0ee43de8e2704570a9c107c685041e2162113c0250a4e3cb41c282a6844b061c27242238dd613da110c0250a4e1b4c33f82a705c5087e1db83b90ead08767468e97089e39e210dc37b2089083e013801f004a005c1fb8b36841b211c338868510b1082e0bc84a684130bec57d41f58a26147c2c78aee83db05cc08881b2838307b41c581b2832305446aa4041949e3e3c02041898d561a9c37141478a9e063a094c6f7135104562fe844880d30bec1a14041832201a408a8091008a2d2c0208b03028e0f4408181f5041207040f381290bce1b941f184fd0a3a1f1c15287a516be23c426d88fc825308240fa8069022a02440228b4b0082051c80281290742001c3e88bd716822b7a094c115028e08240fa810300d2024402380430f2e01dc1e883e30aea178c371812903122a9a104c14702060e7410582090aea29a2105c14702062c0c3df42098f2e082c2e1820884171e5c37b81da841317343788b591dfd064603481150122011458183c904a2051c0818069022a02440228b4b00821e5c1f1851d0aea0a940c889050dee3bdc1ce8b5f0dc608163548aa683eb01a408a8091008a2c0c0fa41f1862e05720f1c16909960ddc05a8ad4822b2c0c0a3879700d201dc1e883b511a203542e1867712e20f8c09a857503e2045448f890b1242244c48b89150dd6136c3d487a50f321f1c0f184f7123212cc801891c83e3147c1ce86f71f3e1b8c0f886a915dd045608a8a63128d045603483e30a3a25c409a86770b86415406c80d511a2022c0f78b03028e0f2403b83d1076a042c2f386e50d9e1bbc78185831fae101427287f513ae276446181e5022907c609a808b03de1b8c78185831e3a07c410541158b0204520fbc4cd03ca35320fac3c904a1051e0348b03028e1ff20f8cf030dc605fc78e41298322070448a81e70252130c27c87cb0f32078c53188f883c70ef41f84129825223fa0edc5a50b4e1b8a0e0cb3f10dd06660938349204d064e06285d1151906462138904813302640f886c90dfd063e2ed852f0b560b8a0c6c3371761062635286a7090505be2d285ab1e9905b66aa82c1197505ae18c8b22828f15d431f83e6828b0c6433341239f421842085c93d04a103f627484e5094211fa075c5ab01d503ce54a80c081df405c44940eb944e0a8c05382e48177097c05cc5450f8102660f8901d0749025e06582e4812b16ac3da409382662e2a03fc3751e6a202c3e6405f86ea017c15f8ae480bf1f6c6a582cb1939014e09185e68077155c10a40378b26278201ac00f002242241f1400d845e0b92005c6411f0d00260b4837b0331001613480ee8007001c0eb81db039207440048b33000a2ed40018bc5001a2dc401a8a9706220c5455f89e917a2093456685430ffe1d4c0058208806b00345b88003178a00245998005176a1b5c36781c903a204040c88453036600d455f831317a21aec23e85c0806b00245998005176a000c5e28453001a2dc40c880e9000e075c0ed81c903a200ec08581890e9e27a4126800b208500360e880091666001436b800309522f140e486cf176a001c0eb81db07421b741ce830b061e0c3455f8bd1152e11f44f486650a8600ec22880e9049a26fc83187450d1a1304266860d143d000e0048b33000a2ed4512800703ae076c0e481d107420e8c1ce803717a217b40018b7106160c3455f8a9713d2150c01d845901d2093438d89bf20c61d143a78145028e08343eb84310c1e19c40b586530ca20d244bb82d91629000e01b80091666000c5c381d703b61b3c0e481d107421b741ce800d006a2f34029906f13d219940ae8af10576196a01ac00d00061bec5c3400d801a00dc5e88009166600145da8003170e29c402f8bcd153e2a5c07480350ee61c8c8358af10572025441b405f806e2f440048b33000a2ed40018b8705e22a5c029d0b30a2e13ba01bc0091666000c5c3839f074217ec184801316ed00361ba80091666000c5c381c903a20e841ce803701fa0c540068a7100ba2a5a01bc03706ea000c5c386d70d9e07240e883a1073a1ae454f8a9700a629c40d7805d831a) (ReplayFast.packedGroup 6 0x1e2a083c8df0962236a002c00509e6125c04ec405175100162798497080a104c20680050bc2107c77c8b90800b103420a8497095e1b7c36685e717962a0c53380d9147a001455985a308de154c0258b0b04de0ebc0e985cd2026041c573852103f202745b7802f09ea40441f08b8100b60fb4040881d0e1e2d9c37c830b01ce2caa083c09501460e2406040059616036451e826f08ea14e4018800515ce401c5588b8100b61dfa002c03105561c340028749020e287225cc539214106ce1c881b2892f125c2d48ba9082a29cc24b8a830971041e77581068973103424b85e1179607742d58eaf0a3a149429483c50b3a2b9c58581f9081a0ebc23a84f507be2e0406c8a3d07da09bc25c82d500ae2e5429a90b50fba1d0c2f685ef170a2a2c59544b9932a13244cb44978d9a12e420f8497097a2ebc2068b90897b10642098b82892f145429485251df2125a20fc41f14fa10545d7441f883e104c53644b989e61f7c5e7841f14e50d6e279835b11ce238425c88ee86b713cc25e835b140d144622485f90cf21aea12dc8eb04b5142e18c8ad089fb188c30b839c8247405c3e8403f8a8a00fc22a812289f316645a744f783a207244dd44ef80e22962273c6f10c560e3435d44db87023bda057c0af0b6a0a921c4c17707122daa26cc1e91ed606ba218c0e90861135e291851b0b351356024810489a322e443488cd091e233a082c0a10209133e58785e6898715bc0ff85490cbe3c6c2fa85b30739129e2c684ff0b15063e2b889b2801300240c741478012051a0fac00903e912860048ffa806f002401b449f80121a0224dc0090c85125e0048aee82fb00240be40cf8012033a249c0091fb112460048fd688f700244bf447180121852236c00913c111ae0048a8488d3002444a41538012054a233c0090e61114e004878087e700241f9443f80123f6a217c0090b9d043e004810e884300242c14417801211ea200c009207905d6004817487ef002481f42fd80120bf2086c00902190fc6004857e87a300242ed43cf80122b621e2c0091f310efe0048f7a8773002440d43b7801239a21dac0090f390ece0048724875b002477343ab80123b9209cc00902710e960048ede80530024014439d801214ba1cac2c1058633221c7c7d10569096e0038ac704b62aaa041c25901050e2e51b8a2c801b175c00642078262081a1bdc82d06ad0dde0518a40834b079c0d2436b87da1c5a1adc4d10c250a261348942843f0a2410f8b1103fa080412a428984060e2c41a421f8722080e14482030402087c7bf80230a520e3c204843f108a0d5c425885b109e083442b435998ee0acc62f4289843e0d6c1ac82030402087c7bf83570512404c422435b9dfe20d21acc21f1dfe20d41018201043e3dfc1bd820103fa0d641bb8d2f06d61de41ad436b84020d641bb8d9a86b33bdc412421f86ae0e541ac8289043e0804588836b1b9d0d661ac837b9dee21121b5c20103fa0e5410f8357051234bc16185b90f790d661ac820304020dac0bb877886b3087c1ac8394843f0e741ca8ef7040608041be837b043e20921cecef710c5089e10181ff044d0e5677b883486ff04d4249437b906a218c1bc884486af112c1ab435983fa08041ac835b18c60abc697435b85560b0463d435983fa08048044357a02e20fa1a9c20303fa046c192434d8d461afc350434387d600cc02c832d13790cde2b782771ead0c3e1b7836b0b66238a17cc5dd0bc617d217bca0311ae13044ff42f588ba115c73042f3902e266c1338924851b00243418687150909fe13f85cc84cb15041e1424f849e099200fc01f051a08aa178c3d31a390bbe46c8e891cf6103474c42d98186179a15bc1e716410ad65eb82988553366469d82b71bfd0a666cc8d3b056a323214bc08f1f0104ae2e8812a851f0e147fc4009a02e0022145c54515350a1e1298d4484ab19bc4358d4484a7094c64182c11b45094e15582b5192d08b6116825f04a6349a116cd45049a360a115c5451745089e320833c8443150429d8eaa843f05dc1b5420f914a083c75084171985086e4c6821b1d421054661420f881e083a10dc40d0836334a107c41d19a5082e17d833d06761b445b041378c8204da0f2cb6503c3092c584402788223882012c6d10d8e199200fc5670459005e68d8ead1a46115c75f40098416209c424800910ca083c42080250a4e0ecc00b83b707720a9441c801f10b21a1410f84d7108e214c42680c105120ef405a8c7c803f083c420885110ba082c41381e5004e007c0128017096e13e43e387a503c1082e428800910ca083c10d820b108d086e1078841076e0024432843f10b22174013801f004a005c59b820d89661e9a105c0250a4e0a9479f41e195862cda004c009109a16f441c4009909a0024413820f10820784105885904361f1c3d28ac310a1078634681e1092e137c4268009104e086c08f820c843704b442e420d90ba1324374820d07660ee43e487d9156e1a6a0f0c85d109a13240048827041a0edc1dc88590d0a1364423885303c235341bc883883c3217426486e9041a07840f38823109213dc3e487a30fb2133c34f80b30012209c0bc8375022e06ba106c3b7077219cc106400990ba0794374884d09aa083c42083b7077221447d487c70f921e9439d87d91586109442c8685108e002420b821a841f))) (q (q (ReplayFast.packedGroup 6 0x140ef405d9446065c42a40518dde166431085bf0da218f423886b8807b001427783e2803f0d7417d8a0e800b074c0ee81d9039627a40028bd3020e020c0e08a7300720eec27a803d12e22e6c39e8bcb0d9a1b6c2798665003e2e7451985e1179e2c5c164805105020272028c10709ea13cc226845508862eda00fc1070a8229cc01c803d09ea13cc124827904ee2b0458b805115a608ac2b38061003e290c3a8832d05aa1e4459a8af314de0d545db8ba908aa0a2a002c083020e0eec27a803d12e22e6c39e8bcb03ba07640e581d300ba2a644f4800504f209dc5608ad3062a088400f400583a607740ec81cb00ba2a644f4831d1582042436681cb000a2f1c02e8a991526020c27a803d12e22e6c1d384770f3e2edc07783d3123501760ee81d90396074c4f48107000a2f1c3cf8bb708ae03a402e8ac10a8a020c0e08a7307fe2dcc35980bb077613d401e897117361cf45e5824d00ca2b4a05dc1070a8a00145e384f3044a1d12032c03d03b21b6c59c8336803f041c126801e80bb04040418107077613d401e897117361cf45e581c114e607740ec86cd0396074c36d804504f227a40ae809114360c4c18c806515a62cd45b981af074e0cb402e4083810607040ee81d90396074c4f48a73017606d45608109020e00145e384f3017206cc2268461179e137c3578bd2836b072c0ec80bb020205740e08a7303a607744f48107007a1b3402281b504f20cc437f8ba903f310444e041b5807a076436681cb0db6286c1a086ff132502ee0e08a7303a607740ec81cb13d200f436d81b501762b042a682791efa0d0480a899281772a6405d810984be2c5a05dc005178e284c5db8107017206cc22a8bcf15422f4a041c1090d9a1b6c04185990cd1020e0028bc701061e7c5db810703f2115c58b810703ba076436681cb03a61b6c4f486ff01763e445608313067d07e601e81dd03b21b340e581d30db627a454c80430dfe286c1a08f908383036401e416380ce09dc7ad4109800a2f1c0ec81cb0db613cc8288abd09bd041e5c4803d008e2aa428040ef89ea13cc497892b085624b201fc5ed007d015e22680b8807b03bc524803d1582041c5e581c11736016c02b8b890a8a0f341308b16820f11d413484b881df292427a80ef15022f2a077c29500af07740e58ef901bd00f602b80ef021200f436686db0cca07e40b1810683f32924077810903f108861968b3483f31b340e586ff162e06f6135887082c7076436681cb0db60c4418b8a0881df29240b1827503ba0924077844d039606f406f81c10bc23be40fc8619044229345c441bd807a2f4a0b1c03d179610b42d1803d0db61b3433184050212058c0a4889a82c72f2c23a803d049203bc2268a530a6a058c51a85ef08f1058e0b18bcb143a00f4529853508ea1b6c3668663080a0924077844d09ea0bb40de85ed09da277c4f587f907a63bf20b1cbcb007a294c29a84750b460924077844d02b206f42f6847882b317bc1968adb1e1e13b2084c1d903960582077c03d03b2072c02b810902c6056454c810717a6292401780ef179614d421682710b12229c5cd845914422eda077c1d90db603bc185833f166a048c36681cb04ea2b4c37f81b7865a2222077c4f517a62a64279832314de2edc22c80ee82c7042402b8005178e076436684f503961b6c2798a1308de0c4418b833f074e05843e88bb7166a09d4569832d1346268421589a4821300f4041c6cd0db6199202bc1dd03b2072c0e989e8807b0c7402b8bcb020e00145e3879f176e2a640e581d902b200f40e08aa503f22e2422b88a0807b29240ee81d90396074c4f48005178e1e7c5db8057179600145e38473052a11dc01e844d0106016412c8a99020e03a43894083800a2f1c23b8473007a015c5e5829502c611341d884f31532041c50e80e91ee6016c08485050a0613fc29e8723179e1dbc3d686f914aa0f6c21883fd1751015e2be85a300ae058c2be85a300ae2a945c4405780ae00145e3879f149207740ec81cb03a627a45db8083036d0e26544839c852b07040fcc1f9173506f627a84f3146a29bc52241b3859e10740de4163800a2f1c2398b88824b003c12140e7824a1e240b180e70bde2b6c2a0812503661e3c1a490a8807b0a5401e803314550a56547802f1479041e0ee81d90396074c08341f994920fac5c441c189ea296a0d9c125007a0a52083c9e91492052454c405194e62b041608b16800b12bc36a86cd0382001435d862b00a2041a002c1c1036600141c689d6838306cc00284af03a60e2420f811f0382275a0d9c3af03f1014625781cb03a601440d943af800a12bc0e581d309e60ebc0e59015000a12bc2798a8706b50ebe209841503650d6e4ea84b513b507e60fc8005095e041c1c486d5075d07e600284f3096e27542798005030e041c0fc835a883f00142798413141a285425d8a06882b29d400284af0daa1b342798bb7082a1adc5e98a5508a21c9c5d4441594ea2edc00284f31dda0c745c487f7089e2ea44b38a5706aa1f7c2844051895e1b5436684f30722047c35e8a7514aa01445c48bb70fee2ea2209c413098a12c45084413941612d450244058d9a072c37f43af89ce230a1c4c00509e60e2450a8a0d098223821c4c35b11ca12d446f435b896e133450841f98daa12bc2734107800a13cc1ad8107098e) (ReplayFast.packedGroup 6 0x8cc1188265094a09cc101821307120b1c1628bef19c6411c0a987bf09820c7426f84d9103a0bd61f78a3f19910b86118805704e6073c101821307122a5422988091e9a0b841638ab11cfe3a4473a8c39006614ca170c2dd04db03841d180db05da03ec5678d211cce3aac62487671d8d016e17a8e4100b630aa0e7c26d0406015c109838905ca0b840e780eb0422128418085ab09dd09b61368056897b28ec44643b988da198a136cef7046208cc13983b90406084c1d182111e5a032c0b78fb101be099425e8009156227d408481eb004217a42e684d302422d6c226881d1c863a441368e9487a3231c65743b984060ee47c78a95046608c425e8f4c85bf080c06582e501c60f4410a8011008a0b7c0e18a888a5b0ac46e6411182220fda294c1db03121732293c1c315d10a7e14f82568a4730f41588c128a4337141588e7a8a330dc434382568a1f312425b8e668a0b30f41648bea8a0735d41588d8c8a030b1464144ff9efe1f8408644f5899618d2279cd75055e31c2277c8e90b99139e60982af17d506f616382c509ce06f45f744ed961e411a26fc4e7113a0de444544c18982137a273c2c7058a316c0a48bee89c326ac1a4889c89bf26e41bc89f689a7175c10b8007040617243778109064606d41ce8577047a070413c415384061bbc0a985e6860f40142d582a3003202ac2e683070b9240141518019015607045e08577048d131e23984c5858e0c9e1628cdc84cb09941938452898717bc13644bd897a114a260c2c7058a2c92252c4a5058e0b1465844bd944e0c9e0bd832689770ac46e2840f1b9112e63fd8057063a3a4c1588dcd0caa374225bc1491a4112d62f18217000e080c123851d154e03bc08484b19f2a0c8a257cc171836103460a44a999de33dc2068cf2894b32941648e468947372c1578cba892f21fc1648af488f3029420480c10a3a1f3c22c44779826052467642f59856391471f8d090a6e0bd45aa447399760b24749446f9b7e36dc2068dba88b3085c0038061075a077a221c6210dda1ae221bc04b0196085c00387ed0a2614540718a951e9a0304153815100de06ca1dcc0e30713040c3b183d0864f0a7412bc20304260e220c8c149111905461228491075a018202bc3b903223e3c0a885e101b2015c6aa81510322015c2eb8a950bc61bec1d1820301963cb477b816f01b62ac415f80950212095c21b80bf02ee06cc035813907560eb407a8326886f175c1d1820306fa172c0e08577001206d437044138da21b1c331437d86fa230215fc0db057d0f3e06583a3017e05dc40a81b3079e01ac09c83ab01e90ee602b84131aa90d9604183b8865f08940da8326857f0124176810500d5015e16182bf1d2617840a881910df6015c7c741838a9e0cba02bc2bf00ae39d2084c54f083e173202bc2bf02a2036423982bf086e054406c84590bc602540c885d70b560e8c10183650b9a107c0e0867f0d7615dc1ce81b5021220540c1805709c10d962a7843702a2028c04a844306ca05dc23780c08887054406d81910a9e10dc16e82bf01b211641d1806b05da110a23acb8f0789107e2e586ef05261a9420f447398720fbc748446f80920c9a22cc26304c230ea227c46d01d1110e7f580b8878315b41e0803c8323113c1638191088635c222bc2250739115612381df078305dc808437d86fa273a1dbc53707810bde1db82f6879b0f3448b445180b2158413780330a6e26020c8c44f055a110c0c890071a6506462218190889f110c6aa43b7876e273a222c1b32021110e0a88437200e0b0c15f8e92886f0aac15f8dca886701642b0898082db238c051851d02da0a82218c4fd161d04de2cc86f31e6604dc216c0ef048d10ae33f80ef0789107e077839c882b16641dfc7fd0cce153c236430784061b4c07183bf060e128a209c2c71ae10c160d980c082db080c014824702f60c14187415182a205b2202c3a103d602fc05e80d901a60eb403a849100c1100e34986991c1d0ffe44b8a0087fb21d4439887910f60f9443e43f1893e129207ac0f502810f6e4108e1e879b0b9c4c3424b9bf2353c1258d88879725d44b18973126e0f944a043bb873e0a3403243b7899a12d446a43b182fe05ec01443538c4a046c828832506a611f43328a6f08da100c1d5426b829209ac042426d8caa13b413687f91df6129a1d7d0130a4220721d3cc3907d639fa1aac1d32021043610985cc81a307a4043817500c2031c068810d03610cc60e38fbe862b0e840998060862707bc065806084cb0a6c0bf8fcb05c501ae037806b00c100ee022803a830b118421b8f2504c903e606e80d50266347c030842101f206340ba80ab0309066637586590e66066217cc409080e16c425442ed81b606ba14ac43317fd001600284c2831f00140c74293800a0be20edc00503b504560028114831300140c4418d800a0632145c005163d0a06002829284f300145c640f9800a03e212cc0050889027e002809e845700142fe4225800a17d2110c00509a5077e0028a7a83bb001455d4157800a055a0ecc00511b9074e002896a839700142b441c1800a19aa0dac0050bfd06ce002900e835f00141f840fb800a03ea084c0051f9d018e0028062820f00141e540ef800a3d4a076c005101903a600283b68177001478d409d800a143a041c00501d9019600286e280c3)) (q (ReplayFast.packedGroup 6 0x16cc24f86030d15016e7c7805b0026015c0008f2301023e8c37b80730f56141426c85c7023501ce02b8001040601ca040c3a3008a3e3450d8215019608f404983130a2a038c17180ab054e05ec067407381b610da02dcf8f0746004c000805704063e8c364805b008a3e340338a1b1e5a08f4049831301560bf202dc0131f461bbc37b805b0002015c101837d01962b740f5843680b7032c1d1801300ae0004791820300b62d6c02587ed006601cc383851501461ed41d6802902f6036c03040138bc2015c0008f49002224f47b68f230102004c80281ed055a0b140c8413d8aa604160b785cc810300040098ef714c5004e02b80010aa63d2402780131eda0b7c0b784d30b99016e16382c519922fbc1f78ce2806700cc06c805a80670ab41638de91bae0fbc06c8c1c800300042c880571dee1664082827511da3e3c01987ab094a02bc51f80810a0a099424b89c107d609ac1ef806d07b23ec4050c88f210e267a040c033020a1312019c0570002164477b810511da08440db831d0ff6148c14980331df2034c06d852107d6028401e81cd09aa0a3c14b813d111d00ce02b800104ea04140db831d0a0623b4291805905261fec2cc81030b223bdc1248ef90bca036c290803301021c3c775829f039a146401e80a116d21d94195832d05aa12f46d5812f04f10a7e02b80011dee041418e89c101b6034c77c81b705260844147420d869222620dbc0010b32040c2c880571dee041413a88ed055a0b1c18e87fb15f235e460e820d053e179406d803d07be15b41e081cd09aa0f6400d829719f609e40a481b71b650836082805700020c743fd82ad058e2be413a8f8f1dee1664108820305c2260c06980db1386272c06089c1041a0eb41d584bc841b06cc03089ad02f208344e4431d80ae000413a8f8f0b32040c2c88211060f080c83780a311c60a8429285b30416179406980db00ca0304326813903650bd610183b308850a7e02b88ed055a0b1c6ee8c1d07d63be46eb429395c20ac45bc428f813e0184060814d0f9e0bba09ec149027a11da050c0a11b8d09ae74082c9196d099673d82c9196908e65f48ca707d632a2082c5e1000304140008473020a0b1c0008326843b07341f9828082db076c2e64105800204140b684a2839f0e941fb80b082db00041568501020b015c0828273039e16ac151820b200a02ac12b80a7004200648358213011e17540b6403980720eda0b6c0dd00c217340a086470381041600081cf00ae084477b816d020a087411c84df0a0908e602b82c7058a2fbc17a8ce2843b1eac057805702a60df451f811b892e2702082c0010386073c02b821113ea046c0828b5b047207b627381ed07de087211cd0050b560a8c14f85790505041608d800100ae08444fa82ad058a04140c8cbe518fa0fbc6434105839e041402b411b8002015c10889f502da073c124811b020a139c0f6821d08a211bc2798a4f0321087665a82af1b8907b665e82af1b99064665b82af1b8d0416109810482db070c101816795ba0444574411b80023bdc0e781c300ae084c1be83af020b0c1c14140a185623a02000c0d90001016e291852109820fbc29640018002064402b82130d89000677b80010322015c10882131012034c06d805b0142053406087cf05de270202dc057042600044048191039e08441018283042e11e4003806b02da148c29087fb00b63a4c158853d097609ac676405b80ae084c000880903220c7425c8e9309da12ec4fd40018df6064406c84dd01b6036477b86fb0322015c10882130492080c2ee85e3215e046c0e880a1020a053406081ed051e12440bc80550506293c11a823904f20c8c08482930b92076c000864f0c4a112402d89c5043a129c0b387e5186a39c468a87151451059e747845d1a2d0006317864d089a12140008c351cf239c468a802f06d500060008e871d2e10344e04001800214dc2af8a4d186d046e0e785e30bba036c06980d900ae0844101811b00a20a0c553826508b200641c4411b81b2036c77b81cf215e178c2ee80d30df6064402b821104060a0c10b8265149e001c030806b0712114c28e855d0aee08dc0778aa7017a04240c484b50cfa3e540b3811b0a223a2c7478e750fee3a0a0b3c2490282059c242844d0786000471f8e3b098639f21e1ce451d2e27041ff84bf09a1000629b85870fba1f943b787910cf60f0c61b800107b9128609c8a7886e3080c1f983708323064406c82828323015c1098273032220245278b5a88ab2c6c5a841918322085c003805704e60b1c15681cf0426092477b880901b6054c527837d017a128447182a10a3a11542d98b28894330746eb8de91bba11be0198537162506460e790070df6015c13982ad0322293c5bf4389842e001c109838903b601942e6867907390e2610b800708a6091c19c809e8323015c77b81cf200e1bec10b800704e60ab410882030bba034c06d847904ca0b8422980c100de01ac7e681050346270423784a9032212ba170c0a1017a0ebc1be4265842e001c1018021003614ac24881ed08b215dc0c48aa6839f015c10982030712025c0e78057049209cc119823105c21eac16e82651e7a128451f8505092e136474982c9197a32d401983b70abe2ac465b44df947e136626082c9197a0fbc65a44c19d360fbc73d44a180ae073c17087ab05ba) (ReplayFast.packedGroup 6 0xd7c24084ab0526271202ac0010506096434e82490702117423281c3149e015476b8319147e13b47e0802f96b6040c01785e7097a1b2419f405580020e1c141869d01022a9c02a8247050a075408685ab06e501560008387154e0a0c5278381073e07fc12c869d049202040078055003227d480283fb16b60dcc4e086870d1206f4086810909ca0bdc2988a7f072a0a5c6ae8a1914991176000869d01024044295845d050a012c18c8453167a13b405183730206267222ec3870d3a401c142804b021a2cf42d3837288b7405c1c9445188a213ec6714451855e0b246f4444d8a2611261f18b5a888701ac11f443786ee0d8419343a5871205241648c4885830b045ba435f81022d6c83f828286af085c00386a90d5a2cf4193c0ef03bd0b966de82b11ccd0b7606d80d300c109ae56e83851db107c654e81c315ba07ac148851d03bd016e13582c1055e016c19383ed17e9071e0ed81c68103020479641e9853e01920eac6d106be0cfa0e3c4fd0cc5035e05f81508103405c1d282d306ae00047d186c90dde10dc2218081038e0b7403380d7089207a418a8491008a3b5a0e3c5d700020b940e381d503e23b5a17fc81905920b0c17f40d7888610dc1d28f8d1dad02062218437074a3e8c37986c90bae035c2268ff101ae110c1d2843701023b5a226c7d10ec23e347c7444987260d747d64443886e0e947d186ef0de61b2406b80010196119456e8faf0b8e0e4c1ae833f0fa21d84791836b0a1a270221bc001074a3e8c37782fd0146036422180d701b20b4c1ab83a301963e3c55880db086e01841d68197009a0f02221c3a51f46000437782fd01ae0b4c1ab83a31f1e2ac406d843700d609140cb851310120f02220c6410b7d10f637681dc87ff0e8c7c781ef03b10f76169835707460194172829f0aee09121e1c5d705a60d5c1d186f308da01921d2c0010b56035c1e183870d5a1aa4513801905a60d5c1d185d70b960e944f643c3a02e2a9c000801301ae0e8c7c783c301260c4a1e1c0cb01ae00041e1838503d6289c04a8b4b01bd0f0e2f18f8f019616ac2e685530bae0004553801301ae0e8c1c9836300ca0f740cb83c287bb3d5c06e833900c10f0e06b8ab1076e0f065ad8912874b0194077829f04890bfe17f8c64872b0aac1608c81190a103463e432798ce0abc69840d781ae3cb218ec9e313a612cc4f2426b974a0aac02d8b6d17c5096618b8284837b169c08dc6830739035e169835701ae1bbc7d185cb0b56175c1d180010d52019414f825904d627b476c8273046608c40048b8f037a037408d426b80020e1c06bd01704b2035c1398f8e803f007c13541b78a2e153c0db42ff98ce0fa463540d784b22dec0008259019600347c785d70b56173428b854f01ae044c1c98a27023e0bfa06bc001074609642eb80cb001a3e3c11980890b5617342a780d70a2e0edc55889f10322270410d84e9070a06ac51382ff94960c9214dc4e113ed096614282592026175c19387be8527113408a801684b300041428259051f1bbc7d1855305a60d5c2eb83a30d521ac435a8317070e0a0c79e8ed9012a08cc004822b171e11f45528f9716b60e52136c31702bd00be18e828f17261184017425987820a140008213947e0a0c16e823104660c641088213062e175c169835707460a6c55885c705260e941c982ff15ba07ac54a83b516b6114c12c826d002e27f42de89f8874b28fc18c8211062e0e14079848316b60e92193c55309290a3e18e8327172600bc1648541051d08364d3820d13e50f06142821309290bfe169835707462b740f580bf152a06b43da80290a2a0bfa1dbc55109290e9e5c7838702350e961c384e9072b086c4e0428f9cb2394c619828f1cd90c9e18e8b93194e11841934389998a2fb2017cc2d1c92394c728802f0a650dae1e882c916c50cb666380e719450cae65682c91ccd0c9e6538caf17d232a4582828e863b31441648d108537084c185831705a60d5c18e81c308ca2b741c9829d05360e7422980ff087a1104271431d84222a543ac42fd86c20bf217fc0fb05fd0bf60d0839285eb0bd417e845d08be395217ece4f08c239aa17acd131a16116c68742e399f20abc62c42e198a60abc67742df994e0abc6db42d59b820abc65742c788c2117c75342c599ea0abc62b42ad9b7a0abc656418f831e0f8a14fc6490c8a0e7214bcc010556306a149c49f02fa12aa147ca5f0cf509ae1538525061100ce01982c3159d052e0a58b4484cb0e545a14253809a40c211ec4930f6a149432641ed85a60d5c1d1829d06c20e740e6c061171e05020dec3870d5a0e8c00982dd144e055c01082790c5106de192801f0612008451341918b2e0b046b78d5b07d2358a089cf4d019608c411982d306ae0a6c00f83a502260c9206bc0d7012a06bc00f832482370e8c16e8013144e0184010814080b734d41578c6a80af094c63482af1a6500ce6ad8ce908ba35b2009c3610156289a000c20300ae0004791801300b600cc2a688ed1a1a1fb40078011009e1eac7ef82a50542147451986f30776057c77b84a50c7e298c0de83e7074e39d2019c013098e016c009805700023c8c3f6807301c61efc0198a6280e7238c28a87ec80b7004c02b80010746016c2a687ed0f56175c16f8d0d009e15341018f7d1f1215bc00286f30c82077417a83230776)))) (q (q (q (ReplayFast.packedGroup 6 0x25c01d800111da0c640738435202206b41c2839120ce0b9407185ad09e20a6c15886931bcd039e01d804b00022cf4017859900060b742ca830b04ea07f408180810a5603040a080a3014a0cf43688292810300ec0258001167a000c16e802f1df2165418b8599020609d404b831903fa164405e81ad02d610141c2845320ce03dc172801705f20fc4071831d09e100ee01785e100763e3c13a8ed6807700ec01785e108ca039c76b802f1382166413a8a3f010202bc10740e7805e17840738ed683e709941f582c104ca0fac1e382c3199d039e01d802f0bca178483d81c308ca16640818591000209d451f80e70ada0f7c00c81d306320c5c04080af00b60a84032838709163edc272847f002e06463fa89d28103020419540e7805e00ec51f827500021784232859900ae0204057820f111e0c5c1c483a505923482040c0010102038c185833a81c725dc4408349132102062d682c90cad015e11c82c91ca630cc1f58e58807700bc4768ed70bc200be01d80d9005d00ee01d80571dad00ee017803b0116039c10a80e31e46015c02080810f7e0b54531403b805e039c5a5808100ae00ec5af82a50a2a3f7c02087bf14c6415417f403b805e039c5a580810076011479182150a2a038c152805708a200bc07380410102405c2f38a630de60644593405780ae020407381f30252298a0f9c0e7005e24f402081f283634014009906b018e018202bc0e7005e24f40408b4b200a015a0c8c1f70caa094a073c02f01b20a5c081802f011a022415786ef0bce27d407380010d521ad4040800300ae063c0578fc70322086c1c189c081cf0a5c08182af0dde179c017808d13ea03742e480010d521ad42e586b10112023c04081fd04e60c5c80b81b109060e1c1858fc700060ab418182c500ca063c1638259053e271407384d109960832157c2af1dae0abc51f8001005e09cc14b81030bce1b243df808f06560b7c16a87b309790b7e01782af147e000418c81fd052e040c2f386c701aa03743df9095011202044b8831705be116c1f981d100c202bc246820f08fe005c4e942df800200bc18b8a690a3a25c41958a3f063207f406a80dd052e040c3df9095010210fc030848d070a0a8c23f801708a20c0c32a89e685ab165c1648ba11d8d0abe2f1800105aa116c1cf802f0112020406e80d516222a9c1f98061037a0abc09f824704f90abe14b8103005e02240478081055e00020decaa71622154c24a81bd03a10b562f1800303d600bc588843f011a0354044808100020b541da82d90aa6015c1c28fc685b3173424a85a901610b560178297020603540f58b11087e0184044808f0102000415582af80ae016c80280650042050419c827c855707ac588843f00c22a9c04683170aa606c42e684950a5214942d480b1075a193214bc081005e02240008145026f09f43fe86dd026d06c621f81b080b716cc02d42938b6e0a7a12ccd911d82056471e425384a609641f48ce5055e37aa12ccdd9055e332a129ccd1055e377a073c25305c60cb41578dd501ce36c2129c25305c209641578dad02b235da12ccc9f02b231ca129c3e904a6039c6d782af1941094e67882af18a907de16f82d507d232a41578db883e7232c0c841d186160dcc0bf817b08a5062e0518b0680b70d8c151405586e60e4a017c05503d602040008bdd070a016c84a818b08ca070c0e9828116be0c5c1858a3f1ea200bc5318b5b06d6293c53b833b0bce1bcc3e8402f80022d7c18c830b062e092414184ed149e00ba0c5c05b212a0154000838517ba02041ba80bd017e06840d681a705ba0a8412a81fd063228fc1d683ab09422d6c53184ed097a05ac07fc2f51389016e02a800107222f740f5808100b611940e185dd20f62b742f181d3018e2a9c036818b062e0c2c2a98a3f1ea217345ad85a714c60a0c22981df01fe077479b84291396271c44683511399062e040828503a2298a02dc00100aa0e440f58081017a02fc0d08aa71622016c7a4828301a6116202dc00100aa0e4455381a7034202cc5ee81eb01020a1437d8a6300b3062c01e8b5a80ab0154040800100b2016c23281f314c63b5c18b830b06323c8c7c0836b16b6293c19d87d10de6133a0f9c1f303ed016e02c80550102036c80881f714c6016c791844d0fd9081637782d883ef1efc1d4810280b7404402a808114c6016c1f1851d11c619ba02dc6c304a62d6a02cc0550102000402c85e320f6016c7918f49202e003c5318b5b032f063c10283e280b7016483d85e30bba01540408001032e0e341c386a90b920dec53182a300ca016c2ba84750441065e80b808100aa01642138a630bc6070c2dc800106ea0e4c4918aa7073e065c45481f7099a207c3e487d9069a18240e8803d07c608840f780190cc2401457e838e83a3016c1db8b5a80b3405c040900700aa3db4059800106ea404414983870d6a1aa412c84270df642bc0e8800707162e1c55f8b2d031612ac45482ab020224445178af705d601645aa4293a022020402a8f6d0b7200041c98aa712460e7c1218267115207dc12cc0810bc6298c37d818f16b507de040800106ea19b40fb842683ab116c55381bd06e50156000808104b20a0c10b81ff00aa001c22d838d0dde030c2f386b50d621aa42e585c901de01941ce829f0456091c0078019003640444fa83fb0386) (ReplayFast.packedGroup 6 0x50424a81b70106044c0d5899b014200b2089cf8f04e6175c046845b022604820a0c5d720d6080435483a70789046e04480fb003e3f1c08d827d070e06f208dc05b20d6178c2ee80dd085a019419c81b081f7178400fc0fb023603642eb9017003e179c14286ef0425007e07d8f8f0236036411880cb0746007c0f781af02bd007e08d8377014603ec7c782310466032c00685d70746080406d85e500ca007c1c2823c803f171c2f280fb0746046c7c7823101960bb406d8595101200347c4901706ee028c11985d7000214ac0f6801f08b60ccc6fc8e2f1c422d74050411ba02e03ec0658f8f001a046c0a08285051e084a0a0cf891dad046e07d8f8f04e63b5a07dd017040203ec08d80a311c6419c06c80db01a614741b082850506012c22c411b81f63b5c51f80af00020c646fc8747041e276207dc0fb062e141c76b40fb823603ec5bd411b81f616442ca827b0bca3b5c54e82011fc2419c1b0803b01b60b7419c843681f723b4057805b01f61bbc1c39067054241ec00c8a3f031e0004081c61b041e270207dc30b063209d447680af00b6080408d8465038641ec2ef85e5067628fc07f800110be03ec4cd848313a503fe0f5810281f716442ca84e909ca03ec7db80fe8237084404040f7853e3eb2071c19b072501d60558b2e80af23b41364033893e12b42458064805f16542c886d108f600ec1c94001805e178401780571f1e15bc796844b01960e8c03a803301c600047d780f91ead000607186f3005e015c7c7856f0bae3cb4019800101ee3d5c5a58a4103b903de02b80e3156200cc01790170de6164c2eb8f8f0896032c1d1807500022b7407486411f1217dc7888761001e3e4477781f281c701d402b802f1f1e15bc0198b970b35015e01785e100ea00bc000819d01c600bc2c78075023607ac019800102822d7c79188ed202e070c83d8317167e298c01e8057005e2d7c47680f6828301d40178141000207ac03a846520f6040e1c2828081c7046c0f58075006600bc00081030376135c5198b9d029e179447680d502ea2d7c18a805b05460e7c0e580e300c906ee08d8075006600bc0008a3303762d7c2a688ed06163df42cd84652072048c17241bb854a0a445a58adc823700bc2f08075005e000408d819d9dae062e476831706623eba08dd017005e00cc03a85df167e046c0a0c8ed1dad046e0a086f300660f340178a6306f6163c2c98075000241ec074863f1dae0cac1ef811b062e0e94178414180ea00cc0178001020605040f78a33173a17940a788ed01aa2d7c02d82a306c20e7c03281cb1e060c54326414f83de01d400080df05222d7c18b8330828300cc01785e5202e040c017857d00020dd459f8b27084e181c53183cd168e1bac3e587b9100a122432c811b0282062c173834b00fa26144599019016a132c0a7418b9152245448681e30c9607044874141968e1f2c3dc8489023600bc2be86eb100a1964000837512460e4c1cf814105ce0d2c03e89851166406426480b5029f06fc0a74141922a24347af864b0cda019205cc1eb034202fc0e9815080eb405c03a80cb074600cc1bd802f000202e40f580bd034202fc7c7856f00d6054205cc075006600bc00083a31e5a3e3c2eb8377014615bc80882450bca01940ee833914662cbc16e4075806602e4000802f120e0dec77c80d10bc201d208dc1fb123503a62c783bb01d20e4a068c0bd035a069c05f84f708d20eac06840758066298c0178ef9120e404406c856d00e902e601785e1005e000405c81a7202200cc02480c10ada2d2c5318ef9120e01d205cc02f0bc200cc59f802f0066241c06c80b881ef0e941624033a02e00cc07b808f1191046608c810e81ff0e7432681070076116a07bc033011e034c07b83a31e5a3e3c15f815e81ef00040178033011e09b42c880f681f70894115847e81ef121c0f7808f16a61ebc13d81d703bd039e1b080e39e06193205cc2950586143a04ec33b067a0eb4368829f012f02942db408181462df4833407596620b0c0dd403b873e019404e811a806700bc2f0802f007601d42cc8103000200cc13b808d012e02040c5825481030304051825480670204017803b1df201d4124800105b609ec10b800701ce07ac05f80bd035a069c0d0806b005215b412a8f3d1db2038c07d8eab1ae231240ce80330171039e03a827b042e001c16d8081007600bc2cc81030b22000422d847b0dde019406980e704aa1ed48338525001a1932073c02f00764044000808108b61bbc2b685990206034c16d847b00ea09ec10b800700ca14ac77c8591171e192c18482471e5a3cf4176833301c63124733819d1d86270425b84d10996228a040c03b00ea00041c29011005e3be42cc81030b2a1644124827b010209541f380a30182171c02480e31d5635c46248eb50a8a067449440e385860a545988d5b1ad2103c44f4081870a40443bc839f180a091c796829d06ee126c2f2806480eb00bc2f0803b1df2166413a80750002012c18c85910102039c1ec84bd01c606b406080a305c9038e000831706ea120c07f4075800200bc01d859100ea02060258b3d01b6000c01e4075805e00ec2cc81030bc209d404b804b11da07f406980e701c602f4040813900e9038e1ec802f1df2166406080a305ca038c2d682b11832374c1f58dda81cf00bc2cc810304ea)) (q (ReplayFast.packedGroup 6 0x29600082bb16ba3682050c0010142275c1ad8dfa8067293c23281c320f600cc141406f85460a8428e8b56806706bc03f85c7149e2ac40468a3f00063bdc10180010b2a16442ef85e50ada01b41ef801903a600cc55782a5007616cc245850b06de1ae418884e510be11fc0c84039804e023451f81af00063bdc10180390096034c06d80a50f0a26bc5ad815306fa02f4057842f02ee06cc1b783ab027203d40378282815f273c1bc89ac814b023401c8a3f035e000c000859104ea02240528e1905763672052c0030bbe179404680390b2209d40258595011206bc0b58203014a02ba089c117082d029638880a50e0614940608065080a1f3c0a7864c815f06bc0468a3f004e000c01c859104ea0224057811282d7000456b82bb1639044e0018ef700022704710840f1c5d03ae2c88595040611ec35c85b708ad02be000883d0576303c1f58d9e81133e3c2ef804b060d00e6013808d035e000c77b8a3f011201fc2e38038811300040dd4039800200e45f38c93193a32541f5883a807300041688e27107a07e2013c08d147e06bc0018ef70002023c044827301b2009c4688a690b8625c42ba83d90072178c55381c101d6044c15c80af1b39044e0008a5d191a06340c740af80020ae46cc8ad7014214a420d8da4807302340138a690a3a25c41398f8f01aa037406c88ed147e06bc0018203000242544d7807f02a602bc10e82a300c2142c1b7848d062211fc25686cb0eed009e04682731f1e035406e80d911da28fc0d780031dee00040d885dd0bc606dc0de802719222e1c15c8d9d0b563f1c08681c1041605aa013c001011209cc08980d90492325c15c8039004e106c2d485c714aa3694086818308163e4c1d74027804e00e20dec00119360ae44e08da7015e18b20dbc001102d06c604682731f1e03644768089147e06bc124800100fe02bc40b81b1022606dc0ddcc9105a238620dbc001041e00e464b41b18002326c1688e36835f000c0d5c0011c11063633e8529014229544cd414580020acc60782891b3d0486000876902420acc0008b5b0ed21f9c6cf8c0f0a722c4a090cbf71a8211bc69f408d811a0a142f0808d04f6000c00087bd0242085c00382850492034c77c85c7149e0afc0a28e2f059a35120a2cd3d1be238347038e051846380c67f853f0292103c1f5808482430234001805f0bc20a12084c203103a0df4544842a811b03640a2859904fa000c02f81ab0b56066c379808d0112080c06e80d5021204842098663045e18ec0c641ad80022b5c1598aa28357000445f81ab05960ae469541ab80020d620cec001192e0b2c6a2419ba0d6066a0b5c5c90112023c101821d1f8e0184544873f01ea191c1e241458006036402f85e30bba178406a80dd011a0224101827d042e001c0a28f2d02de08cc117810902d6173428b832906420634041836704f106361948365064105ae2f185dd04060f140da8320828b000c06c805f0bc209f410b80071196178c2ee8089011e3bdc101814502d6076c084814104fa085c00380d900be035406e8fc7031a0c820b5c217000e035406e80d90672018410e814082b317242e583b303d1051610b80070002091c21685130aee2a9c33f867d0a523f1c52a899b01420a6202fc00100be34f464782cf1c1900be35485a70b99000e01780030b320512017c0030b320a14044802f1e5a048400141378d621ad42e480570046205c098c3fb1336219a090c599026d027657181f080af1bcc2e583b8805f00bc00185ab04021052017c0030b3200363c287fc800700347968003005e023c0f7812103fa012c02b8b3d013a0c5c2a98f0d05061a7420b835703a902760258b3d03fa42544d782dd02620eac05e82050139015e0908057005d038610b8007085a1d6c193402f805e04840708a3f049200041418a4f16b638b46128e1308de387204ec1d108b500be090800300961654185901704ea16440fe80e1001a00042f080d301b6177c77c85e5167a02740ac802f035a05ac01e8b01163a2e1c58c8419014105ae0018ef902420c640008317001a177c2f280e103fa012c2ca830b0bc2034c06d8275013a056401781ad07ae405c0b5861b1bf228ec450402fa02e07f4808845b005e07420accb3d0b221654124800108f60e44808852b1e320f8c2db839d039a001c5188b01170e2c341a18afe824303840908284829f04e416e4121801a178412a40e181b2000a05ac0010551000e0a78317147e000418c885f000604842f0814f062e28fc00f855303fa070c00680010d3a08440ea8add07ee03846128d031c5a384c3b38df8803f070c00086b10d6a27741eb8483136a27e446980b5192d000e0a7812106160c644768089001a00042f185dd01ba03540ac81bd08b6000c08685a903fa007c1554159919609cc18b86b507ae37e46818e2d1b0638c40ac8dee8337000456b900b14b9053e006814180020a1a090c00d023700046d18e2f057a325a089c55d0ac2157c1f18d7e81f700046cc8dff057a323200fc08d011210fc05883b4801b405c006801f200e03642d580fb050a0a3c086400d803e003404781ef1f62119406581b0801b03ec80b801f0002003414282830aa628fc2e38a4f0f2a2d6c4cd89c0801b007c08d85d713e216ac7c7820120d6042406e808d13ea178c13982330196003404490170002) (ReplayFast.packedGroup 6 0xdc05e80bf03420b7410f83ac8093142403f88ed08ca03d201fc005004e1bd437985df03ba164c2c786410742000c10085b3051a0e743da82a313da0a9c0da823b0022347c10a809100be0144074400580b6009c3798003000a1fb44838557099d001602d80db004e0ea406c86f3000601a40028fa30bce262c012c26712250016034805b01b6009c1d480d90006177c00280010f7a00940af8f91016900de2c986f30ef203a2012c6f30092069c18d80250cca1de40608097006d0016013858f0bbe016c06980db0de6000c100906f01460014013805b0bbe41bc1008ef900d2036c1d480d301b21bcc00180011e82238c83385250b660eec05d863f110a033c040832905da020c80882070352047c7c88dfb088e34ec7008df3080600fc6fb408191c616cc83380810092040a034c05b01b6036401386f30002029484a8fa30bce17547f08069105e1ef41f683db14ee1d6c01e40a580b6029c12a40059f1e001415f80a50bee2e2c00d901104f202e419140a781423be406c80010c35016e76b805b03fa009c031c6f303ea1e142f386630ba613f202dc0031dae3c8c00088ed1a1a003c2b6805b00fe062c80b80fb0c363e4202dced700063434007856d1f123e3c4768f230002029c26d88c90c363e446fc404388261984110402180b6010c0818aaf054600845a5852502ba0c240eb806282070e7c1ae806381760c92021c20100860c6c82d808300c6055c055840080c702445a5806306c20a8201ac229006a0852079c3df07c2039e2898b3a814f0a8c150851500220852044c12f04f20c92039c05b00ca039c15182810a4a04d4326404d84ce096c0778240804f000c013804d01e601cc79680a701b6405c081804b135e1e143f6851302322bb428a8711212a3c8c626810f06223c344c78123149e090c5ad806b0112053417741238f0a00041a083d914f22d6c0448e0882330c2c626410380e63cb4001804d014e1fb4289824101e6036c84a8f23004e000408181188237382c61183ef1c050466000810f136a264a087c0011b3237fc15d8df082071fb4289804b1e462cf401e8b5b132625f448940a780e603cc3c28003009a009c80b807f08ca03d403f8465062e3e043e880fa80e703cc84a804d03fa000c05387ed0096036c06980a300e6144c28a82a701823e8c7c781771da20542053d0170b8e029c01380f30f0a000c02684651e4600041a08a4f020503d6185833e814f009c23285c701e6000c0268f2303fa000407a810f1f5e029c064808c821f000c00087d1191a37fc1688df081eb119418b8f810fa2143446289c081e7013401380030a9a28cc68689071efa166c00884651f1e15ac152807f03160c2c07d833f024501fe03f800110063cd2052c56f0bee2e2c222404d809a0952034c001101d013680b8ed70142029484a8205004e000c034804d01a6036c17e831501e50286051820101a6036c55880a1054a003c28e83e2809b028c06980db0002013407a81b3021d03d605180d301b62abc15f815a809b028c10080010756013405f8b5b06fa244c69e8e0b04d2308a079c0a30402034c06d82fd05ba3c0c1d58a79009a2d6c4c9806f8fa6244a034c0a5212a08144d787851dae009c001800101d603cc16e82fd01ea2ac4527806900dd03d6051800101ea2ca4087c0c1009a2d6c1be80ff9a7a382c61182891c0903d600087b50a2a20245ad80af1c1103ce09d813f07c235146128e2d05123872075c0010fa237e2052ced7014a0952067cd4b1b0a161461440a5800628cc069906f11c61ed47c78f7d057e152404ec32906ba0c92046c1ef02323e02028c46520f62b7406580fe804f000c06a80dd16f63c8c4768045042a14542e180270066036408d403381560a9c152817b0bae033a013d0950002018c030809102aa3ca40948817132637e2001c0031dee02340fe81af147e009c2cc803301b2012c06d809d0bba154c04a80510506173452785a716b62bb4057409d809616643798a3f000226bc2f38fa31fc22bb4052408982a602ba019c0270b32023400181af00660224527828303fa29a40288aa68113023400181af004e00cc2ee85990de628fc77b809d03862d6c04481fd00a22a9c28c80ae813b023400181af004e00cc2a98599147e3bdc0fe80510b9a16ac2d38371036e02ba019c5990de607f403f85e703ea3e8c2d78fdf032a05fc12b40278066009c2f0809d149e0a0a04ec08d0066154c2ee85e1004e28fc00181fd16b6027402580db012a3cb41418217000e03ac27f8aed06020bec188836900d612d2075c08d000606bc77b8033004e178451f8b5b013a012c0fe8283042e001c2f1881d015e172420f80eb02e612440d1819f046a12c435d40eb817a085c00380d301b601ac16e8493021e0eb407a828b0645025604a85ab200e028c2e680f3079e3e3a04ec027006617842f181c320f6000c77b808d03fa06bc108828302ce0422044c08d0aa616ac2e6828320f6070c0d780031dee080c084809d007308dc0ac40338006023401380390066012c04489af04062ac406980db01422bb451f81af1dee0004052c153136a02ba050c0a320ce12841824089804e00e4019808d0096293c51f81af00063bdc00085910bbe17942b683df011201c480883d902d60b747e687cf029a05e407580a1014a389c719840d1c31))) (q (q (ReplayFast.packedGroup 6 0x8b4125405786da020202ac5930c821bcc1d0816c807f000c220803e80932d6c4a3403f800600fc32086f307420122001c0550002405c12488771272251c4aa8953000616040cc40558de6406c124800110ee24e44a38953068a049c00189d10bb21cb43608775066a085c10c8f8f1265014661782611a9d01362898515019a2e2c0d982a6808709240168f7d1cca09bc1318c2f1f1a353a018c41d006100f618a80ad080100be4438954805725541a58876803f0e1408b808902b9004e238863d0b7d00162e985d50861000e43b807d11ed00060008003000a004c791893d0bc226d4002800300263c8c7b6893d1e92003c2f0801f06ea3bdc015804f0a4e178c0e1907b00220ebc084807280570dd40e18465154e1124026401f800a004c0018f4900220fec2f0804f127a3db47918001003e308c6478e0319fe382c08d8e071be214dc13884110292021200fc003002600147a4893d1eda17840278f23003e000400280130aa6000c2f0893d1e463d2400785e31eda41ec0cb8b5b005e0c2c18c84650022016c80b81c3009e00ac09e8aa7092a090c071833b030e3e4467e8df31c0206146f640319b0e09746164013800a178402b806d000a00c42e585c90dde01640098ef70406000c2ee80db01a642bc01e8f2d0f6a025433f800f07b900f62ee86fb0b961bbc1018001200e1da40d6803d1226099c1e481451a7e350c02185770a5227042068d4680871bbc0ac8240807b000401e82b31b3a0fbc607403d9a7e0fbc5fb4031800a178402c80131dee080c002800300da1bec018906b200e028c0658f8f007a036c0508aa716b60df402a806b01ad00f67c780130002293c07f403180b2001437d806d00263bdc00180011e5a036c55389b500021da401881ad00860154120803d04ce0482018c11b1a7a308c07f853900620f240288d7c80db036402cc19d00af004c0d5404d84060df405781eb15d206cc08e8110806f019c7b0904d1436147c0778315006e05f4014817b0d15010e02a80af05f60c3a01bc18102fe1a2a00ac641038d004e00a86f500250096036803d0342037a011c1e70dd204aa00ac023000a00544b68aa71622004c37980710006000401285dd01a61bec4da86671e66051c0ee804d1225009606c8023800a008c0f780250aa241540dc82d6804b004c0118005002a2a9c0388003033600947d780c9019601b41218058804b07bc588808b01aa00dc03083ab0cce153c16c4023800a005401183b70281008e0118005002a2a9c58880130de601c40018025038a07240f583930412010c5ad8f9100dd010e1ef80430c7e076c27e40258046001401280de8047001400a80130de601c40cd80230093076c13f4023800a000c5a580130de61b4432080ed012100560118015000a172c00986a90b920f0c35886f300e2000c2ee80db0df610f407082670cc618f431f846d07be20c2011c0d9002b008c00a8087000a232c00986f300e200040cd8197026d008e0118015800a1aa400985dd087a172c2e483c30de601c4001907b00ca18f431f846d04820f7c00a826713ea20c2011c0050b921ac400980710006007402b401380fe04a4002807f03de008c00983a10266012416e84d51e1901267d780258196031c0464013800a020c553807f03de008c0388003012e1bec00980490dae00f416e8b5b01260092009c005012e1bec0418aa7004601c4001801303423cb4808824107c6016613383c08093001404b86fb0166178c0418aa700fe07bc011807100060ffc120900704ce012402c8912812f00140418aa700fe07bc0118071000641ec7d781c308ca00f4065844304ce244c5ad8551012d020e03f81290105025e0dc815a8107001435485cb0b921bbc01180710bba025c1d08065053e00540ff89f504ce020a04bc0050b961724377807f03de008c0388003012e06e437d82d6812f1aa435a8001012e0174059837512262d6c4628677068e247c0688387115213d4487409783de00040cd8faf0386032405481d9031e0bca03fc005012e1544017807f0bba00142a88eef002a1bec1d085e300ca0a7c2d58140812f405c0388023012e017602e87d2812f008c0388003000226d448940838742001400185dd122601945ad8677053d01fe80b800301d501d6058849102fe0e4a011c0d9000a177401140739f1e4012011c0050336000c2f180d501ba01d404380230a26145c28d85cb00fe09147c78073028101fe0458099006e0c52011c005033601d404580dd01aa008c2e68b11092a16a42338061025200da011c0050336178c46580d500ea021c0cb802f00ca020c00180010b921ad41ee8023053e01fa011c023026101fe00180050b9210e41c68993056901d606e80d5000a178c0cd8003169601fc2898515012e05040028075200a29040308f8f0672019204bc00500062d2c7ab80919f1e02368028140810701c40db407f800a000c5a583fb003a232c2f1819b00e20004017806500fe172435a829f133603b41c68251122902066a18d81049a37d203fc495028101c62f080048093069c024406980e204d41f3405f83fa13f202dc1fd011901561be8177015d014612e843280930c3402a4037810e05d41d88392804f0eac014808302b900160138005006e00fe1138062806f009c00286410742000c00085df0dea00fc02489070f7a) (ReplayFast.packedGroup 6 0x5c004800303de09242fb8f41001e00640648f2d1f5e03040268f7c8023002400181ef0492006c02e8011003a1e140998f0d06220cfa00ec2490012000c0f7801f1e5a175c0658faf0fda2a54025801c803f0904073823e803b0134060401b802e000c00482490002099c80b80110f0a3e1c01789471292011c1248f23004a18741e880350062115200bc0090006092400b801b0b1e024c5a9401b802e07fc00480030492017403180119eda004200bc2490006002400b800b000212644a3858f0035002e4838d0d08ca002a00dc01b03de23240b08ef900d22cc200dc1e1049d005e379800904ce07f4002800904ce000c124803f0bce00462328f490017013c7c04009800607bc12480870116002400581ff209e058c2fb8f2d01960c5401980f91465002e02c800980121bbc12480010016413c2b985e701b2172c2e488cb202e004403281890cfa26c4020401183fe1b4414f80ec801709240048251127a0812004c0030116021c0f782490012002c0088163146617dc79680cb00660c52008c003002204cc1248009209e07fc045808703de005c79680cb062602ac0134017801600041248009000607bc043808b209e293c008813302ba07fc7b085130a3a03dc07883f7005200dc01e809f20aa178c02a40118012002c80b8001005e010c6fc400b849200242b9904f0006022c04386f30016163c0b185f701263cb418981dd0b6600ca005c6f30492002482781ff0006179c5538f571ec203e4796400980b20024001808b0492000480b82511e4624f410a87850b863e1c4a3802f0c4d002600485d30baa177c587805f04a10026001849900163e3c0f780010012164c82a801103ae001c5c38949128e0ef48288934802300040018499129220d4004859320aa178406a80d903de0044030905108420d3c3fa80ad080d004600080030016126441a800911da163c2c986f302aa04bc0088329065e0c7c32e803b06110046001808b0002002c24c8835075604bc0aa80090b1e021c1f1837f0b26415406a80d911da1bcc7c781ef0492008403a849900161c0c05d8065003e03f431d8353088e005c4a640098de6092408585e680070024061801100360074124800100063df42a69017005601446fc4003803a004452781ff00121bbc00183a1049200042f3815901de1aa477b894716b63c8c02b4011803a00243778249002200fc4838072807f09242f38f6d04cd004600486ef2036006c00e8465007e004404085e10002009201fc01d00121bbc00185e704ce172c2e481fd053e0d0200ec0d9003a404c004401d8012030c000801b0492000c0048b4b0dde00fc033886d003a179c519840900490076124806710da00745a583a10b9617241fd829f0312010610d8948807f000400d82490006002400e8b4b129200fc55485e1146601f201fc6ef0742179c2e58159119617241fd829f0af60624020899a8013405c00485df007e006c0008003049200ac0248b9f00dd012612482671e460f640798048807f092400180090db2175c448803f0bbe0942004c0090bca406c1248009003628cc02d8003074201fc069890700e63df42a480831e5a08ec3da82ed0139020e004801b0492000c02d807f120e01cc7be854907423d6c007813b06aa135459e832880ff0924004801b1466178402d8001010201fc300802481030924791854b1efa01ca03fc0010036252402d80090492178403f820f00230924519840900223434039407f94663d6c00c807d8812083a039c1e50e8101c64a98955129e079c231406d8a8e041202dc2490012006c55480010bca178406c8b4b14661024107901b12910096107894880130024012806d0f7e016a037c06f0fa5016e527805a80df3c8c02440579026015c137826317fd016e00d800100b501b6012800904922a9c02e813d024a3d2202dc94712aa160402bc24916b6204c6238f231881009600d8009000609240008267004a1e143df802b06821194023c02d0fd900961248f230742178c7a48553154e003c02785cd07c6076c1ec863116b621e44b0896312be25644ae81e70696249c0d283511fce256a004c01b0006092400080d91696009450d8a4f008e002402b8f610a3a102402a4057804a00241248a1b008e293c00d80d90006000479685c700ab083c4b789590b022ab41078eb312ca0f4c4b440098492007400d80d500022a9c4b68f61202e0024015802c804b092400180250f0a094401fc04510210096124810a8037006c06180030c820e8400d8107007e163c2c98227089d006e01f858f0b26000c32086f30742177c0ee805b004a07fc01d801b1e5a16cc3da846b08ca06d457d401b800600fc2ef805b004a015c00086f304920154527858f0b2607fc0ee849f0e061bd41d08f5b001e006c064813b1a1a3bbc03682dd09aa05341948625022a1ddc028894704be2cc2036c00115ba13943fa894880af1bcc2c786410b2607fc01d81dd0dea0e8412480e900ae090c79685b30f6a09aa02bc1eb03fe0e8400c80c9027602e406f402580b61bcc1248003007e164c2c785df03ba1c0c37a864100020094101849f0682119448381e500ad009637985df0b1e164c37a86410742089c074834103d60094202846480b7000c379803f0bbe07742c785930c8209245a5801d0076016c0b18fff1e59016e01f805991da)) (q (ReplayFast.packedGroup 5 0x5c04790170002251c0028009129224e44a588af0996001c11140098002405c00b800909f22552004c00303de005c04790170002251c4ab89491272252c09680078f961ee47da872f129d001604782db0225000e80b8003000200143778009000e002c32d88f707420034061883508f60194325895310ee079c4a389551266253c4a586eb0255002e003857d0012001437790170002005c00583a10bbe21dc0078a9108f60192007c64b00e100361178f8e8017000480b8009001a005a003c009000a405c0018001000e196c47b800b0409001e00286ef0002001c00b800b00a637e2005c94507421bbc2e585c90bba056414f801105060f644b8857a800f00240018001002a001c558800e800f00240008003002a001c83f800e800f002400b8001202e001c1414009a02e000c000800b002e25140028013040900160028f8f202e000c00080090032006c32d4019800a3e3c80b80030002006c002801900da00247c782d3202e000c00083371f1221dc00a8df91cce30bc6a782e900f614fc3a54019800a3e3c80b80030002006400dc22f11ed0066004800500060004558800f002b23e443c801512bd003e7328e57005a189c1f69055185d002680b800300020024005c59911ed002600286f30bae112c2f3816f077d00160009017000a254c004887703ce251c4aa8957126625244a5861f001d002600290170006000432d88770012002a00ac961091e24ea003c077000d003643b800992a624e42478954800f002443b400580060004379800503fe001c2cc856f1e82164c484864111fa177c47d890503ba00ec24f88f50286240a003c00d000200140ff8aa70de6005c10b8007202e00541238067050a04340ed863f07960ff44a98947129624cc011894e800b00142cc8016800b005c13e80010506036406e89450de6405c0318005021a16a42d585a703ba254c03b8947008a13ac43b894b129224e44ab893303ce03140968399024e0f9437487c70e12052c4a787a502ca04043308ac3039e0c644a890210875005e80b8003000223da008c6ef042e001c0ff8038801f13240c9812b0c09002e4788829105621bc4798909120a23f447d88f90736049c37484eb03ce2d1406285d107ca132424e82b70f8e1f24480819300f201ec3d287090f460fac1ea8ac3084a0594072890307ea026c1fc87050df21c0438c800b030e05a47db868911e9002e0b880b7072e108c31b85bb0e55002649c89552046254a001c249000607bc004801100160e2c00b856f001e3c3400c84d50385006604981ef00d60c4c12140178012092400180110016405c00b80010eaa2d34017400f8022) (ReplayFast.packedGroup 0 0x3202e00044a940038006005c243800303de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28711 : (runProg 6 (evenMask 217) (s28711,get4 s28711 0) p28711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h44 h72 h86 h88 h90 h92 h102 h104 h108 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u72 Z2066 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5781 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,Z6760,Z1896,Z1896⟩,⟨(R u113 Z2955 113),(R (R Z7511 u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4955 u32 32),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1020 u92 92),Z6102,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2187,Z6938,Z2187,Z2187⟩,⟨(R u127 Z3162 127),Z7703,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z5202 u86 86),Z459,Z459⟩,⟨(R u90 Z1267 90),(R (R Z6354 u88 88) u92 92),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2510 49),(R Z7085 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3323⟩,⟨⟨(R u79 Z659 79),Z5452,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z6536,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2667,(R Z7312 u88 88),Z2667,Z2667⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4078 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5868,Z934,Z934⟩,⟨(R Z1948 u40 40),(R (R Z6794 u88 88) u92 92),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u90 Z3004 90),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z5014 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),Z6174,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2326,Z6962,Z2326,Z2326⟩,⟨Z3202,(R (R Z7743 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z507,(R Z5266 u32 32),Z507,Z507⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6398 u88 88),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3380⟩,⟨⟨Z705,(R Z5601 u32 32),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6594,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7403 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4328 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z965,Z5998,Z965,Z965⟩,⟨Z2128,Z6846,Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z7634 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5138 u32 32) u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1088,(R (R Z6216 u44 44) u108 108),Z1088,Z1088⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z562,(R Z5351 u86 86),Z562,Z562⟩,⟨(R Z1392 u92 92),(R Z6450 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2549 49),(R Z7206 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5708 u32 32) u100 100) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1735,Z6670,Z1735,Z1735⟩,⟨(R Z2776 u56 56),(R Z7431 u92 92),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4548 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,(R Z6054 u92 92),Z982,Z982⟩,⟨Z2156,(R Z6905 u92 92),Z2156,Z2156⟩,⟨(R Z3118 u108 108),(R Z7674 u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z406,(R (R Z5161 u102 102) u112 112),Z406,Z406⟩,⟨(R Z1177 u88 88),Z6306,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7032,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5380 u86 86) u100 100),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1481,(R Z6486 u92 92),Z1481,Z1481⟩,⟨(R u49 Z2598 49),Z7255,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨Z758,(R (R Z5731 u32 32) u103 103),Z758,Z758⟩,⟨(R (R Z1813 u100 100) u103 103),Z6713,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7466,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z886 u26 26),(R Z5800 u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6767 u92 92),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2965,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z173 72),(R Z4980 u32 32),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1025,(R Z6122 u92 92),Z1025,Z1025⟩,⟨(R Z2214 u44 44),Z6944,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z7710,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5207 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1287,(R Z6362 u88 88),Z1287,Z1287⟩,⟨(R u49 Z2515 49),(R Z7107 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3327⟩,⟨⟨Z676,(R Z5457 u32 32),Z676,Z676⟩,⟨Z1536,(R (R Z6552 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2671,(R (R (R Z7338 u44 44) u92 92) u108 108),Z2671,Z2671⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4189 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z939,Z5958,Z939,Z939⟩,⟨Z2083,(R Z6804 u88 88),Z2083,Z2083⟩,⟨(R u90 Z3009 90),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5062 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z6184,Z1075,Z1075⟩,⟨Z2344,(R Z6973 u92 92),Z2344,Z2344⟩,⟨Z3212,(R (R Z7760 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z519 15),(R Z5276 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u90 Z1340 90) u92 92),Z6410,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u113 Z2536 113),Z7185,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨Z715,(R Z5606 u32 32),Z715,Z715⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6612 u44 44) u108 108),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2732 113),(R Z7409 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4516 u32 32) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z6012 u44 44) u108 108),Z970,Z970⟩,⟨Z2134,(R (R Z6876 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z7643 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5142 u32 32),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1092,Z6226,Z1092,Z1092⟩,⟨Z2362,Z6999,Z2362,Z2362⟩,⟨(R u127 Z3249 127),Z7852,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z579,(R (R (R Z5364 u32 32) u86 86) u102 102),Z579,Z579⟩,⟨Z1404,(R Z6458 u92 92),Z1404,Z1404⟩,⟨(R u113 Z2569 113),(R Z7212 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3488⟩,⟨⟨(R u79 Z745 79),(R (R Z5712 u32 32) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6678 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2781 120),Z7436,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4910 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z6066,Z986,Z986⟩,⟨Z2168,(R (R Z6912 u44 44) u108 108),Z2168,Z2168⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R (R Z7681 u44 44) u92 92) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z5177,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1205 u8 8) u56 56),Z6314,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7048 u44 44) u108 108),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5384 u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z6498,Z1492,Z1492⟩,⟨(R u113 Z2621 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3553⟩,⟨⟨(R u79 Z785 79),(R Z5738 u32 32),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1821,(R Z6719 u92 92),Z1821,Z1821⟩,⟨Z2912,Z7486,Z2912,Z2912⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z904 90),(R Z5810 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1931,(R Z6781 u92 92),Z1931,Z1931⟩,⟨(R Z2990 u26 26),(R Z7523 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z5004 u32 32) u103 103),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1037,Z6134,Z1037,Z1037⟩,⟨(R Z2238 u108 108),(R Z6949 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,(R (R Z7724 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z491 90),Z5253,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1322 90),(R Z6378 u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2524 49),(R Z7116 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z690,(R Z5462 u32 32),Z690,Z690⟩,⟨(R u90 Z1545 90),Z6564,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u120 Z2680 120),(R (R Z7388 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4214 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z949,(R Z5974 u88 88),Z949,Z949⟩,⟨Z2108,(R Z6826 u92 92),Z2108,Z2108⟩,⟨Z3018,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z244,Z5090,Z244,Z244⟩,⟨Z1080,Z6194,Z1080,Z1080⟩,⟨Z2349,(R Z6980 u92 92),Z2349,Z2349⟩,⟨Z3221,Z7774,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z543 79),(R Z5315 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1356,Z6428,Z1356,Z1356⟩,⟨Z2541,Z7193,Z2541,Z2541⟩,Z3434⟩,⟨⟨Z719,(R (R Z5655 u32 32) u103 103),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6626,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z7420,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4524 u32 32) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,Z6026,Z974,Z974⟩,⟨Z2142,(R Z6889 u92 92),Z2142,Z2142⟩,⟨Z3075,(R Z7649 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u72 Z380 72),(R Z5147 u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1096,(R (R Z6274 u44 44) u108 108),Z1096,Z1096⟩,⟨Z2366,Z7008,Z2366,Z2366⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z590 u44 44),(R (R Z5368 u32 32) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R Z6472 u92 92),Z1447,Z1447⟩,⟨(R u113 Z2573 113),(R Z7235 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3495⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5717 u32 32) u102 102) u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z6686 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z7443,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4926 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R (R Z6082 u44 44) u108 108),Z990,Z990⟩,⟨Z2172,Z6921,Z2172,Z2172⟩,⟨(R u63 Z3127 63),Z7688,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5193 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1248,(R (R Z6330 u44 44) u108 108),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7073,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z643,(R (R Z5389 u86 86) u102 102),Z643,Z643⟩,⟨Z1497,(R (R Z6514 u44 44) u108 108),Z1497,Z1497⟩,⟨(R u113 Z2632 113),(R (R Z7285 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩,⟨⟨(R u79 Z790 79),(R Z5746 u32 32),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6731,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2927 49),(R (R Z7501 u88 88) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5843 u112 112),Z922,Z922⟩,⟨Z1941,(R (R Z6788 u44 44) u108 108),Z1941,Z1941⟩,⟨Z2997,(R Z7529 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5008 u32 32) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1048,(R (R Z6152 u44 44) u108 108),Z1048,Z1048⟩,⟨Z2300,(R Z6955 u88 88),Z2300,Z2300⟩,⟨Z3197,Z7728,Z3197,Z3197⟩⟩,⟨⟨(R u90 Z499 90),(R Z5261 u32 32),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1332 90),(R Z6386 u88 88),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2528 113),Z7126,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3372⟩,⟨⟨Z695,(R Z5587 u32 32),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u120 Z2691 120),(R (R Z7399 u88 88) u92 92),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4272 u32 32) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,Z5986,Z953,Z953⟩,⟨Z2115,(R (R Z6834 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u8 8),(R Z5116 u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1084,Z6204,Z1084,Z1084⟩,⟨Z2353,Z6984,Z2353,Z2353⟩,⟨Z3225,(R (R Z7810 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5341 u32 32) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,Z6436,Z1387,Z1387⟩,⟨(R u49 Z2545 49),Z7201,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3451⟩,⟨⟨Z723,(R Z5661 u32 32),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z7425 u92 92),Z2753,Z2753⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4536 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,Z6036,Z978,Z978⟩,⟨Z2146,Z6898,Z2146,Z2146⟩,⟨(R Z3096 u44 44),(R Z7658 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5157 u102 102) u103 103),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1136,(R Z6296 u88 88),Z1136,Z1136⟩,⟨Z2381,(R (R Z7027 u44 44) u108 108),Z2381,Z2381⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5373 u86 86) u100 100) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1470,(R (R (R Z6476 u44 44) u92 92) u108 108),Z1470,Z1470⟩,⟨(R u113 Z2577 113),Z7248,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3517⟩,⟨⟨(R u79 Z753 79),(R (R Z5723 u32 32) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,Z6700,Z1783,Z1783⟩,⟨(R u127 Z2847 127),Z7452,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩⟩,⟨⟨⟨Z150,(R (R Z4942 u86 86) u100 100),Z150,Z150⟩,⟨Z1012,Z6090,Z1012,Z1012⟩,⟨Z2182,(R Z6934 u92 92),Z2182,Z2182⟩,⟨(R u127 Z3151 127),Z7694,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5198 u86 86) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),Z6342,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),Z7079,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u79 Z648 79),(R Z5434 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,Z6526,Z1509,Z1509⟩,⟨(R u113 Z2636 113),Z7305,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5754 u100 100) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1874,(R Z6752 u92 92),Z1874,Z1874⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5785 u100 100) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z6761,Z1917,Z1917⟩,⟨(R u113 Z2956 113),(R Z7512 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z165,(R Z4957 u102 102),Z165,Z165⟩,⟨(R (R Z1021 u88 88) u92 92),Z6110,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2188 u108 108),(R (R Z6941 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z463,(R Z5203 u86 86),Z463,Z463⟩,⟨(R u90 Z1268 90),(R (R Z6356 u88 88) u92 92),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2511 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨(R u79 Z660 79),(R (R Z5454 u32 32) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,Z6540,Z1530,Z1530⟩,⟨(R Z2668 u56 56),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z5871 u112 112),Z935,Z935⟩,⟨(R Z1950 u40 40),(R Z6795 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u90 Z3006 90),(R Z7542 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5017 u100 100) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R Z6178 u88 88),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2330,Z6968,Z2330,Z2330⟩,⟨Z3203,Z7746,Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z5267 u32 32),Z512,Z512⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z6400 u88 88),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2533 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨Z706,(R Z5602 u32 32),Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6598,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4428 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,Z6006,Z966,Z966⟩,⟨Z2130,(R (R Z6851 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R (R (R Z7638 u44 44) u92 92) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5139 u32 32) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1089,Z6218,Z1089,Z1089⟩,⟨Z2359,(R (R Z6996 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,(R (R Z5352 u32 32) u86 86),Z565,Z565⟩,⟨Z1393,(R Z6452 u92 92),Z1393,Z1393⟩,⟨(R u49 Z2550 49),(R Z7207 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5709 u32 32) u100 100) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z6672,Z1736,Z1736⟩,⟨(R Z2777 u56 56),(R Z7432 u92 92),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4550 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,Z6058,Z983,Z983⟩,⟨(R Z2158 u44 44),Z6906,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3119 u92 92),(R (R (R Z7678 u44 44) u92 92) u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5163 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1179 u88 88),Z6308,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2397 u112 112),Z7034,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z5381 u86 86) u100 100),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1482,(R Z6490 u92 92),Z1482,Z1482⟩,⟨(R u49 Z2607 49),(R (R Z7260 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3545⟩,⟨⟨(R u15 Z759 15),(R Z5733 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6714,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7479 u44 44) u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z5801 u102 102),Z887,Z887⟩,⟨(R Z1922 u102 102),(R (R Z6774 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2966,(R Z7519 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u72 Z178 72),(R Z4991 u32 32),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1027,Z6126,Z1027,Z1027⟩,⟨Z2229,Z6945,Z2229,Z2229⟩,⟨Z3175,(R (R Z7718 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z5211 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1319 90),(R Z6364 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2518 49),(R Z7108 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3331⟩,⟨⟨Z682,(R Z5458 u32 32),Z682,Z682⟩,⟨(R u90 Z1538 90),Z6556,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2672 u56 56),(R Z7340 u92 92),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R Z4191 u86 86),Z35,Z35⟩,⟨Z940,Z5960,Z940,Z940⟩,⟨Z2084,(R Z6818 u92 92),Z2084,Z2084⟩,⟨(R u90 Z3010 90),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5075 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1077,(R Z6186 u92 92),Z1077,Z1077⟩,⟨Z2345,(R Z6974 u92 92),Z2345,Z2345⟩,⟨Z3217,(R (R Z7761 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),(R Z5285 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,Z6412,Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R Z7188 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3427⟩,⟨⟨Z716,(R Z5607 u32 32),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6616,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z7412,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4518 u32 32) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z6014,Z971,Z971⟩,⟨Z2135,Z6881,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z7644 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5143 u32 32),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1093,Z6230,Z1093,Z1093⟩,⟨Z2363,Z7000,Z2363,Z2363⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5365 u32 32) u86 86) u103 103),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1414,(R Z6462 u92 92),Z1414,Z1414⟩,⟨(R u113 Z2570 113),(R Z7213 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3489⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5713 u32 32) u100 100) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6680 u44 44) u108 108),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2790 120),(R (R Z7439 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4912 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z6070,Z987,Z987⟩,⟨Z2169,Z6914,Z2169,Z2169⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7684 u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z5178,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1208 u8 8) u32 32) u56 56),Z6320,(R (R (R Z1208 u8 8) u32 32) u56 56),(R (R (R Z1208 u8 8) u32 32) u56 56)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7049,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5385 u86 86) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z6500,Z1494,Z1494⟩,⟨(R u113 Z2622 113),Z7270,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3555⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5741 u32 32),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,⟨(R u49 Z2917 49),Z7487,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z905 90),(R (R Z5812 u102 102) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1932,Z6782,Z1932,Z1932⟩,⟨(R Z2991 u26 26),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z194,(R Z5005 u32 32),Z194,Z194⟩,⟨Z1044,Z6138,Z1044,Z1044⟩,⟨(R Z2240 u108 108),(R Z6950 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,(R (R Z7725 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5258 u32 32) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1323 90),(R Z6380 u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2525 113),(R Z7117 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3355⟩,⟨⟨Z691,(R Z5463 u32 32),Z691,Z691⟩,⟨(R Z1550 u86 86),Z6566,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u120 Z2684 120),(R (R Z7389 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4269 u32 32) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,Z5978,Z950,Z950⟩,⟨Z2110,(R Z6827 u92 92),Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z7562 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R Z5091 u32 32),Z247,Z247⟩,⟨Z1081,Z6196,Z1081,Z1081⟩,⟨Z2350,(R Z6981 u92 92),Z2350,Z2350⟩,⟨Z3222,(R (R Z7788 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5316 u32 32) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1364,(R (R Z6430 u44 44) u108 108),Z1364,Z1364⟩,⟨(R u49 Z2542 49),(R (R Z7197 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3437⟩,⟨⟨Z720,(R Z5656 u32 32),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6628,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z7421,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4528 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z975,Z6028,Z975,Z975⟩,⟨Z2143,Z6891,Z2143,Z2143⟩,⟨Z3084,(R Z7650 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z5150 u100 100),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1129,(R (R Z6276 u44 44) u108 108),Z1129,Z1129⟩,⟨Z2367,(R (R Z7011 u44 44) u108 108),Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5369 u32 32) u86 86) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,(R (R (R Z6473 u44 44) u92 92) u108 108),Z1452,Z1452⟩,⟨(R u113 Z2574 113),(R Z7236 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3496⟩,⟨⟨(R u79 Z750 79),(R (R Z5718 u32 32) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R (R Z6688 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z7448 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4937 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R (R Z6084 u44 44) u108 108),Z999,Z999⟩,⟨Z2179,Z6922,Z2179,Z2179⟩,⟨(R u63 Z3128 63),Z7689,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5195 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1256 u26 26),(R (R Z6332 u44 44) u108 108),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7074,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5396 u86 86) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R (R Z6516 u44 44) u108 108),Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z7290,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R Z5748 u32 32) u112 112),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6748,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z7502 u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5845,Z923,Z923⟩,⟨Z1942,Z6789,Z1942,Z1942⟩,⟨(R u90 Z2998 90),(R Z7530 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z212 1),(R Z5010 u32 32),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1063,Z6154,Z1063,Z1063⟩,⟨Z2312,(R Z6956 u88 88),Z2312,Z2312⟩,⟨Z3198,Z7730,Z3198,Z3198⟩⟩,⟨⟨(R u90 Z501 90),(R Z5262 u32 32),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1333 90),(R Z6390 u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2529 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3375⟩,⟨⟨Z696,Z5591,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6584 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2697 u100 100),(R Z7400 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4274 u86 86) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,Z5990,Z960,Z960⟩,⟨Z2116,Z6836,Z2116,Z2116⟩,⟨(R u127 Z3045 127),Z7578,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z272,(R Z5118 u102 102),Z272,Z272⟩,⟨Z1085,Z6210,Z1085,Z1085⟩,⟨Z2354,(R (R Z6987 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3226,Z7813,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5342 u86 86) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1388 u92 92),Z6438,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2546 49),(R (R Z7203 u88 88) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3452⟩,⟨⟨(R u15 Z726 15),(R Z5662 u32 32),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z6660,Z1712,Z1712⟩,⟨Z2770,(R Z7426 u92 92),Z2770,Z2770⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4538 u32 32) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z6042,Z979,Z979⟩,⟨Z2153,Z6899,Z2153,Z2153⟩,⟨(R Z3097 u44 44),(R (R (R Z7662 u44 44) u92 92) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R Z5158 u102 102),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1155,Z6298,Z1155,Z1155⟩,⟨Z2384,(R (R Z7028 u44 44) u108 108),Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z613 u108 108),(R (R Z5375 u86 86) u100 100),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1471,(R Z6478 u92 92),Z1471,Z1471⟩,⟨Z2593,(R (R Z7252 u44 44) u108 108),Z2593,Z2593⟩,Z3519⟩,⟨⟨(R u79 Z754 79),(R (R Z5724 u32 32) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,Z6702,Z1788,Z1788⟩,⟨(R u127 Z2850 127),(R (R Z7456 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩⟩,⟨⟨⟨Z156,(R (R Z4944 u86 86) u103 103),Z156,Z156⟩,⟨(R (R Z1017 u88 88) u92 92),Z6094,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2183 u108 108),Z6935,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3152 127),Z7695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5199 u86 86) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),Z6346,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2477 u44 44),Z7080,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3318⟩,⟨⟨(R u79 Z656 79),Z5436,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z6530,Z1510,Z1510⟩,⟨Z2645,(R (R Z7308 u88 88) u92 92),Z2645,Z2645⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5759 u100 100) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1879,Z6754,Z1879,Z1879⟩,⟨(R u113 Z2947 113),(R (R Z7508 u88 88) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5797 u102 102),Z864,Z864⟩,⟨(R (R Z1918 u102 102) u103 103),Z6762,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2958 113),(R Z7513 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z167 u8 8),Z4960,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z6114 u88 88),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2189,Z6942,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7708,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R (R Z5204 u86 86) u112 112),Z472,Z472⟩,⟨Z1273,(R Z6358 u88 88),Z1273,Z1273⟩,⟨(R u49 Z2513 49),(R Z7091 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3325⟩,⟨⟨Z669,(R (R Z5455 u32 32) u102 102),Z669,Z669⟩,⟨(R u90 Z1532 90),Z6548,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2669 u56 56),(R Z7318 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R (R Z5935 u44 44) u108 108),Z936,Z936⟩,⟨(R Z2001 u40 40),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3007 90),(R Z7543 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5028 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z6180 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2342,(R Z6971 u92 92),Z2342,Z2342⟩,⟨Z3208,(R (R Z7754 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5268 u100 100) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6402 u92 92),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2534 113),(R Z7176 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨Z707,(R Z5603 u32 32),Z707,Z707⟩,⟨(R (R Z1653 u88 88) u92 92),Z6608,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2727 113),(R Z7407 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4470 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z6008,Z967,Z967⟩,⟨Z2131,Z6861,Z2131,Z2131⟩,⟨(R u127 Z3057 127),(R Z7640 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5140 u32 32) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1090,Z6220,Z1090,Z1090⟩,⟨Z2360,Z6997,Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z568,(R Z5356 u86 86),Z568,Z568⟩,⟨Z1402,(R Z6454 u92 92),Z1402,Z1402⟩,⟨(R u49 Z2551 49),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3462⟩,⟨⟨(R u79 Z743 79),(R (R Z5710 u32 32) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1737,(R (R Z6674 u44 44) u108 108),Z1737,Z1737⟩,⟨Z2778,Z7434,Z2778,Z2778⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4552 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,Z6062,Z984,Z984⟩,⟨(R Z2162 u44 44),Z6907,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z7679 u44 44) u92 92) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5164 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1180 u88 88),Z6310,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7035,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3264⟩,⟨⟨Z618,(R (R (R Z5382 u86 86) u102 102) u103 103),Z618,Z618⟩,⟨Z1490,Z6494,Z1490,Z1490⟩,⟨(R u49 Z2609 49),Z7262,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3546⟩,⟨⟨(R u15 Z762 15),(R (R Z5734 u32 32) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),Z6716,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7481 u44 44) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R (R Z5807 u102 102) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1929,Z6776,Z1929,Z1929⟩,⟨Z2977,(R Z7520 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z5002 u32 32) u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1031,Z6130,Z1031,Z1031⟩,⟨Z2230,(R (R Z6947 u88 88) u92 92),Z2230,Z2230⟩,⟨Z3177,Z7720,Z3177,Z3177⟩⟩,⟨⟨Z486,(R Z5236 u32 32),Z486,Z486⟩,⟨(R u90 Z1320 90),(R Z6366 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2521 49),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3341⟩,⟨⟨Z688,(R Z5459 u32 32),Z688,Z688⟩,⟨(R u90 Z1539 90),Z6558,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2673 u56 56),Z7351,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4210 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5962,Z941,Z941⟩,⟨Z2096,(R Z6819 u92 92),Z2096,Z2096⟩,⟨(R u90 Z3011 90),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5076 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1078,Z6190,Z1078,Z1078⟩,⟨Z2347,(R (R (R Z6977 u44 44) u92 92) u108 108),Z2347,Z2347⟩,⟨Z3218,(R (R Z7762 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z536,(R Z5286 u103 103),Z536,Z536⟩,⟨Z1343,Z6414,Z1343,Z1343⟩,⟨(R u113 Z2539 113),(R Z7190 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3432⟩,⟨⟨Z717,(R (R Z5653 u32 32) u100 100),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6622,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z7413,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4520 u32 32) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,Z6018,Z972,Z972⟩,⟨Z2136,Z6883,Z2136,Z2136⟩,⟨Z3068,(R (R (R Z7647 u44 44) u92 92) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5144 u32 32) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1094,Z6232,Z1094,Z1094⟩,⟨Z2364,(R (R Z7004 u44 44) u108 108),Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5366 u32 32) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6464 u92 92),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u113 Z2571 113),(R Z7214 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3491⟩,⟨⟨(R u79 Z747 79),(R (R Z5715 u32 32) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u100 100),(R (R Z6682 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7441,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4920,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z6072,Z988,Z988⟩,⟨Z2170,Z6915,Z2170,Z2170⟩,⟨Z3124,(R Z7685 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z5179 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z6326,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7071,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5386 u86 86) u102 102) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1495,Z6504,Z1495,Z1495⟩,⟨(R u113 Z2623 113),(R (R Z7283 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3557⟩,⟨⟨(R u79 Z787 79),(R Z5742 u32 32),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1828,(R (R Z6726 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u49 Z2920 49),(R (R Z7489 u88 88) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R (R Z5813 u102 102) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1933,Z6783,Z1933,Z1933⟩,⟨Z2992,(R Z7527 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z200 1),(R Z5006 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1045,Z6146,Z1045,Z1045⟩,⟨Z2241,(R Z6951 u88 88),Z2241,Z2241⟩,⟨Z3195,(R (R Z7726 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z496,(R (R Z5259 u32 32) u102 102),Z496,Z496⟩,⟨(R u90 Z1324 90),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2526 113),Z7118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3357⟩,⟨⟨Z693,(R (R Z5469 u100 100) u112 112),Z693,Z693⟩,⟨Z1553,Z6568,Z1553,Z1553⟩,⟨(R u120 Z2686 120),(R (R Z7390 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4270 u32 32) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,Z5980,Z951,Z951⟩,⟨Z2112,Z6829,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R Z7563 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z267,(R Z5093 u102 102),Z267,Z267⟩,⟨Z1082,Z6198,Z1082,Z1082⟩,⟨Z2351,Z6982,Z2351,Z2351⟩,⟨Z3223,(R (R Z7789 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z545 79),(R Z5320 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1366,(R (R Z6432 u44 44) u108 108),Z1366,Z1366⟩,⟨(R u49 Z2543 49),Z7199,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3439⟩,⟨⟨Z721,(R Z5657 u32 32),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6654 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7423 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4531 u32 32),Z88,Z88⟩,⟨Z976,Z6030,Z976,Z976⟩,⟨Z2144,Z6892,Z2144,Z2144⟩,⟨Z3086,(R Z7651 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5152 u100 100),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1130,Z6280,Z1130,Z1130⟩,⟨Z2368,Z7012,Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨Z593,(R (R Z5371 u32 32) u86 86),Z593,Z593⟩,⟨Z1464,(R (R (R Z6474 u44 44) u92 92) u108 108),Z1464,Z1464⟩,⟨(R u113 Z2575 113),(R (R Z7243 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),(R (R Z5720 u32 32) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1771,Z6696,Z1771,Z1771⟩,⟨(R u127 (R u120 Z2837 120) 127),Z7450,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3765⟩⟩,⟨⟨⟨Z139,(R Z4939 u86 86),Z139,Z139⟩,⟨Z1000,Z6086,Z1000,Z1000⟩,⟨Z2180,(R (R Z6927 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u63 Z3136 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5196 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1257 u26 26),Z6336,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7077 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z646 79),(R Z5407 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,Z6520,Z1500,Z1500⟩,⟨(R u113 Z2634 113),Z7296,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5749 u32 32) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z7504 u88 88) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,(R Z5848 u112 112),Z925,Z925⟩,⟨Z1943,Z6791,Z1943,Z1943⟩,⟨(R u90 Z3001 90),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z5011 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,Z6158,Z1064,Z1064⟩,⟨Z2318,(R Z6957 u88 88),Z2318,Z2318⟩,⟨Z3200,(R (R Z7736 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u90 Z502 90),(R Z5263 u32 32),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1334 90),(R Z6394 u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2530 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3376⟩,⟨⟨Z697,(R (R Z5598 u32 32) u100 100),Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6586,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R Z7401 u88 88),Z2700,Z2700⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4276 u86 86) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5992,Z961,Z961⟩,⟨Z2119,Z6837,Z2119,Z2119⟩,⟨(R u127 Z3049 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u72 Z275 72),Z5126,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1086,Z6212,Z1086,Z1086⟩,⟨Z2355,Z6989,Z2355,Z2355⟩,⟨Z3227,(R (R Z7835 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z556 79),(R Z5345 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1389 u92 92),Z6442,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2547 49),(R Z7204 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3454⟩,⟨⟨(R u15 Z727 15),(R Z5678 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1723,Z6662,Z1723,Z1723⟩,⟨Z2773,(R (R (R Z7429 u44 44) u92 92) u108 108),Z2773,Z2773⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4540 u32 32) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R Z6046 u88 88),Z980,Z980⟩,⟨Z2154,Z6902,Z2154,Z2154⟩,⟨Z3099,(R Z7665 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z5159 u102 102),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1167,Z6300,Z1167,Z1167⟩,⟨Z2393,(R (R Z7029 u44 44) u108 108),Z2393,Z2393⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5376 u86 86) u100 100),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1478,(R Z6480 u92 92),Z1478,Z1478⟩,⟨Z2594,Z7253,Z2594,Z2594⟩,Z3521⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5728 u32 32) u103 103) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,Z6706,Z1789,Z1789⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7459,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3793⟩⟩,⟨⟨⟨Z161,(R Z4946 u86 86),Z161,Z161⟩,⟨(R (R Z1018 u88 88) u92 92),Z6096,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2185 u108 108),Z6936,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3153 127),Z7696,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5200 u86 86) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),Z6348,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7083 u88 88) u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3320⟩,⟨⟨(R u79 Z657 79),(R Z5443 u32 32),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z6532,Z1520,Z1520⟩,⟨Z2647,(R Z7309 u88 88),Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5773 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,Z6755,Z1886,Z1886⟩,⟨(R u113 Z2952 113),(R (R Z7509 u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R (R Z5798 u102 102) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6765 u88 88),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2961,(R Z7514 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z172 72),Z4965,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1023,Z6118,Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6943,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),Z7709,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z5206 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1274,(R Z6360 u88 88),Z1274,Z1274⟩,⟨(R u49 Z2514 49),(R Z7094 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3326⟩,⟨⟨Z671,(R (R Z5456 u32 32) u103 103),Z671,Z671⟩,⟨(R u90 Z1533 90),(R (R Z6550 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2670 u56 56),(R Z7333 u92 92),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4148 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z5954,Z937,Z937⟩,⟨(R Z2002 u40 40),(R Z6803 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3008,(R Z7544 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z232 65),Z5040,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z6182,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2343,(R Z6972 u92 92),Z2343,Z2343⟩,⟨Z3211,(R (R Z7759 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),(R Z5275 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1339 90),Z6408,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2535 113),(R (R Z7183 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨Z714,(R (R Z5604 u32 32) u112 112),Z714,Z714⟩,⟨(R Z1656 u88 88),(R (R Z6610 u44 44) u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2731 113),(R Z7408 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4472 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R (R Z6010 u44 44) u108 108),Z969,Z969⟩,⟨Z2133,(R (R Z6875 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z7641 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5141 u32 32),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1091,Z6222,Z1091,Z1091⟩,⟨Z2361,Z6998,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R Z7846 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z577,(R (R (R Z5363 u32 32) u86 86) u100 100),Z577,Z577⟩,⟨Z1403,(R Z6456 u92 92),Z1403,Z1403⟩,⟨(R u113 Z2568 113),(R Z7211 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3465⟩,⟨⟨(R u79 Z744 79),(R (R Z5711 u32 32) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6676 u44 44) u108 108),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2779 u56 56),Z7435,(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4554 u100 100) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z6064,Z985,Z985⟩,⟨Z2167,Z6908,Z2167,Z2167⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7680 u44 44) u92 92) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5174 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1183,Z6312,Z1183,Z1183⟩,⟨(R Z2399 u102 102),Z7036,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5383 u86 86) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,Z6496,Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z7263,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3547⟩,⟨⟨(R u15 Z765 15),(R Z5736 u32 32),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1817 u103 103),(R Z6717 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z7482 u44 44) u108 108),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),(R Z5809 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1930,(R Z6779 u88 88),Z1930,Z1930⟩,⟨(R Z2989 u26 26),(R Z7521 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z5003 u32 32) u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1032,Z6132,Z1032,Z1032⟩,⟨(R Z2236 u108 108),(R Z6948 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R (R Z7723 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z488 90),(R Z5247 u32 32),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1321 90),(R Z6372 u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2522 49),(R Z7114 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3351⟩,⟨⟨Z689,(R (R Z5460 u32 32) u112 112),Z689,Z689⟩,⟨Z1542,Z6562,Z1542,Z1542⟩,⟨(R u120 Z2678 120),(R (R Z7365 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4212 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z5970,Z948,Z948⟩,⟨Z2107,(R (R (R Z6824 u44 44) u92 92) u108 108),Z2107,Z2107⟩,⟨Z3012,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5077 u32 32) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1079,Z6192,Z1079,Z1079⟩,⟨Z2348,(R Z6979 u92 92),Z2348,Z2348⟩,⟨Z3220,Z7764,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z539 79),(R Z5287 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1349,Z6418,Z1349,Z1349⟩,⟨(R u113 Z2540 113),Z7191,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3433⟩,⟨⟨Z718,(R (R Z5654 u32 32) u102 102),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6624,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z7414,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4522 u32 32) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z6022,Z973,Z973⟩,⟨Z2141,Z6884,Z2141,Z2141⟩,⟨Z3071,(R Z7648 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R Z5146 u32 32),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1095,Z6256,Z1095,Z1095⟩,⟨Z2365,Z7007,Z2365,Z2365⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z589 u44 44),(R (R Z5367 u32 32) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6470 u92 92),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2572 113),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3493⟩,⟨⟨(R u79 Z748 79),(R (R Z5716 u32 32) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),(R (R Z6684 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2806,Z7442,Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4921 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z6078,Z989,Z989⟩,⟨Z2171,Z6916,Z2171,Z2171⟩,⟨(R u63 Z3126 63),(R Z7687 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5183 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1247,Z6328,Z1247,Z1247⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7072,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5388 u86 86) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z6512,Z1496,Z1496⟩,⟨(R u113 Z2624 113),(R (R Z7284 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3559⟩,⟨⟨(R u79 (R u72 Z789 72) 79),(R (R Z5743 u32 32) u112 112),(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1834,Z6729,Z1834,Z1834⟩,⟨(R u49 Z2921 49),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5816 u102 102),Z917,Z917⟩,⟨Z1934,Z6785,Z1934,Z1934⟩,⟨(R u90 Z2995 90),(R Z7528 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z201 1),(R Z5007 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1046,(R (R Z6150 u44 44) u108 108),Z1046,Z1046⟩,⟨Z2295,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2295,Z2295⟩,⟨Z3196,Z7727,Z3196,Z3196⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5260 u32 32) u103 103),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1331 90),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2527 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3359⟩,⟨⟨Z694,(R Z5472 u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6578,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,Z7395,Z2688,Z2688⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4271 u32 32) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,(R Z5982 u92 92),Z952,Z952⟩,⟨Z2113,Z6830,Z2113,Z2113⟩,⟨(R u63 Z3031 63),(R Z7564 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z268 u8 8),Z5101,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1083,Z6202,Z1083,Z1083⟩,⟨Z2352,Z6983,Z2352,Z2352⟩,⟨Z3224,(R (R Z7808 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z550 79),(R Z5326 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,Z6434,Z1381,Z1381⟩,⟨(R u49 Z2544 49),Z7200,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3446⟩,⟨⟨Z722,(R (R Z5659 u32 32) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6656 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z7424 u92 92),Z2750,Z2750⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4534 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z977,Z6034,Z977,Z977⟩,⟨Z2145,(R (R Z6896 u44 44) u108 108),Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R (R (R Z7655 u44 44) u92 92) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z5153 u100 100) u112 112),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1135,(R Z6294 u88 88),Z1135,Z1135⟩,⟨Z2380,Z7014,Z2380,Z2380⟩,(R u127 Z3256 127)⟩,⟨⟨Z602,(R (R Z5372 u32 32) u86 86),Z602,Z602⟩,⟨Z1465,(R (R (R Z6475 u44 44) u92 92) u108 108),Z1465,Z1465⟩,⟨(R u113 Z2576 113),Z7246,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3500⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5721 u32 32) u102 102) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1772,Z6698,Z1772,Z1772⟩,⟨(R u127 (R u120 Z2841 120) 127),Z7451,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R (R Z4941 u32 32) u86 86),Z141,Z141⟩,⟨Z1006,Z6088,Z1006,Z1006⟩,⟨Z2181,(R Z6932 u88 88),Z2181,Z2181⟩,⟨(R u63 Z3140 63),Z7693,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5197 u32 32) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),Z6338,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7078,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R u79 Z647 79),(R Z5432 u32 32),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,Z6522,Z1508,Z1508⟩,⟨(R u113 Z2635 113),Z7297,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5752 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,(R Z6750 u88 88),Z1873,Z1873⟩,⟨(R u113 Z2943 113),(R (R Z7506 u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5864 u112 112),Z926,Z926⟩,⟨Z1944,Z6792,Z1944,Z1944⟩,⟨Z3002,(R Z7537 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5012 u100 100) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,Z6162,Z1069,Z1069⟩,⟨Z2319,Z6961,Z2319,Z2319⟩,⟨Z3201,Z7739,Z3201,Z3201⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z5264 u32 32) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6396 u88 88),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨Z702,(R (R Z5599 u32 32) u102 102),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6588,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R Z7402 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4326 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z964,Z5994,Z964,Z964⟩,⟨Z2121,(R (R Z6843 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z7633 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z5127 u32 32),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1087,(R (R Z6214 u44 44) u108 108),Z1087,Z1087⟩,⟨Z2357,Z6990,Z2357,Z2357⟩,⟨(R u63 Z3232 63),(R (R Z7836 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5350 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1390 u92 92),Z6444,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2548 49),(R Z7205 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3456⟩,⟨⟨(R u15 Z731 15),Z5707,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1733,Z6668,Z1733,Z1733⟩,⟨(R Z2775 u56 56),(R Z7430 u92 92),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4546 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z981,Z6050,Z981,Z981⟩,⟨Z2155,(R Z6903 u88 88),Z2155,Z2155⟩,⟨Z3108,(R (R (R Z7673 u44 44) u92 92) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z5160 u102 102),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1176 u88 88),(R Z6302 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7030 u44 44) u108 108),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z5378 u86 86) u100 100) u112 112),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1480,(R Z6482 u92 92),Z1480,Z1480⟩,⟨(R u49 Z2597 49),Z7254,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3522⟩,⟨⟨(R u79 Z757 79),(R (R Z5730 u32 32) u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6710,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7460,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4951 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1019 u88 88),Z6098,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2186 u108 108),Z6937,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z5201 u86 86),Z455,Z455⟩,⟨(R u90 Z1265 90),(R Z6350 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2509 49),(R Z7084 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3322⟩,⟨⟨(R u79 Z658 79),Z5447,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u26 26),Z6534,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2655,(R Z7311 u88 88),Z2655,Z2655⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5779 u100 100) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,(R (R Z6759 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u113 Z2953 113),(R (R Z7510 u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28711 ok28711)
