import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 6567788569145960087572) (lf 90117)) (node (lf 6912663591) (lf 1134996726765027356) (lf 945863679390810172) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 136347495596056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1004396185324437524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3326259) (lf 882796790993436708) (lf 13624254603)) (node (lf 11745452175) (lf 107214866645050) (lf 8560280157574954451026) (lf 11745452175)) (node (lf 64327672045651) (lf 9298167905236374257692) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194343) (lf 1099000915765919782) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 1098997064119549988) (lf 7748434236364146507923)) (node (lf 134152768102578) (lf 1080943082922508304) (lf 134152768102578) (lf 134152768102578)) (node (lf 136354476007638) (lf 1116991671688036404) (lf 136354476007638) (lf 136354476007638)) (node (lf 1135041812513980596) (lf 1044957722250641476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572230797) (lf 89619862028304) (lf 9002902914162754109482) (lf 121506572230797)) (node (lf 33538661785629) (lf 1080949679992307736) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517664) (lf 8265123242996786741326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846250203) (lf 801717702841630732) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3260685) (lf 7969795161945964691476) (lf 1204363)) (node (lf 7046897701) (lf 963864889196724268) (lf 1062970465587003452) (lf 7046897701)) (node (lf 1810629) (lf 6641602571436743295004) (lf 1810629) (lf 1810629)) (node (lf 136355080093924) (lf 1004421474092253204) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049483) (lf 3178821) (lf 990885382684229668) (lf 95118293049483)) (node (lf 1974417) (lf 119859854393416) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632852) (lf 6863008545114027376684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 1004421476105519154) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771907383428) (lf 3441009) (lf 8560090982201348735014) (lf 85771907383428)) (node (lf 135802102669479) (lf 783705504831881232) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 9150666023434607001652) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 972888576562495562) (lf 16577781943) (lf 16577781943))) (node (node (lf 221199) (lf 107214061027352) (lf 990889780730888242) (lf 221199)) (node (lf 565315) (lf 810743593928343576) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1117024657037197396) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 765688906493804556) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 990873288056471572) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1080959579020197934) (lf 8707809066472044118084) (lf 6862972516324592599178)) (node (lf 13893165199) (lf 8264952078723155656732) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 14965768228) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3342667) (lf 990893079265738788) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 123156241842260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164759) (lf 1135001672419541036) (lf 135804116164759) (lf 135804116164759)) (node (lf 7718199347) (lf 1062950674377728056) (lf 7718199347) (lf 7718199347))) (node (node (lf 5972893717) (lf 3219847) (lf 8117450189224807006246) (lf 5972893717)) (node (lf 8120639541) (lf 79170474934288) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 1135009369000935482) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 1062972121699680338) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826959) (lf 117660831105048) (lf 9003074055346641010738) (lf 1826959)) (node (lf 1630279) (lf 1116991671687872536) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 127558314950719) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 1044912086343712780) (lf 1056863) (lf 1056863)))) (node (node (node (lf 891803995751956615) (lf 3522857) (lf 8560235087493820203028) (lf 891803995751956615)) (node (lf 11068532865973856059428) (lf 107214598209590) (lf 9002983994349209714758) (lf 11068532865973856059428)) (node (lf 102157552558725185994768402) (lf 1134992876326420508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15906726061) (lf 129757338239012) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187981) (lf 3211609) (lf 990899676335603748) (lf 1187981)) (node (lf 33538930286629) (lf 1135030264486920288) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106505241) (lf 1080959575597318190) (lf 48934106505241) (lf 48934106505241)) (node (lf 112434676557187077582389300) (lf 127550328660028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14698111115) (lf 89619861536784) (lf 7969822195638356869162) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8855446040869469945872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 981902372551442504) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360920) (lf 1098999263142838335) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 319523) (lf 878301993364799516) (lf 7969903268128231079992) (lf 319523)) (node (lf 57729259987013) (lf 117653516124184) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1004413776973873164) (lf 16443547845) (lf 16443547845)) (node (lf 2023647) (lf 8707854071681992327180) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 7748380189865518874644) (lf 155659)) (node (lf 819750800901554310) (lf 810742501865848876) (lf 1062957271447273532) (lf 819750800901554310)) (node (lf 129207314800843) (lf 1080981565829988376) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161895) (lf 1004403881905946644) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624500363) (lf 3473719) (lf 972868784883023908) (lf 13624500363)) (node (lf 96218744414351) (lf 1008908582051905594) (lf 8560280160873489334360) (lf 96218744414351)) (node (lf 64327135158293) (lf 6641611587432091074604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040911023) (lf 909820589593149482) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 3162467) (lf 1062977062656868388) (lf 46731190542357)) (node (lf 1499191) (lf 702640711539064848) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 981883680853753908) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121147495) (lf 909835982755938374) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572181645) (lf 1008895936393117712) (lf 9002956957358282653738) (lf 121506572181645)) (node (lf 11658617006051033448476) (lf 810742494416699416) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101305049) (lf 981902372551442516) (lf 15101305049) (lf 15101305049)) (node (lf 2072701) (lf 972854491231846412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3457297) (lf 7231952420594004721684) (lf 1597587)) (node (lf 1400875) (lf 1116987276527599660) (lf 1099008059235991612) (lf 1400875)) (node (lf 1810573) (lf 8043555121041219354652) (lf 1810573) (lf 1810573)) (node (lf 7315742795) (lf 1044957719029415956) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3293509) (lf 97860561813540) (lf 10537279629)) (node (lf 63225610018867) (lf 136352529055816) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426915254295) (lf 94563637723180) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177961) (lf 882806688410271800) (lf 16175177961) (lf 16175177961))) (node (node (lf 98966516703364) (lf 3539313) (lf 8560118003799113007142) (lf 98966516703364)) (node (lf 1107986675685277862) (lf 7600869285471334072336) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 1008906378532159542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393833) (lf 1044946171204460618) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 778263) (lf 107214597963800) (lf 9002920932959310135346) (lf 778263)) (node (lf 1614019) (lf 95663149137944) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9298140915524447191126) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 8560054939110678544396) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 107762072780933) (lf 3522845) (lf 7305793440084505690132) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 1135014320159031342) (lf 8707836088069808390212) (lf 8633913991695749628042)) (node (lf 1974479) (lf 9297978754052024352796) (lf 1974479) (lf 1974479)) (node (lf 68727060930661) (lf 122608834625572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706443) (lf 3490127) (lf 107756703416356) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 136352529055828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 9298140892434703007788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 107758515421244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946378259) (lf 3473789) (lf 9002956955159259398182) (lf 1946378259)) (node (lf 136901614297269) (lf 1080943082922901520) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492374438441861204) (lf 113255335444552) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905775456441) (lf 1004423677678944344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214830097) (lf 131952334995480) (lf 1062950674377441336) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 963870381587218456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 747674510333100044) (lf 7047258149) (lf 7047258149)) (node (lf 1007711) (lf 7969876222341210996748) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4899151889) (lf 3326251) (lf 8707836061681529323540) (lf 4899151889)) (node (lf 130303739125901) (lf 1008906383028650038) (lf 9003056051943247773766) (lf 130303739125901)) (node (lf 120410953375891) (lf 963856087936303132) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177901) (lf 1004400584578973734) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 3440987) (lf 972886377069330468) (lf 3422740499)) (node (lf 64325255864357) (lf 702640708586242064) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 819754093865517108) (lf 53332287332377) (lf 53332287332377)) (node (lf 112434676557187076642734132) (lf 134155384815676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 51129237069845) (lf 774708755769425936) (lf 9002839863767970807850) (lf 51129237069845)) (node (lf 138001260044443) (lf 9298275985030361579536) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 1117012562409111624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302006923448) (lf 1062977070374420584) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1400995) (lf 89620667236380) (lf 9002956965054864048184) (lf 1400995)) (node (lf 7047028807) (lf 136347495497752) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 1004421473555382284) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 747678904554389524) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 9002758786880050085908) (lf 1138821)) (node (lf 8486322024707295297670) (lf 837764099630121004) (lf 972892974139195452) (lf 8486322024707295297670)) (node (lf 1941707) (lf 1080983764853276696) (lf 1941707) (lf 1941707)) (node (lf 8121098345) (lf 1004410478975811604) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740152582149) (lf 3391803) (lf 1098969576328445988) (lf 24740152582149)) (node (lf 1433773) (lf 1135009371618508858) (lf 9003056061838852423768) (lf 1433773)) (node (lf 64327403610181) (lf 810742495758942252) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242088) (lf 1098971775352168490) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 765703200144965670) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 9150287701274697891856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 1135006070466052148) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986667575) (lf 1004421477447696454) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084556) (lf 1116982327450206224) (lf 8707854088174666743850) (lf 990879889489084556)) (node (lf 516155) (lf 927836086473162776) (lf 516155) (lf 516155)) (node (lf 15101272225) (lf 1135024762163740756) (lf 15101272225) (lf 15101272225)) (node (lf 68727329366109) (lf 1098955282677268492) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 172037) (lf 3277077) (lf 7969822183543728963604) (lf 172037)) (node (lf 32438747488267) (lf 878301994572759086) (lf 8560181070686570725444) (lf 32438747488267)) (node (lf 1062970471896088716) (lf 783712102706954268) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040960235) (lf 91265840758820) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 3227975) (lf 990889780730806308) (lf 11611119757)) (node (lf 63225878470707) (lf 981897981551394894) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 1080958476085690412) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952553) (lf 909828286174543928) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838921751) (lf 3375481) (lf 909818389160493094) (lf 5838921751)) (node (lf 1515577) (lf 8264952072126085890064) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 9150666024534118629430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528305946681) (lf 1098989367538212938) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319063) (lf 10939334680) (lf 9002956961756329164850) (lf 1319063)) (node (lf 1613893) (lf 819754091852234776) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 9298276023513268551766) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975724) (lf 828739301277106188) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 8560172037099036901396) (lf 2617368583)) (node (lf 59926403964965) (lf 1008905283517022260) (lf 8707908145663846449220) (lf 59926403964965)) (node (lf 1974497) (lf 9297996768450533867548) (lf 1974497) (lf 1974497)) (node (lf 13429734148749317144620) (lf 122609640030244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 118753161871396) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 1117010368419266646) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 9150666019036560490540) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315699) (lf 111057050353724) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 3383707) (lf 8560280133385698639910) (lf 6107389979)) (node (lf 1531963) (lf 8043708236831480463376) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 1080977167783411784) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283577) (lf 1062972122102333528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6509830161) (lf 138551552344088) (lf 7969876246530466807864) (lf 6509830161)) (node (lf 118211393151111) (lf 1135007169977434136) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 828739303625916428) (lf 7852564549) (lf 7852564549)) (node (lf 2105595) (lf 8560181039900245147660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1138699) (lf 3359023) (lf 9003001981259928535060) (lf 1138699)) (node (lf 25841409253391) (lf 1116992774085738550) (lf 9002983996548232970314) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1116978477548601372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980484269) (lf 909818390569893926) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 3244381) (lf 1098989367538040868) (lf 10403094675)) (node (lf 64325524299797) (lf 819734300642705424) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769417) (lf 837768492375031860) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028069) (lf 1004413780731969604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51131384569877) (lf 810737552788455440) (lf 990885382684377130) (lf 51131384569877)) (node (lf 137451504222362) (lf 819740897712504856) (lf 137451504222362) (lf 137451504222362)) (node (lf 778327) (lf 1117024657037197384) (lf 778327) (lf 778327)) (node (lf 8389615675) (lf 1099008059235991647) (lf 8389615675) (lf 8389615675))) (node (node (lf 6778363941) (lf 963877533110681628) (lf 9002983986652628320312) (lf 6778363941)) (node (lf 7047159881) (lf 981897974504865816) (lf 7047159881) (lf 7047159881)) (node (lf 16577798375) (lf 1044957718492545036) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 81367887282196) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 9002776801278559600660) (lf 1138823)) (node (lf 466983) (lf 107213927022636) (lf 1044953867785797692) (lf 466983)) (node (lf 13624713357) (lf 1135030259721961496) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803301) (lf 1004413777510744084) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997286160605194) (lf 3277117) (lf 882798990016725028) (lf 9887652997286160605194)) (node (lf 1974447) (lf 10939433032) (lf 9003074085033454960744) (lf 1974447)) (node (lf 51132995510293) (lf 8043591158634331406380) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657395039200723048) (lf 1004410480989077554) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83418980840616371656237060) (lf 3342701) (lf 801731997163995174) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 774698306382430224) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 8855419039062914973748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 270359) (lf 107212852920344) (lf 8560118010396182773810) (lf 270359)) (node (lf 2105529) (lf 1008900880973791256) (lf 2105529) (lf 2105529)) (node (lf 876647) (lf 1135026961187029076) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419804) (lf 7969741114352389636108) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 9002839851673342902292) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 95668451049518) (lf 8560199085085080240196) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 810733699665920028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943819) (lf 122607492284452) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3195211) (lf 882806686598234148) (lf 3154239499)) (node (lf 133602945179827) (lf 1135020368882270286) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 963864884029325356) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679251) (lf 990893079467360312) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 3473785) (lf 1062940778772791334) (lf 14429642887)) (node (lf 3825655833) (lf 9150404794865009737744) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 1135009369000837178) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950812216) (lf 1004423677276291154) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269903) (lf 10939432984) (lf 8560280139982768406578) (lf 1269903)) (node (lf 11953940559313576148996) (lf 963869282075574296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 9298276025712291807322) (lf 1990851) (lf 1990851)) (node (lf 1153060609204256988) (lf 8707691942095406694412) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 8117459186528457113620) (lf 13355835527)) (node (lf 33538124849165) (lf 837769597188259894) (lf 7969939304621831503942) (lf 33538124849165)) (node (lf 1728595) (lf 981870486714122268) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 122610311200804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784716) (lf 3408215) (lf 134148203708452) (lf 1224996691971784716)) (node (lf 64325524299827) (lf 1080983770423492698) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348809) (lf 927837185985019950) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 118753631862844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698127515) (lf 3539327) (lf 7231925411090868355114) (lf 14698127515)) (node (lf 67624059232299) (lf 1116971880478834704) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 123151745450056) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956185305) (lf 1044956066809110620) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1319057) (lf 878297595318222876) (lf 7748524324844804292664) (lf 1319057)) (node (lf 1035941177349128326) (lf 1008908577555300376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443580645) (lf 882782499154460684) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 8117540246923703418892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 5033517067) (lf 3506479) (lf 765703198936973348) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 107214866546746) (lf 8117540285406610391122) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 9150566931048665137180) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 990883183862710310) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3318163) (lf 1098993765584617508) (lf 14161207443)) (node (lf 134702591025331) (lf 79170474541072) (lf 134702591025331) (lf 134702591025331)) (node (lf 103972048137830297584173128) (lf 963869282075738164) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1135043461982863588) (lf 1004421477313478724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736280084) (lf 878304191582781456) (lf 7305793452179133595690) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 85767544340504) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1008919572671791182) (lf 1827031) (lf 1827031)) (node (lf 16980599003) (lf 7969660049559096819724) (lf 16980599003) (lf 16980599003))) (node (node (lf 1368103) (lf 1008913529384468508) (lf 8707908139066776682552) (lf 1368103)) (node (lf 12175328519692063694914) (lf 117653516222488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911015) (lf 81370236092436) (lf 16040911015) (lf 16040911015)) (node (lf 2105597) (lf 990873288056274964) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 155653) (lf 2105585) (lf 6789149498030877360148) (lf 155653)) (node (lf 100617059360903) (lf 1135014318951071772) (lf 972885277557686332) (lf 100617059360903)) (node (lf 14698537163) (lf 138546787287064) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 801722103908155412) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3375413) (lf 891803990382395428) (lf 11476787339)) (node (lf 16040452267) (lf 963872585778118714) (lf 9003002015344788996178) (lf 16040452267)) (node (lf 51132995624981) (lf 9150666010240467468316) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040943823) (lf 882798991828877354) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3490145) (lf 1044956066809085988) (lf 1220629)) (node (lf 1098979476296319124) (lf 1116971880478343184) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15034163414) (lf 1135006070465953844) (lf 15034163414) (lf 15034163414)) (node (lf 1135043461982748852) (lf 1062957271447494724) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88521223348365) (lf 107212048072720) (lf 9002920928561263624234) (lf 88521223348365)) (node (lf 68723570810925) (lf 1116978477548142616) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095537184) (lf 9298140911126400680014) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846250171) (lf 828739301008506892) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3293453) (lf 8560090972305744085012) (lf 1335435)) (node (lf 860197) (lf 981879287706239020) (lf 1098999263142838332) (lf 860197)) (node (lf 1941701) (lf 6862963500321660567580) (lf 1941701) (lf 1941701)) (node (lf 136355549880550) (lf 990873288258060308) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10537246859) (lf 3195205) (lf 1044928579017981988) (lf 10537246859)) (node (lf 131953073684624) (lf 123156241842248) (lf 131953073684624) (lf 131953073684624)) (node (lf 102762974726248130400518164) (lf 819749695013699628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194345) (lf 1044957721042681906) (lf 16175194345) (lf 16175194345))) (node (node (lf 98966516703378) (lf 3457393) (lf 9002812839971183280166) (lf 98966516703378)) (node (lf 100617327796375) (lf 783705505637187600) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 9298239976024551850036) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 1004421477716131914) (lf 16577650871) (lf 16577650871))) (node (node (lf 778267) (lf 98966985670680) (lf 1044932977064640562) (lf 778267)) (node (lf 581699) (lf 819750793317302296) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1135043453861691476) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 7231889365801174908940) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 1044916484390223892) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 1080971124630487086) (lf 9002956971651933814852) (lf 8633913991695816810658)) (node (lf 16040714383) (lf 8855247889082935050268) (lf 16040714383) (lf 16040714383)) (node (lf 9224444023324234301610) (lf 107758515421220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3359055) (lf 1044936275599491108) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 123158389325908) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 8265105209906579554348) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1062972119954849848) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155865) (lf 3375485) (lf 8560172046994641551398) (lf 5973155865)) (node (lf 66524279119897) (lf 963849490866438160) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555767837) (lf 8265105217603160948794) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554777) (lf 1098993765584724050) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999887088542466190) (lf 119859854393368) (lf 972878680487854136) (lf 999887088542466190)) (node (lf 47834058006599) (lf 1135006070465789976) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 666609717040283660) (lf 7315726437) (lf 7315726437)) (node (lf 1056831) (lf 1062926485121630220) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1677860871) (lf 3162411) (lf 9002956945263654748180) (lf 1677860871)) (node (lf 11068532865973856010252) (lf 963877534855512118) (lf 8560280150977884684358) (lf 11068532865973856010252)) (node (lf 102158438002440724053245970) (lf 7896134290838605381660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091621) (lf 134148203995172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3277145) (lf 1044942872669356068) (lf 1204243)) (node (lf 33538930286613) (lf 1117024659922944112) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882073) (lf 1116988373153153070) (lf 66526426882073) (lf 66526426882073)) (node (lf 112434676557187077582258228) (lf 127558314950716) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14698373275) (lf 107212047581200) (lf 8117396148228301717546) (lf 14698373275)) (node (lf 102816351084699) (lf 9150593946049359642640) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 1008923970718318664) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360888) (lf 1098999263142862940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 352291) (lf 837759151358033948) (lf 7969939296925250109496) (lf 352291)) (node (lf 4899528773) (lf 119852807815192) (lf 4899528773) (lf 4899528773)) (node (lf 1099008067021611204) (lf 945832893937762316) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 7969741118750436147220) (lf 286739)) (node (lf 1035927981531652258) (lf 878300894926897196) (lf 1098986069003108412) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1117010363385823256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755017) (lf 81370236289044) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3506487) (lf 990883183660941348) (lf 1155085)) (node (lf 131403384971431) (lf 1008913531397734458) (lf 8707854113463434182744) (lf 131403384971431)) (node (lf 51133264076869) (lf 6862972516317008347180) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040714415) (lf 1004418177033715754) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801155093) (lf 3309923) (lf 1099005860212703268) (lf 46732801155093)) (node (lf 30239992635415) (lf 702640712344371216) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833497) (lf 1008905279020630068) (lf 16644833497) (lf 16644833497)) (node (lf 8121147479) (lf 1004413780866187334) (lf 8121147479) (lf 8121147479))) (node (node (lf 720662262378037388) (lf 1008913528579162128) (lf 8117540263416377835562) (lf 720662262378037388)) (node (lf 11658900734477227950124) (lf 819749693805658136) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 17248821469) (lf 1008923970718318676) (lf 17248821469) (lf 17248821469)) (node (lf 68727732019293) (lf 990868890009763852) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 7305739396888977145876) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1135001675037114412) (lf 7748524331441874059332) (lf 32438747504683)) (node (lf 1941645) (lf 8264916049926136627228) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293049477) (lf 3342661) (lf 882803388063301668) (lf 95118293049477)) (node (lf 32439150206995) (lf 138551552344136) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215151174) (lf 963864884029227052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952557) (lf 1004410481391730744) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 3277173) (lf 8707691956389057855526) (lf 1237015)) (node (lf 1107986675685277846) (lf 810727103401459728) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191345281055680184474) (lf 1116992771199664182) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621122665) (lf 1044957722653294666) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 516111) (lf 102258473984024) (lf 7969939293626715226162) (lf 516111)) (node (lf 1630403) (lf 1008901980485435416) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 8707628891700623392780) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3359007) (lf 7748515297854340235284) (lf 1105927)) (node (lf 1417261) (lf 819754099167117364) (lf 9002983993249698086980) (lf 1417261)) (node (lf 1695889) (lf 837755297430192156) (lf 1695889) (lf 1695889)) (node (lf 68727060930605) (lf 111057050353700) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3162451) (lf 108856349261860) (lf 11745222791)) (node (lf 1482805) (lf 138551552344148) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 8855446056262632734764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880275) (lf 122608700391484) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 3506557) (lf 8117540261217354580006) (lf 3959660571)) (node (lf 16711622839) (lf 1116971880478736400) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406669852) (lf 963883575726948424) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775325369) (lf 1044953867785855064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6509830173) (lf 131954482479128) (lf 1098979471933276216) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1008906378532012056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1004393985764278284) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 8560172032700990390284) (lf 974959) (lf 974959)))) (node (node (node (lf 598033) (lf 3375405) (lf 9002983966861419020308) (lf 598033)) (node (lf 15906218125) (lf 1008913531129298998) (lf 9003074066341757288518) (lf 15906218125)) (node (lf 133605092909203) (lf 981870486714220572) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980484325) (lf 122606687060006) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 3490139) (lf 1044943972181000228) (lf 5570256915)) (node (lf 64325255864341) (lf 774698303697911824) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426865737) (lf 7896026217641687826484) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028083) (lf 891820484734795844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129505521677) (lf 878296495001272336) (lf 882798990016872490) (lf 51129505521677)) (node (lf 102816283967642) (lf 774704900767711256) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 1080987063388209224) (lf 1826911) (lf 1826911)) (node (lf 9445854496202495295672) (lf 1099005860212703295) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1466531) (lf 107212853280796) (lf 8117540271112959230008) (lf 1466531)) (node (lf 57730333745221) (lf 138546787188760) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 990868890211549196) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 765693303332306964) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 6789167512429386874900) (lf 1204357)) (node (lf 3825524773) (lf 94562832187427) (lf 1044950569250865212) (lf 3825524773)) (node (lf 1663117) (lf 1135026961187029016) (lf 1663117) (lf 1663117)) (node (lf 7584161865) (lf 891794096455729172) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3440955) (lf 801734195516096548) (lf 24740957921293)) (node (lf 11745468561) (lf 1135014320964337722) (lf 9003074076237361938520) (lf 11745468561)) (node (lf 48933972254741) (lf 7600869300864496861228) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323242088) (lf 1004403883919212594) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 8117333095634495160358) (lf 83418980840616371656237074)) (node (lf 93696104730989123407855654) (lf 9297861653864642740240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 8265105214304626065460) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130803) (lf 990900776048754758) (lf 16712130803) (lf 16712130803))) (node (node (lf 990878240020267148) (lf 1116999919636250640) (lf 9003001993354556440618) (lf 990878240020267148)) (node (lf 516151) (lf 94563637493784) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 1008926169741606996) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727329366077) (lf 6272640659568023879692) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 303109) (lf 3293461) (lf 8117396136133673811988) (lf 303109)) (node (lf 58827831894059) (lf 837765199141748782) (lf 8707755023276515573828) (lf 58827831894059)) (node (lf 1695823) (lf 9297942725255005323292) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 122606686879780) (lf 16846266603) (lf 16846266603))) (node (node (lf 6346382602072256233604) (lf 3260743) (lf 1044932977064558628) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 1008919577168183374) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 1116987273641525292) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974505) (lf 1004413779926663224) (lf 1974505) (lf 1974505))) (node (node (lf 12282159251) (lf 3408249) (lf 972868784883204134) (lf 12282159251)) (node (lf 3825655861) (lf 8855247882485865283600) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 102260219117626) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 1099000918181838922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319055) (lf 13086818328) (lf 8117540267814424346674) (lf 1319055)) (node (lf 55531042054213) (lf 837768490630152216) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 8855446081551400173658) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975708) (lf 7969822179145682452492) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 8707745989688981749780) (lf 4764917767)) (node (lf 33538124898317) (lf 1080962877555081268) (lf 9003056050843736145988) (lf 33538124898317)) (node (lf 1843345) (lf 927827290380369948) (lf 1843345) (lf 1843345)) (node (lf 13429788193594314407980) (lf 118753631862820) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1187857) (lf 3391829) (lf 120952453562404) (lf 1187857)) (node (lf 64325255864371) (lf 1135024766928781398) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603593) (lf 9298276000423524368428) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 122609103093820) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 3441023) (lf 9003001991155533185062) (lf 10537361555)) (node (lf 33539064487979) (lf 981863889644453904) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441811996) (lf 1117005965339246664) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238745) (lf 1098997064119550015) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805813393) (lf 774708756574732316) (lf 8117450199120411656248) (lf 10805813393)) (node (lf 127008023044231) (lf 102259413696536) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 1004403881369075724) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 9002902897670079692812) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2885787659) (lf 3408175) (lf 8707908119275567382548) (lf 2885787659)) (node (lf 61026049810471) (lf 1135007172595253302) (lf 9003002010946742485066) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1134992876326518812) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298240007368016167084) (lf 1004413778718703654) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3277149) (lf 972892974139195428) (lf 12013707411)) (node (lf 64324987297813) (lf 837748699420622864) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287234073) (lf 8855274923874838855732) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104933028021) (lf 945863680263340100) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51131384569869) (lf 819744752043212816) (lf 1044928579018129450) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 837755296490422296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 1135043453861691464) (lf 778319) (lf 778319)) (node (lf 8255135803) (lf 666609713080860684) (lf 8255135803) (lf 8255135803))) (node (node (lf 3557072901) (lf 981874339434151964) (lf 8560280143281303289912) (lf 3557072901)) (node (lf 1663051) (lf 1008919572671741976) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1062926485121916940) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 882786895388770324) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 6789203541226405904404) (lf 1204359)) (node (lf 7046897703) (lf 927836092177694764) (lf 1062968266563715132) (lf 7046897703)) (node (lf 15906611403) (lf 1117024657037197336) (lf 15906611403) (lf 15906611403)) (node (lf 1117024664621465828) (lf 945837291984273428) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997285959254020) (lf 3326269) (lf 909820588183601188) (lf 9887652997285959254020)) (node (lf 1417361) (lf 13086916680) (lf 1417361) (lf 1417361)) (node (lf 64327672045589) (lf 8264952087519248678956) (lf 64327672045589) (lf 64327672045589)) (node (lf 1657395039200706664) (lf 891810589130145842) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 99516339626131) (lf 3285391) (lf 7748434242956652068902) (lf 99516339626131)) (node (lf 101717107957911) (lf 8264916043329066860560) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 9298140896832749518900) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 270351) (lf 94568939094040) (lf 9002839868166017318962) (lf 270351)) (node (lf 2105505) (lf 1080958476085461016) (lf 2105505) (lf 2105505)) (node (lf 942183) (lf 1080987063388209236) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 8117315066942334484492) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 882786895388966932) (lf 4630618117)) (node (lf 102816082665643) (lf 107214061338670) (lf 7969939303522319876164) (lf 102816082665643)) (node (lf 13893198023) (lf 810733700471226396) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 101161445556260) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3244363) (lf 891813885987192868) (lf 5301723147)) (node (lf 133603213615283) (lf 117660831105108) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415255) (lf 981879282807242796) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679219) (lf 1004423675531460664) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 3506553) (lf 1098969576328626214) (lf 14429905047)) (node (lf 8120639543) (lf 837748700360425488) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 8265069188806141919290) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643491687329514818043960) (lf 1044950569250971730) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1826971) (lf 5637693464) (lf 9003001997752602951730) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 981883680853491736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9298240000213807661152) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 882782497342455820) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 59927477723173) (lf 878304194132918326) (lf 8117513257211776352326) (lf 59927477723173)) (node (lf 50033618231379) (lf 1008892084880998428) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177963) (lf 127550328922148) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956877) (lf 3424599) (lf 891820483057057828) (lf 9731956877)) (node (lf 29140480991253) (lf 1135026965952036954) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 95663149350958) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305913909) (lf 122610042732604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627475) (lf 94568939282476) (lf 7748434245155675324458) (lf 12550627475)) (node (lf 32439015923739) (lf 1134986279256752144) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 131948912214088) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185273) (lf 1044957723861254236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1843361) (lf 810737553593761820) (lf 7969885253729721565240) (lf 1843361)) (node (lf 1035945575395639430) (lf 1080966172666970136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1004410478438940684) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 8560262104693537964044) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597722763) (lf 3522863) (lf 801731996492808228) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 927843788759089210) (lf 8560262143176444936274) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 9298140883638609985564) (lf 64327403610195) (lf 64327403610195)) (node (lf 7449927727) (lf 1004423674323501094) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3375457) (lf 990910671452045348) (lf 12013756563)) (node (lf 134702322573461) (lf 963849490866044944) (lf 134702322573461) (lf 134702322573461)) (node (lf 103971162662587912732344344) (lf 981883680853655604) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9298276040563618513076) (lf 990899676537126980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736280076) (lf 89619861930000) (lf 8560172049193664806954) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 963856087935844376) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 1135020364117213262) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691372583) (lf 1080953531236483100) (lf 9003056044246666379320) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 119852807913496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781959) (lf 122605478903828) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 1044916484390027284) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90119) (lf 2105569) (lf 747678906030800916) (lf 90119)) (node (lf 127005875364007) (lf 783720904101576748) (lf 990899676335603772) (lf 127005875364007)) (node (lf 15772377291) (lf 981902372551442456) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642343) (lf 1004400583371014164) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3359031) (lf 909818389160312868) (lf 11476885643)) (node (lf 11745419407) (lf 963877535123947578) (lf 9003056058540317540434) (lf 11745419407)) (node (lf 64327135158341) (lf 9298239962830412316700) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040943791) (lf 1004410480452206634) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 3514795) (lf 1062970465587003428) (lf 29139004465171)) (node (lf 134152566751380) (lf 1134986279256260624) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354476007638) (lf 8265069185507607035956) (lf 136354476007638) (lf 136354476007638)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 963877532305375248) (lf 7969939289228668715050) (lf 121506840682645)) (node (lf 68723570810909) (lf 1134992876326060056) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 9150593980134220103758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846119099) (lf 76969840771084) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3326221) (lf 9002812830075578630164) (lf 1597579)) (node (lf 860217) (lf 1008900885470511148) (lf 1062977062656868412) (lf 860217)) (node (lf 1613965) (lf 774704902646890524) (lf 1613965) (lf 1613965)) (node (lf 136355549880548) (lf 1004423673115541524) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11610988683) (lf 3227973) (lf 1062942977795899428) (lf 11610988683)) (node (lf 1466419) (lf 123158389325896) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 837764093523214380) (lf 1761367) (lf 1761367)) (node (lf 1974511) (lf 1099000916571226162) (lf 1974511) (lf 1974511))) (node (node (lf 98966046916740) (lf 3482023) (lf 828753594928267302) (lf 98966046916740)) (node (lf 135801968418983) (lf 6715425569931664982032) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 100061195862070) (lf 138003407855771) (lf 138003407855771)) (node (lf 9150697582724241866934) (lf 990902975072010314) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 188431) (lf 107214463729688) (lf 1098976173398392882) (lf 188431)) (node (lf 614467) (lf 95662343831576) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8265123247394833252438) (lf 1990885) (lf 1990885)) (node (lf 139105067245805) (lf 7969759128750899150860) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 1062930883168141332) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1116988376039227438) (lf 8117540277710028996676) (lf 8633859947400709554314)) (node (lf 8781650092016033906830) (lf 9297969746852769595420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 122608700391460) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3440975) (lf 1062950674377408548) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 131954482479188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 9150548925446248644652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846332147) (lf 1098979471933562936) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 9002893904764476096550) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 981863889644355600) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 8265123232001670463546) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554745) (lf 1099000918718709842) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1318945) (lf 123156241842200) (lf 990893079265771576) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 100060390408216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 76972189581324) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 1098955282677465100) (lf 1007735) (lf 1007735)))) (node (node (node (lf 139271) (lf 3244331) (lf 8117540251321749930004) (lf 139271)) (node (lf 11611234445) (lf 981884785264377910) (lf 9003002008747719229510) (lf 11611234445)) (node (lf 102158438020455122562727954) (lf 8043708243428550230044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175177957) (lf 134155384815652) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3359067) (lf 1062957271447273508) (lf 3422724115)) (node (lf 64325524332597) (lf 1135039058432458864) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287332425) (lf 9150512897748741242926) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434528969722038816768052) (lf 129749620613180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 734172510832263184) (lf 8560118005998136262698) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 9298167898639304491024) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1117010363385823304) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812229816) (lf 1099000919389798492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 417827) (lf 878304192388087836) (lf 8117513249515194957880) (lf 417827)) (node (lf 57730333745223) (lf 123151745351704) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1004418175020449804) (lf 1892455) (lf 1892455)) (node (lf 1153058960071049438) (lf 8707908114877520871436) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8117315071340380995604) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 819749701120606252) (lf 1044943972181000252) (lf 1035923583015338118)) (node (lf 1663173) (lf 1135024762163740696) (lf 1663173) (lf 1663173)) (node (lf 66528037642341) (lf 122605479100436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3522871) (lf 1044926379994693668) (lf 15944059559947)) (node (lf 131403384971407) (lf 1080966176089964602) (lf 9003002018643323879512) (lf 131403384971407)) (node (lf 64327672078421) (lf 783720897994670124) (lf 64327672078421) (lf 64327672078421)) (node (lf 8855513644349823500462) (lf 990885382885965866) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3342691) (lf 1099008059235991588) (lf 46732801187861)) (node (lf 65424633258023) (lf 8043483056850111528976) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1080962874132299828) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 945864779774967878) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117288054694580748428) (lf 1080953530431176720) (lf 8560262121186212380714) (lf 8117288054694580748428)) (node (lf 11658900734477227950108) (lf 837764092583575576) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15101304993) (lf 1080981565829988436) (lf 15101304993) (lf 15101304993)) (node (lf 68727732019261) (lf 1044912086343516172) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1089541) (lf 3522833) (lf 7453313349478921994260) (lf 1089541)) (node (lf 32438613270539) (lf 810743601377476654) (lf 7969885260326791331908) (lf 32438613270539)) (node (lf 15906611397) (lf 9297933718055750565916) (lf 15906611397) (lf 15906611397)) (node (lf 7449960523) (lf 1062972117538930708) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246853) (lf 3162439) (lf 945853783786012708) (lf 10537246853)) (node (lf 63225878454323) (lf 113262784577614) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038939215151126) (lf 981879282807144492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974509) (lf 891813887665029176) (lf 1974509) (lf 1974509))) (node (node (lf 3691192343) (lf 3309941) (lf 9002839861568947552294) (lf 3691192343)) (node (lf 1107986675685179542) (lf 7896017190651223769104) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675162) (lf 8265069186607118663734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077785) (lf 1062960569982378058) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572614215221262) (lf 102265520603160) (lf 8117513246216660074546) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1080959575597105176) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9150593984532266614870) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 801717703512834060) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 319495) (lf 3440927) (lf 7969876226739257507860) (lf 319495)) (node (lf 33538124898341) (lf 837768497676632116) (lf 8560280149878373056580) (lf 33538124898341)) (node (lf 16175079631) (lf 837755298235498524) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314408036) (lf 122609103093796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3227987) (lf 111055640952868) (lf 13892706439)) (node (lf 33538930286643) (lf 981902379597906006) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 9150593961442522431532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 108858027065404) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 3539325) (lf 8560262118987189125158) (lf 6107144219)) (node (lf 16711622837) (lf 1134986279256653840) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983196) (lf 981897974504865864) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956283625) (lf 1044957723592818776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214797329) (lf 136350381572120) (lf 7305793459875714990136) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 1080963973643681816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 765688908842614796) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 8707745985290935238668) (lf 909407) (lf 909407)))) (node (node (node (lf 598041) (lf 3391789) (lf 8560280123490093989908) (lf 598041)) (node (lf 129753983303820) (lf 1080963977066709046) (lf 8117513259410799607882) (lf 129753983303820)) (node (lf 1089990970954113218) (lf 1008892084881096732) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104127590573) (lf 882796792805621798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570453523) (lf 3539291) (lf 1098987168514752548) (lf 5570453523)) (node (lf 33538661720085) (lf 783705503086870544) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972287513) (lf 8264961099116549947444) (lf 48933972287513) (lf 48933972287513)) (node (lf 136905641320629) (lf 1004411581708681284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537050976269) (lf 783715955024183312) (lf 891806189405831210) (lf 33537050976269)) (node (lf 137451504287914) (lf 783712100156669976) (lf 137451504287914) (lf 137451504287914)) (node (lf 794719) (lf 1117015860944044104) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 3557138469) (lf 89620667334684) (lf 8560262128882793775160) (lf 3557138469)) (node (lf 5973286981) (lf 113255335444504) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118569510) (lf 1004423672578670604) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658034801) (lf 801722100888141844) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 765693304540315668) (lf 1335429)) (node (lf 319525) (lf 94568939323436) (lf 1098993765584617532) (lf 319525)) (node (lf 14832722117) (lf 1080987063388209176) (lf 14832722117) (lf 14832722117)) (node (lf 8121032777) (lf 1004411578487455764) (lf 8121032777) (lf 8121032777))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 828755793682972708) (lf 9887580933094851559428)) (node (lf 16174669997) (lf 113260637044808) (lf 9003056064037875679324) (lf 16174669997)) (node (lf 64327403610133) (lf 810742496564248620) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662171752) (lf 122607492366386) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980840614172431630340) (lf 3260781) (lf 8560054953404329705510) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 6641602564839673528336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 8855401024664405458996) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489035404) (lf 1135014318145765392) (lf 8707908131370195288106) (lf 990879889489035404)) (node (lf 516143) (lf 963864884028997656) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1080983764853276756) (lf 876645) (lf 876645)) (node (lf 68727329235005) (lf 747674507984289804) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 565253) (lf 3326229) (lf 8560117993903508357140) (lf 565253)) (node (lf 90068884532267570048622626) (lf 107214061240366) (lf 9002902928456405270596) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 6715425576528734748700) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 93464864047140) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3342663) (lf 1098976173398310948) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1008919579315667022) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 1135001672419442732) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105585) (lf 1004418177973239864) (lf 2105585) (lf 2105585))) (node (node (lf 14429642899) (lf 3424633) (lf 990883183661121574) (lf 14429642899)) (node (lf 31339772813337) (lf 9150395787665754980368) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817045) (lf 1008908577555415098) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943320) (lf 1004421478253002834) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1826977) (lf 113262784528408) (lf 8560262125584258891826) (lf 1826977)) (node (lf 11953940565910847266882) (lf 98960878764056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925315) (lf 9150593986731289870426) (lf 1925315) (lf 1925315)) (node (lf 1153060609606910172) (lf 8117396131735627300876) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 59927477723179) (lf 1135006073083625524) (lf 9003074065242245660740) (lf 59927477723179)) (node (lf 1974417) (lf 85767544700956) (lf 1974417) (lf 1974417)) (node (lf 13429788191944845590572) (lf 122610042732580) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140973581) (lf 3424597) (lf 127550328635428) (lf 1140973581)) (node (lf 33538661834789) (lf 1008926174237950042) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882133) (lf 810743595270570030) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007157) (lf 115455096930364) (lf 2007157) (lf 2007157))) (node (node (lf 10537361547) (lf 3473791) (lf 8707908129171172032550) (lf 10537361547)) (node (lf 67624059232307) (lf 1008885487811330064) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305051) (lf 117653516222536) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238713) (lf 1098997064119607384) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319069) (lf 878296495806578716) (lf 8560172056890246201400) (lf 1319069)) (node (lf 1035945575865442498) (lf 927843783054671896) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6778560549) (lf 76972189777932) (lf 6778560549) (lf 6778560549)) (node (lf 2105583) (lf 9002920912068589207564) (lf 2105583) (lf 2105583)))) (node (node (node (lf 5033271307) (lf 3440943) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 61026049810447) (lf 1135014320695902262) (lf 9003056054142271029322) (lf 61026049810447)) (node (lf 8929206034056095482002) (lf 8265105201110486532124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1957999) (lf 1004418176765280294) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3293533) (lf 990907372917112868) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 79169669234704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769369) (lf 927840484519903284) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641205941) (lf 1004418178778546244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85835946946058649289785356) (lf 878301992559493136) (lf 1062942977796046890) (lf 85835946946058649289785356)) (node (lf 33539064504365) (lf 85766739034136) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 963883575726997582) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 6789068428839538032652) (lf 16980599027) (lf 16980599027))) (node (node (lf 6778429477) (lf 1008892084880695324) (lf 8707854095871248138296) (lf 6778429477)) (node (lf 58829979639883) (lf 1080977167783411736) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 1098955282677751820) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 945837291111481364) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 801722101559345172) (lf 1335431)) (node (lf 860199) (lf 94568939421740) (lf 1098997064119550012) (lf 860199)) (node (lf 14832722061) (lf 1135039055815114776) (lf 14832722061) (lf 14832722061)) (node (lf 1117024664621465828) (lf 1004418175557320724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997286160605188) (lf 3350935) (lf 945849385739436068) (lf 9887652997286160605188)) (node (lf 1974445) (lf 117658683621448) (lf 1974445) (lf 1974445)) (node (lf 64327135043605) (lf 8855247897879028072492) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 909824987639660594) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 3375473) (lf 7969795171841569341478) (lf 99516339626117)) (node (lf 135802102669491) (lf 8855211853688846254096) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 9150593965840568942644) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 945866978798223434) (lf 16577880247) (lf 16577880247))) (node (node (lf 778273) (lf 107213926793240) (lf 882803388063383602) (lf 778273)) (node (lf 17181376672) (lf 1116987273641295896) (lf 17181376672) (lf 17181376672)) (node (lf 942187) (lf 1117015860944044116) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 8560036924712169029644) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 891794094777925652) (lf 2483200005)) (node (lf 129205167038635) (lf 963877534318641198) (lf 8117513256112264724548) (lf 129205167038635)) (node (lf 16040714443) (lf 7896017197248293535772) (lf 16040714443) (lf 16040714443)) (node (lf 16846250187) (lf 122607894986788) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3260747) (lf 945857082320945188) (lf 3154239495)) (node (lf 133603213631667) (lf 119857706909780) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1008900880974118956) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896947) (lf 1044936275599810616) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870385950048390) (lf 3539321) (lf 7748515307749944885286) (lf 963870385950048390)) (node (lf 66524279136281) (lf 8264979093723850162192) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 981886979388637242) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445145505848) (lf 1044957723190165586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237135) (lf 13086916632) (lf 8707908135768241799218) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1008905279020367896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1597603) (lf 9298276029010826690656) (lf 1597603) (lf 1597603)) (node (lf 1056887) (lf 972854491232043020) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 7969939277134040809492) (lf 13355901063)) (node (lf 59926403915789) (lf 107214598111286) (lf 8560235114981610897478) (lf 59926403915789)) (node (lf 50033618214931) (lf 1080949679992668188) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484331) (lf 127558314950692) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187983) (lf 3490135) (lf 945863679390810148) (lf 1187983)) (node (lf 64324987412517) (lf 1080987068958376032) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348761) (lf 963865983540854830) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329169461) (lf 120952655151164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698111123) (lf 95668450910254) (lf 9002812842170206535722) (lf 14698111123)) (node (lf 67623924949035) (lf 8265123208911926280208) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 136347495596104) (lf 14832853149) (lf 14832853149)) (node (lf 141303956054201) (lf 1062970465587028060) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1335331) (lf 878300893853155356) (lf 8560181064089500958776) (lf 1335331)) (node (lf 8486466157489704943750) (lf 113254932742168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 891789698409218060) (lf 16443613413) (lf 16443613413)) (node (lf 2056415) (lf 8707836057283482812428) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10403029131) (lf 3162419) (lf 828753594659684388) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 927848738104918074) (lf 8707836095766389784658) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 8855446047466539712540) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449731119) (lf 1044926379995160614) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3408225) (lf 1044953867785797668) (lf 14161240211)) (node (lf 134702591025301) (lf 981863889643962384) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584173080) (lf 1008905279020531764) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1135043461982863540) (lf 1004423676336767044) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86322065875085) (lf 107212047974416) (lf 8707746001783609655338) (lf 86322065875085)) (node (lf 68723570860077) (lf 981870486713761816) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 8043744299713359953998) (lf 1843297) (lf 1843297)) (node (lf 16846315739) (lf 747674506507878412) (lf 16846315739) (lf 16846315739))) (node (node (lf 6912598055) (lf 1080971123422527516) (lf 9003074058645175894072) (lf 6912598055)) (node (lf 12175328513094792527882) (lf 123151745450008) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781927) (lf 747678908379611156) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 1062930883167944724) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 7231871355800711905300) (lf 155655)) (node (lf 127005338427527) (lf 878297596391964716) (lf 1044942872669356092) (lf 127005338427527)) (node (lf 14698504331) (lf 1008923970718318616) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243913) (lf 828743701672427540) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624369291) (lf 3424567) (lf 945847186716147748) (lf 13624369291)) (node (lf 16040452263) (lf 981886984287633466) (lf 9003074072938827055186) (lf 16040452263)) (node (lf 46734814781461) (lf 9298275991627431346204) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911055) (lf 891806191083634730) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 3539297) (lf 1098999263142838308) (lf 29139004497941)) (node (lf 134152768102548) (lf 6641530507245635469328) (lf 134152768102548) (lf 134152768102548)) (node (lf 16644776150) (lf 9150512901047276126260) (lf 16644776150) (lf 16644776150)) (node (lf 8121147507) (lf 1099000917779185732) (lf 8121147507) (lf 8121147507))) (node (node (lf 121506840682637) (lf 981891930814890000) (lf 8707809052178392956970) (lf 121506840682637)) (node (lf 68723570745373) (lf 783720896249823256) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450662432) (lf 9298167932724164952142) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9298289549712696230074) (lf 882782497342259212) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3375377) (lf 828743699323617300) (lf 1335443)) (node (lf 1333122668064718884) (lf 1080958479508570156) (lf 1099005860212703292) (lf 1333122668064718884)) (node (lf 1941725) (lf 774704903452196892) (lf 1941725) (lf 1941725)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3260741) (lf 828760191729549348) (lf 95118293082253)) (node (lf 32439284441139) (lf 131954482479176) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 927836086473392172) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175177961) (lf 122607895019576) (lf 16175177961) (lf 16175177961))) (node (node (lf 810733704834072708) (lf 3506545) (lf 7969822193439333613606) (lf 810733704834072708)) (node (lf 828762948696850582) (lf 810727102596153360) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407790235) (lf 963870381587365942) (lf 138003407790235) (lf 138003407790235)) (node (lf 2039929) (lf 1004423676739420234) (lf 2039929) (lf 2039929))) (node (node (lf 516119) (lf 100066497314840) (lf 9002893911361545863218) (lf 516119)) (node (lf 680003) (lf 927837185984806936) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 9150566962934502342742) (lf 1876163) (lf 1876163)) (node (lf 139105067245789) (lf 8117333081340843999244) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 1098959680723976212) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1135002774548742190) (lf 8560262135479863541828) (lf 8633913990596238000266)) (node (lf 1843407) (lf 819740899725983772) (lf 1843407) (lf 1843407)) (node (lf 68727060930667) (lf 108858027065380) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3457359) (lf 1098979471933243428) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 136347495596067) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 8265123224305089069100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 3416479) (lf 7969939287029645459494) (lf 1269787)) (node (lf 12416639157) (lf 1008885487811231760) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 9298140900131284402234) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775456473) (lf 990910671653404760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214830105) (lf 123158389325848) (lf 1044936275599523896) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 100061195714584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 122604942032908) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 7305793435686459179020) (lf 1007727) (lf 1007727)))) (node (node (node (lf 204817) (lf 3309867) (lf 8560262109091584475156) (lf 204817)) (node (lf 15906218155) (lf 981891933365026870) (lf 8707908146763358076998) (lf 15906218155)) (node (lf 102158438020456222074355730) (lf 8265069172313467502620) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980517101) (lf 801731999512805414) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3391835) (lf 1098986069003108388) (lf 5570207763)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 819754093060210740) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676543674628493180980) (lf 129757338239036) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286173) (lf 878287698908119056) (lf 8707691958588081111082) (lf 1286173)) (node (lf 138001260109979) (lf 9150666003643397701648) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 1008926169741606984) (lf 16980353181) (lf 16980353181)) (node (lf 9187586568371679461560) (lf 1062977062656868447) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1368227) (lf 85766739091484) (lf 8560235107285029503032) (lf 1368227)) (node (lf 5973286983) (lf 131948912115736) (lf 5973286983) (lf 5973286983)) (node (lf 7047274567) (lf 972854491702034444) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8560036929110215540756) (lf 1106053)) (node (lf 1035927981061849222) (lf 878301994438541356) (lf 1044946171204288572) (lf 1035927981061849222)) (node (lf 1810635) (lf 1008926169741606936) (lf 1810635) (lf 1810635)) (node (lf 66528037642313) (lf 882786897200971796) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740152582155) (lf 3359035) (lf 1062940778772611108) (lf 24740152582155)) (node (lf 1071952929991475342) (lf 1116994973108994106) (lf 8707908156658962727000) (lf 1071952929991475342)) (node (lf 51133264076821) (lf 6715425585324827770924) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974385) (lf 1044957720505810986) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 6567806593440074252326) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 8264843985735028801552) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 1116991671688134708) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 972886377539240006) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084564) (lf 1080971122617221136) (lf 8707836073776157229098) (lf 990879889489084564)) (node (lf 11658900734476825231388) (lf 94562832187416) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 17248821465) (lf 1117010363385823316) (lf 17248821465) (lf 17248821465)) (node (lf 70926889492573) (lf 1062926485121433612) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 106501) (lf 3178773) (lf 7748461254658811691028) (lf 106501)) (node (lf 58827831877675) (lf 819750800632234030) (lf 8117459212916736180292) (lf 58827831877675)) (node (lf 15906611341) (lf 6641611578635998052380) (lf 15906611341) (lf 15906611341)) (node (lf 7181262891) (lf 1099000914557960212) (lf 7181262891) (lf 7181262891))) (node (node (lf 11610988677) (lf 3211591) (lf 972875381952888868) (lf 11610988677)) (node (lf 32439284424723) (lf 963883583041880142) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 1008900880974020652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952553) (lf 1004411580903374904) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 3252619) (lf 882796790993616934) (lf 5838675991)) (node (lf 1107986125593821334) (lf 8043591143241168617488) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029609626) (lf 1008906378532257846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 1062972121162809418) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319067) (lf 107214866432024) (lf 8560235103986494619698) (lf 1319067)) (node (lf 1728707) (lf 1116988373152940056) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9298167937122211463254) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 9002812825677532119052) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 581639) (lf 3473695) (lf 8117450179329202356244) (lf 581639)) (node (lf 24741897609229) (lf 107214463893556) (lf 9003002007648207601732) (lf 24741897609229)) (node (lf 15101190289) (lf 8264979100320919928860) (lf 15101190289) (lf 15101190289)) (node (lf 110016824881924623630630956) (lf 115455096930340) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892968591) (lf 3277139) (lf 115454224334884) (lf 13892968591)) (node (lf 31339638579237) (lf 1008923977362178134) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 9298167914032467279916) (lf 1777753) (lf 1777753)) (node (lf 16846315731) (lf 122608834625596) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107127827) (lf 3359103) (lf 9002983976757023670310) (lf 6107127827)) (node (lf 136351858475188) (lf 7896134284241535614992) (lf 136351858475188) (lf 136351858475188)) (node (lf 12839492374438441861148) (lf 1008919572671742024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283609) (lf 1062968266563772504) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6509830169) (lf 136352529055768) (lf 7748515317645549535288) (lf 6509830169)) (node (lf 127008023109831) (lf 1116992771199516696) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 801717705861644300) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 9002893890470824935436) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740205143287027253252) (lf 3522861) (lf 8707854076080038838292) (lf 9740205143287027253252)) (node (lf 1433647) (lf 1080971125167358006) (lf 8560262138778398425162) (lf 1433647)) (node (lf 981902380672499858) (lf 1080949679992766492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906676909) (lf 1004410480183771174) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3178845) (lf 1044946171204288548) (lf 10134659219)) (node (lf 64325524299813) (lf 810727101253746704) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426865689) (lf 837768491569725492) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104664576181) (lf 909834883244310596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237020685) (lf 878297594512916496) (lf 972870983906459690) (lf 51129237020685)) (node (lf 137451504287898) (lf 810733698323546136) (lf 137451504287898) (lf 137451504287898)) (node (lf 778331) (lf 1135030259721961544) (lf 778331) (lf 778331)) (node (lf 8389615707) (lf 1099005867393450088) (lf 8389615707) (lf 8389615707))) (node (node (lf 3020201989) (lf 107212853379100) (lf 8707836081472738623544) (lf 3020201989)) (node (lf 7047028805) (lf 963883575726948376) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 1044912086343999500) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 828743699055018004) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8707628896098669903892) (lf 1597573)) (node (lf 7046750245) (lf 94562832375852) (lf 990910671452045372) (lf 7046750245)) (node (lf 15906463941) (lf 1117015860944044056) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803303) (lf 909808494965243924) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 93462515236900) (lf 9887652990688889487364)) (node (lf 1433745) (lf 113262784528456) (lf 9003074078436385194076) (lf 1433745)) (node (lf 64327672045637) (lf 7896017206044386557996) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395039200723052) (lf 882803389875388466) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 8707628905994274553894) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 774698305577123856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 8265123228703135580212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130775) (lf 1044943972181205062) (lf 16712130775) (lf 16712130775))) (node (node (lf 270363) (lf 89620666875928) (lf 828760191998033970) (lf 270363)) (node (lf 1515681) (lf 981879282806915096) (lf 1515681) (lf 1515681)) (node (lf 942181) (lf 1117012562409111636) (lf 942181) (lf 942181)) (node (lf 68726792364093) (lf 7231871351402665394188) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 8707691946493453205524) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 927848737299611694) (lf 8117477227315245695044) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 6862999529118679597084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 122606955348004) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3162443) (lf 101159096746020) (lf 5301739535)) (node (lf 102816619602099) (lf 1080977173353726030) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415303) (lf 8265069181109560524844) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 1004421476508172344) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 3449251) (lf 1044926379994873894) (lf 12282159239)) (node (lf 66524279136309) (lf 819734301850910736) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1116994970222919738) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 990907373118521426) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269911) (lf 5637431320) (lf 9002983983354093436978) (lf 1269911)) (node (lf 11953868501719538221060) (lf 98961684070424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925283) (lf 9298167939321234718810) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 8560117989505461846028) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 7748524305053594992660) (lf 11208351879)) (node (lf 59926403964941) (lf 1135014320561684532) (lf 8560199086184591867974) (lf 59926403964941)) (node (lf 131956429406352) (lf 963856087936204828) (lf 131956429406352) (lf 131956429406352)) (node (lf 13429788193594314358828) (lf 120952655151140) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2214731789) (lf 3359063) (lf 129749620326436) (lf 2214731789)) (node (lf 33538661834773) (lf 1008926176385433690) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106603545) (lf 810743596075876398) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727597867093) (lf 122609640030268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550643867) (lf 3506559) (lf 9003056034351061729318) (lf 12550643867)) (node (lf 33539064422427) (lf 1080943082922999824) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218715) (lf 119852807913544) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641107641) (lf 1099000919121363032) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813469) (lf 783715955829489692) (lf 9002893914660080746552) (lf 15100813469)) (node (lf 963883583311200390) (lf 102260219002904) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709733) (lf 122604942229516) (lf 15906709733) (lf 15906709733)) (node (lf 2105567) (lf 9002956940865608237068) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2885804043) (lf 3457327) (lf 9003074038853966594068) (lf 2885804043)) (node (lf 11142112669538808283150) (lf 102265520717882) (lf 9003074068540780544074) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 8265123215508996046876) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584211023) (lf 1004421475300212774) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3342685) (lf 1044950569250865188) (lf 12013723795)) (node (lf 101716973740181) (lf 927820693310210064) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 98961684234292) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104664461493) (lf 972885278027612228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127537679366701088780) (lf 837759150552727568) (lf 1098971775351881770) (lf 85837127537679366701088780)) (node (lf 33539064504349) (lf 927827290380009496) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 981897974504915022) (lf 1827035) (lf 1827035)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 1008895937198424092) (lf 9003002001051137835064) (lf 88255274414894044026257412)) (node (lf 50033081278475) (lf 1117005965339246616) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 1099000914021089292) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 972858889278357524) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 7231925398996240449556) (lf 1597575)) (node (lf 466981) (lf 107213927120940) (lf 1044956066809086012) (lf 466981)) (node (lf 15906463885) (lf 1135043453861691416) (lf 15906463885) (lf 15906463885)) (node (lf 131957033582820) (lf 972858889748545556) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 3547567) (lf 972870983906312228) (lf 86321394720907)) (node (lf 16174653585) (lf 117660831105096) (lf 16174653585) (lf 16174653585)) (node (lf 102762974726248130400632900) (lf 9297969755648862617644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 1004413779524010034) (lf 16175194349) (lf 16175194349))) (node (node (lf 810733704834072708) (lf 3408241) (lf 8117369124431514189862) (lf 810733704834072708)) (node (lf 101717107859607) (lf 6641611572038928285712) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 9298167918430513791028) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 1004418179181199434) (lf 16577781975) (lf 16577781975))) (node (node (lf 221207) (lf 95668450738200) (lf 972875381952970802) (lf 221207)) (node (lf 1597507) (lf 1135001672419213336) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1135030259721961556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 6789167508031340363788) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 972858889278554132) (lf 4630683653)) (node (lf 129205167055019) (lf 1008913530592428078) (lf 8560235113882099269700) (lf 129205167055019)) (node (lf 16040714439) (lf 8043591149838238384156) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 6375833636) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3293515) (lf 972878680487821348) (lf 5301723143)) (node (lf 133603213598867) (lf 119859854393428) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1116987273641623596) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332403) (lf 1044957721445335096) (lf 8255332403) (lf 8255332403))) (node (node (lf 3825410069) (lf 3187075) (lf 7969876236634862157862) (lf 3825410069)) (node (lf 3825639449) (lf 927820693310603280) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 1008908577555513402) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955257345633878072) (lf 1062964968028889170) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1826967) (lf 117658683621400) (lf 9003056040948131495986) (lf 1826967)) (node (lf 125357547602052) (lf 1080962874132037656) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 122605479125012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 990868890009960460) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 8117513229723985657876) (lf 13356032135)) (node (lf 59927477723149) (lf 927848737836482614) (lf 8560262136579375169606) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 1116978477548503068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104127639725) (lf 129749620613156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805715085) (lf 3178841) (lf 972885277557686308) (lf 10805715085)) (node (lf 64324987412501) (lf 1117015863829921888) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 1008901980485648430) (lf 66526426882121) (lf 66526426882121)) (node (lf 112434676557187077582389332) (lf 122610311200828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627467) (lf 123156241842243) (lf 828755793951522858) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9298140877041540218896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 138546787287112) (lf 139103053766813) (lf 139103053766813)) (node (lf 136904835801273) (lf 1062972122370768988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 303139) (lf 819744752848519196) (lf 9002902921859335503928) (lf 303139)) (node (lf 48933166964805) (lf 5637734424) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 909804096918732812) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11476770955) (lf 3227955) (lf 91263491948580) (lf 11476770955)) (node (lf 11745452199) (lf 102265520816186) (lf 9002984000946279481426) (lf 11745452199)) (node (lf 51132995625029) (lf 9150593952646429409308) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194347) (lf 1098969576328912934) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3440993) (lf 1062968266563715108) (lf 14161436819)) (node (lf 101167217918100) (lf 1008885487810838544) (lf 101167217918100) (lf 101167217918100)) (node (lf 136904298930391) (lf 1080962874132201524) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117027414004498612) (lf 1044942872669577284) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 121506572230805) (lf 927848735286345744) (lf 8560181056392919564330) (lf 121506572230805)) (node (lf 68723570860061) (lf 1008892084880637976) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695256) (lf 8265105228598277226574) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846315707) (lf 765688905285795852) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691307015) (lf 1116982328255512604) (lf 891820483057057852) (lf 3691307015)) (node (lf 12175328519691862294538) (lf 131948912214040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15503777959) (lf 1004393986301149204) (lf 15503777959) (lf 15503777959)) (node (lf 2105593) (lf 1098959680723779604) (lf 2105593) (lf 2105593)))))))
set_option maxRecDepth 524288 in
private def p37402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122491f48d98fde15c49e9845b11ca239c4a8894711f623649b4819909594f5e2eb8620a7ab1fbc27385432786072c48381791093227c42453d382a21dcc22d8518a66b1dec1b6417781264cd40bb53d1847e0db29e7d39d21ba3fcc24190e08b0f15b42c353cd8bea18827ccd00b226605b47cc53cb89de139c26a8c06a793491c833849925114f1e340867f0b7d4f1647f8935926e24d29e1c56d0396150c2c153c1814e064a9dfc5f50c394ef613f8242a7774154925847d24854ee6838924f090e4a0a9dbc7d30fb21eba9b8c3a1007e04549b883ba88e31b4c23853b582aa02840c553b3a02245242439144a763411c90a8487241511c607f8470a75f30040338b58a75b2fa40338b4aa01b010c13292ee9f3740347cd816d22694abe2d7801f041d21a644e8868a53b4abc94e845b1b594eae07a8472a75315e42ba8504a74f1f5431887b4a74b15dc2bc846ca74717f42fc87e48567079415953a1875e03d4238539f8ef60dba9ced39d1fea11fc7fc539d8932121c87a51f18fea47c29cdc7f907394e661d78470a5471f849515397875617cc1ec539583ce17d410552d9816a0e4c33c87f1265e1a64438d2d910e14e4e05a827ca723074c2b3938ca71f1dec1b8538d82ae06429c5c6410112091a9c4c7e70db21e729c3c6890d0a16fa1dbc3a1076d497e92f924707d248b29bac25726e9497e1f783e324bd4e1627b8d62a707138c26e84e11ad94e061f785c707754dfe3ec87d10ed14b2e1d2862f25964de29bec03b26ed4dee36286c906d94de60f1807904714dde2e683bca6eb173431583a103c601cc01d823910c60ef2454c8f9115120ce47c8832a6e71ac435187e4a6e322ac41ac89d10694dbe2d585ad0f0d4ad62ff92b4a6db04340bc536b8bae17d499d42078fb6081c147536989ce160a9b3c80503b60e729b2c7f90f694d8e33c8395016a09ea9b0c945128e247a9afc6790c961a5a9aec56d0fe21612489c5cb0066244a967c5cb259d4d6e2e7862b03c601cc990823725aa21529acd33b0fe61f929abc7490eb61f929aac079046d21f649f887ca6a74d4c2e985cf24a94d4e87285cb21cd4d4607f8474862b0e4c18a534f806a0ee2106c1e700be0a1c106534d86324ad29a5c4d109ba300a9a4c579257200ac0a981c2a68f254443853458ada16140bb934391fa4d064a38840a65b1c34996533f8fe215b433b8439267b1a6496c88c2a6771ddc3ba85bea673079c10652b583ce4ad299bc5d90eaa187299ac1a101b14cce3bc855f0f694cc633c8698a65f19e40fd827c92072414481532d872607ec33c827d034a0c5a995c04325be00aa994c77302a20d7a985c78323e319fc3f251e38aee1e143f251e18da603fc16241958d8616fc38a86fe8327064c0d78194822f0b7c24e80e5022d20462f58055079517062e0932923da42fc2eb91ef0bb247c42ed91d1008220448e1891383be205e177825b03ed20468e1885b102e22a442b881112264ca48f685db23a20e8485f80410bb247c42eb91ef0b821e4c12d83bd0caa478c31491e0a60f42fc98591f08ed71dec3f247678ed61f4c3b351eba626215a8f1c49d092e121481891eb23c603d49835329844642fa993c7910ca94c9640488a0a60f169c2d28485260d4c8e12c91c2a643077c01c825d03ed4c7e3148650a63b077c177824d03ed4c6e31582570ca14c66059817d0306070a98bc3b90caa4c564529313925e244a988c68f05454c1617787930dcd218e9828862a61f47bc986c25b23854c2e17791c2a6131c8c09d832aa60f478c28d8472916f22dc982c93f11414c0e45b893f10a94c062e8803f093a0ef297fc5d305e607da97ec7230276132297dc1cb035a160c425895111f520c642c891b10614be645b893f10394bde3a0874d0fc94bd60b7809ca5e720f4482893aa5e30e4c096870d062e1cf44428951126104a63bc852c824704a40098122a5df01fc05952ed8c364bae3a387590fc9195e2fa831f00b6083a329c6570b2a194a974d2df023d4b9e3148654a5cb16fc34686c50fc94b8e03f827f04894b8608f802125be037c05952df81e203bc0e152dd8af61a2c22247b984aa42823dbc7b70fa21ee2956c1eb05f64ab2962d2c510c54b6e3e78699129e4b664a8891c915b24fc45b4809901222b296bc0f302494b5649f8862a5a7095486448cf8042049a409c813119d4b4607a8120a59f1e4c32a48af80420482406c80d115d4b3645d892f11994b2e1fe88bf10cd0efe1d483bea5931954963c8b7258b24fc48852c38fd21a62960c6b30c3d4afe0798126917f205c45f487f8fda1ce2432c87f125e219295ec0f5024d4aee4808829924a20a295cc135027200aa95bc77902b214b295ac05f041d06ae0d581a10ee20d843cf92b3911e25444a152b181060a04124470385ee03cc16246fd8e06169437e52af89d2139c2688c0aa55b03cc36482c4a55706c40db8190a5531f5c3ea83ab075a1112951c17f030a070a950c1b303720642169d2a305a64a827d6cfad1f0a0b747e242d385a6436416791a4a5474a8c17282cd05c242d2953c7d1254b055c1b742d385a60ba485452a1a5424a8e95182d905de429a951d0c705aa466a950d0b7232e0b748e5529f8fae015c02d81c2a53b4a7427384d51b494a766da84d11b4d4a6e02181269ee700c401780331ee5) (ReplayFast.packedGroup 6 0x4240a2542f829205e2a0bc1cb01264ff4a0b8901034220a406c531d8ee2052c1c885450fd6072c2b688fb11fa223c9a0892b06c20d7c0bc817b0f3e1e7498e80730c561aec072865112224b5443e859f046e0acc387867b121150b600982c4929b058c297484990922532a15cfa504ba463a9e5d3cb0b0950a62fa9338a84f056429754258cee10daa11c5ff07b5227644e894aa843100c297541f8b9e507612e932123d61952a0bc1cb282d506e3f4941b27f950363b892cb0cf208ac48e9347111e503413d41ab8ee21e7c0d58943268e09ea3dfc1630f0a14ba34dc10902f11a5634d87bf0d29506e47e89011256248c3cf87c70d2d50660358d009a0f112c6838d009a1f240c6878586a82f4ff49a1817aa82b17643105413829605eaa08c677078610e2a07d4050b0d343e2728d0ea81b06841b0540b88b61462683cd070c26502633b8698a80f1614a02c903124d500e3099330a80319f413e53ef9026229a9f4c76f0a314f4e9b0879ea7971e7c9dec92b11f94eee0099398a72722a44285381921223ea9bbc81911f54dae40a8850a6d3175c30e535f835a2432416c0d90d2e20b4494535b8ba24fba9aac1fb20f94d3e2eb93bea68b225c483532d81fe1b4c1635327801e006c093531d8f3a172c3cf52e180864b820bbc1c902ed4c660219318a5f715b497d531787424c5a46cc70b11b14a769e5929ca60b072c9a252ff86764cb297ac1e727d14bc69ee93baa5c71fbc9b452cb8fd24d7a8f8c03725e9256619e92f092af174c98249558b964c9a4a9c56f27a5254601a9380929f1ddc8f8494780f24b2a4a2c1e7277925061ca9392927f079c9b5493787424dda497c25d26b524961d0934e920b18bc9aa48f9807a4bfa475c5d32639045e01f8116913f07a4971427b872a09ea11ac1e3046908e60f18238846f078c11b4401874a10022c2c56d0b090f161d183c487970e8c1e5431787260c5a13ec39504f909de1ca827687fb0e941fe431387260c4a188c393062109e61ca827883ef077c0fb42b583ca0ad21dcc3a107710ed61d083b4877b0e841de4463874e118a1e3c3a3078d0f261d183c8879b0e8c1e6445f874e117a233c3a708cd11861d38460886f15cc21b45178ade145a426c89f1099225e44f8896911b227c446487b913e21ea437c89f10dd218644f8860905b227c41641ad920a06b2423c905108d232648288c8913b2414475482b920a20aa41ec9051079003644e800c9137227444d485d913a2172412c89d1049206e44e881a91032274440481591f2205247ac8f911e9208e47c882291a323e44684923924a248a463c925118d21de492887691ab24dc46a48db926e236a495c9471289239e4a388e691a7251c4694891928e2242436c94710d924264a889089033254440c48e592a2239246bc95111ad230e4a888c2911f2544447488592a2221248dc91b125523ce48d88f291c7246c471489992362262478c92f11e122ee49788ba903f24bc40f48e1928223822cfc93f0b3d201e49f8806919724fc46547cf92aa1f3a487c9590f9d24364ab87ce9217254c3e74909929e1f3a2f6c90f0bd9167e484859e90a724342cf48519216167a0d6c8510359213e42781ac909b214c0d6484b909a06b240cc84b0359003640c800c902b2054006480f901e0032405c80b0019201e403800c9083072c2b6858511fa251c420814b02f225143b8879d11f6254444782df06bd4ffe21d840a902f077c2e5881686bf0e441af436187220d8228cc56f0a3112ae2b884aa895b15c425644af8ae212ba21cc57308710fee1d283fa87ff0e941ff43f9874a0fe2232c3a708c9160e2b685828aff15b42bf45818ada16029f6c1e927d904a62bb8128a74f1f6c9d3539181524e429d5c3af27554d362ff934ca7fb07449ae53798c5e4de2103c0cb040d4d463699350a6030e8498053218b9e4c82994c391265120461d18810a7cb176c1df52b78abe4ada222c57b088909060f48240848b07a4122424383d2090a294c5770a51102e1d6840a8e0707ac381446d875e11b2107c1e7041d082e0f3820a8423079c108424783d2091a958c1e925610b060f582c0858b07ac1624475875e11d2237c3af08dd08260f3820887b70eac1ed44cd8af21332265c579099513262bc84c8859307ac16442c383d60b0a163c1eb058d09260f4824887bb0eac1ee43d987560f621eac3ab07a90f5e1d583d688e70ebc23944c58af21312263c579098d164e2ba85928a6315dc298452d8aee14b2295c5770a5514be2bb852ea74b0eac9f2538b875e4e92957c1e9271516f62de92aea5fb15e497e51e183d6478232bc1e70cad4fee2ec86faa7f3051447f883b926e20ea9fbd0b9093a431a106c5ff041944f689e9011229e124c8a253f5807e0eea9f9c5ad0df5237648288dc910f24dc44353f182ae062a9f7c6e507764ece454892ca6e303949b85009a0124eca9f6c281010609129f5d34710bd20ce419892ca7d3015c9f09338a7cf196433185bea7cb017c2ff83dca7c707ac3bd877505914f8606580c700550eee1d083baa7bf16bc00f9338a7bb4f7423d84950922412a9eed3dd0912121482653dda0ba127491d513f8ef2157c3d94471875e11c289ed13d227e1274805513d892a12448035009a7ba402424e913ca7bb12242429006a7b7122491e53d9893a)) (q (ReplayFast.packedGroup 6 0x9640fb55ab8ef214a2ad4c27f2989569e12295a58b564ce2ad1c27f2671568612d8fc4ab3f01d404b559d82b214c2acdc50b0e2e140a1fec07507f956662f383e9009e0f221fec62907f9565e18c820eab2b1dec3d85593889e0f6294bc589252d564618c82c4ab1f0f7c1dc558d8fb21f4cac5c6f70f61539639194e4ab1301040fb52c980ea18a496483fcab0f3bd475584770eae3be2100c0ed05aa0ad410081f6a9830beca605585a7de0ef2ac1c51b2755560602085d50779080643e885483ff07840ff820126d555fe45383bcaafb03b43608464aa835504486557b8f5a55e62ee8700aaef002415a5575aace07da650c62b0ca9322e3ab86fc91030ad4440885280ef32840fd8c8a80a3078403b8051001955ce2d986f8aae316b42d28620aadf0ef498a8650aadb1a9c311556ba7de118aab4c29f0c3d559e42d88a9077955963158954aac7143c1ff486586a62192ab0c6c72731557ea1c83b8aabb16cc124555b8ea6186aaacc7270c35555e443884aaaab03cc16452f3a5e60512aa9c5dd0f5a1be2aa8c5b30df5553e007801b0249553603f8248aa9701cc04b55498c82022412455478c5e0ff2a2cd4591115551627a8da4aa67171416f9532aa8713746da55418ae603040d6480b901a202aa99c6bb2a6554fe00c8210a3d7173c0fb91eb25cd54f62ec92c0aa771bcc28543c58bce0f12a9cc0790c5e0ffaa9bc075013554d62c48502aa671cb424a86e4aa630044124552f90b2246c370552d8d8e1be2a95c0ff0da60b22a94c5890a15549e02393e4aa4b4c4c3275523903e025a432c001000608e443282b4921f19e413c883390f6243a08ac11510661b92a90c6c90585547e039809a903f207c42b551d83124a6aa8dc7ad0df9546603f8240aa2f0fa42f3804f0795545625893a0aa2717cc1ed55118d8203b4231550f8ace1ed2a86c6c7275553d627194f4aa170e443b88908a95706cc0dc94aaaa1330e4681837f19dd11ae2d683d908d61332366c6d10d99541e3b8879ea8c30304a30544d8a6e1dbc3f581cb289a0e149de55058152074c0c85503839e528e0a2883b11fe161a296c1630f0a14b2062c7eb2945030e06180c5005554063fe94faa9ff1dc41af54fd8e420cbaa7dc1d70b25510e0e89442a9f307442c354f78e2204c418b54f5825e1c2c2564893910e224aa79c2a50daa0c12a78c5d5077536c627a84dd1b6121164918844a65701fc0f4932a912b072c44a54ef867a04b43868316a9db53b48fc8731253153b6396873323f94e162719384a70718444ac4dad9b5a305c5f284df180d36b69c193851b59537ea688c0109ca2fa2a6dd4db29bd3de60b881731ef153ae38594d91276240c46e858729d3066425654e7a9ce332429c8c2ca9cf14dc2a28c28a8131844a0454db89e6536aa72c13b0999538e29b8b84a9c31dbc9e554dfa9be359427a8be0a9bf136ca6ec4dd17d1536e27884d9181553663858738a9af03f407c81c2a9ab06449c68155048d534e27984e91ab9534627884e717bd533e0ab81c2a99b055c1b854cb82b21014297549982625262a64c0470249531e03f94c58c6e0912a61c157273d530636486fea8eb15940eb938c912b052c3b9853906c222540bd4625921251d2311c6230b421892a34c7e90a8251a2a5fc7f10a8651a2a5ec0b7039252eea2692bba57603625e0c7f103a22f02427c84f01b152e62b684dd025e4ddc2c354afa95e057416054b78bba1beaa57d1e1295e0b0aa5ac19f06c152ce0e5944ca9631dbc3cf54af8da214b2463c8c7120152b6058938ca95702c40c55329854e4ca2a52c541039e5292a54c0f30581529e09d84caa94b13a4a51c583277b4ef43ce54a1911a243a0d5c22b03554f2e3f593caa93f4ef42c2549d875e0eb4295549b82ae063aa4cc7110629525e20381610a5d525636e810d20e1524e049882ca87b50f44625491909205ea44ac8471129523e41d884aa837192ca0d548d80864bbaa45c043016521062a28840a913025ca17c82511550416082942ea90f487481f849d240544d689a821521a552160ac85590321520e2d185b30dfd253612282410c822532a40c8db11fd51fe2ec86fea8fb248c34a48e791ce23f2a21c0b701b13486a1c83ba978319dc05b882c966b2cd422a8b3508a62f02683c14b1a0d347633c932f1a1f21c434b4d0182a605540154bc19a3a34040e78bc09a03340468e4d0786fe510a680cd21166a34043f88d071a1e249aa3dc159032151e636393a08647070c191828e909f20a4427547783f20cb2a3ac91d0d2d51ce0ab938ea8e3178437f545b8cf202d447d8901268e20a4491936328b60362a37c7d30fb21ed2a36c825123151ae0588671271a06443da81550eee09241365469a8964ff2a33c77b0f69519607a8124a8c71c6c3f254618cfa10da366c6cd0fc9517e33e827aa8bb07549c6545b84ae1a5aa2cc9030b0d515e01d809aa8ab18fc12454538ef2155c3da5451816a19e4416531d86fe4c72a27c0b501b150663ef828e966b506459a544d8a8a1fac2c2544b9202248c47d93470cf24cc410e8940a89319c43bd87f70ac21ed2a23c53326c951160a594438ee20d82a20c637048550fe2f083bea87b236c257542182b25082a1dd40f0d2d50e642e88aa904f4d1c4135437818210e2a1ac545282d50ce3c28530a863) (q (ReplayFast.packedGroup 6 0x3b2c76f8edb1dae3b4c28783bd114222b446595630b3a117c2538ecf274a085c73542b38d5a19ca08bc5d52b1102fe39a8071926a242a028d29d1e9a3b8c05f8f0100a2571c79e87dd0fae06d40dd8577084210942118f5b1be206447b487b52c020144ae38f3d08ee02fc78085790aee36242878070817f3b8c72e85d500820144ae38f3d022e11e47a685750af214143ab8ebf017e0b8415a8f6904b60aca15ace5d0baa010402895c71e7a045c23f8f5b017e10bc6f895e50567557c0fb4117817e045a0b4c567031d045e60285750af2140c6aa8d5909ba3d3205fc5750af20fb4af34071881a3caa028c0711e5601442068f0080e301c47ad929d180a3d346d381410a1e57ba038c0bf00a33dbcb0a95d91ede17441de88a71236014435c8071022e58243724117980a3dbc02886b90ba20ef445088cb00e2039cafd846281d74f1439e4071980a15d42bc80710e4e4ea47a680bb89ea4e12038cf6f00a21ae405d85d1077a229c48d88ab104a1b7c372807101d63da43c98ee281d738a47ad82cb01d6059c09140eb885e106c6f88f2b00ea026c1c18ee280e315dc2bd850f0a7e1e447958f692bfe107c31a840b1d1e37c403895ed0135014605d8f6f0ba20ef4453891b114221f44558c051b8215e42b585771e7a0ebc9a88ea32c0e1aec41a85d107420b7c08b80e50dce1b940e3814d0d7e0ad4159853f0a320dfc09688e911da221c44b884d29de0144a2240bb9ede17441de88a7123622ac41a88a110fa0e846028dc10af215dc0758f3d075e4d4475181e50d7620dc7ad95c91c520b7c08b80e50dca071c0b482b30176151437340bb8aea15e42b585770af636946c0813129ea02ec46d884a9b4f30143eb85750af21f842bb8f4d0ec25514aa18da6aa8b15d42bc85772a8920de7b788a7123622ac41a85d1106e1e24b05554589c65512b05c5790aee0ebc9a88ea30aea57242b48e2902ce045a41bcf6f0af215dc1d793511d461aec2ba86df0e4e3624282960a81d73dbc2e883bd114e246c45088cb180a1ae422f846501ce03acb0c88370dbe57ee39384e32bf5586660287d70fc20cc43b1961909ba57eab0cc5750aee364a41bcc050aea15dc6c9812f039e13743f593f90b0503ae7b785d1077a228446586b908ca039c71480eb01c60024602845f025e55f475188a7123622ac4128dc10fae15d42b587e10aee15ec6c98d772c16073c26e93a90e4e1d8c36f833105ee15140a28123024a20dc05688191be202dc04a56178c52233440988bb114e0ffc0008936ac2b127424295efabde38a2b09c7911b3158462f0960f808e0efab06c08b036a06ec2bb810302de0634287848318d5582e2ba85771b261f5c3f08f4d0ec2136c6cb560985e23b8ab03d5c91c51559612b9564ac0b16cc23a56038aea15dc6398d990a72367ab00c79702e631cc22d8c7aabff15dc2bd95f38112190420555f18d920b1aaf6c2531dc557563c48568aba700640594c05980a3d3494ec5750af2140a602d5f12ba657542ba85772bda1e242b481b5037630140c584292bd930163f084cf0fae4a743b48c052bfe57c4aea95f31dc557fe2ba8577181e13445fd55f385fa1f740dd845b176e0de45eb834b255a0dbaaf8c4cf0fae1f84af987611c524a74af7d5c91e79578626c8bbcabab57b4aff85672be238a4af78f690a6615d42bd840f085210847958df11e0218a401b80750b9a57541de8bfd16f22fb445588a502da209498992e70c9a505c33b95e0abff57c471495ed1806575405fc4211e0102ee05d80bf100d57c6af78c050aee572479e95f11826116c60155f1ab923cf494e95ed0ace048c37995fea53b30142ba85790aee14147a6929d2be157fe3ee87d70f6157ce7b78c050fae15d43f08f4d0ec21254af8cc0109b62ff2af7c4272bdb57b47ad85772bde3d6c2ba85772be2303aaf7c5372be557b67ad85750aee57b460995ef183157de2ba85772bed57e62bc85772b8157b6afc81b503763b8caf695ff2c0206440218e5d05aa4b5c7515601abfe57e409155ffabf257b47718e2905da3972afcd5f51eb61f743eb81b503761ecc17e818f2bf157f63ee87d70f6957ee9d48f4ca9c7538cafd8c0f0a8a304aafdc5390a7e3062afcc5750af215dc37986ef2716141479e8f4d08ee57de5fd8bfd0a722de2afac7d7036a0e72af9c54117f557c629d8bfcabdf14d460155ed9eb615d42bb8bbd177614d45db55e98d921c02a2fc0c128bd578e3338456980b578caf48c051eb557ae21587b4980b15d42bc8577180a14d460355e9abc615d42bc84211e02575471495c91e7a11e4af3c5031e99579612c8ee2abc715e45fc55e18fe20254aefc1cb2bbb573c2c255db8af215dc29b85411b1136a62bc85771b2214d46d455d980823972470c4fb1147238445155d781ce1ae49b555d5893a121c7b795d3ab8e3cf2ae8c7f127fa573ea028698ab9b06642c355cb81ea11d2ae1d5c31be157262bc85772b89571e363938aab8b03d423755c38446371aae0c3af26a156fe3fb856529f556f629b8c6aab771e140b18370aadf18a42e6956e8d7f1afc3b882b4a847017ca1155b98ada150436b92e3278a1ce2a71cb7d29c62dfaadbc7fb0ed11dae3fa876aab6b535c9cc55b38bea565aab1c0752ac523e612e88f8ab63167423255af88c6001c1e555ad85de) (ReplayFast.packedGroup 6 0x22063708dfa90a70f941f08ef888c73cbc2878f40882b03b4360888080a7014c20884148137094c0b9809a882b014c02888e918c6214caff8e010b861054708803b07de118c1dc485380a223a463180532bfe380471288530c56095c2e1803b07de225c98b4c6391d21b8402995ff00a238dc2078e5918c610347224c638c56095c03985c3074200ec48b8e652b92394423f937d26ea228445588a506a2232c41293130d7e026c32a8e390a7e55f2563c53f0a8a364a231c62b04ae01cc01d8462922f0e8424b9565262a4df2476c2cb0249214e2068e108e570ef4a17809a88c715d42bb8c6282d7129c757405380a605ac395885311d2118c563862900a2170c6cb87890caa245c45486e111d9365e029816b0e56214c47480510b862b1c23180750dc215d42bb856902ce026c41288ab11db108472283c9253a3952370c22300a1118e563805111d2393437088ed08c64c82476d5c91e3e216c45488ed08423bc2476c3a726fa11e44764d9587de2492370c0511e663b4cae48f1f0d72170c3c9881705de216448d86e70dc211ec3938da698c722ac45288252626026c32a81672ba92b1e01c803b08423912474c05104463982429c72b10a63b9c12c8e6090a7097412f8e408e57109c02947298c6e091a231c221042e118a22ec2ef08b917a62f485e70c5b38cc9d28e4889571b2417d957a87930fac1dc42b5a85e0ee20b5c05302d6014c70c8051011615d40da81bb0aee171c01d83ef0772109c71682b50f12062c2b442b5914a4c4c2e392e704be38320b5c4211c21014e04580510af206d40dd857b02d60ad47128e19031a214c47480531c2a4e9410e8dfe80a738bc7128e11011606d40dd818d099e014c7178e251c22125c1f085771aad014e6ca84970b8a00ec1de88a71236228440483a51b7e15e42b585770a1e144470e83af26a238140f286bb158e1ca4395859f0c5a0fd448688dd18c612ac25683e100a60f22631c5750af215ec6bf853918c536562bc857b0bd2179c6ff93a51c292b1e35d86df0f2a3832474ce2f1c4a384424b80510fae15d43f085771c421d8439688e91b2d214e717885300a123a66ce853918e1214e2e284651c3a1ae424088e91c2a179c42948e98af215ec1ea85e510a7002c21186291c5911962bc8577271611bc2d28013077d0ad60b582b508ca23a4563929d2b921f5c3f085770ec2214c6ca850f08ee365a6cac7dd0fae15d42bb8f45091a365c6ce85371b46108c3d748538aee3d5c79a848110a52b1e15a816b08ca23a4ae4929d0aea15e42bb8d951eae3d1423b8ac69b2b01443ee87d70aee1cb479a84810a1e108c3d796131ea123a60288f331b2a23a43968da7a7523c8a6cac7d70fc24a743b048e99e66572478f848100a223a4476d29d1e4523a61f88d5c88cb0ad40b580512b9236541d085c7007611944748f1f1e6611fc35c83bd114223b42cf81df1c9923b62bc857b0bd2179c73993a51e1523a602885c72b9223b401d847f2ac622dc1de4465856a05ac6ca80512b92119478f8f4500ea18a43178f411d16572447480d30d5a099c10e82a304fe39d2474c4970076171c1de88ab104a23a404a446580a211941118e4c917f16742cc95ae88cb0ad46ca847f00a2143c2bb83ef1aad002e28783a52ac622f445f881310a2002c2324d9580a235d61118e44980b088c72a4ac78a1e364c26d8d8890a7143c6cb484b81e60b1a22ec2dd1d290ad60b582b50072396215acf652b923ce435c80511b2a17147938075074a1f5c2bc87e10aee0ad47af8629253a1d847a4847b0e5a363c6cb8ac708ba129c429884b00190ad615a84231df90ad660295c91e721ae46ca85c51e4e01d41d28577090a0ef445088ab104a21742cf8d751cb2369c15a8cba9b4f15dc1258671013620dc6cc83851dbd35d6ae48f39074a15e42bd8da707ea35d26cac5790af617a42f38e7b274a3c52425cd951e2905ae028884b2c2205ac1118e589b4f11744038d951e2a129c94e8f489b2b012c2bc857b07ad30160ef8e58856b096476f416b82d60ad423f84771df23914ae382212b0e4ea215ad5c70aea15e477a848b0a063cd20b5cc0500ea571c0b5850f1dea171c01d83bd1156209415a809b11d305cc76b42b59ca2096476b42b38c6e19ca0b5c08b0862177460280752b8e0ad477a85c700760ef445088ab114e22b441288f307fe189c0b5809b0aa2092c3c482b2856b022c0da81bb0aee0ad40c88ecb02e631aa15ac577011630140da81bb0b8e00ec1de88a1115a558c0b5819118d505ae602862d0aea15dc6c9808b08621914ae3816702e605ac47485452c06199c7208d95056a1fc4267943a980b571c78f8f271de2171c01d847f077a22844658c051e5e17746e0957d1d3e1b2417d87011b4e05cc7694dc19e4e571c78f847f1e5e37042ba83ef1ab13706793808b036a06ec29b85391b4e06446394da7811606d40dd867103223b4c7268259184d30160458645086123b61118e5091d315d42bb88e91b2632ec2a286711b3123a62ba85770a86151c66386711b6d212eae3808b036a06ec2bb8e251c32063470e850f109631ac23b929d1c41212e4258e24912f1e5c706484b82e6383241bc5c9007207da372c50f2af91afe36480f305f60b1a231ced305aa39cc7598e9f08370c6495642b5807217242bc857b04b2)))) (q (q (ReplayFast.packedGroup 6 0x585627f8768a4cf49441f19266aa4b549442b495989ee2562ae1d5c32b71584e4428316a9230534a4894b0ac1b1d7c311558b88b649fa59cc7db0faa562a592c2f3093a3582420c7eb10810d0e59c834315de0cdc5784343867a0d0c5924b3996722cd419a8b02ac17016c1075609a2120fbc872560789be13ac5fc5601a65a0cbaafdc7ef2ad521be4378928abef058c1b955ef80be4ce27a6c70d1e9957b602e84b907b5537e9fa94deabcf41447679074abcb11cc26655db8e1a04b49af55d98fde073c27a8586aba7003cae955d59732136c5ca55c389ea138c66155b9973a333426e8cc4a1d343a41f383ed21b556c6412959ea1db0f8c87650e9a1be0f8c87454eb8fda53aaad7c3c3095d05d60a2819f02e9568e07982c4a4670fa41f79232ab1f1cbc9495589992a330436c8cbeab0f00840595575a9ae11d2ab5c4f101d703ac2c3555f8216309aaa2c7570a150276386873c813302740008098aa870bdc0c55533a78a161aa16d42d06dd53d6038873ca9d71c34348873d29c324d449054dd92461a428dec3532379534e36e86db19a5532e07b82c4a98f006412254b9810a091220ac5a50b420c64acb801b05910e9e1d3841484031b0410054a789b653aaa52c1cf29714c5e2e693168aa311fc2a848bf8a6a22fa04dc07301350f2601d83c8a92b00ecac74f4d8fce3d32a42c53729c151163f594a4a81b0df4a0654358a8e525246cc4db11b121061bc8840a4f7124493d4f2f8bde3cba6f2c1d11bc935862ea8d6091d314e447445e98b8e17a247cc1df11f150be01d83bc9b53576c6d454218b9a4b9a9fac4f529a54f461c39434a5c715b4971532f872a4cba631c5d518c508de12b8236a74b1574a65538b83ae52129c2c55d28414df63c193d0a6a30e849be495187422542482c1e31209227e132889e84d309a4a6352b78aee4ada944d0911fd212748404d958b8e365211bc0730c5608da93dc5d107da0eea937c723294d3dbe2ec875327993da62f785f10fc93d6e36482f90dfd3d5e2fa95a29e9b139cadc4f498e1a0c52463c585118e10e27a0d26f2512143c93d4f3d8b5e169c30d4f3980ba0f5a235c01b026a11aa797c6310bae16fa795c55d08e53c9e2fb83d89e3f01640e14f0b9e1613942798af89e172bd42748b409e033b8c6b78d9f09da3062771cee31abe13a45f54ee389ca13cc6014edb9db6408416a8ff69db70bb416b90ae9d9f125c24e906c9d7f3afc8df82f320453afe16e82db20e93ace17b818e9d471b3416349c183ce0eac2ff933a937f26fc4e085be8c5b136c31645518a1e1b942a888f111993a3e22d853d20bd1a0e34185be9bcb02d495d93fc9bc3192c3f486969aeb076c40285929ac30104aba4c6980fe091a602c7f30ec1254e0ea839c91d3053442948bf89a2254c473858090a7072c0bd462d8fde5362313c2f305be38e22f4c3e127e9012e94e804b2b8e17a43138de91e6a108430180531e9258342068f228c4f012cae386270c5a108479c462d8c4e17a402586030c5a040c02984211bd918b6316804b094e108430188811d1e17a43138579036a06ec6f6818d18d205b476f46278c5a17a4025860310a611dc25385330af206d40dd88bf18d2063408180530c4e143c2068de0917f11dc25385750af2189c29c8d8a90a714cc2f495c7036a06ec3018de500a6040c747818d028257da313c5790aee129c23b8d888bd31094025d29d0c5a0e8c2f4860310a635d42e38c0500a622046d195c9009635846f48e551ea23cd475081df00821b04313859f117d189e313862911d23c8a6b0c04b0c06301444095c91aea18b41d182231c7239446b084a70d8203b423c956a9cef135c6b14d619ca211e44a8404b8c06301444095c9253a18b4029804b255a0c643f086030fae1da44298d611caa088475b4d618af215dc73b87331d6a374c253841308523584759850f1d7539de2ba85791aca53746b64e7585f20b12602ce8f253a18b442985750af239d46028d5509ba3562602d29d180939d694e862d1d1e214c5ef4e6f8d921bea46bc8d71261388672c81711c81372e6e58e3905da3a526e5c2db05ae39026d3c2ed05ce3a9a54ec07f04fe090245fc8a107710f2e28795b12ac5012e025929d1ced012e316860307ca012c73783cb1d1e39721e5c0531d45012e31683e50bd2180c2e38ecf1cea014c4408dcb1c66077c71083a30af2129c23c8a9d153e0eec4508809119622fc1e5859f00961ae43608e811b4e39a273acecf0b8e18b41f285791d1e0eec453891b1d7e39d42538d549d7f15e42bb8ebe9d9f01047194ebf875e4d44ae38e692a663a02751c4251b953a7e13f83709d1f088c7478e9f1c8a12747324e9f9d3e571c7284e9f9d1e121c7224e8f88424a7474795c71d3e3d9424a8f489d3f126c2478f569d1f3a3c24784831e693a3e79c847d1e913a2e3d885688c5b088c3164e73abfe1f743eb81bb0aee15ec3da83710c6a0b1c010840a9cbb05045ef462d8af215ec3164e2d86320b1400d95968bd3088c2f44e2985fa38960c481229c43572473a4e1985ee4b5a70ac2f71c0303cc6ffc043024917a62bc857b0bd137c635682a29b8301fc1224dbf8eae4ea26d3c0430fba06ec07986bf005601fc1b84da380a610acae14d9786320b0a631c041077123a62bb857b0102102a44bc045077d) (q (ReplayFast.packedGroup 6 0x40a481c8485205d5cfe08b943918c55bce18396f306015cf6183831906094d6e242935aa533172494c507da0fa089410c821f211941f6894907d043a430a894c223042a44a2b9dc5cd0b8e4422b9cc5c90b9e175492857378bf24ce2b9ac5f9050e4ce2b99c03526b521263f1801b00ba2122b98d731093a121c8f45731a3ae12248e7572f890e43e2b96c04325a15cae45088ad07fd4206871821d21015ca635c86e6ae4f5c9c86a821d20fd5c9e10a8223226d5c9686e8ff30912439ab91c6f30c41214e0e58852ae4317bcb8fc5d70c3d5c760908304a24f42fc10a9126ae37358c26b8be496731f6c3ea87b116721bbc9e355dd8fe25772b8cc7db0faa4e6caa287b0ae2f449c10e91eca70707ec9c1571597ca337c6948d6d1ad607ec3f69382ae271bcc60253c9a792088c9e75711850e082c1a3939aae1f5c3c10e822320f15c3e851821522295c361279194a8570944a15570b9fee04fc85f517da1ca45f41269208ae13093490d5707ae0e492492a847b24815c1eb83847909224a1ab83d293090a49f2b82c2f90f615b4636996d0ae0717349a95701a44a088c86b4d8f8dee178a6b2cd8f1ac95bfe3ed87d50f69573e3f895cead87072cb615667867a599ab7ec7f1039e50eab7dcfc104ba43528bacfc322ea093c86b56f9a9ae11bab58d6310c1e573ab03c60f0d313596b0396b11aba135c6b254dfa0be12148274d9da9be36745f28bfd09d6305ab7bc4cb1b595bd6b179405a80a1a52b79c0f302415bc69a3827c9fa30f8c7e856ef862e5b7c13c56ed8fe250eab75c7b305fa064ab74c6f30ec55a6e3798764a68b5a6c5fe484982ca070a0afd33502be4e7a3cfc771029621243cf4d07a9664d14683549fa93e1e72b73c533271954ce3f784db2a6618b2b5fc7e30c760924b5f808303855b967a4819f06bd5b8e36b84e70a820312b70d32d29c91a6e2a3869aadbf21dc44456dd88b6417294bd29725255b6e2148d74adb3409c8cb82db216d5b5e3389364adab19b42df56d392561e62075c7ef0e16136c07556d181fe11cab67c5570f5d5b361f191d6ad9758a426653f5856e4fd41b7561d80aa5872b64c1d12bf505d60e3810702e93676a6f8d9d09ee13bc6ac56c786f2312ab62c11b03155b0e0a58852a3b7476c8f683e123a1550e0ab954306dd5b06836910305b646e2b5fc0852d5d5af62d885b70d190c460968310ad771b24162494786a6251ab5cc0e5100d5ade6818cfd0a6e33eab5ac3f107da481ab59d21907de480ab58c4ef09c63552b03cbdf17c213545f44d8fac0e138427b84ed1b1d581eb038c0109a6302ab57c63b04915ab629c85431aad5aae9378dacad5317dc1ea56a78b425a9aa6dc6db2c9a300a6d6d4db1b595966b359658ad4f168c34656838b5e5a0ab52d24f252a0f8493255cd8c1e56be93183e3249923161e18439118a230c46d88fb2b9a56bab51c07d00f6070a022c045016558a602c83d8895f1c2c1e19629095d5a8631d8244ad3f02140e1569da80a58bab4dc4db17f15a665bf810d17794fd60db832a9b3b4fd46ce84ed1ad95a3e19e968ea88b1dc41be9444ad2f00641ec56958a72053497d5693a9c21ceab48c63b04855a3e3f381c709de042436b9666ad1b4fe40cf93d485770aec95253d582124f52b45c4e909ca2e3ab44ca19142a16fab43c5ef0c3d007600e83d8ad0b16b42d9868caccf04b438692f2ac970cac1948137267152e61b694b906dd057e0af8244ac43151cb2547bd8f7a2e74b108ccc8f7b1ef4b338cbcad0716d4346568182960ddc9b6567f8c6219cab3ec157056e0dbab3dc63b1b8159e63ed87d50f6159de2f7861a8d071a1c341567585760dbab39c7e70dae1ce2b38c13b2ce2539265fd67319662e742768cbeace759cc27b84ef195159ce5c784eb172559c6369832eacdf010c090566d8992131409c83d8acd70ebc1d584c4acd307ac1d786d30b7d599e3de9621172559964cd899d0b7d0ae615c832aacc70bc4880566185be42ba9fcc4e9039e04249fc93c2acbf1dcc0a88518998b331426f84d3197d331665c84eb198943ae87583e321c559762798cbca87b02dca1e565b82823fa2aafd55f17122e4c0868b6aacb34ae426547bd89de139c5cc473f8d8e1bfa39dc73f0f7a1ceab2bc0d1038559560fd900890a7214c2c05639899658e4262565381060912b28cd731abe1b6c6814c2f82160424617564f818250f6098943cac9b1b5c36c8bb6ac971e74424c84902f1592636e8b34a87b0f0c388943cac8f16243b054278abe509a979d2f30e7159163f78586ac87008400d80d0ac830adc984563f82760cba256c131095958b6b1f962d188558fe08381091a1958b60858c6eaabf58b4aaf8c20ac5b041c0848c94a6870d2c3b14ebf9d7e58b4b1f910a90a74d0c42954eb8c1e53aab1fc2df05e642cab1ec7eb0a82160aa1ed43d087158ee22d84acac7304d42395637836e0cbab1ac12d1e91504e0e5837b282558ce38584ae926724ac4995459839e5162b18c7f10b0d58be3f8857e917f073c45f562d9d7e3feab15c887062d58a60d28438a8b353bc27a9458a1b70fbc1f490da9b1b13746c65627a5be04f2b12c7e30fbe0cbc1b181c2ac471c3419e873cac4313a427a8cbea91f523c0a2561f8f2e1e4c8fb561d8bd60f32b0dc16302b611cab0cc13b0659) (ReplayFast.packedGroup 6 0x1bc434157d18e321f92b11c4f72c455f3602f97cc8c33186430b85beaf8b1c5c3b15179af8a0bcc16e901ea1d745e41f4917aa1b7436c87557cf976a019c59357cd8bfe0f62be5c06d00d62bbabe4ccb519221b6465957c78e3e132abe2cff305be42aabe1c5ab0b461882be0c6cd05855946b28964919ee1b646ae57bf80ce2dd2bdec06717a5592636b96488d971b3c36587e4af77120486e50f5890a43d2bdcc497093a3fe2bdbc5f5041d4ace9598360926724cc9c457b58d8a1b0c3f2417b83920e1c049817a8f331dbc29d8798a9270724a4957b3823604749f0410186de04043c2877f08d95ec63f585410dba1dc49ded3bd0afd500606094009d6f3adc0e157af920653e2b6ac7150e2616fa32fc65f2da95eb63ff834d12a54f9e3fd93e70e261bac3b154e1a9c2581abd5c70b09c61cf2bd4d59f25f20ff2b19c12f09c658cabd3d40f26615e963fc834d2dd15e8e3f894f8af431fcc3d748718c221fb405a933110e24cba39ac7ed29f223fc480893512461cd43e58698af3f12fc02e83daaf3b1c5c265579b823a02b40c957998b421694b36963908e6006c1ec579787aa5aa4b66c5fb0fc9477e7b4861a89bf5b348ef44af89be12ba942c47f092e4a12bcad70527b2579abc9c1e7051d5e46957828ead27183cb499606af1f1ddc3da5419a8320cba40fc81f2a3d5e3633c827d10e2581a93ad275252a143c942578b90e209f2b03c7ed2c0d20ce2b983950cfa20cc13e44af8cee1fb430786991242249c46d84ae906320c4087578991ba12be46484aeaae71774ab98672af0f1b1c23657858b5a186abc1d7190aa55c16b829252803b16c400e4a15942a286401557818b4216ac339577fa2125df6851825521a950f633b943caef706e40c757798ce21edaa48c1c9070e024ca4849598c2a2562bbbcc692eee091ab58c6330ce558063f696b0823304ec93792fd2bde5802089c6190c2e4cea025c04b00a1000e08c800302255dde0428190aeeb17cc30f55df8bae16ac31993570c39556e3f895de8bdf17bcaad576f87565dbabb9c49d1a415dc630986948793171c1e454958b9a525246cc53511b15cee2ea973aae5b0624b9657038c8a5c0a15cc71d057158d619e9634ace31c8cb3854378cfa50da235c71b08d549ee01a927a85771dfc15d54278ef2509ab0cc7232c3157be2ff95eea74b1e049d2490f872a243a68ec3951a3951ae2b3946aae471f6c3ea85ef2baa1ec437b9722ab9f573cb185721887e3c9aaeac69d2e41570eae1822104364222ae1d0fd04264532adcd5b92b865752bb7c5f70b7d50e6a1c9320aedb097484a53458fde160a05dc0bb268945d6bb39174acbb2e4cb2e8ca8aed717bc2ed861e99732e4c65e84dd19715da626884e917295d9ebb49766ae1b4424b868fe4aed3097c12a825b1efd5d9ebb38f8504a23e82bb3c25d2e855d96042836301f60592bb1c2172e095d862f7868caebf4bc49ee849308f2418a6c6cd8d1b355d4e86a8fc1049e45ca899d2192266085c868572f8a925c6647888a4ae2b3df41299078ae2309641268f93042e3ea27d1cfa32ea55c16942848720e93e8e12682591f453fd6242849d1fea085c83056eba00e085c9ec9252ad7b3fd4b978ffe9feb121424e8ff4ab6b44bc8648217240d451692982172289401e7f99007042e41427cbcf971f0e085c7e55141a282438410b924c80931a94024542ba8565af28a8d15102e6088cba45151ae4e3e740b6900f9ff60854807508ba116088c10a915080930a6c02454598bf2082a6c6cd8d17fe501e2688c089b1b13a46c64ca38fe2501c34b4849856e4cd2024c0490fb61f54baf88490c4656d2424c0490fb61f54baf845300920384b758623052e5c14b8896ff03b20d1c3ed87d50f625c4c65f82f9266a5c6406e8ca3089610842b3855b1091328eb8a8c8d171e328c6598cb10fe207eca2c48499092497ab75c0490fb61f54b75975f8de61ec2b75c6232dd55d6e12c8faa90933c9c00c8848a25744acbad90c4a2575d6c10a912aaeb7087c10c908eae8f43147dc824f22cd5c163ed87d52e095d0e12b825f212d5c4eb87974704ae5d22b82c63b2d225c140af56eb80925c448aa542ba856427c12b8f88ad7b463c7ee824f21fd4556b5e9155042a4422b5ec2232e85012602497212b6b5c4483e404988a61f7cb90975b2e26038402484270fb61f54b754049aeb65c843188297084601249e48d9d24bd4f262fb843f0d1901266ce80e1052e0764b88975f01ba5d6cb90844b084618c43ed87d50d1a5a14b5e84270bee1ecc17c82fd02be0124bb195b527925d8462a57638fb61f7cb2c94972c715d86699837b19515d7eb909726ad6b453410a90fcad675ad4b59575d88a6142abadc7db0faa114c213953b0f655d6624b83bca4d30fbc1f192689b4318543098da0aeaf18543098c1aaa8f01e4aa3447d88fa123c9415755892a123423d905e98470d4c6115753a132094c7c34f9384b209347c957519f7a4344127916eab6b1f8cada4f9d9f1a08547ce574f83b24e6a896c21f042a44b2ba6c4971ac15d2e10c9090a6d701549b557499f1a08747be508ba20608748455747ae1e0854111824f1f395c462fc81d92e21348608b85d500823482ba2c47921f143be2e8910aa10b43bc10e9084ae87423c10e9108a10701340279082ae83))) (q (ReplayFast.packedGroup 6 0x22345d4826315f254142ae81fb17f61dbc487488d876e2e4c0478c03106621ac4a9880317fe192c3e8967d178e4a9c15294cd03aa57d414094cf0676184409586951e922234494486b90660d1c5e3886b05320242448d40527f921ae41983b717262ffc308808f1806192c1a38bc706621f9c34a8921126a0274267886b0ac635d2435c7271b3920ce1db8b93011e300c5db83832c9a1c9c37e81ed21b10ede14d82f595f201ac5ef42778c22489a134c37905e902465d482690662023c60187e7175202445ff82a11066114457c8bf901762ff40fd94f72f5e222a048cb930662023c60187e71752192c33c81fb0c220244bc5869284c719e432580b503a25034416945b0b0a2f5c04596e682631ffcc1640918e1a07ec0d280b5062e2be444482a112462ffc33c982a811f07540988bb7011e2be414d8297172607b45d48567015254149c892ab037652d4448408f82622edc0ea87f9011e0a7414c8b93175207b433385671c021ed43bb82431121023e0ea87f901a62ffc13b81d50ff258ac5fd8131176e0a445c981ed0ace38045eb8375011e19143db87b50eee1dd4bbb97431f0a434c20990cd0a1e433ca86847301fa063a047c291172604c45db81d50ace38045eb837503da1fe4b158bfb273626ec4db82630116023c04881910326054c09290d721a6011c208806b00ca432486683b70a1e228486788072da20aac854426383da0dd4131886b10da223c48f93290d2a2f1c308834b180158ae0ac94270abe4ccc20f81908e7b1fe413bd46b054504c60ea939b06620d1cbd68bc718021c34098829705322be45ff87ed0c2209dc5fe95bf099e1cf449c89230d3219dc2238bec84ef5b245ef4131af5a30040ea939b068e2f1c5d4813104d30a6c14e8af910e22ffa098d6df17521fe40ea939b04d22f5c5c9822b068e2f1c0fd97ad18021c34198827715f20a845ff87ed0c2219e4b778279025604c49a38bf9123a15e434994b52ecd09de5d4826917ae2e4c11581fb0e1a0cc406980b5054609dc43a8879110e240c41594f706260c5c5fc82a502560664b1585330aca2ff43f78584ac574a84b1556df97521fe40ea939b04d22f5c5c9822b068e2f1c0fd97ad18021c34198808b01c25b7c57c58438ace1edab6fc0b504ee21d443c888710560c5c0cc80d8ac572be42bc81c32c56022c06c562bac560c140bf969f8cce1edab15c2fd2a87159c0c954b58482020cb4f42698ef651cca61954305f209a43d84891a8e62f5c1ba822b212d20ce40189530662300c3f3829917520a8457c80b5053a2e4c0ea872730860d1c5e3870d03f620cc5eb837d04561dc413b887510e6221c44894b5062d20ce05a815710661f64a66836f04520a9413b94f9adbe0c4a419c157016a15e4985883304524fb413b81c310ea04acb15483382ae02d4a66836b0eda0a94419831317da222c226890317fa3674a7c584398061bf45db964d03da0e0c86c5841868e58623f1c7db0fc61f547b49336b07f0d343798766b07b0d2c38c8768b07713cc2c358398fe2516cbd157418a3a11b2b98d7312e8125660fd8958af275b44a725627ac4e070ab72cf8f049a3eaab27d8230601584e12f8f82a45b45e48d382db20a943be2e390ee9107220c916556b8b6216a430e54898b56168c30d541583d25e4a9b5d26f2bde5862930c71906553d962ed85f30c413c563a994149dfb19f4b274edf89e21fbc30a833b03f60274ab589310332584a32fc65f0f61078e0f18073100d396610e804a9bdb37b472c4ebb83c24daa73dd489124937b675d8f650ba637b437082151cf617d49308efd1e2a2494455885d022e0bbc76f52618bb64b0275dc6e1042a087c73d8ebb0bea3d7e35993369e2b15e42bd83ef07c60144c188f149bdb3b7c12c825b1bda10ac7af52598bae1aa43394883a4c2121492c42f5866e0a9c38687710fce1b64b72888312620bd41118736adcb221444796e4b06f57bc06797cc9c03530c0ab938d1c02063ac1ac717098960ce1a6839c8d131a243f258318be60f520aec16102b9382e76e8ec90932382ac17d8190c6a14bac16c34b12a51026c0c85bf081214bac15c6110d2560a61a39366b04f058c3c2836eb04b3cfc2438f02b04716a42dd86f8b043176437c4635875a177431a415d82ba00aac0fc1bd099960762f984cca867058ca19581b8ade15b46c958198efa1e042df53ef8ba24fbac0bc015004e0482457c011115d60562f8871b0b7d604e2b9856d1af1604613f95eeafdf15cc2b797eeb01f125c7a3580d82de22f4c05c8f30a9518d631a85beb01300ecbf088b70771601e2588f088d3f1a7c3f258058ae615bc03c862f0801600e31497e5258e1932bebd7e52fae5fa2c00c7fb2fff1c5c3b057fd80360482bfdd5151e7d5fe62b7856d0aba158c6b357f792263b22bfac26f05455fce12d92ceafe34b2436e9320afdf22c440488bb11420fec00083b8afc315cc2b797e0afd315bc2b697e8a7df12141dd93ef2fdb15bc2b886b908bd5fae00d9398afcf15bc2b884850d725f9c49b57e98f221522bf3d3ef08bd5f962b9856f0c520fe21e2c5730ae20f12bf1c8e309f55f8603a83faafbf4fbcbed57dd82de152abedc56f0ae2039c23057d987f65f5e45688eeafab013c1e3493d8ace5de21ffc62907fd21860fd809d044e218449e57d38dd6) (q (ReplayFast.packedGroup 6 0x1c641958329037e04dcb9a87e4b08b054c08d818eb07b1b3c2365833b0660bbc7a45833b0663ffc16c8fecb0670b5c17890b4b05b2e242798c90b0571f9429093eaafc75f8c27b84f117795f8e67e84f517695ebe37a87669dbf1c3476f53cb8a8a072c9e557a78fe6140c3b4522d810e102a8bcd17924595e2e31886330fc9595eb519656aeef17743638700ae8741ac7fb82dd20415cee17482e124395ce633786610b7d58b6b168b81021a2efab73c7f30ed15b8637a85e2aaa3168caa84dab89d236aab6fc1352aad59f63638472aceb1f7c3ea8768ac9b5ce4b9d90e50b86438ab22c6eb0de216fab20d0fd0e5e4402ac7d58f251d58fe3ff983ca90f521cb1f903b0922411ab1fc493092a482a063c0c7010e070aad6c1350991569638b8723069d56563fc9594a09f4154246904ea0d35694834849120ed5696249849d252555de12282410c7e0dba2fdc5fb0e2e0f72aabc7170991541e828849524a553e61a99120a9ef3fec16b90b2a9d7430c39690c68143028445754dd84de57baa6dc3532aee08e2a4cc8e70afd51d60e585390b09518e9928c62a8b7184c3f884f32f4d511e0e896448d274d84349541ba83601ac0368aeaa8372c5c0338b8ea81b1c8cb1f522da45a439a994c51b2da1224e1bc82a72652224ca4c540588765f329f5c6cb08e522cebf188b2a72316b42d2861aa6f31acc31152c788760f62962c5e10e014816363851b08e5409616e82ef05e640727a4cf4905b60bb48d24f49a08e0b548124e01a44612749024c01a58e0ffa5f6c12d2aae58d25ebc33d09ee53aa5e3c2550caa4b149bc4bc1adc24c224ddc7f92a1d26e62d185b30e0126de058819092531e5c973407786a601da487c497285d234e1658d609113012cbda48738af2518a437c6cd0591045635c80e7022921b614293389093174cad647e38baa50ba1dbc27f2b4a227a1afc393025a2132189c1b706dd0bd62c184a311a623f215ec77b0fee57aca3a42778f8a0d7a047c08f05e906a63bf967481771dec9b2408f90e60a5c0d48c01017608a40478b79175208ac5eb82a12b762ffc5fd87ed0cf209dc15e8c03076e0e1c32594b112921844a6e42bd85422ffc33c81a918021fb405d822903b21fe4424877b266a4e6c5e382a505f20cc40fd870d0f621844189864529ba222213bc2a117fe02ec5d4822b17ae06a4600822903b2023c5bc89b9137a2edc1c08277271e4cd40dd81ed0c224e6c3bd87f9069e0af418e87e510da1f8c3d8486d9e5e435213bc08f16f22edc1c082a117fe092c0d48c0118061bf4a6d864b24525e049b48276835307643ff9833052e2edc0d48c0305362e4c0f6808f16f20e0405d822903b22ea41158bd7271e4cd49cd815b06960b145e385ad03f6082c83f41a990e621b443781a9125121be32587e9176e023c5bc8385076e02ec114950729622f5cadd8bfa84c31ffc0d5c1d9073906a633c89491246378205dc873052e2ea41508bff0cf221bc60187e9076e06a40ec808f16f20e1c32581ab17ae243c1ce93670ffe2ff460081cb0c221a4c130892703da240c5db93452c8202ea487c34706962edc60081ed0c220982437c29703520764437834b273521be600886f0c2221b2437c86d05362e4c4378049176e07b4600808f16f20e043ed86750fda09843228453121e2ff23f1d39b0fc64352487c08f16f2511caad486f98022ea40478b7905422ffc33c861110de15dc2ba8bfb17fa14e4aad486f980206a43fc82a117fe18443f68ba90cf20a6c5c981d9011e2de49cd8347176e0e040f682610c8a21bc3bd87e50f621c7418e86ff0b46057a437c29b172606a45d486790fda18440478b7903b24e6c1a38bb7070207b4130845317fa19145eb814b0d32556c48e8533111e4d943b6836084c309844378692835306a4436c2a117fd06a64368c0305362e4c3fc8bc703b206a4c198bb7066607b44db890f0f9626ec49481fb04f24fac11349bb8c262f7a4dbc7f903b260cc5db829b054a0a9c5eb877b273e4cd49cd81bb010a0a5cb5094c50fca1d143d8490f90da300c0d48bc70ff20764c198bb70666243c494c2971751243e33c81fb29f209e20d4cc0110da300c3f68bc70e1a1fe414b8ba90cf207ec308833b2dde09e40d48875268e243c49a891d0eda1cdc34986d50c8a1ec2436c86d10e70a6c5c943b7811e0edc5bc486d85422ffc325808f16f20e1c3f48bc703b20a5c5d481fb0cf209e4439934710da2474130869303da18445db8c01111b1ffcc1943b78a8a114c5fe40918b4216b4380408f876e2ffc14c809118025eb45db829d172607b40478c0307062ea40988bc703f641fcaf79395219643541f48bde9067082c10485ab298d0ede17a883317da024460083b706962f1c0478c030fd20a6c14b8b931752192c0608d1c90d70e0ca0d483388960bd21dbc0911802098e3ff89528123023c60181d5076e2e4c1318bd706fa024414b8af905322ffc325886b12a64d9c3e88bfd283614dc2998bfb02b24e140c88bed01162f02048c26317ae0edc5c98ba9011e300c4198091178e0d1c4a98803281a2ffa048c26317ae0edc5c98ba90456023c60187710fce1c34048895326ce200c5fe8bff0ada07ec487426390660edc5c9808f18061f9c0ea815710d6254c9b387d110062ff4a66967d17fe15b41148bc70e1a) (ReplayFast.packedGroup 6 0x10cc0349262b10315bc4c989cb319a26cc3f697158cee183c96d497f939e114c223988112fd29864c983ab075e2982b11c9cf08a6261cc618aa09f273e4cb8a496f87222b244b744ad88b612b2530c70b0e1a29824b7c90911f615fa46cc7730ade0e444c9898311b225d4386896f121223ecb11496f8cee19e44bf985b12dd297e33b867914be616c51e4a438cee19f45214acd87560ebc385870d1599612e564857e955307540ab984a9327264c4e7cac90a1616f24c9c9cf1552114c0348992ad93185419d96c8b03f0eac1d683af0fb21f6cc0f58d795921ce439d870d319d635633c86771342616c4da58d3888e26d2c68c1c7039a259ac5ec3ab075e1c2cc5e583983a260e2c67ca5d0c1e29baa85c3ad075e2424a85876f317163362dc85a70b6a16bc1d583af0e161c344df94e51351632e19f83451669632622482a2b18f200c4a9498b938e11544c5806915492b3e1d583af0e161c3456758c583f25002c61c0691385620e0348984955f0eb41d7988294bf0eac1d78a5f29ca2aba4bac3ab075e25d2c60c3e907de48aac4dc3ab075e04bc096989ab17f1fbc56483ab075e1ce431698bd8e1a626a51ec3ab075e28c4a728a3cb16f06bc1b858b586d60db40d787d10739550633e9540b1672b242de58b18162064a566cacd29ca299ab69d6d311f961a6c4989a095a31dec3d94ac9b162133c564986931652b265688ac913792b46c5a98b715a162d627798b4b1770e5451fd893147d62e656b943315152ad633b8679156a616c51f58b1b162135c2708a9ab16f62e4c5b89bcb173133cc3498b715932a6c27b8ac8b16f133cc3498b709de13b455458b7899e61a44e798b589d626cac59cabb0b72169c2da85af137e13b454f5215a42a11e490558b1937a134c4d958af84b23482c56c679156d62ae198839cb1531c643b258a783761f92c52c25d21a11b9602085d52b0a1b92c36c71906515ad6c498a3aaad3055c1b55443a8865e8a960c5710ade119a835c2ef05da41aa2dec5a7075216bc1d585bd2582497a189c2b706520c9c3ec8312a0431fc404993048b7b169c2d790210b7a4b048a6d6b5044608748445021a0420d1c8a685a70b5e42fc11192c123d945362d385af043e089496090fca0430ea4527902121be0ea40f68223143255a49235021949e16e40149021229a297416290af054e29e486890af05b23b6cc529100a29b4084527914d067e26ca8a6d0bf0b4e16bcc4993df06964224310821d21f94086527914d20420b540f68a19044655a490c514db14e293c0f68223043e085450c956923da0c648a655698b4e16bcab4986d12f940868108029002e0492c53c5b90052005c16298a7024a40861d791ab2042121c54d58a7949e0b5416d903f149e0b5416e921d14ba293c1538a790b7200a416298a58b7200a42d380170e02530c09358a38b9a2492c50c7d90fa21d92b4dc7f32d355cae03c862f2e55627e835848724fd62763ec87b0b13729d4a728ad2b1330e4c1ca8a30b03f607c222575f899e5d7ac4bc0b5312b074406c52bb83a24aec2c25893852e53822abc5572639566e281959b09994db61c0936cb1230ea41d680a90ace10c2c47d0251e9161e6c3c818ab11b192cb76588b8642083ac44c999026226a2c43c34f30ed62162b989b4b107270ca1989aeae930eb41d78a7928662a827ced74904463e72c40c067136961fe0339664959f29aca728aceb0fb191434b497592ea53944c2586f835e0e72b11d5d912c55386c37987ca4c7263c4be860f12fe19dc1d583af24ba0f0c4c294e512ea25f430787ed12c65384b11525d87520eac1d79263246211fc92e587d92fa01b44b1587ba2aa422c3cb9726b0f3055c164587783aa4e6ac3ac0691555576e0e695dab0e7085480449f193c253944f85871869a4d9ac37c06b30db019c4d9531d875a0ebcad54841a966210498e586bb0d6151c2a28ac2b0d727bc2a089f8b0a7614c4f558698e2e59aaa21c9011052510ac33c2b70601619608686dd2c41618e909921f08fe481ac30c559309158062789600b0bf1c5c27f966ab0bb0eb41d787790ab614a2c2dc68b07560eb40678444b0b306dc0d8818ea4b706cc147505987560ebcc2a83e124b6121c82c5855a502121c8365191a4f24914242928ca20b1ee4910917104a2434a3dcd1910f7244128c8c24d04b64642c29c99900d2259ac24c159293952161d483ab249a4dde1f4922e943f27bc254c4a9158626f4229984e909f01a44c144a9909e61240ac8abf0ade055c5408391037206dc0a3985313060744c2384a9159614dca42837d143e0a744de8ac5309a4ddc9fe44a9b08e0744c2a86450ade1dcc1c883ab075e199c56287f130ae1a5ca1d8927123a133c0d68909098e12a455d585787560eb433a8677088a2ab2c2ac3a9075a10c2c29d8530536287ac29d84902ae2a042d380250b6a16bc125824705420a5c51d93df0c3e08acb874827a886209ca2f58518c8a20b2427c0e1130661240dc98470116056455f856f02ae2a041c8814730a2213c0e6808eb0a36134047584787560eb405a80b7308d6126c2489bd01c2613e0338982b09b0eac1d7812d025e298296ec0cf25b9612e1b8836b0fa23acc4a9584983aa0642a42c3a9075a10c4322948494c32984a728abab08f2ab496e8a3aae6b0bbc85741378696))))) (q (q (q (ReplayFast.packedGroup 6 0x53e564899312de27642a0895911fe24d44c583af075a50cc53398930b72169c37c89d513261fbc4ec896f159215044ac88fd12561e643b788fb118623fc46a8903120e260c2b9801f073e16bc1d583af31320844518867d01825184a1b890d07ee0fd4382870b0e0e1c2453184cd135204ac0e7884d0a2a053c24f84a12292173401f8eba93b327544c98ac912de0ebc1d68197152650cc56d853512b223fc49a98bf0afa16e42d386f907560cec53a94e515a6116c282927e93ab264c4b786d7075e15f41d58aab13aa11544ca89dd29ca276453a49dd9556260c4b785b90b4e1be456483a907560ebc56985010786220a4ecd8bd2d9127565558ac9132625bc1d783ad032e2a4ca198adb0a6a2564480892313062b9c33b96069307260c4e7498b8e1a0cecb39498392fe25bc2dc85a70df2065c4c98ac9075a0ebc2288447156e3cf455c8a7d0c1e1b5ca1992911562162493a497f888e2a5a4b7c19713260eb41d78a6115022b2ca1987e7157e15bc3b7896f12fe2ab44c1954092ff2b2c1d783ad032e2a04a198abf0ede264c3f3897f12de0ebc1d68197150250cc55f856f14c2264c2288ac52e2a2a6a4bfc3af075a065c5409433157e15bc4c98acb0fce2b24561853712b223ec3b78a6112de295c484496f872a5ad24b3c3a9075a0ebc91b926d090a49ca4acc7ef0afd0d5656483ad06aa49ca46cc3ab075e2a14a728a5a87231f643d943558b1249c20cbc19708a60d54c2789bc86ab25fc0cb83550ac6114c1d583af14ba539422885b90b6a0d44c30878703ae15d44c989590fce1dc41c886d7312620142238f3d24c628dcb4187e50e0a62acc6b8931121215bcc42806915410d56014801702420d54c4989d913de16e42d3897f0df2007c1d485af075e23644f082112ca923661aa89990b72169c4bf86f913de23644c983a9075e0d1c1a2973091b325644c9835513de1b5c2dc85a712fe1be401483a9002e0ebc09389dd06f24ec20cbc8d906aa264c4ac89f913de624c4ec86d730d61f9c3b8896f12ce27541be96e30f3a065c959496f86aa25644fc89ef3126276411589d512cf0a7414d89fd28d2259a46cc8d9309225bc4c58ac292df23641aa8a1f132625643f387710b72169c4bf86f906a22b2401480250b6a1b5c2a08a0331260b2412491bb23260d4c9de48d98a66264c4ac87e70ee20e4456488d914c22b0c2b68a4891b314cc2ae89f106a200a42dc8a03059216d44bf8787132625643f385a70df20e4456483ab075e1b5c4c5856d312625bc382870d159a13345188151025663340e794450b06283c47d829d103229bc05a829b11b125be2998a430ada1f9c3b8896e9487624c29987e715920eac1d683af0cea2ad451b8445037a15fc26688ff0fa624d4b39833112a528de52198ad146d2ad633a85330ee2112455a8abb06f20df414e8a0a95771b5c3f38ac927792ad62bc8ac9003e0094c49880305421f9406885bd060a12ec951498b92b2264c501877107222b5c535856f067b0cf44c58adc867b2b3c3f38ac9156a242c49a9673067a271a524c983155a29244868a578cfa5ad2524c9030afd260e564985b0896112451d8983158a5e8c33c938094070eac1d794e513e32b24524495987560ebc4ac94e514b925664bf8355140627c44c998bd07222b244ac986130922b84299856d0fde295c55c857f11f6242433e962294af25fc1aa8a0330c20eb41d7959d1592607c524c5010b7925664bf8a751326295c570949d312629244e889591555295e4bf8adb0ade0d5450189f1132662f456583910fde14d452b95db11f5295e3f7984a93e30eb41d7876d0ee6567456d43558b72169c4bf86f906a20e444c98ac90052007c01285b5075216bc1d7814b13e22b2c55d92fb15c21fbc0e5858311f623f49a09789312609245248a57059229d4108835502f2040cb2a435587520ebc1ac835522b24574242915a94af27c44bf98931492264c97d8ae103962b243f7839115962aec2c188fb2f121db41d683af0ee62b6c29881b9035e23f49a0968114ae4d1c1a393d506b20e74954945f15714f564f8897f13262b2c97d8ae102964f544e857898fde15b4c5e83912bb72424aed9623b1262922aedc67d0cf22ae42248ae6a5f7264c4bf89f12bb64beca4ec7ed2939576e1d683af0eda1dcc56d85550a514bee4bf89f125f6111c55c52fb92fe27c497d949d88a22b9a97dc97f13e24bec2298994a5f715cc4c9897f13e262f41c886770296072405b935f3136274255dd8bd15920eac1d683af0a6614f42a18adb15c25274294844708a206dc3ec876d15722b9c26685730cee1fb4569890d2f122aaa4f8c1670722264c1d583ad075e1dc43f389f10a6661ac29f854708a6114455f8a6113062b14a4e8529088e06dc0dc87d9155a611cc2b84cd0ae6243455d88c928222a6a4f8c9f125f626f2a52c58908614bee4f88a6113261f9c3b8814b0722071cc2698931476529455692fb089602d44c152fb95924becaa0c447158552962b9954093e30dfc4c981670b72169c4bf86f900520ea400b83af0dae04849d8497fb0ba25fa1afc56d07560ebca52835f13e125fe4e7845312fe297656485070b7925fe4e783912c461dcc4bf84511e7a15840a8856f13260eac1d794e531022974c61884e94bb2a9c4be8a5d0fda19dc05b95dab187) (ReplayFast.packedGroup 6 0x142c937402587c60fa49034017a9c2624c9ef829b0b4e16bc46c868f0c3e009400b80bf14160d3483e4025804a005c05f8029069a01b4527402991b2624c9ef85a70b5e1a3c3844025b166236434780bf0b72169c2da85af004a271cc2f89bf0c3e26cc4de86130b1249741e198d2804b005c4d288d931aa02fc564802512c60d34bd6974f133227440e5988c804b2364564983930d1007e2e883ba802f23645648017004a271c3f8801f03962664014857f0a6661244e18535137900a600b8025138e007c0e5819b017e2364c4989a111f64d1c9979888803f009446c8017138e2b2400f9893134260e44b187f131aa58c4a1d88fb11fa1914325934726822744225989130ba26d44cc89c328be0e0412b88e8804b007c46c85151592624c01481cf2c6223fc47d88fd1202241c41d93472682248c3f88025034a067c0d3812d025e297c51e9839259609eca1d89753136095412b864502ea62441af4025839e2b2428a94a302162364b1888ff1076220c0e780dd01c24f7c56488d92c622404491801f049600942da82451476615c998943b0c065c4a014c90d002f02fcc2f82cb0052005cc59812508a616240a783a90d360eac42743a98b4e005c165801f0496236434785b9005200942da83ad075e50cc2949849263a0b1c12396b1016612a20a7d8b3017e114c2c4985f029e61841d444a98e0260cc8ba401f802e2b242de87990052007c01284a9142a2674034845312d512a600b80bf00520b2c092858930be155cc3083a9278212a21d4c01700520b2c0928515017e0ea41d78a9f13662a6c550810b08b640bc825905f0eae125c83144a9802e00a416581250d3612a41d5c10b075601a44c2845b130d0eae1d483ab075e415c1f1904a8d3702fc2dc85a70b6a0ea42d783ab075e26f44df89c308b61c443af875731825e522abc017017e00a416581250b12617c2dc85a70b6a16bc1d7845330a6053c34d89bd137e043474789c30aae1c04a1a89d08d37213c08380bf30be1a6c2ab9883075e3a3c03489868d370b2c2dc85a70e0250d4484414f817e614c00b802905960494c2f851515920ebc54f89b3153604bcc6881071d1e051455097491072155c0a7837726821a6c55547998f32271c486c06d15491e663cc88d90fe22b24486897d31265e8ca258a34921b1e6414d8a188f3324343cc494387d24732486c8d90fe22b24c49829b140e184c33c8699124e240cb1881cf13392426034899491b3538446c8455154d236622a806d1395220e28a8ac9028a042cc27479980da01ac4b1478d87c60fbc8ee47118a2a0ea41d583af23b20f8c8e744ad8e2212b23c5c44508ad145628a98930662169c2d793df0e13187c83e4515b1264f7c1988354886b1ffc1ce43f78ea641f21fad7c50a061d9a1d3c7f32dd10e7e0d8839c86ab1acc83e433d8fb61eca0cbc3ef22fd053e0a8814b154227acc30850282431c6419640bf939e02fc0cb80290b4e005c19e89bd135e2abc0a7856108a204844cc8f3d0a7a26cc82c9484867b114c05f8561017e065c4c98029003e169c01283a9002e0eb419e897d14f21144a24897f039a053c55380b3142a19dc05b98530fda10c40499850867b114400b833d017e264c01485a71e7a213c1aa814f0242614c084839f00d2263a1cfc3a90756183cae6847f20a10d560cb806912f10cf605f819708a6158419e82bd14f225e403489ae867b005c05f845308a23cf42b083ab032e264c01483a90242614c19e89bd155e272c4d9853d2b990cf60cb984f07520eac1d7810920ae412c82f83e30a7a5d220a7c77b0fee1594a6181d702ae1ecca60818e817f053c05f8ae113a2114cc3a8994817f25bc0cb833d073e151c1d38355067a114405f8983032e264c1d583af15b2297433b94e5155e299c5eb9748873f0d5419e896f13261b5c44143559326260c2b987e70ede2b242dc85a70df225bc36b833d0a76145405f879912860fdc1aa843512121c341cf928d07ea1c221cfc993159216e42d386f912de1b5c19e853b017e109c94b433d817e25bc4c986d70fce053c4c185730b72169c37c819707560eb41d78a8b31762b3ca198ad70a761e641cf89432a1610d44b3842724ed02fe0a7896f032e0eb41d7833d0a7662e419e896f0a761e2c2a389930dae1f9c4c185730b72169c37c81971592114479e9749074e2b3456c86770c1e3dac05f43a7875a0ebca19986113c90cf64b789930dae0cf41d3878d0ede220e2dc85a70df2065c56483a907565d242288f3d2d4a16242de478d959216e42d386f912de264c36b83a70a2a0d544c183f7086a1f9c2b9819707560eb41d7879d12862424382870b0e1a2364a198acd14ba5394b35870993260eb41d784510b123cf4c6792748a2b3d4c2c48f6087ef2b241d483ab075e220c2c49264874f25bc4c986d70fce053c4c18573032e0eb41d78a8b31762b3ca198ad70ede1e744a1950b0cfa28fa19ec96f1326053c4c185730f1a62cc1fa83a731760cf453543a792de264c36b98b307ea007c2d7989304224d9c2dc85a70df20d54314858912de16e42d386f9032e00a41d4801707560ebc927926525064ee48a985cd024a0bdc0f085eb05960e9c8dd43f587560ebca728506873f4994213926a829f053c2be8a02829f2b244c9896f13b215044ac88ff126a065c0a7898b14b5)) (q (ReplayFast.packedGroup 6 0x19e43f88d0f26c5219612580bf013a09bc0f4837b22ea199c151479b83f60272117c22f1f0918be3178bc6861300eca8f42018d82219410040bf813a07ac01381e703d200543cd82a10536263c05f8309145607ec3f489092ad20db44e9876d0d2625d45048385020e25f608f90049213263c3cd829b061228ac3f4809d017e07ec15081eb03ce28443b886931212282415391188d2702740fd8679072a079c49c956b1452266c308870d29de39f4a504309817e263c2d485b70f360a8414d8673013a079c0f483090c9626640fd897e86130c2405f85a90b6e1e6c150829b0ce602740f381e9152207ec1159111222e096c83c4309817e16a42db879b05420a6c339809d03ce07a40fd8993017e1e6c14d85a90b6e0a84339898f061207ac0f495691402079c1c08a55127255ac8aa82552e1d0c260f581e92ad20c240f3864b0d2625f44bfd08f049a445a349c09d03ce07ec89c40bf813a263c33c85a90b6e1e6c150829b0ce607ac0f381e912fe02fcab4899514ca277c5398a0d0a7e0e1c3f4864b2272435c10b869292ff263c2d485b70f360a8414d8673130629cc506897f0c9626624c1c09d131e19e43cd829b072a07ac0f3940d133a28ac4cd8a1114421fa43b8857112ba28a4385890b126a18441a297aa92bb07ac0f38982842716a40f385b103d2444484b8217042645cc4ae915e933b02744cf8a91045625bc3cd829b03d626724cfc5a90b6e1e6c150829b0ce6263c0f5864b133226764848939068e593a4ccc1e72272085486b498f8b5216dc3cd82a1053619cc04e8ae5144e263c0fd8a6d132a2a34115837d12dd26560f581e703d20db41b587d92c6d263e0f581e703d2263c546956913f60e1c4c9d11120fe094489c498f813a079c0f4822b06fa44424c5c1fb14d91a4e34994b0930f02c44c2c1d528f5260e1a5986c92ff29cc1be8a5892fb02741c381fb13bd25be0f381e912dd25e60f381e9049a096c10a970f0d52445a4bac5bb0b5216dc2d8966492df444410a909692db278c049897692d716a42d8861e92cf1acc151496388a20a8a4b0c98900ce27124aec34b0c3909de1379310813b027414b827692b308648444939af5a24e24a3c6110d310c9e0f381e9064d24e60f5834d302e0bfa193c32704a65c3a486c90d127228441c089e292730dd41bb89d2921b2824526837b13b524264848a09149a0df452a490992120de41c18a10921328ac1ba8a908f47079cb934277813a09dc3d188e98532115a185c35d06160c349af48d78a862872441c4e72c7920ee4418ad5107627da441c88313e614d44f648838a72150c55e483b8a7a2b023d1c4530f371e8c3cd806713611e8e3cd897a8f435034283479b80d601b44b04335a8fa24e2194c56325410c9e0f38f9c84ef033c3459414845b079c1168f95045f085c7e0422d83ce07a41279111042e45ca0ffd22321a60b748d041ef8ce209b204ec8d7133e07fc517809d0f4228cc4ae833903de08b404e834d110628b20f7c1eb03ce07a485b919722be07bc89241ff83fe0d2c116c09d10761e8a0ffc1eb03ce0ca419387d3073d07c63f4864b0f3507be117822d05620abc0f881ef03fd02764cf87a11466027451683750669027613b8347145e0d34522870d133e0cc404e87a11466079c0f487a305422904ab587ed0c2223a439b4335866a281213bc7a1146607ac13b8a2d06020bfc46c8a4706fe275cbd6982291b361dcc0b42778f4228cc1bb837913ae61dc523409d83d61b5404e82d3060228b204ec33104ee1e8451981e703d22364516834d068e29144cf8a2f147213bc3d182a1148255ac3f68611013a23a649888852c6a0d4cb87433585360cd246cc2770f4228cc1ba88d7940a0a6c3d1488383da1e8451981eb0696235a13bc883145a09dc4eb87a1146607ac3d1829b1076281409881ed11af28bc15390a8910709dc4eb85a903ce16c4bd6972710871acc30e483b83ce20ea13bc1e704ee1e8c41dc2a12ad65c9a3d1c99f066b019c4b64303aad6184486a42778daa0cd45168277020e267a13bca39002a059c01386d5066a049c51687a11466052c0f585a9133e09dc0e38179092e0efc8bc4277907e223c4218887145a1e84519814b02ce009c00a899f023e0c0c198834b145e04b4153827706290cd60f5834d06010c0e0f581e730da0c0c5178a2d066a0a9c083901a8f4307ac0f4956913ae1e8c1b581af06da1f441ce899f03ce06dc3ec832f145e1e84523834d148a5a3c51c47a383d607a4ab489d70b7616a4516933506d6291c0d781b903760e143d1883b0e02213e0f58f4921b120ee00a92e8907344ec10a90d88f47275c516838503d6009c00a899f023e041c8128ff0817f058c05f47a183d607a499a4799839e13a42c347838f461eec3d04711868e254a384c7d90fa661bc1b741458e1a04b441d8887126a0514b1a8739020653ca34dc4b1284516f61b7836b0b7318fc6e045b5af56235cb1945af977e192c5e145a78e861d3c3f245579ade316c29f8d668a2b126424391e489531f7c3ea87608787355c6998d5f1aaa224c69243afa7ba4bc4baf989e875b06ccbbd43ab849a251a1d4c70306dd0dce00b877f0f0618621afc96500d627a20d3c035262d067e248847b247905d6246848b08ee490a0a7c53d0a8e150c6db40bf83d607a43c283728053) (q (ReplayFast.packedGroup 6 0x7ac01385a9002a2604093810d203a3fc416e82cf109e5b643aa86fe84e716a42d8898e84e302cc09681eb03d202fc99a89770b5216c41bb898f12e102ce14d80bd08a604b40f581e9017e4cd4011801512d225dc0598864825b034c0968271013a09bc15186b30f4509c6096829d12d61e8a0eec451017906b63fb9452825b04b40d68377130506b605f81eb03d24cd4096890d053a02f49b383310392009c0f38015149a2a340d68a59281a2574541811f135a2a3c271870b025e60cc08387ed0daa4bca0d6c0bf03d607a499a8a4d013a009c0f3801503f629fc093810d1fd20b54800412d83d607a405f9335025a069603389ac825b24e41bd812d00ce2732096c0bd305204b40a2c067134d04b60698939025a0d4c03385bb0b5216dc2d89665053a25ba096c09d0b7607ac2d485b703ce16c40339665053a07ecab589c90c22448205ec1eb03d202fc99a809d072a079c0968145017a069414d81ad151227dc4c4835706a607241bb81fb016a2944733893915be2fb44e241ad83ba0514150856d053606b40d280bd025a07ac0f480bf266a02741ca8a8d13f626341ab835306ee02d4529893915c62fb44e441dd828a0a6c05e81eb03d202fc99a809d0cf20774136808b04e237944bb896506ee556c308897112722642138c145017e14cc13a96d683bb0abc0a241ad853a05120d2c145035a0a740d241ad817a07ac0f480bf266a2a244fb8a6906ee077452841a5817a05140f581e9017e4cd40d281ad151a29b41bb8a5303bb0d1c13841ad8fe205140d280bd03d607a405f9335013a0a6c0d68a5912e625d4a2589392f4629c427a89a6835b07ac0f3940d12ba55ac0d6897706ee41f41a38970835b1fc404e944b1b5a5e8a0d2c29b06bd02f60a28273017a069405f89df0542027414d829d12e629b43f8944b0b0a51d42998a650ef25b5a0d2c145017a07ac0f480bf266a02740f381a505360a744bb8a8d03f64b64111907e834b051404e81eb03ce1e6c88c82a7035a19e414e8a53127206920d6c1eb03ce1e6c88c82a7025a0d741ad809d0466051405e82a10ada0e54158827d035a0a740ee41ad90f221dc0d6830f0f9d0ac60a280bf0ce2079c04e812d018241fc0a2824b017e1e240f4826d2272173c32a8911123222b442e9547022e44c420c912e855f19c405f42a183a2072c14d896483bb1fbc3f88ae31272294a05ec14504e629a4096809d03d607a405f9335151208c415083030466257c125878903ce09ac0fd911920fe44e415882af054e173c04e81fb03ba088c01981f710aa215c403859f262602f4027867b0e1e193c997887b0bd90c0e04e81e703f63e52150c0bf03d2022c0f742758ef220ea139c14512ba0a740d2d56b0f4505160968861144a06942b689d3039607ac0f480bf266a28440a5809d072a24341a983591272266c51487ef09ea09c41988347141a1c340a28bed04ea242a138c0bf03d6236417f41a590c228942b689d3039607ac0f480bf266a28440a5812d013a0e540f381a520fe42a41398271132a289c3f8830b141a25741818a28834b218451289d3017e02744be821505420764513939b0cf21fc419888d7133221e413e81a50b7616a42db85b1143a4fe4b3249999206072c9ae497d90c207ac0f480bf266a2844096809d0466266410a8015004602cc0f580bf0f12009c0f391191f2a199c89c85cf283a0b2c16d897c93335fd404e4861825a07ac0f480bf266a027401181e7002a08ac4f18a8910c226741278251133202cc4bb91751f2a02d413986ad151a1fc4a494999817e267c3338998933f07ac0f480bf266a16a42d880e1045b07b4116898f14992676430809d0456008c00a899d01c202ca4cec1e9017e45d4333890983d607a405f9335151a079c83f809d03f629644ae8303151d21860f581e9017e4cd404e822b13c6072c0118015121a09341298255127226b454787ef09ea218405989771f1e51443338a8c90c307ac0f480bf266a24e4547809d2e9e0a841988347151a18444308a58825b24240968997853a2656150896912db16ec2d485b70b6261fa4b0c77926c904b6484812d053625b44b0412d83d607a405f9335013a09bc0f382a3144e076433c939b025a2434888821303f62832096c331013a24e41a3899b145204b4506496d83d607a405f9335013a0a6c4b78a8d12ee19e43f89363268e2474c3e896c92df02740f585a903ce16c40f4896f2e1e187449c895d12ea07ec88782a712e2260e03389a292eb277c1bb8a4a92db07a413680bf03ce16c421496d70f6e1de4b8793371076444c10c9162921307ac0f480bf266a25d4544824b03d607a405f9335013a008c0f38015130602cc4bb896d2ece24247d08fab1efe2a3435497109307092c0f581e9017e4cd404e82a103b22a349cd87f11306243449c8347135a2a3c52c84f52705260e04e81e703d22654888497583d2079c4c1837b222225d404e82a1132b07ec0f4909703ce44442d485b103da084c10b8993949645cc4c7c9390c39260e4ba824b03d607a405f9335013a0a844fd86791306243449c974f068e265c4ff833113be04b60fd812d0e1a5bba4c1c09d0542079c0f4911103f6084c4ef4975849607a405f809d00460054059976710ca27dc4b2890913f625d4333897f83d25d6c8524975817e07a433391749213) (ReplayFast.packedGroup 6 0xea46d48463011654142bb857b0576150429a84d11b06257c0e880b70ad6243c3e18586921f1fbcbd68db88ad71f740dd85771a360dd44878d46857706ec29981b50322063c056895d075236a423195050fba0aec29b8b5b0ad634441ba8d41121f4b5c1b7456b8af635ec05b81d10fae15ac4a947c3920220a4c4a456b8376300c097934b036a063c08187dd0ad60cc4759890f06de1f0c6a08151291d0aee3ee87d7037615dc6cc838306fa342415d8d3c88c757242bb8ed7084a104c2158ecb1da63b9c23f850f2c2e3664abe87911d2a21ec77443a9837614cc0da8191016215d42bb846312ca0ea421284131d96256c76949658aea15e42bb8cc3198e116c65e43a992ba118c4b28533036a06ec0c787dd0aea0e0c1be83a90a1e14ec4b58d3f2bfe53321d4c7dd0fae15d40dd85771a2e351415dc71112a60aec1d4446392ba14cc0da81bb031e57240c880b10aea3b5c4b484130856118c3cb8ccf04b639424b4c7d70aea15dc6638db707061e5468b89691e8925ae2ba81bb0a6606d40c880b1197a063c3eb8ed30f2a0e0c7998d0b12d30bf44a949658aea15e42bb8daf1b6e116c6cf495f96a615045af495d8a6606d40dd81910fba1f5caf5495b8a1e11fc6c9493f9c9a143c72849398a6657f248cce551df23a8479a82331e45243e0979502921b3d141798e508c4f189c7178dfb05ba3812313c6271d4a0b6c732470989ce4f0a355c4730d8e1dd43d9439f9f2644447ca824f20fd0cae1a3870927ea0cac3e8839e8d3f1ffc1cf92608ccb1aac34f465b8cb6199414f490b8cba19ac20c49098dea1bb414f48d9abde49ba46bc4ef09d2361243dc0f305f6049208ac2eb027e045243bd72b18c52196add82c88cbf197c09a84c690c3058c3c295bb06de1c3c8f09432909f024ca5d48498e2e1d9241dc7f10d3105ee9a0817a904f176438047cf99f233f42688cf68f47175c339479f99725da45cc84d719851e6e02e8f1e8e7b14fca48470f8112190412246e583f24e8c2fa804a8d270a44a3546838856064a16fd0d905be42a2188c88706210336066802a8cf71b1cb0d939e8cbf1314937871b058919563bc87b08c9f14b420e94328c9b1f7c3ea87628c4b0a7c4a7861a8c33011ca3245ef8bea187a2f6c5f72d99135626a870b0a6a116ca7492e2802f005cb2245bf802e5ce22dbc017305d16d600b865e8813005c20445b1802e60622d4c0173029057600b815c8aa3005c6804113802e044a23ec01727cd106600b96d486bf005cbd9435d802e5f4a1adc0170c310d6600b8b3886af005c3414327802e3cba061c01701850c3e00b932a861b005c9c3430b802e4bd2181c017278d0b3e00b893e857b005c9ac42b1802e4d220cac01703290abe00b933a855b005c97242a1802e4ae2015c01700550a7e00b85be84eb16744aa4273a06a085c7f742719efa095c83c419f891a067a119c47f0dc904de3ff81368463073cc1d422d839e516a109c5d90bdd07d6367974083e700e442441ef8ac60af20eec5d1121d06962ea90ee828b099cad44127802e09bc04e93e0817f0dfc3cf40bd8fde5a32059c7ef294d029e10f9128804f125423e402382a65b1200ec5cd0c9900560f4809d0046029c1158015004e1acc356917322ea022c07084510892109400e916b22da0f844bd8aa3104e2a52053c997004f008c00a809d03ce07a40538027045607ec8884027814e009c05e829b0046005404e81eb03ce07a40fd911122320d741538a0912721a4c3f68a28814f009c05f80b330ee0cc405e829b0ff2008c00a809d03d6079c053940d02621c44ab58127045608cc118895b144228a44cd8a090fda184489b90d5234616d40fe81f503e60ab41558eba824f029c00a8212814f02f414d8023002a02742d481e70b6207a4506822b2222425c10b81ed1325009e05e829b0046005404e81e703d2289c11591110426262a011c127004602cc054801503d607a405f9335053e199c8ba8a10804702cc05f80a903d607a499a80150b5216c414d8909045a284200ac0a7034a07740f581e9017e4cd450880b3028a159ca82815914461dcc2298a250fe215b405492ab013a19e41ca85bb004e16a401185b70b62112c50d801d08165a2406080150c8a1a5c31289270e0a2324a0895e51441005605980bf0ace16a400a83bf086107760ee809d0456051405981e703d202a4bb38f9312fe10442118fa3042a02cc05f85672a0a05640b387890b7607ac01381e92126426c850855108e642720eec09d034a19e40a280b303d607a405f9335072a079c05484530ace5414bb38f9315120564225856d0fe22a1c53d8a770d2e0304493891d11924d1ca30941128be2a0c1268253281a3e047c58a590a220c3431241a5828a038405381450b5216c422a8a270c3e0c9a053c0b3028a029c05f81e903dd051609380bf017a1fd4059809d03ce07a414e814512d208ac1ba89710e2225cc0fd897920f1051605980bf017a1fd414e8127013a079c0f4814503f625b4115907904b6199c88b414592da0dd44c18711028904b61989876824f07ac0f480bf266a06944bb40bd813a02cc13780bf03aa1cf2059c0bd08a60d7c05e81eb03d202fc99a809d03ce04b4059897703ba263409387a306ee25c4c14893912e626440fd861129f24452093c0b3025a09cc4b882710b76)))) (q (q (ReplayFast.packedGroup 6 0x21ba344c04b0d1125c602596f892df012c751496d8096477a4b5c04b2d451b2e02586ca92d3012cbda495d80965e5a4a7c04b2bbd24fe02597d0921b012c7b448ed80964dca3b5c04b0ed51b3602586cc9103012ca67430f80960c3a416c04b29ad0c8e02583229023012c98c47e58096253a3f0c04b27451f760259356857b012c15e47d780964bda370c04b261517ae02592ec855b012c156459f80964ba22bdc04b25bd15e602592e08aef012c3f241c38096070a2bac04b0d9655d22b5c4190ec9118e025879b07b110be02581e70f4a1ea432e93a3053d107e22b83d507531ff427f97fe837700e401b8fee82d723cc2a4414f89d2344a03bd3210072548a029c5ad0b4a187a028c5eb0b3d012e4b58077275206ec0b58077009639142b5857b1b8e014c081814f0eae15da025c57b0376371c03b816b00960ea4393875f0eae01440298e6507de107c24e973287534ea403b41bb80ee05ac2b586e0829f053c2168dec80ef01dc0dd8e550066012c0a78ded075217542148427077237a4a1c8f508753053c1d48dec8377053c6f681bb00a20fbc1d4c4211df106ee4b683a880ef01dc0dd85750af20706b8d81bf89a213a45f041bb8aea15e40dacd591aaa13745ef4077829e37b41f3842100ed05ae0e081bf0fae15d42bc81b503761f840b5929d1d6e36b41f3876908c63aba0b5c1b5037e10bc71e81c10af206ec94e8eb70fba0504ae386e117c23ad4231816a885f38f40e081bf0aea15e40da81bb1c1210bc75b85051c12572475a803300961c9c370875308c6549c7638eaf1d561ae41f1935a885f572475a8e3d0fae15d42bc87e1099e36b43b48ea712da3aac23c83a90096053c6f68d21315e096c6e9842f1d851f760e081bf0fae15d42bc81b503761f843b289688dcb2ef42688bb88c4f019c595457b829e10a46f64577836a06ec0c5814f1bda1f743eb85750aee3a2a1d4c463075112ae2d686fe875324fc788807780ee014423183ed1dd901de1f5890c8097012c0288e590751012e1d4804b00ee1d542ec84ab1eb638e2255c3a9042a1764025875500ee3d6c9e68e6887530ea47328ee909560bb471780771d4a012c16587dd037608543728e8089570bb403b8ea51c5e03cc165814f1bda014ca8e8df687530ea472080771d2a012c2558319105912ae1d48e4105e6383403b8e9501e60b2ca5482c50b5a12ac105882c89571f740dd837104fe20b21d4c0770596053c6f682ef05e238e46fd80f30752014ca8e8dc687530bbc4b68e4500ee38e402583a924f6228440484ab1c6656cc007862689570bbc1d484ab12da189c267800f0af6392487488108753012c2ba857907523952372c319272a3a7ca54462785de0bc46fd80771c7203cc47644ab895639447a282ef1dad12ae22c95c72b92189a025c96b00963b1c75382ef1c7911760108246809725ac03b8e93037e1f8422e804b03f20cb4956895c88bb25742ec896b00ee3a4c36481eb0596053c6f687dd038206fc3eb85750af206d40dd87e1255a03cc35f84ab065a54741b88ec31c7a530438086e51ba609743a980171d6e08f43cf407792d60b2c22e82d905ae0b547328e3d110217643aa8077279a38ca03bc2a50fc206fc0fc832f0eaa053c6f6951b1cc2176437f85b30b5a1f740dd836f266e0a6414e82431c6e095403b4881829e37b444080531c4a371a22ec2a51b960a9422e496d829e10846f6445d92da1174720496d859625b4706814f1bda014c7128dd692db25ac75382cb0eaa210e2ec947f0b5a210a4b5c3312be925a66d68eb6879722b446583ca92cb0944650495d92ba369c70482e11c19257671e8dfb05c639022bdc5790af617cc1ee495b97c62f9429b8bea927f0f9c1f18ef888bb117477482d51d4908061a9820092735814205491985ee0c641a7490f84fe0994151490d87e23be2416c2151cd5204625388108c4f15dc2bc86272b82243470e47c3894e358a2b5c5750af20ea2231c5790af660c220fc6b90d763944afc8e38882f2c4c5868537161d0aee2e3803f0779085e07082a2829f4a740a78463083e012c02885750af2085c6d68e54829f118c20f8417029e1bcc2b586eb00960144ae382bb0a6615dc10b95fd1b46372c7108e73127e31aa20fc4630bb21f0cafa87551eb6107c23195c70aea15e42828dad082224623e1c939029d1ebe00797fc883f053c29987dd0fae108c3da44178fba053c3eb85330f6a118cae38417121e118cae384170fae06d42458f351b7e0e7220bc423090611fc20b814f0ce20aec2bb8ecb1de2143c722841f0856376a20fc25902e630a220bc14f0ce2118c15d87dd037657fc20f841706e23a147658e111bb61afc129817318463a62231c7d70fba14cc0a784630f5d053e15d814f0f86580a0a7c5750aee053c41685350a763202416c5770aea053c63d854118ed118e416896512b657244ae849b08c52576717849912b92596240847f12bb108c783495b9e8a125c487c4231de920b615d85330fba1f5c3e187b32c051f0e15d85750aee1f0cade8c6c8f8715d42bb8ac68ad70aec2ba85771a16342429c8c3a88cb02dc33b864b1059118e7178481092e38742328e1087531d7c28242bb8a6606d40dd8577032202c44ae83a90576118c66085371975118e2a0853519910aee0dd8533036a06440c780ad12ba) (q (ReplayFast.packedGroup 6 0x36a63fa87b49b4f436c51882ed0049368e20c8a850f4a15da6ccca51059129f60ac8a7c9b0760b464d4d47acba5a2c5cc84ed195d35161e094369a831dec3d84d3d8ef215da277c1c709dd34ce08d811d005529f6c53815714f9349610f821920fd343e6878d1b844a087c86a4d0fa38e088c85b4d01893a12249004cf9a00a08547f84cc98d920c0a661d0bf044647b265dd52503ed32e63f0820a98f73ce4af794fd07a931ae3fd86a30e92272246cc8d9281931660ae852a985f3e2c12990a0985309641268fa698475c9c601d70f04a63e72570c74515c12fee1b380fb05912fb67d890b7049e457a5ebd1711f7e093c86946f98bba1be25e3d751178e3e941268f88978f094c12c909e9787470c7d9825322c12d6651081c29673177456e4b0db0f20c12573c54518a92b968f9822321812b8e5fd8bfd0a6e300a570c97d12112b7e5d581fb17952b764b486f895b745947db824f21852b6638f860093675df412d977d04a245ca2abc55713665ab46304ac99592094412d911095af457c85b825123912b4e8ba96e504a6096485249c59f1227147de422f845e3e52567c5a10b5a1be208ac03102292b36b84918e9597425412a90b6959341e412a907e958f459c12691c8958b18fc1214271955e087c10c827122552b0e31f85769387486c4e190fe958309647dc4abf84b609747d84a8186c62a0255ec225043e5c347c68257214527ee02589fb03852aee3fd876130021f644ae4ab982761c8c553caa703852ade6d68a61156b5f34a064ab1844a43f2557d747155e095cbb64aaf9f0609447cf4aadae4e455412f8f9c9557436c50e825d14b92a9e1b498a6954b090c12085ab2d2d1ec63fa87b0954725a436683049543006c22080d0897b12f42bb46438c860a7a54fc085048d2a6e2eb8a82952f1fbc3f38dba952b30bc5b6810d17412a4e2e885d52e064432548c9690dfd2a3e1d7808e951b28d48384a8b89da342a44ec64b11392a263ef87d50ec92a1e2f997c694a315dc3708a50950b10643b04a8392fa19ca540c1c301ee276253fc7852bed29f64be878694f71774aa8867294f319ac32e8a2e94ef25a4a5b4a218032288253ac6cb273129ce3ff893e94e3192c6ad498f8ffe263a537c04b07b529b64ce820894d728bc2bb4a5d94ba0fbc7e84a698ffe15da533c5ad27310e9e38c8349074d29963f9893e94c7109c6ba4a61899e5aaa52fc7e1041d29767e383e91f95296e19085768cbf478432f4a59893212748834a578932264a52ac993093a4ee2529c63314a31dfc14f4a4f90e61c7c14f4a4d9d7e45e41f589bdae8626f4b309100949716cc1234a498a165f142814a4787de0fa49159235090248ba4afc95f0a6a14dc5ad464d802e1932522cfd307c63f3a521d4ed2b1d29063658a3f905a4e6251eca3d0932126c8eb4a3da3a612748fb4a3b892e40ca51cc49d0936491251bcb5909ea2d5251ac493092a123c9274a338bda0f62518ca3120a20f8c82d4a3187de0fa48244a2f8e421c7414f4a2d848e16cc164463d8c7a15da515d069249128a63f687ef1ad5289e3a287510aed289687e83ef21bd288e8bc83ef1d7d2886010813c943f437c7fb849921f512ee25d857694331b3438147318e961d742bb4049809259fa397ca190e5e489c39892188e5f1cbc399921c943b48cc9334197a1d60f8c0cb4a0588321d8a012c025140a47fa50dcfdb07de3f2250cd1cb238e1cb48e14a158f661f6430082ae9417282c3ec83a6942301fc2de8240941f17f4c454a0d892e489a4fcc9f91f812806500867294171bcc504c7f30f61061e3ec87d10ec506060c381810385281e03f948b00fe20440c1805b061d28161f7920c9407472c1799026857f0afc14f4a0188320af24ffc7a912d127f65848387169927ee25c83d685d70bac86c49f98e5e3f124fbd5b70ece177420c48c581e600aa385c7ef09e21c2c46249f381be036c0e149f193e227cc577810d15d127ce084810b160d27c657c8b2b020e2c2a4f7d5f1058604cc4f149edafc62cd24f5c2a1099927a62d8852893cb03dc09e49e382420cb42f8861a93c3173c2e9907693bf00e4acf49dd91c613e203bc25d00ed276e179921c93b31b3416249d785de0b548d845278a4e274a4eac6a32d0d274e31e840a8a4b1494c5349d186d2091a4e7c5b10a5d27361b4824893971de40b249c986e615da4e3c07500ed271612d89c384b23f724dfc7ff0ec926f6ba182f305b646da4dac4070a5526ce2a2853718b126c6add96d085bf623c16f8ff086570adc195489d829a1fa41c3853f296222749f449af8d4e26b62eb9774935312f428e851f134f15dc0259720934b1fdc2b0859293471b5c2a387829343049c147499f84fe1c3a4cec05b00ae070a07fc0ff0da656424cdc48f16f126663ab85a10dfd265eb0c8470932b008409249939326265483184972095265623f848120a9264ea6f907089df13bca184991810a070a4c7c719268526360ea93f093170bccbb9428b85165aba167c5d7059e5ac24c4d70b1307050c0a08fee8f371be43cd86c30d8a23b23cdd7850df1012e025879a8bdb012c2f6462580961892332c04b0cc9169e02585a69303012cbe040c78096031a4bfc04b2cad25f6025978a92f7012cc15497980964faa4bbc04b2c4d25d602592ea92e7012ca5a486f8096) (ReplayFast.packedGroup 6 0x5a1c029861f176e2f9c3eb85f50c9661b45f5877b13dd3efe5e58fbf1a8d2f2e7ec87ff2c7e1da438b8bca9fb31ffcb1f87691fa71c5c5e44fbf9f7e2a2a7e8cfc71f9f1b1408988269f9313642798bb89f8f1d044764fbf8cb609840f686b304e31764b438e810c3e2edc2fa85f30c8a43a422b8425081a09c496e965308893eae83e937f1f553ee610f8225043243f484485d90bdd2ede2ec874d0e825a1c30f85770bea36ac8954a8b89ca2a2c5de44e589ca2eda7d5c7ff2c7e0a5c65c4cc98bb21f5c664813683e30e0c6f087c703e13e9e1c1864b03e24d8434a4fa59b3a3e4a7d0d36b041257bc10581392f8d3e4e2e08cc3279a449a7bbcdfb1ed70fc48614713973a3b1c3894f698cf25bb279ec06b16052e76c658b9d06822e22763d8cb08aa188c0f6834117d2306c30990fc9bf71acc6fd4eab99fa2ed42748cf69bf70fb41f390b9217633ae2ed977497972f2caf08bb89797138419c8cea97930cfc1998bc5179213645e54a43867e0ccc5c5472f979a192c5e8465b8e5e196c79e941b148627b47bb8f6a94871cbc32d8d9d260d1cbe32d8f3d0e5e1ef47c08f688e5f1c4c4f68b351bf61acc397964104b61ab45214dfb966a27b43118ec72432590412d8259148610ac7ed4713b1960d04581806b17d1196e79e80150ece37eca0d8f930cb63a043ff87650e2e106475585c08cb71d9c3fd86170eca1c4c38b865b1d563d4a7c9d8a11d2a4c1c780838303da42da7c7c0fb06e137eec508a891bf61ffc49f8f8f17120ce46474f8fb1422a2479e8e950ffe0e740d981af0eca1c4c3b382631f1e1acc7c94f9599ce0ce45da4f93927e3a0415187a31386574c75a828f18d250b49774f8f9bf63cf43ff87650e2e3aae3e7806b1da537eec508e9515120b4c7c087ff04c61d9449f86cd0e2e0b140798eab067e06fc6fd4f3d88aa09843118f3d1ed64c1c3de8d0f03da07641c194eb273635cc0368c1e9e7b115431182971e7a3e0459a8f8b843e59027c0d73b21a20b948804a03940642da7bfcb8900da32427bbd0bf2386096c35691ee9ed7188c4f68ec723d93da6c658b889ec303dc1634f53a61e42fa7a8cfb1216e09748e44f498a5a4784c134f458d5a270a79ecdad13da4dac75fd8cb06823afa79ccd9d138536267be816d1fd12b8e6c48ae2951b2a3451a4d8989ba362279ac2591fc93c7eb7d92249cab16cc72a4f11a49a35848814ee99dd20f6a728cf111e652ede2798bb6938b155c72849c393863c7c4e249c7a41e3f044e390d49e5f120c9004f11a0123c447974f33ad7a5c92797d6eb20113c8e63a84d716fd3c7e12f98a495a75d9c5694f119fea5d8a783cf0705de0b548d34f07a1ce0b64855447ba1ce437c23d90dc9df3124423d920085bf60cc16f4d919b3e4d2c6c84ef59c8a4352778cff109264322776d0b32a2243da735ce6b03ed3ba69b785ec9b13364429b8d889c8306dc7204ee78b424fca5d8cbb11669295e163968512dd29562bd8124932729544c9849b14ad3b6e3fe87f70df93a9638c876097630d145d843e587ca476a662ccc51d493b5e6598611196136ae2ee897d0f4a19ca6c6cdab1b193b4e5988aef09ba2cb24e9c7a70ef2274c2184ecf8a4a371a765d6bb01ef03ec07b81c29d8f2cd430a861119fd3b0e2d085ad1d6e1c0275fc333179d3a8e3f987629c9b579c7518e4c9d772f7c67b810718a934f63fc8d3c8c7b5a144b446398c7218f275bc7a71cd13ad649f8a5e9d67005415e414f89ae053a757c63f0c76289a755c33f011d2ec619d8bb09d4f1c644be4ea599562e3c2718cb287cb0f948ea83df23b90f961f283eb239939ae0208e6a9d47579c767849925293a863f98a049d3f1064b4d4e998ffa591a74ac7f30f653a4e0d984449d1f3f640b690649d170d8c742d55d05913a062d585a30c3d39f65ef84d117c139ee9c898209b5736aca038c149b57135c6d54e75a48e419c24e92909ce7150c2a08c609cd700e401e8f769cd31f643e887609ccf11fc93f4e65ae7e125c8804e61946a5cfcbdc8a591ffd368e3f98da29cb319e4b7e4ae18ea22b8272ac5a50ce53946922973f21f5320e309861519053936929849b249902fe2a380be9c934dbc3f04e459c8a0bb416a90229c8b468c16d90429c8306c40c549c98ff62722217c66b085d045624481149473125451c404988aa01224b2c5cf12c921963648864952f1fb454b49b58d9239d20b0c16113692b463fc8ad08e131fbc384469f86961a7a71ec04129e1196e00a865a97f71b445fd4e398bfa15da71bc0351cf5056e1c298648203056c0804e338fda5022717c3792f6104663918118929f18c44a74359802a0d62712d309040a59a2710c2ed05de40e211ec15b04792a362458a8c946b388451a904e9c434914925849b2099190e00a8642951b12445464e1d85de0b6485841bf89ca06fa52bc48314ae490a708c5ab00324ce2706c6d32c364cb2704c6cb0991381626796f6847b005411e83709bf72dfc60c8bbd286a2ff26fbcedb207e434416d919e9bdb1f9c36c8736857f2dfc62d84ed18d908f611e82bf06dd37a615084c88c870c0c3214ddb82261ec26ebcce303f634aa6e9c085049129569dc8a5527b6264a6e5c3c319ed018615084b100c1371e41689788b0b1facb6985849b7f1c5cb734dbb860615da527ca4f0aed))) (q (ReplayFast.packedGroup 6 0x42524f7c827042310ac42180c520fa08444f7484399922ff42ec8843018a0bfc41386c9176e52249df861d225617c407082a3159601fc12383650d121fe4c104bb797fa176426e80c50de62edc30f8a8b0bea4072664c0c5002a2ff42ec8bca97fb210c18380c49797188c7408e9f0f4529ce3df96d094e32f9c3088be8842f0a1c10b4a438c7618fc3eb4997932e54aa421c84320fa343c5218a73057d290e421907d018a290c108c637028a29c44a2827f00321684195821097934fb456dcadb02362b0256dc07f008600ac0708811027236b2565cac9042a2b2a421c8430c452b1e02196f29087031442188272f5a2b06b3788af01e203bc4f9948a957f2b1c8624827904e3d4456090c495173ddc5f3864b17d529ce413825b04aa4254534c0e1121d137606284dd14d23672538c27f05665d3c1514a69a0fa343c53482bf104e095412d90951f56243a534c7670de65ebc1598a43885627be6878adb04463e0c3f5c25321291f0e07b82c889bb26fc0bb84e909ea13746d687eb275e038441346e9915e091a26ec17709d213cc37484dd176e29c477144dd82ee13a426e84f331422a243e18d5493bb192c6c649d5ad361fcc379989c937f210c3114983914e1cb44ee417782ee3672413cf51157e584a3f5d12b239243143f5827f049a459a271cdbd09c636ba3c1c7170ed31ffc3b442bfa3f2088c86241778f0605dc0628d0f070e5eb415f4783818a05dc3b386f31e0105de06286030dd2209c60a8c1917fa5eb43258695123e24ac5bf8177070e151c24a878282ef192c34a89271056211c5bf854702ee098457f48438dd23a043d148278dd23c04421864b104e1c5c5db89be908735ac2768d9a904f01b473b8d5889a7134c5fe46e9818a5a6c38a861f0bae5632371c6e90b2e1b8a39ec64b0fd21cf23f5d36b27291f3e14c95ee8af3036c2bc476d851e0a8a3b2c07f0e270a0cb50465ba13e095486846179712019c58a45af843e2562272c2152005129e38b879e86e744b4863433384c20a8a153c99d285109c63a687411f9d07b629f8b5c818b031442180c51efe031480481ed018a0a9c1388fbf14861ffcc5442718b8209c466142a783da03145c7833f0b82506c7d582718bde449a0f6cd47018b07b4062827113da3e4c53f82a708aa5f2a153cb3513da188c7c54271818a09c43898f9284e303146ce41ed818a07b453f827113da3ee43598eb484e3632c53f83411b3a3b1c79e41ed9f4a031613887671512628406281ed094e0a9c199806d177a1acc3018533177e5bd410f82190b5e42245328421256a43a2199ca8931421394279833914e633b2153c271151262840f68f810ffe15dc49f8fd284e303140f6827117963efa138c0c503da3efc1308a8b002a17643a082710c2e3f1c35082bd0d8a209a062c1ed0ffe0a9cb1f8719018a1d92153cf9506660cfc5e240c58daa196c0f684a70a663ee41538015176a3e5467e8cc9039e1db43d383731a0633bc1be80c48cb707b43ff865b31422a243b2893f0e2e2f247ca465b9d560a9e0f684a704c2005436a853306660cfc5e28be515ea27bc0e88cc90eda1e9c5f583830fd6527a0f6c2a70cb642fc2e09127198607b42fa97cb08aa187a32dc2a7217e17048938cc303da17d45da861f00ce115459342a7854e196cc508a8900da3ddc0f68bbd1f921f0e38b8a688cb70a9c6fd8fd8854f0a9c32d87cf0e2e26fa32dc2a70cb62f943ff87650e2e39f232dc2a700ce1d9c0f68a893142196c5a387ff052e24fc9ca8cdf26aa34a232dc76703da2a24c5084dd0ffe1d9449f87171a4e2d0c14b939526aa3372153c7c320fa196c4ea8989054d196e1318122894f129c32d88438f7a2e747c9465b894e196c42189831b06367475ad07d1f720a64af7925f0bc21ab444b89c29b07260c42184a71f6627b40f68f6a9307129c4c18a7fb1962fa41a08bb49307129c7d244c7a5fa4ad426284c70bfa582a421c4a71086196a253cd83094e406c25390090cb617647f284a79306360c6618fdd094e27560f68eaa894f260c32d907d1fba360c4ea82a78ffe2ed49bf96750ed225a449f8eb50fc21c5c5e2820b256a006c5f0827f21765aec25390a7217a0a9c23a8a7f17a527564c18fdd00ce27547d58b4693ab260c7ee84dd09d21ffc3b487171aa9260e7ee8d830cb61f0e35989d50e821d342ec968700a6187c2fa85f3176e243480e87c317ca2f9c3258beb0ef22f7cb1c81be8f8717cc85d8983205e51e481287c3217940be2f987410e9a17645439835026a5434380897b284e048a812c4e909ba355280ec25b1feb08548924fdd9b063f747fa901b9a8e330a7facfdd1fea402622a941a9feb196c2ec8fdd1fcb360c30f85f51a8e449a7eec65b1b0637ec7d98fd99ed62a2e0f68a8a89cb13945de4fb38b8242fc8f683ef23a2225c9918fb29bf7275454581ed1bf527563a0874d0bb242fc4ea87d7261a47bc3548daa9f9f0af44b488269b07196c6c18fb91f7e3f447e78b8f067e32427e8c7fb20fa4dfcb1f829919713f3e32d8d831f7e098400a8fcf2f9d3efe130941b1f721fec7df907d2cea4dfc3f0893f256a082c92f827f0d5a178444b942a9f7f3ee400a8fd09b073efc7ec8fdd1b060cfc5c74fd9ac7e3f647ca4fdd9f7e196c00a8eab1f9f0ccc19f8bc513de3f3c66449ef8bb2) (q (ReplayFast.packedGroup 6 0xa441cc829b072e099c135824b1c3a142a7e4d5bb26593f1ea2595d89f4b03d4091812503220564950800f2e6e371a7c5c7951f2d38761a5874b0ebe38743138fb30efe3e2c1058a6d041251642d681b9001e3b3c53e859f13253e2e393908b2e4e3e2c091819102b24a840a98125005a3e949d58dc70d6e4f24b5b90db1d56065c2e988eb0f2a54ba7d2d08b1f6e5f2c7be4f8bae4e064c7268c430c263df410e92889c3b3e2c7d982df024606440a98125001e08247d241ff9c3a07fa7c5c08f1f8e048c0c8815902a6049400782091f153f1e16f8fb91f163efe1058a6d17f61f827dcd5bb295d3ede7c997bb1f2d1dfeab4836d06d6048c3bf961b13253ece4d889931f57048c9c694a88c4f189c0474fa5a1165c9c7ca8f9705b2125c8554f97a21608748484f9585aa0bbc11191be9f27125c23f90f89f17422c4afc06712bd3e067fd82f122153df6b9f9141228a56d47cb81f30f2a05cc42c8f7791320e3a70ece1d220e0b548dd4f539ea63dae7b582d92e693dae8db82d522013d4e90e919f05ba43427a8c7d90fbe293a79ec4111ccb1e0c95a92dc98e339949258c47890248ea4d8c9b12a5530c66388c6f188e30c44388b0a9a7f17b414f4d23a1a63fc40b78f8499e7184491f4c439886348c1bf8cf29a5f12a44ec82de912734bc6c58d3f1126364a769cd8d1da6053c4488bbc9dc702241b28248998708947c64651998619424e5c20b0fc21dec105820914da1f8400c801b13953b1e10f822522053afe1bd83871a7112b6a4084ac9d6b5c149ec9061090a4142755d269246a0fa492949d1810a274222ec63f06ca11744374ea7a002086c8114e9f8b6214c2427c1d1109d39f6a9587852da139de02581c308c603240154e118be63c524c8c0831321382600995869bf725aca454d8381e625ba5a9c7172c2911ae235846307b200640b24a1b94360fb41f88fca92872c2c5a9853f16b51e363c68942803b125c3c8801c9a6305649b74d27943a065c12890da8d031dac326c0150cfe1a043264ced831e10a40c54cdd879e140a668d61f23fa1e548fa478786ca1e1a664cc2506fe329251ec70f086127263fd8015139225ba00ec01d126d28ee51e9029147640e2561cac318d1250e4a191d4818b142c0624cc3a62a0ee24afc95f16a92ff60e48afe976307440e58ae895af3afc5d8401da62a0072565c53f1b692afe55f8acb15ad2f2e6068c1909b6307a5e4d1d5044642e25e1c2952bdd2ede164952b2b592b6e543829f0b523822566c6cb08d92b2690e9203090a48420e0c3012aaa0c1a0dac1c103690c2e00d830a958f184c6684abd8f263302558c4211ae92abe2f088968f0f18fc3c34a8b81ee0b12253d367094d27be7c09306937f287412d802484e307a4521890904e125662f98a6e8b5f3edc1118f8289bb1a2c96e80cf2f21129e2d784a6818b0314253c959106503164ac80c509ba129cadb49898c3e17d415f495992b21acc130862292b30314a0d472f9d9e070a2d7c0c51a8d137606287bc82ef243414f40c592b21cbc0bb80c50b5e13743b397af0de60acc21589ee89bb031439785af0bae13724acc0c5137e085c4ac898902ee27be5e1822513bb3f6c90c825323192756a628bc6937f05dc4c489be92b310ac4ac49bfab865c5a4acc98902ee03144ac82170cb525660bb8cc3137e05dc4ac49bfa51e088c87f4959a266096c4ac49898e5e188a2d7c1771386038439781771ea616bc32d47838d161e0a2d7c90f0b5d210e19c83451a5520ce66187b9843e2ac2397c6ad0e5e031410b81770cb7196c566825b04a245ba32dc65b21fd1e0e067828e8e5f05dc359914c8c3b11241ea42bf8b5e449a0bbc1771b39085e13f83330656090c708824084232af4557417782ee3f4435981779b3a085cb1f821704221cbc0a1907d0c3a031437686f302ee0ccc95a82bf0e2e131cbce963901f2219417f42bfaf5a3eac15f472f8c3a085c06282fb0e5e4c24b1f8dac8e5f367406282170c3a41f41998d0f05f605dc9bf86f306da3b8c1c3837d0f0606fcbd68c4c8c3b085c3b38d9c866709fc4194323978a0cec5f443138aee17b4392430b803205944ce4217818a05dc10889bf0666085c2ec861d0be259dc9df956b291244ac4f78d250f72096c9f68c6906260c2c3258adb05fe26241b285770ff20c8a10bc3332ad652244df8211018a085c397912b060e2f243dcc21915911cbe10b89bf13de0842191c72f0676307a185c30b09ea0ce4698430b98360cec5e64217818a26fc19987b90bea522444f8217060e0c0402180f306160384151884312a607540be929f0646083a421c0c5066626fc56387b9a9122b4c7ab827f298d0cce4df8177018a210c00a89d5176e17643a086ed0f7244ac199830d0fae2a2c03f8a431212091c2f98ee306ca609cb1c89dc8f7303145db86ed0bb226fc4ea80150bea0a7c5218333050e1f5c2d897ad042215a40a194e30f72087c8694bb7818a210cbd68ac7958e0c1a15fc08f09a20afa421c211137e210a545c7ff04c20e7492d82a290872b4c42189efa256349410f825f04323df2421c27f0665137600a8bca87cb18dc3ff839d1d4e62dc43742bf96f62bec60493d11819084606284dd108608444f784251a1e0afc5db825b07ca430c5458a0b14e12ede83e8d0f057e6044565c25504b6) (ReplayFast.packedGroup 6 0x18446ae4c85990a0092185c30b267131eea068c7a9f573eac0c94fc9af9a00927e3c3651b05275e4eb90ad05b243e27dcc7a50f5225b26dec7c71945347e0b781732085311e68f8c4695972b2c6de45878396161a7d9c46d075d1ce63f787389df33be490a44bd8d9612f2542c7fd150933de09182df1f6633da7dbd01f2a22412a7d5c12501e206427d2c4710efe0c127cac04325364afc078836a9f2718f437f49cfa74257142d689ce9efb06e40d9818a9dd30c6c18e85fd314e070a626c22318993636a848d8d2d8e31826c6c38506ee34e219ac7ed0c220cd439b4c4d85de307e10a9156970735cc1c28c5e961b31347ca82d9188508ce119921295bb38749b749c5abde0824a2c80570889222616a91b48fab307c2a28b82819b15145b4402380462c32064c0c901991a361ab8e48867b1f5419e439181ee21ba156c7d3072104de0b68ffa80c301842ee826704d61a344e286712eee55e42138411012226e43ab87450ea20ab46ba89b90eae1d443aa801508ae10cc09b878312d24f24c1a88892d66286c0cb90db24be00cc6c6908b0c26026c40e88ad2a8e48e41ef9256911306d48a641378d921b140fc8a6b11124b7409b9458855b0054149844b055927161a6868c8f431e841a7468d884e27143468d74938b01844e286230bba142c14d839908ae3674338925f087e2b724e2c061138a19c437e49c5884e1a346ba868d00c20bf416585dd002a09ac12584271b3a064c3388411138a54b456789e88d1b01842ee850b0b1e0a443388acf15ba1984223868c9c9b4ad48454e49879e2b6266bcc310245321675582ef21b53136b938f951f2d312687984852201310e859821d20f530c60c2817f0385304e1a5850a95b750344af92fc95430bb41779054932b00444ca44bda756147425e877e80c3109c0304a97860a26c41d74a6ba56a08345354a57855e1eca517d0c9233a0b74905481f8da253322fec1c306ce3d821e1c7793079067e0b68fde820f06942e985c924a501860838d752c1a09ac0cf8193020e075c0c880f1271a4e2c0b3826704960cc41cc829100c20d2cbd684ff024a571400782090ce23ba440f866d07862a5a030c10705220e64135819f0326075c0c880f1271a4aac9c58015049619c4030834f024a003c2fe866f0cc2111c5178a57065d17f6724933880c3064c0c88155254200541658347023a17f42a8850700c219b4047806d152f2b6c6af49439efa3e4c7d5481f804a297486d8eab032e00cc40f81f28cdb422c58982231f6d067e0838d752c1a304c0cf810704ce09ac1cb829b07320a44618866d152e56ec047894306963efc845806d10e1250e1a78319211621c40348942952f2a5c1608981058603dc2219684952f0c64b938a97187631341bc8c728cdb00543368ad10f661f643ed8775055e25bc6cb8f610c0200845504c31868e61c417b86710bfa30c484591512e4d30ce27f83d69827067c083826b05360a44b068c130246189e16f862698270d1cc38830518621ebc1049727152f422c0b98f9c90e3357c62a853f1aad1dfe36593a08467483c8d19207046643520cfc267033e2a5c1a38ce8833f041c6ba960d05220e6414d839704ce09ac1258671033e048c3bf899305be39344388e011f66009434d972690e3310c3099508833f35d4165834730e217f40cf95bb06da422c5898cd71906151c29e8c1300ce2d7a0cfc19f211621c466b4b13a50a3e92438d7271f6e01b403582152e1e088ca7c8af2833f141c258908b19ae3aac52e80250f2a05cc6428c331626321c4388c4882eb05d40cf4a9792be2a5a7d9cd030a8e30e27d5d7bb21cd3e9691f848124a53e6e5e28067166d283650692069f173df41118f509efb441c87a90e09ea34a5492684852501399e17b8122988f342c61d85450ce234420bac1751cce125c6234e6782ea399c9254bdf97be019c5a04ed38fa63d42355d13f0d550db6add96d106d9067e8c8819f249e11e49414d1f9a3e150c2a086711889347e62085470ce2347a1b6c36d06d61b3cb0d4e019c024102767c6110d29398630893309c3b0564295478b88221e2a6c8c77b130131c69558893065d041e1cb8399020e0d1c1a68c71052219c42fe862303fd17f61058a6d041251642fe8fbf0b5a29f4007801b2e3933a617b89b11325335e8458f7d1f2e125c8404c71820e31be1a6850a95c757bc1058a6d28b217f40db81b91d9e133256dd72721163df47c54a978246264a4afcfc92da1224e0c9938d1095041e330866f0ce20a441cc829b072e0054133826b04963874083834f145e257c59a8a9715b6224c5718193271a4aac9df96771b060cba571c34f112607fc0c995ef1f4a298492f8c7123212b6e0478d0b19ae34347e38b2a92bf0d3c31181ff2bde0c645308f5283ff36748a64107802a1914198834b150a180c08381ff0c06224c0c9819102b24aac56d955712be05d4769495f92be464256dc0532755257ebe58c709127048cbe58e6083ff33a46858cd71a1a4b645954107802a2a149ca8645020e3ecc7a982df03fe048c0ba819102b24a84aea8dc6820f00545428603011e041c00a8a851ea60b7c0ff8123271a06440ac92ab02a6049400788932f3a5c8456d48939b222b8c44941079f723eac0c9895f020e31bc585889118d9041e7cd8107042a3fe270ec6610ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132a07bc42b0d5a449463791250b1219b4334819301ee0d1c95a82a3050e0a1410b858f0b220c141c895bb15a2108ca0d852319d221c438e40f78d5a44946378669054603dc141912881ef44942c4866d0cd20d1c2c780f7055a0c147fc912881ef19b43349125068e0d3472a9781060a44a42c785910c6e4fb407b8ff908ba070c25d8724a253308ca0d51258d5a4492893c321041544963368a63084e108c1a68d9d1617064c7478c5d1cea023c0338b0a8cdb10ac35691250822115c336866905460d1c1a691199cca367488c4a1bad66286c12c8a24a24b19b45314b138fee15843358a568dd3075ca6a466d98de19b42c785890b221ab42118669088e506c37481972f9a308a374d8710546308c2838287050a1cbc7c58bde8cdb163c2c485910cd218dca6a866d0f661dec374466d8cd216242c8863729aa163c35684232f02111c9f68b130546085cc3882830cd9309e0e384648cdb141c457872f0f02309c291866d10e2422a589c7af07b1291e5238b1280c31ab40305121843a596a88cc2172299445e229850b229908be12b822ea22b12e42845113a4a20fb49474c7babde31ea888cd4f28be337a887d0592aed31c61568c70a20f0914120863f254943d633c96929f7b18fc1224f79a5564e344b94e8f9f7a3de47474fbda07e3ef40b792169b231f2cafd4a098fe659e46c88a0885e70bcc86450ef8f22357a7e7c3191515390672089731c82220249cc31b1271292ea06813b1273292c0e1453799222e2464b84e1127112ee2c784ba89ef538c29b84f70aad28fe7b0832e896b12d451f47878d9a1e1c2bb4c498ea64e44a3f447b9f9e312423d50eb8f8a1cda870c0851d5e091a86ec44f07ad43167f295a30da216cc1228370a03b1d9cb73870098072ab4a628c029f9f407423d4c838bda0f6a4e6c085314e18fc4e64c5d9906317c3088c5c9b4336847e74c9faf264c22616d64929a6327a615cc2b0a86150461650c1b14e0da45614a9395264d4a797c4991e5d30ae6678547185542feadd95950ad142ee22a8622a1735a9cb4350b395a2510228ad1d30a2a40ca665c4210f6d12ae2d084aa8a631e142984a2d9996183c66645318a5a103c29840f7810a03dc1b18a2c94b70a1c52d4a4b810a0d8c5258f60a1373b4c2664ebf81ee426a664d01b0565312e6648ebf18c20df46254cc9999232d284dca8b2d0a276276bd09b1ad92b1e3088dd694bb3b5c30a8ac6832f436c0cb824f14b942ae3c690db05d23aaa77ace4529ee3bd2852c1fb073d42861f890e281fb508c14787832d51021e07e80869dfb1f643e88daa9273324c64b8c8f1dfa3222291d0db14ba09640124087810e148c49c50938b8a424a100d18b242e46cc94590fb24f218ac100509f8fba188a3c0c52d255e091c3c08528a13b4a2c9468793242d426e30a86111ad5425612f8f8c955b2b4c1998aaca1271cb436f4e8b838603dc7454cc7a9ce331a066c0cd16c52ff60e38bfc88eb15d4b218474a11f478c18e9826a11309448b5507ba2aa5c3c12a97268cbf49bc32f50798b8e0ed2838cf530e06276a517cf07145d41ae4be8d3e9ca3394464a4c4580f6034261bcfa3219130868458f9d2e4e2c340b98c3718420df46224d7f8ada15c42b98d7ea083005c20c86889c734aac2644dd3841651649b78e3896b309246e9808316b140960929465204919a63348fde9ea3410c763c2231fe12c4e5898f5095cb3b1c57249f78d5227da16dd04121a60b6c8d05063808e5bca236c6b708d911963f48464840309341004a8d899e2a32745c0851d153f6e3f894029c93015c7ed46878d0e3922771c6411dc5417e359960c96a71ff45a9428d8c760a32293c0870a4d23160f588c49f8b1fc4a25479b8bb21e6a100c2d5040116de2ee85b68b6b00542da4e259c4a5862565cacb1f89416ea2e819102aa1ca2663cccf198e14fc61550598e263fe2643d44115a20aca63fd619038131e68b5824f1f7530be3df8779292e1ca24e7c9cf0b4a4e82565d177049e436229bcacb18fe321c29b8c7894a7294ca664bd78a8a32f250ac7f914291c7638e8c2f17ad415e19e967ea0ab40bc0b981711ee941462138192a09f0e641488ae2a09b0a0c15149f993f23ec2825c73d1a113e3e2a88190919f00444674db99c124a6a565cacb0a8a14e46dc42c3858a3e3c1615049831e054c0ac8474a05f409c8e2816f1f61409607784cc903f03cc40f5023a612141240fd5a3103e0b025f6c56303251fae3f58bec984f3e74b93908b0cda05cc61347eb84b21faa7c5c9431f16088c589501d89225d1280dc63702be5102261c4c30385400696e82a29ff311742bb4eb5ab723d4a710ceb504463cca614d6d108da11cca06828510592ec631b94412ca62a2c0af4a03839e2ec207dc2c5058603ec9c7428d851a594a38ecc2917ad0bae2d6871d2c950b965018ff905ca0bac7f842e585ca0b8c7ff4a039406388486382f11fdd3fe617382e105d2411a11ec2c5047a0b0a7f2c0f70581276e4ed906b2cc63fda586cb0d2e4d3f7e211806093b740fc4ed90d094e729cc99649c5a56a4b744e24fdda0ca4a342449278939f57140ac89ce9fb70a2410441a5ab2216b4acb4107820e069487385c521c51cbe25a84b30e5d3f660e8953285e740ec179920a9d3f057474f4fd3915e4b446f44fcf9ab6) (ReplayFast.packedGroup 6 0x54638865d0cd634343d987752b9605540f7872903721144151828f01fa0b3ca0d815503de159463887290846509c2be878902ce1c740cb8c790a1e318c24b97829a1b1e945278ce58b4e141a638c7b72c2210c2601d4272b7e16442b28a8b0321143e601824f230646048c483e30a1d300e7ea8fd7148a143e23f850f1aad2a2e3ef8015088e56fc2b281b7067a4e9cb7f950d0bba2a2c2668b0b8a0e1d5cc3b4a8b9e4e5dbc377954e949b1594adf859103211c763fb856502aa1c74394978f153d286e3ab8f5a898f547ca368ca081d72e240e784c7193a286c30880ea94371c9c5ce44c788aa185a1adc35b1cd10586638841114361ab42ef84a714c6115c96e80cf0cd6109c07b8c03085617742eb85a50b4616840b0979f098e586c3c044c7819e131c7328a9f0f030e5c0e144c7931e36740918b0a82c34b740678a6302ea29340b087810f06131c07e4a4d819e2934545898f063207fa545c397151529360918a4d05be34446868b2b209630ea662c6770cf23392638c6ad14360a8a610d39902e9286e2d085d7094e286c1a3829704160d346384bb198422ec250dc4271435308649c901a8b3f308c648411d823a167a50dc4a714361ffc2eb963f0bba39a40ec8c030b4a168c07080dd052e2a2c74a8cb92972308250dcd751806177c2ee85d701c220846ce8e8f198a276c50d8c38980737c407084271805008e3888022980737c42eb85a1094e0a5ca2e8d750732064c4108711069a082c6014df18d5a109c21585a50b4637c46ba845708224b747619423032626149d584c69d8707546ba94d51c5b1e0c22b4a4d992a29346544dab9dd22a2a66bc5a50b4238b2662c1931d1e280234ec7f50bb21e9432c869d13fe05da65fd1e10a5a52ba51fc881147d320e0a6940a984b14746e34b6b8c221cd2500cb6b00da30924a7c7f1281e38ca410c11d03b2030e56d8a54813f047400a894f01860a5c0ec8a01013e05540c881c3027629b4410952908aa188c638d14d08a63672601d14d0f7a308ca208aac9403047400a894f01860a6c1cc829703b2115415081c302fa2804092834715c6188c55b8cbf222d253e0ec894e95b74a840914a01823a07641a68125129f03742bd4919823a076452a488992e60da44e6863b297120861a68124889f3ef42bb411d808600440078889089e0472339c94f1401113e14b95ef053611542278fbd184626b4569444f852e57bc14d839908aa320c519843f213e15dcb9387231805047614b88892bde0a6c1cc8011001e115408e82452d4218fc2bb86731906427c5198717229a113c3de4673896e320a08ec4531112003c22583d90b5a16ac2d08f27073228cc22a89192c1a2b6c25884b70972010c14b95ef0536011c0ec80dd13f6149c08e84310a1630c479e411d80863e74016970f01a6552c41288ab10422264b938047002600440ec84551b5619cc21381070f1234f43bd8f8b211605941de8173023a31c440f8f07071d2b6e48c8889001e0f5c1ed844f19b92466444800f1232544c14b88892bde0a6c007914d21ba1e7a48cc043052e0a6c008800f12321c5c39190bb223124660218297111257bc14d8011001e115448c862322320d1c56d491980860a5c44495ef05360e64007834d198a555c48c8fa2998b0d3414b88892bde0a6c1cc800f03b206dc4d38919229a1d846a395931d8635d248cc44b272d222614d839900860a5c0098011001e076422a8919036e06f46628889069a0d2c10490c5027a55dcc1a871719ae3e8c0298755024611cc9c58c891a8e41c27d1d14d0ec254346a3938b0245335e6118ad31d02014c92c95d51a7a58e2444c919198a010c0db829b052e011c008800f26f244641a3926f063e0c6c44495771845331648c975d0086417c0de81b705360e6414b80130022003c0ec834d06961d2c3ab8209218a04f48878b0d0752308c6444919889624624eac9d51385246614d8043052e011c008800f08aa2464311960d28523a04029834d06961d54bce8245198a114c3cf9071191133165e3839f042a114c87481b492330a6c0218297008e00440078fa319ae44641a3926f1112246455bcf9d2e4e308c12f94c522a9246614d839900860a5c008800f03b2115448c8a0f2b4e4ce45e38ad30b422adc4d28a829113115452e8cc5229a486487e925f12322224648511984124534b938c03197d335e7d1829b00860a5c008800f069a0d2cbce8209229a5c9c601879f1aea037466b4fa39f460a6c1cc8043052e00440079119069a0d2c3ab82092e4e300c14d81d908aa037429b8ebf161944662838fa388a60a6c02182970022003c285834d06961d2c3ab8209099a5c9c8f08c03161a322279ec34d0245322622a8c88847318ac11c4ce9929e1e8a63ccfa318f10ad601d82b528ad32265c48c91191232741168c9a93d71c5c4f545a9aad652242eb93690b526072357c5f3258d12f635786a10979281e23f958085130a245034c6f9696024c62f48718ea61e6a07bc0f70d4e0d34311472589622b6207bcc6f01ee1c9433485dd2a7621c2637c0f718de1bcc39286690d5a0a8c22b834708224462637c72501ee19a42ee88718d5a0a8c22b82b3068e3cf2392c0f714c6163c3ab86690bba1c9437787a5002a1ab4151830d0a0e1974527472581ee298c33487570cdb1ab4ab944bb879e)) (q (ReplayFast.packedGroup 6 0x2a82387ca630fee417c2c8839c83570a5c686863704ce06ac387842708a651043df87a319820214688d08b0aaf155c03694e29a1b18dc1338245003206acbc087a3267241f20d5c2670355335e82a902f1f6a05b481941ab8356109c8594cd19da610642844cc183a618dc13380a9084e53524ffc26713fe1b24141901a83570a5c13381ab0bba0acc6608f5b199106ae2ee826705661ea40d54cc18de607a42ee87f30c6e1e948208cc9048a0084b5d834b2e9d2256115837b1129094e7c690a304a65d4a615c66b055e293a5ebcdf70eae0b7a0a2ca0118562f5c6604085a7da05141998085063e1e024ccc5ad1331327613293ec93c309448b4486f804e3f7220acfff10de085410f9011082a40e22f5c2af0bd517262e488ad1222184c98f486fa0ea088c7ff441590de1acc20a486f8d66278220ac86f06a209fc1439019082a327403b486f8bea21bcb8f907690df21bc4f0c5f504160d2c311486f8c8a09bc13f90190c563ffc01989e104a208d496a885503ee0b2c2f78cd705bd105618c95b3082a006c437875b0d624efa64ec353208d202e027880b2a2d324eb608f1090e7177402f85ff07b612dc1ec81e70e9e25f414f86c510e61a2caf74c8f85fa5514091802d191531e6112821f2efd31c614c820883db15140f64c37916e628a601c1890f6d200640094fa976351bcb7f82bc97271d4c73d4b4384ca51741488248963333448e591c50f22472258ac55d03251cae01d872a8d3b177434e8fb88eb3175cbc087590c35131600c89a1272e131254dcc9119262c546478c9d287a325a521c083051a3ef43ee47598eb21d1c54d4489a4824954244905284e31acc5218271087e2c2e14197608987130c2bb4aa18c6e2644123409f813e3902545c6cd1b5505760ae847294cb0acc66482f9176103ae59a8c9b01d6325a526c72726f1268651089908e431c54390834e92db1f643e987e1224d259e3a58506863b1f4c18e89d892871ffc1a598a8913f099413f889f042e0ccc2dc967b13722994a4148679da613123becb4b1686136c5a3467382da280232bc623279a0d52263c5dd2d6259fc5138a7a80ef01dc891821521690de616f8d20854f17cc07a9515096211bc2d2877d306210fc2f5429580be1aba03bd0b5098e195c8df8077052a0de419491a7054e58348db83ed18c50de603b8657237e17d426382952e3e47048d290b5006609fc8ae862b0b9e092c13788a11156229496a885d262608d40fb837912c901de32b91bf00ee188c32b86b3237d01de32b91bf0d66131c32b91bf054e079c14385f50ce6470403b8faf0ebe46dc85a827f22ba094413788670bb6469c1f684132352241443198a290cf195c2f791be8ce71aa42eb867327ad01de32b91bf098e09fc8ae826f216a24bc1658076898f131c8df8657844642d22bcc5791b71131ea14805b0bea082c9bc834b24c10a9e26390b480ef42d41538077098f087c8cd42a7a16a25b48e0825d006609fc4a1915d10ce01cc41188a9012e1acc0358c630652469a03bc07712da022c153826d12cd0a9e2fa820b224e0d2c1cb8399054e2734351862280ef42d44b691c100660a6c0698657216a09742e7808b134201dc04b881d25aa250ca14805703b2131c16f81c302fe04724a1c26f04fe250a4d0c07500e646a44cf915c92db17d4354971e928708dc8ae44c79f5e469412f91bb0f2e05cc2638a0122ba07547bc47718ee20dfc9e5493d8bb21d4c0bb9820832b15dc2d3948303291ece4ca93b48e3b552421846e98162550cb08893c8d5719e4ae746838fa662722d4c7ab0f4e1bcc4b641778f561e9c4b481768acb58e47d9450fb0e63cca179caa105e500b6228802c81fb03f496e402d888e00b2194c5db0bdd00b6194802d2b7e16443fb85650326063ca3796ff02a6143cc5880ad218216a44d082a28b5300b4adf85910aca063c0dc83292dfe51bcc2c87f72f9a16a439784cc8b5356fc2b2832916161eda2bac6f30a0d143e016856501c2064a194c5650d0600b60168411065112ae25a81c286bf111caf94329805a56fc2c887f70aca58ac3da84130eee0644223922c83df5c641de402d805a15940f780b118e107be338802c820f091c2d5863b057900b6a1395bf0b2215941af819102a600b43fb85652a1a1aaa016c02d08a6041c6548b1900d22e4a083c5652b7e509c1af8c710cd619742118591032212ac00a87f70a1e250a016c7b30aca1edca1384ab0f661974adf842306be005422881ef0b221fdc2b2857d0f12059c194819125560cf41568b130dd21c7461b857509fe1cbc26685a912860f4c08385531f1e23cc016957e8aeb0d7cadf84230aca164422987f7067a0ca4228857512860a8c2b2865d0dd20ca4335842308a6114407e828f0bde436c5ef47b3a84e0d7c00a95bf0b221fdc2b296110862197433581910a1f2a2c686435f88a6111cadf856506bd12ae2298447284e56fc2b2850f06bf10ac05187b728de54343d98043002a13fc15084cd102258a41e980d106be12aa3d9c5650fee10ac3da87772b7e1edcb7f946f02fa114c00a84470b22141c37980170ea637fcaa780ef0af625fc1eb82850c01143e2298015088e11440f795bf0b221fdc2b28c03149a06dc0dc815518e2197433587291a1a0ab4287872f099a5f343b6450fa84e15943fb95bf08a6) (q (ReplayFast.packedGroup 6 0x118c0b8816d1fc1118e7e1816f2441067e0cf817102de3f020cfc19f243d10e668093b083eb07d41d7402790de009c24d848324fd0e7e51a8a39151a12649464297af7e2c22118c611169108bebde8b3a8457172c37393b326a107663c985cb0c56328448892d510fa1aeca6d4051874601420cdc31f14d9051e0a3825b2111051e9699098823b24749a3888525fd00a60a38028813f378432587e927a500a6014826101ba2464115809f03360a5c0ec80290ffe115422580dd06963afc070829b05be08bc6418bd706961ffc14b829b03b2115408e820b13965e02117c5370752322208ec0e1053608bc08e422b852e076401487ff08aa112c1a5829b1d0242e482f87490456090c1228861004225e4262422b81c2037401487ff20be0a5c0ec845508960d2c75f819b04624e5414d809f023a2b4c1cf8423135e0854874411d80da2e2204fc19b052e076401487ff08aa112c06e834b1d7e038414d822b272a027c08e823192320b7a08ecc9119aa4294673409f805208ac3a4905f08aa3a040cd829703b21ffc22580dd06963afc070829b0356090c122959510c213144d08459013e047416f8c9119fe340c67d889d187108ae0cd829703b200a43ff8455089603741a58ebf01c20a6c11581ab06662ab45868c908457066c14b81d900521ffc22a844b01ba0d2c75f80e1053608ac104800f128e324467f8cf519aa339cbb380c11a3a114c3f88cfc84572c342cf419b853611540cd84c700521d143ab87550ffe112c14b863d03b20d2c070870113720244b53820b04622b4c115914c8463090c12289cd10c2268423196388337076414b80e100521ffc1a587550eae066c14d914d04560a6c3aa80e1045f320c0d58c228457114c6a3419b997208244e58eb72a9e064a0a3cc2f0053114c14b8455045e00a40a3806d1759051e1178029028e11540368c1a828f051c036822e828f00a411793790896037414d81d908aa2e6c60a8bf50c2a3b7c2b684f10fde19f40608bcd0e163024391813b0386051c0cd8b810396161c42688fb068e4d1c5df9401070207e42859132833703740ec802908aa0a6c5cd9379052e22045ed89730456142c8c64029845e112c9bc80dd01c20a5c14d81d90462183c35584f10f3219dc2578e33129e249c48e819b039e072c48188c9268e10e4b1783c10a66277476f827d03f200a45c58b9514021c8c09d98412ce228fa014c533110e2dc40148b7a93bb13c4307829705362db45c38887852e0a6c0ec8f790a1627723ccc79900da2e9a3ccc4f1045a3f6c33c8b91124e2474b008903268e066c0e5962f04f62ddc299822b28ba2f52355c22f08961aac0368bf28d5708bc11882970d5601b45d546ab9c66249c46484af01825e34a1b83c100da2b7c0148c06846308bc2258297046201b460b42318c2633143f8883b124e247448188c9268e08c45d78bf7018250dc997941107822f3c0148c0a845f112c14b822f0f321aac6718d531ada2fa466280c10fe2073c34b8d1d1ed2249c6608d2a8d5711545148799045e0a5c2258ecf1242249c48e8887126a240c4649347178a57643558ba5318a2f725e2c6111a9e2f9466f83452f564bfca1b8d631a520f0401446ab845e1e6476789271206184422a8a2905360a5c3559379089603840ec8bc52bb25bd42c3853316ea3de4611479985360a5c35593790896038422a8be71aa235ac6708d712bb223ec9a3940128be07e41148c22845f0a6c14b86ab26f2112c0708455045e2f9c6a88d6b19c235c4aec88fb268e34ba355c7bd0d5508be225937901c20a5c68687f119b2338c6a98be9198a0304117827d10f2240c3cc8d5c845f2fa40e78ce303f2375c117945f10f2240c4648c8d2c6133663088d4519b22f7433c81cf09ea573a6a2ce33124e247448193472bb234bc5d24d0da6f2112c07082971a9e35b466f8e33123a4d1c8888d0d280134bea00945f1a1b07e4117c255045d33064648c8d9a8a29825e2c455145213d45d28bdd17ce29c4060933f1a3a0f045308bc48d5711546578b8f1962323452e81cf0d55321e22a8caf171e32c472c8c8c99070d2c5564c2f869a09825ebcf7d1c82114c0c9842715a6351c5eb8c88980b36b46fb49478596076452a82de8f771fb44a342ab8f7643aa0f1c2ab03c52ff69db8c0496170a7c157897d0f69255e48d895695b30c644da455f8abe5b42532c63b1615253629e8c8281fb033c07e46d18ce21b4222ec7d108b921b67de894c8fef1fdc532431d8fbe0c7238fc05710d912ee38f84ba9543072c5fe41ab88aa06aa54fc0150fea36ea319c2cb1a5d11ae2d6846a87cb18cc1f249c7adf6271a542c1d520b529aec0b8fd283cf079c53546518b9a19424e9c7a513a51b462ad8c2e8bfb1b442fe445d8fb611724c3c55d130d241e2b09778909b23ec9a38907072a213413e812b28ed29963bc96ce942b555c09c8717306a59b49cb979901222a124ffc50b094d01c603887368e43011c95e470f8fda1fa46b9468994c618dc0f4866b0fee2a849f6870f0f4a15d44ff829f03b64d9c53287210d111c3e5318591088e18dc9f6870f0ac219ac0f48c8715a20a0c13f8a9f13f62852550cad914c61c3c2b0866b190e0a0c13f8aa095b318dc33581e91da61fdc0d587a5209a15da550c7f70cd618dc0f48a4f18562b643bd84b90b22) (ReplayFast.packedGroup 6 0x22dca1749c1a64a0f124c1c3eb1306007a475c42b11d60a524d2c85d11ed23ae133824b084e10442118669138223ac6ec8dd51ba237ac170974c91d700e44d289d31e4a3a344758edc934b3a0c7778ec911d7269447549d383ba125c4508d61115a0bbcbf08ed0938337147218e351c7e395c2e880731381272610f82251cb5270624b81730e5526862b7856d0a911f8e24b849d1c450a5673182951ee2108c78284111e6210ac6fa97e1115a22846ca8f6d0d4e22e440683c71e36109c7b189a10fc6281c1f682051e860a9c7aa49a5a60660124d0c5d530110a5614a8e62933300ec4c0c5cd07710a564d08f05052a3c6c1f19463078d0a564c08df513423c142e78999301208541118f311cfe0a547b64999930237d412e80330ae62664798806b2f512666a028998878f15cc2b8804f07c60f1a4c0c2231eda2684782856f01c21acc10a821f1cfe3b14487905f1d223d541f68877130126861118f6d0bb61acc2f78999842a39fa4c0c4131e6105debe19571002a60842ec947f2e4605da279d225237a465226cc4f309b22fe248cd0ed21cd20c6af185f325b900f601e883103ed241e92f83ed07ce0fc4918488b80960f5a43fccdb175200a40348b22909b012c9cb483d8c7e169a3d0c64b19451e1e00a869c8e4b1acc3aa86228e0716444fd4601a8de18045854627904e335c50040278c4e009cbaa84148d1300b40914627804e3f7420a848120b915d622383d8826f3e3409b90d48aa70b7c72844e1864209fc4e644d3836a134c27684e11b15134e2698c0688d72d04654809318a9079e4e081e6871f1fd43bc890c862f05f469981830095081624c89a0835b5a143654195aa3228f2063c80503b6114c4d28447040a15840ca96ff018e0e7405d857d08a200b4313831708d626640d6430b837a5b2a0d6c1ad017600b40ed830b071d11aeaf8964315150e3e40281db0f420e7218bc7b5073a1ddcb7f80bb191e583400a878905960d1c17c86f7139621f42ba82af0e4a092c2528317084a0efca98826c862f593418b9081006607dc42a885b10b2232c47a889908d6422c1c792071e5e3b1a1c7c38f02e2401a235cda119263edc2a98171240d0c5e01a8317279e3684ac28eec862f00d46b081f72e7e216c42c83ef11522264c319855140e0e3c0b89060818f20142b081950f6a1ddcb7f81ad28de02ec0ed89a5073a081436a84512c1a111c2298015005a0a4423586f70aea0abc18b860109721a240638ac320f6506a344c425077e0044277c247095d0c5e1ce82912c1a133c0fc827f050a5f346e384cd02560c5c21284af95a6506a18bd41b068e0cc46938297095e3e6c38683171116221441e893110fe2f9c2778d5a88d7076c4d284470c4e20141ce82050ac2065405d87b528de06b4362846b0a0d031e4e980c7086111ae4cc834f027630a426697cd2c523d84a06419583b62694402839d040a189c2238453002a15840168451082219ac33880f71dfa286c37f8f93032a0d8c363937b050e56ac344846b2d511a2640281db073a141cb38834e840b15843db880503b60e7422980f7002a2c4c215890708a22694b068627069e21f434482052251189e0ed89a50ac200b42288453100a13fc446870302460e743ad834b0e961d5c211866b20ae15dc56883c31302264c313475b873a1d5c3db470383b62694402839d0eae241a358d54f01a2295232fc2d705b210521b1c28319910c7622b85930ac6048a11dc3630d6208ec1b18283123108ee1cb83630d6203cc17b831d1392299431d875b04761d7c9e484430cbe1c0c74582f72a9e2792358c75b05ee1f746c1877b0d611c0e18d83192c4a5afa358c2f701e60c7450c8d83211e1e1a1b1c2f701e60c741cb870306361ac41cc823b109a4e44a44884b06ca0d8c2bb81c308865d82426c6a31f8e23b2381c3990e051ac618d893913224fb4140884d0d6252224e4c6a31391246617b81e914860d2c1cb89191fca31ac151423b84760a0c6c147038e0628643519390919f233c12342b1ac02183c6c840ab83aa02ac1584a39992a326c2a1853514024adc64c4a29880611124fbc491092610524eec25f259d26be13382b292e73b1c8218379207633e4194c6b306510de61bc8ff0928f13fc22b43799ea20ec40148887208a25cc4a3903f07da1acc4ee89af054640541cb839904a233e42fa871f050e4cdca4383791a421b341658fce93bb251c4b984a6935f1acc4b98029054609fc67c444f9eae09fc00c896d089d251e82f89469343125c20a4973849625cc2f989a1207e0fb410a90051786251c9a6933706f126864b98cf9178658344a34973a07a0f8c10f8cf9204e417c2fa824b1ebe0de418c894f8522082a1bcc3b1290e0de24a3c21f204d221e7f888870446410a44ec2872851221e2eb86a90bde33e243ec029054521be437887d21b20974914487d84b2097c886486f9f2256847f3486185c20b341718fec8463297462e8093046231ba426c28d089d1e6638687388e171e4ca0f46e781ca043a355c7a70f561f8233ec5dd13ee0c0c2d3463d89625582139c273200518be317825b049a405a317cffd04aa3faa2cfc34b0411051e0a3917c88c7118c8228f7b02e641ba2c3cb6f00ce2c1a29bc3930e1a53d2278c4db268913162e6862e895f0d349d6435384aa0d4c03c823888c7)))) (q (q (ReplayFast.packedGroup 6 0x385cbf489a511f10de61af82a701ba007c14a83791e3a5fb446688f12fd210847924379881a0d7e1538eef01ba007c00082950ae60de477d87912fd223cc48a95651d06110c1af87f7080635ea221d81b0806604a1bcc443054f037414a801f0ae60ff445e88f32fd20a9c77d85730ade0de42aa83fb888e35da1bcc56f0ada364c2ad8d9f0f263b22174c06b16a90a9e210857307fa22f447997e910265fb479b8e570ae60ff4460885d104a00e412e88f9264254dc71182cb02ce1c8206ec01f052a15cc17480dd054e2b7c77d840d1cae0de479242a781ba007c14a82a708420fec221c40f1ddd0fee2b9862907fa22b448889dd1d910de61fe88c110ba172c12e97f0854f172c2b98491054e103c79092c90f263b62153c25f1db1037614a801f0b9615cc28d8599054e03742078eef2592097c76440dd8b320a9c2c48295003e172c2b9803b2fce12744a283fb0886103c06e8e172592097c1bc44438b12110c78689810ace15cc2b7856d081e112c2ad8f1d16ba31dc04992c8930316242b683e31add0fee2b9840f09620fea4a2c56f0ae215b46d7855b1b491f8e2b985712c3903762cc82a70b12110ca9a84b101b9110e2b9856f0ada361c2ad8d8081bb1624207800101ba1114b3c856d07b735bc60c806908962d9206ec5890a1615b406e844307b61fcc6b78c1900d22d92153c51b05d20a5400f85cb1df61f8c01d97e71e6e0a9c01d980907723c94450808710120f1c789459985d20a5400f87930b323b72153c3e307de3c4c7ac86b3054d166614a801f0a3654d420785988eff01ac5ae45998f26172c7648ed100765f9cc048ed507c612c4766451b85d2007c14a851b0dba10842b98e572642215445683fd1301146e00f82950b960ba42b98421081a395c0ee8f2485d30a5400f85cb0ae61e4424b848109360ba402a8ef3081a0fee72781dd1e390ba624684970f22172c2b98ef7081a394c0ee8f2080ab007c14a87910a66172c045857300aa0ba428d8df9081a0fea28dc573081a583c2d295151c8e077478442e980023bac043843080ab1e4429985cb00aa390c3c885730ae2146c77f905f1d520ba4990941f10aa1664404804f0799146e2b89517007222d442e877e80ab10342b980551bf20fee70b81dd84ba4b2202ac5730ae2549cb0785a30b4a4eac3df81dd1c96396c1fe92c90bce22e41258257101a38d41e6894500aa38c20eec57304ba4b241118f28803f000414a85730ade15c400f8f0303ba3d3c28d84211eba120424d8f3f1c56583c20695270b4a3cb47b3951500ea0fec5328f188a3700040ee8f4f003e3c0c4d08f19081a3cb428d807500020a542b9856f11d60fec71588bd008e204c1df97ed0b4a5fea4d0c00113ca3d9c00f8f03134215cc2b7857100ea0fec532c8b9101a545a475c0750ae615bc47549e58002007c78185730ade549c71584211eba1034796807511d75f645c341dd8002007c78188eb03b926862068f2c91d7000414a848d0a350776000801f1e06103479680750002007c78185730ade07741f88f670bb60fec45e88f32c1e38ac5c3851b88423d720eec00103ba176c4758f6683bb00042b8856d2c1e38ac0a084fb11be22b4bf0401f80020a542e8803b03ba3d3c24889d31e5a007c28d8f18803f0a5424883df1342007a28dc57308760fb46a441dd852a1744000851b1e32077479f84b1010e3cb44e984972a6a3d72043c4b108760f5c6bf80870b22012a0eec001052a174424289d32fda3cb4409840f114e07747ae451b87c6000401d82950ba260249f78f2d1e7e146c7ae81dd134322844c1c809078d146e2b7856d0b12146c6b34981881a3c92475c2231cbd1dfe40b8ec88e5b088c729461d938226022e2ceff0b77088c72143db8d961dfc9d584b30a3a15da000c42300020a544c1842b1bb25f84460885d13ca390a002c3e91dfd0006396898308220a542e8800113a660242428497084e1f8c79b83e31e26545425885ad0b760f6c4e787ae80031cb44c185c511d610ac14a8dc30002125c0024001800200162138dea800315cc2b785710ada000445088a7101222b446588f307f60fe4bf68549000a16646f18789079a18746ee40018ba215cc2b783bd00020fec6ea88bd0f2a23cc4d0472d9306108c475842b052a05842138a650ba22b7c4e98de71bd61cb46f786a716ee228eac08dc48e5b15c42b6872d07d613e4451907895bf1244c074a658ade15b46ec8ef71df61234bf088bd11e6152c521c1731d91260e2e28423082223ac21582951bbe3bbc70b8983084e3c924c1c1dd114220244c18a3d878e3c224c1ca3d092e077445088cb2fda3c743c4803b0c3a058479089831e521a9cbba461daa2a12c42d6861d1ca91716211841108560a542b7856d16461714777849d14c9260e2b8856d1305171614a842b11d610442118b070b8a2c8c5218b13160e17145918a4315bd2e1e2b7856d2fb92c8e2b7856d1bb2127421393011bd6229c479854b02e23752583cb23160e37646ef8def0bae1a9c21393011bd62dde45088a7115a23ccc0289a11b9a1e241594b07964615bc2b68b071dde299621393011e4a29944534b23893a2c4e24d84271df52c1e56f85d113a52b7e2b7856d084e5f84c068efa94cb05bcc054a43893a274a51ec56f0ada077424b972e93cb07cc76449d3afc2) (q (ReplayFast.packedGroup 6 0x4e6429084b107d2118a290cf2109763d3a242cf1d09763cfa231cf1909763c22221c0011ca6393c1f486c7273212c472342719e523d9c25d8e5a8137026420680010132584400f809b084209c47158f2d1dca118c01b850104b2397a138c4230131026e04c818d003e00042f096110842026c35985ef0002385c7928ed11ce200dc0b8844304be23bc47b8809104a1f8ca8f8f091d1217cc138861a813700042b9856f0ada0ff425d88bd1bf2395c479816f11d6153c247878910e2394a04cc4851df6063400f809b1e063b240b9825f088623dc412806b0131026e2428efb003e00042ee802f08223bbcbf088c1117a1ab441288f30a4226bc741809b1d911526b3f85a72ae514862b7856d0f12290c2a744fd89065f6a242c4fd0909146e3d685a70df113f600f818d081e3bbc72184bb8ae60ff4460882504ba01ac4ef43799ac607762238d4a831b0de40ee8e0f003e063425d84fd1df512ee2b9856f0976111c2aa8d4c897706342b681dd06f2383c00f8c5b02da3b220c6d7f906f215cc2b784bb03ae06340ac84471a9912ee1bc856f0ada359c0ac81d50319102620483570b5612ec222909b0a1614842d341dd86f210840c981dc8a035f8497c953683bb007c21081dd092e05bc0b68edc83bb108420684230ae6388c7158e17092e09d42a38df90b9e077227ec16f092d12f612c82ed106d125e2b9856d18a6111c62d4485884e3c0a233c2231c8d110e2b7856d02e61e5c2a7437986f2015400086b31c86087c10a8ea91cda17d499b43798b8a0156b088000803f000402a8dc3003e58446ec4221805a36b200fc01f088609d200fc01f00aa370c000848b08f237ac6f1950d044215740914221803e122c6f584791bc60de46ee80551b86000417e8dd11b8a08846f785d90be612f430f4379803e01546e18001078e22c445d8467091611e46f583791bc5119e1e388091142007c1ef8e3d1b89110e1f6801e86f31b1cac18ddf2fca109c6f9416b8be654f400040ed8d8203b4960401f9bce000400f88711bde0de46f98d95043a22846e48809115a0f1cbf28ddd280a377a00fc789088637142b7856d0082560400f88a702d637aa221c3791be6000402a8dc30762110c24b85d91b1e37bc2428de308fe37ac2b38122888700042b785710d6e1b1c3648de31b9e11fc0768deb08ce103c46684431bbd125e02a8dc30002125c6f78753191e195a24bc78906f237cc2e680010ae615bc2b684851bc611fc6f5840f0b12156c3d38ddf15aa3604c0183571ace169c3078db4890b0de46f985cd00aa370ca8a8ddd07c20f1440488a112490de602a8dc3000217741bc84850f5a1e943d48deb002a11fc6f194790d8e54542598ddd161624343f08def1b92171c1f087e32fde10446ef448586f200042ee88711bde109c6f5847f1bc654b43ab8dc5044237421bcc0010bba0de424280551b860004a3c84b11bba15b4438952d1bde1d5c5a983e11ab112161bc80551b860004a3c84b11bba15bc2b687890f5a37ac2a483cd930623ba1bcc0010bba01546e185730ade15c46f188a31142202445688cb08be55f4230859d0b361adc6e7800707f207ac17d94c10d7e0f346ef86350e021d3c3bd85ed1bb90156000837900aa37bc1dec8710ea60a56063850a80ab01546f583bd1bba12146ec8499052912162b98423081a56646f98ddf1162110e45d97e4877b0de402a8deb00020ef424184991bc6376436384b1277650fa1dec3bd1bb210342118ddf1b8a09d46f997e5088617221dec3ef04e90de66f383791bb201546f5848f07da39721bcc0551bd6123c00085710ada17841bc81411bba10341df8ddf0846003c13a8df307e25f946f788bd0be64e5c47184492ab213f202ac0550842376202ac0550002121c2498de31bce1b1c2c483bd1bde176443887530f4e1eac280890d002a12cc31243bd884e103c6f98ddf2fca22b44508d94852b0f844e085e880ab10846ec803f003f103c6ef842701ba37ca000c01f00aa0ef400084211bd5000600f83bd090a370c0008df300aa0a5424d97d7081a377a242c01f077a371400f83bd00aa549c1118dee8887096c6ea43bd884a01521bcc5710ada05041f388b306bf15cc2b897d483e75cb47894055803e000414a80551bb23c0c72181f310aa5fda0f9c8ad082607bebf28eee80ab07bc02a8001052a125c2428adf1eba3cdc72b81f310aa202445683c72fca3c4c0438f2483e7244c76e41ef80aa0d7c01a81f30002104c0f78f5d01ba3c920f7c2950ba20ef445388f3000215bc2b681ef0a921e54772435f80aa007c00082951bb23c0c77d97d708263bba153c4131e4907be2e881ee83e70a542e8801f000237cc6f581ef83de5fa206ed7e5116e24da02ac01f000210a42078df31bbe18a4bf288ad1222007c6e2801f000237cc14a97f31ba9007e14a801f0b96037402a803b2fce0ef44e988a711e65fa40f98f1d081e3cda0f9c0dd00aa00ec14a801f0b960ef4450880913a615c42b681f3081e09d41f68f210b12362c2588a3c84eb15cc2b68d59088e35220f9c03b0b960ef445388f32fd222ac42e8e5703e63b7202ac0dd003e0a54153835f081a108402a81030885015614a801f01ba0a9c1af8421081a3c94bf488f5125a23cc48a879106f2385ca9380551e52392c790825d04ea424a221ce4b1e4a) (ReplayFast.packedGroup 6 0x20cec09f01320ec40008499033a3d640d1c8710ea61e1c218419d9b2a02620cbc0bf0132007c7a38e1f09322e1a0adc4872fb5027e04d8555013e026c2b9856f07f5027e04f815a825302fc04c81291c2d056e04d85730ade111c2b18c64813f026c2c480bf0132007c000809f1c2e387cbf08479115a386c223842711421b1c2398e2b0792525400d8e27272e384a04fc09907b6007a04dc09b0ade15b4229409b8ae615b404d8d7908960ba46ac409b833a109c20780bf003e026c70b8e2b090a068a04dc09f0136026400f816d090e3b5204fc09b033a156c213840f02b6007c04c803b0ae615c42b68c7518ce125c6368c81032e112463e864b053e14042438f1c813706742ad8427081e056c04c80010ae615c42b68459013631d4633849718da32040cb844918fa0a7c249827117260ce204dc001033a156c213840f0a66007c04c803b0daa1f343e487c10ada026cc098d9f0892366c04f816d0f3a25244918ed101ba274c2e38690813f02fc00f80990076385c06e8e2a81370674213840f017e007c202848f0ae615b40848bf30132124c086801f02da10141d9819d0ab6109c20785330f9a1f242b6844b0892026c0498b65013e2d8204dc4090a3a02fc04c83b1003e0004735852110aa2e4c45697e11e5a3ca404d8f09087e12c46724409813200047298b9307de396a202c19d084e103c2b681a302122f921edc16d09263b620d1c0bf0132007c70b8e2b0b9a60220cec099076206742b984490ada056c6338173017e068a1dfc5dd0f52197469f419d833a056c05f8099076215cc2b6844b18ce05cc0d1ce0b3025067604c83b108ae100c218815b0ada068c0b9819c834702fc04c83b1003e3b444438e0b11d63b720b9c0bf003e05b40b98e2282b702fc828815b0892059c04c83b1000215bc2b8856d0346103c2ae85672ff236946d98db71b260a7c249848704e221c419c8f67304a0f842588f188673007c04c803b0c9614047948f1d0136601a138c01f013200ec7a782711e410a7e05f801f013200ec70b8e2b04e3192c28041a382b6112c04c83b10ade15b421884030a59065e05f8099076200047159825092611a47a7863d10e23c641f08f6682f302fc04c8e2b09323d720adc56f0ada15cc6c080bf162904a62498f20817f04a404c83b1032e10c4000833909760efc36393a1017e112c00a815b0ada09c4c138179033b316c0358b0e832f000425d83bf0d8e4e8405f8015032e177437c83570e2e06743ff8524833b00041df81972eee0bf425d8129084e02fc00a86c70bba0d5c9d085b70a5e0f3c3e8844503660e720adc6c70aba056421885dd0b6e4aac95083cf081102fe0cb84bb067204a40818099076215cc2b68d791b0e056c3df84311a76191405f898518cd02fe0ce87c1017d056e2b683390ae635e425d80010f92068c0ce87c10aba319c0bc815b080a34120cbc001077e1b1c9d084bb067204a404c83b10ae615b43bc855b086217743d486710cba1b4400a8ed3053e293c835890d06ae32dc0cb8d4e877f040c094833909760efc04c83b100020f6cad585290a5610c43ec87d10fb606bc0db8b3909921d5c1ce43db897604a4a198339003e026401d87cd0f9215cc2b68533084e156c2ae817918da125c4fa8c671902313c2248c7d07b614041be809e87b702641d98001097604a4a1986bf07423c747968e9d08f203b436086471e42234442888710c0e3ca20bcc4bb0ab614cc19c810300021b543e48573034606743e0856d09da05e4423894b0f3a0f6a276c3390ae615b42768d3b089634d40358b3c89db0ce425d856d0ab615cc1bf83db87b6361a1dfd43300021b543e481a3033a1f042b8856d1b16350c27689450aba0efa276d4330ada15c46a180010daa1f240d1819d0f8256ac70e8daf077f0efc63a44bb8ade15b419c8453981e15cc6c08d67089601a45ae4407a59a03b2202c2fb304d0ce622984470ae615bc19c8bf11a9a01a45a8433980024e2c2028122825304a4223812906720004202c2fd26cd0ce60918001081e04a476d85730ae200b4a7d86fd09fe2fbc6a5845300d22d3a0c6cedb0d121bf461994fb024504a6207818d020600042b9856f0ada12ec2cc8d791b02101c202859b1a5a0ce45f985c90e2e13b4aa7812307b23c9c0ac809102521fcc07a897a89db15cc2b68ab30ade360408180010daa1f240d1819d0f822424379982707a6361c69d8d33077e319a19cc56d0b3215cc2cd8d2d082235e46a784ed0a16000464785730ada1d4c5f983391d823ab404d8ebc89db15cc2b6809917e613b41f18f0e8b9315b42b98d8500021b540ce87c111ae599a2cdc4bb031a0004984859b191e49ba2cdc4bb0b32063455a4599880615bc2b6844b0a5b1dfc6b344bb8ade15c42b68d7f080636921dfc37f2c410636000840f0d7e0bec956856f0ae215b40c6852d10f600441df8447087653946d243bf800215cc2b785710ada102c6c08d7d290613fc97e418d881e0632138c2fb0245063600082fb024600044c2950c8137007c04c803b07c2187204cc01f031a026404d840d08460efc1384443888638aa1dfc0012c220efc247ce171c56121625d8df8877f10841df822308c7395c4758e4a88873d744758f2c877f00042f083bf0026110c7928e5709763d72221c001091e120c22184850d8e))) (q (ReplayFast.packedGroup 6 0x17404080591c4611fc04d408187de067202ec4b10a0d016624397df12a1015602c8055007e124c1f685710ada050427d88e3114e0eec2e6805d003e10ac72f405d80aa016424983ed02820ce202cc005003e017405f800100b23bfc72180810eaa087c754408180021acc04f4059817e16ea02ac01f0002016402a8aaf1c1d015602c8055003e060c040800080ab016400f8055014622ba02ac00100aa0206b088001003e010c96880a11de60bec04040a1803e010ca3292bf1de6020674b840702f10156040801f008600042b9856d02fa062400a804b062e519452a80551de63bec2208477031a35e2040c005003e01762128eea80b3133c002801f00020174363811f00864e8402c80a1019225ac04084bf1d99032600f80010d8e4e8400a80f5008600acaa780a12e5a4b442c983170fa65962040c01f00021b1c9d08043000a15cc040807f10f625ac25f8e471d363a1c1d58f088143075c9684059803e010c02c80a103064b4202cc01f002a03d4021800500f60324015981300b2122c0f940a1803e010c050817d25a1028600f80010d8e4e8400a8043000a15b40e18139097e0a84b96830f1c8e3c4c0508e8709163b341268cbc823f007c070811f1b3a0fb40a180051c2601742b9856f02e635346a481970b1a162c4d44173800a384c00f843b1c2e10ac71598a3116e5f920a1c5730ae215b41bc411f87da047c0a18173000a384c00085730ade15b46a78d67087e07bc513417387da15cc2b8817303ba0fb408f814300021d440028e1300ba15cc2b782711a9a35240cb858d135109c61f6811f0286001470980010ade10fc51381ef00ce2d120f7c05d0a3a065c13a41738ae6111c5ee41439c4e15c42b68e0702861ccc5f08be516a62fa208fc3ed002a001470980010ae615bc2b685d90be6047c703814317c62f945ee85b1087e11343eb809e823f1c94000405d80ba386c23c85710ada00d408f83ed1c4e0aec52684f8823f017401a8e1b08f20fac174809b0286381a04dc0010ade15c44a888a11196118407680e31c0626d418c809a813f176404f405d803e038402e409f8be6186a02ec173002a000408f85d9013e050c1f68271003e010c002856f0ae215b471e88a1114e22b446588e311e613e439381ef1e1a17cc02e861b0d5e4e5c74f844d1acd07be002801f0ae615bc2b8846108be0024071859d0d6e10040f78ead1d6217cc02e86ae83df007c000856f0ada0bf4714929b27f6059c3c4854d054d047e04f814307da09c414f801f000215bc2b88f3b1d7a11e417e8e3d1142232c0f7846080bb006402e409f87da027a02ec0150086006c02e80591022092c1af88d3023d0d7e02e801b008605f40c18e76813f09c4020801f05d2027c19cc5710ada238471e42e98ae215b423c82bb09f509c614f80050ae215b472d8e471c9e17cc23c803507da0aec27d84f902861c9c13893d71026397c4538936857715bc2b888df11c6232c453845f0b2e0eea14fc3eb0b8e15c42b6803502e60eec45088a71196238c27d8143044609c600f80010ade15c47278e3b08c20bf40f7c0e31bfd05ce00f8479013f122c2148f36800b001405f81731dee05e445c880d013d05ce00f84130852021c00283c7116222ec0b983df1e9e5f947904173901222840f781731e4107be45888bb0ae615bcbf7859507f105ce7968f250b9a122c1da400582e60f8c00080050ea6176405f8179117220343f193cd1cd900160b983e3017e00120d1c02d0a1506760948f1d0346067472741a3803e10ac79f419dafca22dc6314179803e10ac20981ef1e0505ce0b980bf003e000421584131e063bbcbf288b9101a1f8c1e28e6d1ede3bfa0b9c35f1162202445d88a118c6021c72f97e518c6392c094c413003d0376214801e817f109400f409f87ce0d7a04dc21d1bf902663a99528810f10ac00fc09f081e026c6ba80dd013e007c04c856f0ada04a40b980bf02de152c47788f31196229c27e93510822027c78c80871e7d02fe04f80bf0002384ca028dfd043a38447134173803e026404f80bf000205cc0bc8e27082238ac9a881a3114105e600f80990ade15b40b783cd0a9504a672b80990baa05e4094821f1d7105e606e801f013200ecab341298252417c7ac4129817e388c00f84bd1db9037604c8129093203747a384871e6e0674789817902e63d620bcc0990252126406e8f47090e3cdc0ce8f1300021b1c00f85d90ea621c437f8787059605e413888b510ba4c8472b427180021f8c7b78e788253037405f80990002388c70f847f1c36067470981731c4e04a447781a390121f8c7b78dfc833b021c04f41738132171c00f803b07c227041dc4129800202fc04c8e2301ba387c1d8856f0ada21c43c4854f02e6382a06ec0bf032e026204fc0bf0132027c06e8129032f124c2458e228253007c04f81292fc222b445080bf013256042318df882530374267809f017e026400f856f0ada3c9470b812902de152c47988a72b02392a06ec09f017e007c04c80010ade15b406e8f251c2e3c840b784990a9623cc45382bb26a23ca41388f2c81bb027c05f801f013200ec00097e1117a23cc0cb819d01ba110c0d182718ea61a9c3c38b928347026400f89d30b8e02fc7ac8b871c4d067600f97e1115a228405f8099033a068c6ca8e268347027c04c83b10346) (q (ReplayFast.packedGroup 6 0x6563db820080b71ab414c87fb08aa01fc0ca85b91b8221b437087310b661c5c483847502ea2f7a00fc42908920a7435986a50ff61ab422a82990b3e08844b6834d131e0e5cae9805b0f6e15dc199820b003e17f4ab48d308443015c62241f38d661a9435a84510d5a03442128429094e098c1fa85a7113e016422a95d30a060a641048c9f0f0a343c5728c4b1a4e05120c3c763030e1c6465c41ef868e04620f6c01b12dd03462128429089207b410980d1003607cc6ff81f3042607bc3a587570ebe1094214844903da034400d97cd04420f4c25882410d5a1fec00a940d0d4a25bc2f18a508483109435687fb0d4a15dc4ec8299053a16e483d8552844307bc228850283e7084c0f7874b0eae1d7c2128429089211440f680d10036005428183d303e60d7c3d741f38d5a5b843fd8349060a07cc35286cc83e700541818d9883df07bc22497cd03e607b48a640d1af9a4e5c8a6834d07b21fec9cb8a330b560f5c25c97cd053a1d5c1108455131e0a641cb80d112fe2fec51197ca84431ab43fd8299072e37043ad820081a315e46ff8995030603442bd421388925f341aa41ed899e07b40f7c44903dd07b622497cd08a21ab40f9805903d908162dc8201b0f641ec65a41edaf9a07b20f9c75506a907be3598aba83db10a4c3d8f0083bb0fb485041d39f4241f20d1cff7093a44020cec4511b39065e1e5881d2a6d063620b81ed16be14e45b24181899a110418541798ea6084ca449391127905de2e8975882e75b4433d416b89ba0a8a0b4c2f912723b2a0add31512c9054e317824d090e461a0a7c4b70625050e3f0933882630a04120412982521bdc09886c9058e054c35f81d502d104c6c3b8131255a51cc09486f70b461b241cb831b110232742b3889282631deca3981290dee168c0549877069e4d944c6831b193a0602094c0a90d921bfc17c987680931eb421581930092517435f404982621e943d481290aee19c43d6842b032617740e9804910420e72098c7a5025219c433282a30f4a1ea409485770bba19c433283630f5a10ac95092ab0152027414386ef283207541a7839c825304a43d6842b2542064c35686c30fbe00543388a79085e4ab4a618131255e1db2098c7ad08564a8400a86c30f4a0efc3ef8445005a578c094c7ad08564a840c981290d861f7c00a85dd0f4a1914054802d03a606ac338819102aa19741df842f1da60a3c34e96110a1227544838c86825302a400a85dd0cba3b4c11040a98de202a43d280150252196420c8664825302a400a87a50fe604a44858576825302a437586f1013a00a433882a2823f00541814107809617ea076c14f0dc90276137809d061902ae141969081531fcc054856728cd02a6c3b87570eaa1d143f980150dd61bc405480ab01da041c1868577057a2b0c3d3820703aa028c05685510056063c2bd82852299041e3aa80ed00b202ac43e40ed8de202ac05487570fe64ccc00a86eb138603b4083830310f9041e0ea86f30de21d543a287f32666005437585770f4e1ddc0c98fab2a9e2654023859f0c024ffc21840ed8eae1d543a280150dd61bc437987f3005a0c342bb87a70eee064c95592a1132a54342648107051e07540f38fab008e241c5c78cab1952329465788bf195902ae14880b10de602ac4ca826d1d5e0922055c0b12a8502a63aa86f1015603b43d380a90eee00b40ea813105221e7c08f94d515a5047e016879f002a0abc3bb8c69040e02b42a8818f12ee0a1483d40a981da1ddc3f980ab0eaa00b40ea813116b2047c3cf8ad300b202a4151411f83aa51aa076c7f32a1d02ae05587db137502ae3ab86eb0fe64ccc3a296390de61bc400a81d50eaa00b42bb82bd0f4e0f3c1e9802911d203b43d980d11b8e02ac71c40ed9a8e2a94151805915a50006000853680e3000403840dd80024b6a064c001103102fe37786f706ad028622081c2813f068c37e409b951a28d41cf820520c9021e28484a6810302046b78c5b0a8e3562040ce7315ce357a02ec0590d8a1c0202cc6ad0ff6115400a86eb0de61bc418180590eae1d145138eb70ef20a7402e80430af22654a86954f030637a422486b114aa0f5c142860080bb1bc400a86eb060601643a2829d0de6289c3ab801506061fec35682bd0ed62b0c75b889700ba17fc6ba914d20f6351a02ed64d0ef23adc30089072c72365c6ba81b5078608046fb865b1471016614e86f1002a01643bd82af0fb21bcc1aa85ff00ba2f049b397a680bb61dc1aa84552ba631c202cc6f10dd61fec00a83030aee1ab4214946e80ab1e9433e401f833626744bf400595160b7a000c00102d60162000c0051c8e001402c800100aa3c3c3a9801f02ee3c4a00fc005003e01642128eeb0082015478780871e3200043a985d900ba3c34363812930421bfc7848789059647ac12d8ecc80bb001402a8f0f00b2007c2128eeb00021d4c2ec8a071142232c0ad80ed1c26530474d4059800a01642338f1680b3017402c89c91d79016611180dd0136020400f85730ade15c472d8e4f1cae0fbc02c847f1bf2010c6a48a991aaa355c1e8843b18b1026e02e809b1cb6089471d409b80aa0174419869b014d017602e8081817e171202ec05500ba1cb47a5405d80021d5c06e8c8f01023d64713809b00ba3cea04dce5b02b6204c4538a068103000464780dd0eae) (ReplayFast.packedGroup 6 0x540400f810708ea115a083c0a3019600540be818300860c5c0258dff14aa519422096df07ba041c3ff876101520242050c0a3019600540be818300864de43a484772cb20a84050884c88ef4de400f80cb031254040be818308ae256423ac0b108264b7443e40eb9d6a03aa204c23b103d06066ce865b2835032e0658181003e141a0c0c1810196141a0c0c0b102fa060c06581810b664e849d285a30b5610ac3ab8c030e961d7c3ae80431c3206241988a6f2c1e21f41a6868526fa1a7c561847501b50606065842b0eae300c3af80431c3200540c4817d03060cc428184250826273c204844711160d3452a869f27da11d4ab480db9f16372a065c0150086032c05182a08197032c02180db28ca5eb428540db8086060c4b580cb002a036c4f5850a81b7010c058817d13e6060c025834912d6070c065983701b60a6471640db802a0c5c0c1804331921ac2065c0b1031205f40c180431c32032ca328a552a9e036c1a4956908ee12dc0de802d100a104c4d38add030111dead29024819702c405180ca88eb28740128d271d56291c55e40cb802a05f40c18043054234cc0e189f30196258a234c4db29b24f1427843eb87d60a3a030c06104d905be536815702dd119e3fc93328813273c70e42d9804a436c170878c83b30b640ec43f9887610c21e3c25f0ce50c3e3bd84291b5107a63f983c683370c3cb7d401783d2005a097c4d7025d016e12b805a826306dc0cd405183c20142042c637010904a63e8840881f303e41fc4083810604c2024c0490251118e350976a88c3178439f4401837a100222fc24b156d008e0ea802288a73a94319444b8cba30aa1d1c3a31015110e1119120885f058c2984417872e413a1f2c63107c90e46540839088131f6c6124407802a294a202c72f148107760ee8a24880306c425a43fb8f860c121fcc4bf14ce5e7a0bdc84f296606840bd88fc87d70a0c12387770aed0f9e0ea87f90d250f8ebab8a7087c301b458043dfaf965f3a1edc3870396151432587a10f8e4f2a1e9c7ed1cc10f46a6181291a810f3603f8044879710ac21487b4879325a4abc43c78de241021e2d065251a43ec5929244878728ac8349053092a49521dfc48d21dd0af69b382bc87771d0c3a78a82876b5a6c3f986f30fb217c42da41ad835a11ca1d9d64310590eae3a99820873f1fac7cf8f83049a3ec21c7c02928350886aaf8220802f3abc00b4379985a5622129d75304a6093412c8fa886c7019c035895a86bf57bc1cc8397063e0c8418c835f10fa11441a58a611826196a1afc27f111228421a4c015201a01fc0be8183118a00ac50882810af50ce64b996d905ce0b44854432f9e3e0c4e1878f3522110c3e12d9094861b2e0c59a430b8ea63c543cd967d071e188a184c6ab159d0c0e2089000810f021c3c142e9a73606cc9b395d5135a1e2a15ec0292bc509d63d28274857734947fa42a792fa4fb44c8872905062a9a068c0d11d750a7eaaf812302ed09de37e9649082909ce7e297a284a309448f685c10d662622128c6031065093e15f85ef106509064c89058800b0b2c00282e4837743e41289188834f0bb41778414832f3bf43d48969077d05e6749845682df29b40ac8dd2806f00dc0b7819682ef05dc0bc8421205105e60bb8179084e40da0bcc17702f210a47ba41799fde0aec0bb8179081e40b20bccfef0d66409c12f80150b9a01d431481bb02f25cfc15a8385034d05e60bb83ed02f240c20ddcfef082a0b94385417784ee40ac12781bb02ee3dd41208fef19ae064c5008215135a400cc08826c849f0aec7f741bb84ee40ac0bb8f75049e40a412081bb0d1e1ab43599037206a0fbc32882730c52501481642779fde093c814903302ee3dd412082770d1e1ab43599037206a0f8463188a526260a7c329427782ee3dd4120824f20523fbc1f1973f0446085481a90030bde1764172424f9fde0aec35985db054d09067f7825d049e40da11bd31b04ee08da0bbc42b02ee3fbc12083bd0577088c81a4177884a40a47f78041206640dc20a81771156217440b90268483090481a8fef2062109481483ed0d66188c81990292062122c81b82bb0bb21054c5097a121dd0aee35982a78bde1392120d033084a40a4818848b206e17341f583b5114a4c4c1208413205a24a481342419fde090481b429f8f2e409a13ac7a90aed093e1278087202509c60ea949a8483096c813422182461052099c6dd08290346068813316e9015600a82211d4601543414221802a1aa46ed412f825e58ea102c56701521eda100c7a70f5615da02ac47d0cb2198c2d680551d4107ce238961923c106ae9b3850b032b1ffc5244087832a07cc35681e90c6e06ac13382a304fe0a0c9b387f90402578c3358cd10aee3bf43ba82af140a1a3404342018d5a175c2f58411106107ce13381ab0d5a18dc3d182a304fe41f20cac267094d04ce084810d17690346084810b1871017623795c1159a006c0999737065d016e01d85cd10b6215c41188a926260c2449b854719410166b4e883a803f01641a6801e80b30a7402d401f81a21094214829d0d66007c3528a270eae241c02c82990696082c2d0805c80b3289c02c86ad0532081200fc29d003e016e0f98354803f0344212842908920a7435986a50d5a115400f834d072e016c0ca8d271d56436c01282ef0c2d))))) (q (q (q (ReplayFast.packedGroup 6 0x8601086ad02d600a400a8669054602141cc8397050a0a1c07b842b08ae2a2c21184110f1603f44e285ff0e460c7c1a5844b03ce070c72a8a7d2836094c1ef8c5d145e0e041f782311f59008633480290d5a0e5c1cc82a301ee109c208845725ba033c3c1868b0c6e008407c81e3054d03e601486ad07320a8c00a95ed222a12e4bc0834b144206ea010c0290d5a10ac21382a30846115c3c18a850c6e1a2c067841125ba0e5c1cc80f702d600540b082b3032e1b446d181bb08ea2b4401089910b5a1a1c46780f9184236b40028da11e8234220f3c27514ed078e3a595a50a1105ae3548fdf0052575431189ad19d21f743bd82cf02d6115a0ddc66b032e079c1568ad107d506ae03281e283171e2413b411785d2197400a86710546045c0d58766822f1e940f4410fb0ee081425a8397069619c4151802d0ace115c21584110cba535473240ff97be01b40358af881c31134b2140d3abde4ad4a118e2525f902661ab878a80df0de411040078ffe15aa001c8350006127401f86e7000e01dc08780e3090e124c25f806f01a646ac04c8f6f235e088c8564099a236087404c91ae81a7217401f88350dce12fc0018493090e043c0718007093a01dc03786c72cfa481428e80d301c203fcaa9830b22aa5c9c621825b022d03fe3ab83f681c320d4001803f021e038c24e86e7000e01dcab0885d09261b1c25f848700de4814b3e851d01a603843ab874f0b4e4c241438cb881c31b1c902967d0a3a034c2aa850a81a742bc08b8223043e085412591b504a244742ec85f50eaa4cdc9eb86ff042e190a037d1b3235a1b1cab0967d096642c411182152372447c1d585d90ea64efc3bc8a9e800f00fc41a810f01c6000c25f8103000e01bc070818b03762b6407f86c92ac259f4259877901a62b943a985d9153e4efa0ddc6c907562b9417c8c8a8317038403780070d9220d425f818b0756422a0c5c0e1000e20d425f818b0bb2422a0c5c835000e01bc0818003097e038450d80ff1136265c1a88789071a44d207fc3b1273a087c28a40e180de001c364803f106a043c07180e12ac259f4259851d01fe123c1d585d9153d03fe41a84bf007e043c071800700de038407f818b2cfa0024412855b063206ec68786c92cfa3cac2aa8b8506fe2dcc1be8a0128ae0a4414e829b16da2e046f28ae883771b2415b8f2b16dd062e41a803f021e038c003806f01c203fcab0889b0316586417c8c8b2e4e57c43c48351071903feb3e851d136a21940dd827f28b2082c2d3830881c301bc00386c903d600fc41a810f01c6000c243885d020603844da96bb059206ec120811701fe092c3e987d90fbe32e428d82c71a1e085c12d8152858f1f643ef851b091e0eac49e823f061e2b4a120d0bd044a43dc2478299272906ee0c5907c81c31b24070818b0376045c05382f92af60866b93825b22a906ee843821d21ed062e24785d914360d52070c6c9064a0c6407f90bd044a038487b40ff8446087c8f380e1891e0eac3d388ec80df001c01f8835021e038c0018487092601bc879821f042a094456c914680df001c01f8835021e038c0048003092612fc42e8825020603fc070967d2ac21474364806e81ff124c081842901c30ec450f821f042a09448a580d385f203fa037c0d300de270c38b955281a7045ca2b8f8880df270c5e385dd0f5a19944d7400790ba20d400184e5007e043c0048487093a12fc41283b1000e045c52c90f9265211c4b6890f1096212cc286851d123201bc8638219044a424488585f511da5c7c26b910c80df11c4258806f20be3e5a037c0ff063226c410b826504ce136c886400790ba20d400184e5007e043c0718007090e127440d81030762092c0708a5921f21b4c23896d1080212c4259851d0a3e246403780d30376062c86341bb84320894848910b11da17d4151871f050e12ac1cd857681c3217441a800309ca00fc08780e3000e121c24e881b02060ec40dd80e1043e47a2070c49d049607ac01f810307621b4c23896d1096212cc10f8a3b09be1474896822300de47ec06988ed0546038413f89e123f90386070934e837709042878e210bea0c649ca827f0ebe4f5c0dd92868483092c3698471080212cc0c5c18b07320e5c1a382411361062e23884b30da65b4412582c71c1a0e641cb895f23c62dbc3b2818a89cb124c24e810307620ebc88081170496129c10a914f01fe0c6410b8a9689b75b4428683b128ae29147f193291faa135e61b83fe897f126400144bd872e2a2a25dc41308890c5e0ea8316896b199c102417b8a8a05ea24bc06700522d32247c5d9189216a45c9437f96fe2f641bf8c18891b1cec9e292e2890b18fc4e8447f9df22b2223ec7ff2f8905760e1882d02b911de2e7929888eb005452b43d787aa0f5c2d697ea88d717cc9eb43dd843e330a1d9c0f329910d262ac812e864f2e6c193802916390c9e0348cb0862f4e34025949a8513307c7cb41ad98aa2d046548d5b08d635246138d5e83070ecc0d64181952a21fa097d367020f07540ac89850096063a080c94d0f8a04ba070c32712e9032e9cc84710201028637e807680970384058804b008610ac06581891002041c050817d1c3206740c08a1105124532025c1890196060c0be8107016235d4209842b0086386402184570302284496e804b0691041e06580a10312) (q (ReplayFast.packedGroup 6 0xa400e90d5007e25cc0df8040807f012c806401da2e610a401f897321aa487c1d88d1b238e0084907801d2e4e323c20d96b304660ba443b403fa43e45cc68d91c7004248949078ee1007e126449b88a1114a22b498995472a72144c28889b325aa01e42e686292ade508411c89050cee1e3c06092c301ba249c48e88c9268e223ca1b827d29fe1af402843a9a94a115a1cdc40f241d0e360a0897286ff211496143799d5e520a159c99d076d06fe68797270042489419789b302b709fc4b682b28083040c21292070852487c24c8d611dea5c9c13f82ac803b48949078629243e00a41d89227141a1e4486a8041003a056c3479173121e5c9a0adc15b126d06d626981bf09b206d219cc2fd00dd085e40b821710b216744ab4293826227340e142779692019c5f34261ab5e0fbc9bb420d867221840bb82ed05ae429a0a9c3012c220bfa094c5d308ed037e21487be80bf11541cc829d0532017c06f86170a1e0ab416f40df804238843518f330a1e096c22781530911017e21c897280bb09840d1913d04460de402f805d01be4e5413f8a9681bf5cf402ec3af01360e6406f832124de0dfc143889d00ba147c1cb899c81bf0e641d793952f6e0a1c00d837f2b4a29d202fc3990bfe1c7cc08820d00be283c95a934d2bde0ebc04d857702525cf413b802107860f7c06f82932ece3dfa1bfc3af01361b2c2bb851d0ac90de673a89f72a0d098610a8260842f096c3c9821684c309840d1821d06f2417c8714379834608740fc837920be0a221bcc1a3043a127482f8ffa84c34fdc0bb41a384c2068c86f41f3860e07ca1b9cdbd0b090cb60688972864b142c264431d8a16241a187c6131dad0a8e3b894b311fa4d042a2941304ae341a0f1cbcb1b62138a07ec02901fa140c28584b9061e0c74151845703aa304c21f8441087639940f18730863b0c3c82f8c8f009603f428587ff0d4a0a643e78c132f5a28644ca845f161a185a187c0fd0613098c285415580920bec37e40fd86122014185858928ba0c3caf693670042075c0e1815500520c7407e8485095d0c760108713095d03f69b3880501fa15da187c589005a16b42f6951526de38740ac843b0e050c26184830b80964d9a184c58925410ba6286950c859f176c9e642b380fe0aca164c49b18e50ace13287651f7a0e642bb42ad86320e5c1cc8fbe819705c4065426193ee3fcc24a90e6832f3bf42ee854882f30f742d740bf802a02fc0cb83028267042c099417582f205d41208307048205d40bc826105ca0f7a0bcc029069a0d2c3af8175048205e415691e1075e03fa156c029069a1d7c0ba824102f203fc1ef8277a90e26f432f89f700ee0bc480f4249806607da0bac24102f21ffc0ba875f06960d3409189952a9e012c0ea84092f6e1acc01480ff063a3a0402982ad052201841249827275611fc13b83de855b1acc3af802110fa033c34587830fba5354094847b2e0e11fc12d847f0c2e09de7838f6b08f2275a0bac24104c6048c18080f304c21acc07f936702f21ffc02982771286129c544884902ea0b241da8fa5085e15a213bc6b31d020984131824102465bcc021830101e61ffc1ce81b30f5e22bc3a382b3055a21f413b82cf30ce13ba167d7b720b20a3a156c2b312ea1acc02982630482048cb798043060203cc3ff839d03621ebc9b38015052250a409082c91cfa0d9415685d704d90ace9b384cf0d66098422b82630482048cb7980430ffe0e740d881c50f5e05e430186752baa1a2c21e97370862048429982b3059e573c2c08bcd175a2c0447d80b503f65bc2167caff058f01ac5f242b3a6ce01b403382b2857f5d2c1b942b780964a6a159cb492bba2d1a156d7750a063a0484d427784c20ba41f2925882f309dc3af8179084235d4014840d0d66115c43e8ceb25b90a6e1418ff884ef0984120952705ca0c1c1ef4179853a33ac21095270ffe0a6c2ed842508461034231861f04da243413b936702f20e7213bc2411d021d7c1a68d7508ae1114958836505be0f7a129c1930c4d09069bc86b3077a090413b872505364d9c3a6839d0362094c9ca80ff057e0ef42ec861f150e06fe0df84d2854f5a64084810b188109de39283bd094d094e3a087250bb217bc19681b10e9a0e72120c725077a08c614884a68443196c6e089c2842f173c65d41eb960a2d9427a8b6883d3024c44a41e78c5e25ca0f1c485038506ee05b8677267a5092018c0311fe506b6a3787e4806f039c01b4175984205d407a809a82d70d1c1fd4113802a044c3eb4161899e35d2097c17b108103f625b896681f32ffc014806716ad03de13682a281b7594420a40cb988230ec29a8c3e811f12c41eb406f809615e2010c021018e1ab400a806f0cd25e040478ae1098d023e356866919d25e040378029004203e4223841f08560d2c1a681db0ffa03dc3a58a830bbe133c1d48e5501b6023c9d08401019647848248c4b19ee380407f40db9d56148c86d802505de2a6a047c331011e041c18b80da811f048c4c9808e81f300842c480f6811f06b404740f794c60082037c6ad1fbe19b401086ad0cd2298c283880503b63954bc08623005203dc213842b0846111c1a795a502760a8c153806f0546076c31194e501f230a41b69651025e506c6c68aca80df5f34b148a3f184601ba07cceab0a460de2042c3191f7d) (ReplayFast.packedGroup 6 0x408a04ac425011a1acc00f834f0fea112414c86ad012a1684b7f8da908a21dec006831d07b207b463d4095811a007c3fa86ad2dfe2a42046c2990d5a031c05d81ad2a9a1bcc6ce953b08aa1ab432d829d2835012614c87f508aa1ab422884b50162012412096ff035a51bc224987712d2109419c9859075a0234a9d8d9d0442506a046c1d50d5a11541a78a3f001a31ec1af8da70c2d0036228808d0662631c14e808d0d1e00a40068095162e28046578b8f142e284c19f812f19220cac652409580520a5c006808d005202545a38af505460cfc59d832b164d0256006817b00ce2f92006c29d0052023419884a70d5a025457a8b75171e2fac04980bd065654ec5e987b70d660dec006842913f102f653f801f0d660f7204ac08d06620cfc04a832b14fe340c38c86b30d010256046833f068a02546778d39017a34da04ac08d067e0d1414e802907be025465a8cb3017b1acc1d340958052023414e833f07be0d1419884a7099e00346308d6f169a312c0a580930102214a006c80306621ab4a9d8655053201546b48ce3001a317c6378894811b0a7404a808d0052631c1c780bd0a164bf440182990d4a07bc46c908f2da102f6c6388030e221ab42848dad07be02f41c1837501920f4411740c9892e2faa05ec6ad05321acc899835f13850256046834b318d023614e808d0696007c401802928360e7c14c86a5127e2b141b2869e811b02340148be500ce2d1a046c08d011f00a414b408d853a00a41c7808d15ea2d2c0478b27070202f407f408f868e27fa046cd9d071e024c0e5806717d2511c4808829289e0a645d240798a163ce2039c123065901a601682050a150196014827680c7530c02487b680b71ab4223878a80a3008483e404f84b609647e6404d868e29b201ec5570ad2422a01dc99128aa5afc3984037a0c60c1a017c25503b100764218322801b2f941a28d6c8017002c21190d68017002c868800d12e6011cb0893e500120fc421090d90c8a00bc869400d8016434400e90d9092a040c210842521a6064c691800c803b007421090d2803b178444b810300164344299801c805f1edc1df400d8c8a1b543c887b718e5002e00584251f09002e01b8009011600a4211840d0842435c86690d30b8618a4006960f2c22169486c87b70f22002c6af802f0902433c07a898508e5002e1f490cb2a2a433cab184810d7222f4005891b0c161b7a017c7910c5201d46308b4d1abe024c29e8c0112a9003621190d7081a43343148075074a1084869802f011625cc0c98d23007a00ec867881d105e039cab18483012a0444460806900c6279c0064037aa4e022c026842d006d013620683bd21b2435c2e5952712e6176c017808b219a00f41d280750c52433c0268621059e3d942f2907f21060784aeb404d877a4364393875f022a42da01ed0d7219a3e1403a804d07fa0ffc01e84330a1a00249f2801308e611bc01486b3128e4e42026c04d1f0a433403a810321ae00bc46088b9115a22ec434880d1222014407290a908e2129425890cb2a2e00242ed83bd27ca436400785cb009e417c0f9404fa1ae3e147ab85ef212e09b422a8236809b0134027907f0d36432a028d0cd074a203c0f081e520fe42a434d847121961294a8b8329001100f63148075074a170c01783fd07fe10cc286808f2da2432c854804f0bce0794072881507462144252846c807718a403a83a5005e22b4ab183fd07fe433c219850d011e5b4486590a9009e0794b5c40379a46064c4b990d3004242dc09f8b7912e6126421190c8803b434c0c98d2300a225ca004d72721aa077c00e808b1a36471c01092250336002490f8037240e00ec1d0805b007a01949a88d6101ae228445588a5115a2094989840f241e01d4ab783fd2a6e5084403867706fe041202dcd1b238e5c9c00e808b004248940cd90d50012487c01b9207007601cc035806513325cfc45088ab00b62094a9b839a80e75c9c01ec01d0116346c8e38021244a066c01b9207007600f4039920f2b622302039c01d0116346c8e38021244a066c01b92070b9a00f4907807507fa38dc2198fc880b7007406b80d5059643540ef8009006e481c01d83a11a36471c7708167011a0434403897301c605240829327107e069406480e9234500f6004840f243d00260048973006e481c68d91c7007a489c64780410916486201ec037240e007468d91c70042489486a808b03365c9c01e917330220094b9f827f05ba0ab48d14041805203fa01ec00912e600740458d1b238e0084912819b006e481cb9390d5007617341d08073122e016c9139321191e106c90c96b32346122c4cc8e3726ea06ac45040098a66346c8e38021244a007401b920700761734045819f09324d444558835104a066c39591f10012019c0884037803a022c68d91c700424894210921f008225cc0c98d1f006e489c3db8791059100de00e8421243e010468f8973081a022c68d91c70042489401b82cb05f2271c86a819b2346173c0728067007900de68d91c700420074210921f081a483c0208973006e484c68f808b032611843ab921900a305044cd40378116120c197803680830104b089226808300740458d1b238e0084912819b21aa103490786290842487c2e58791283e4b9c16589110c3222b4ab19212803b3f04209801d084a481a00ecd1b238e))) (q (ReplayFast.packedGroup 6 0x142160c6ad00420b044d6876680b702fc4d8805a8583021c38b802104821da215ec01b2f5a0af4010801b0cde198413380870d5a142c16082c3048217bc9c88c7e858700842858d9d10650b061b68407059e17fc2f98050857b006cbd6802113fd02fe010939b03661ab43fc866b084e021c05f8475067a0cb4127c3cf044102fe00d86ad0ce202fc127401b810e006c00387f9057a19c43568302857b0f3c21f832884d706d4419424f80420af2043c0870042140c25340878cde140c0da86ad0042093a02dc0210602001e160805b0042001c330866f04a605d43ff8762800f0ea401086d5017a109c003887300b617741de80212bd2021c091820d188e2b92043c05b04d6001cbbb92ab2b35016e00386ad00b617741dd8a7a80b7008400d839b010e1ab401082c1000e1d6400d839b00b611f4a1142c18036111c285800684631ab4010811680370e7c003858f0b2200841ce400780361ab4311801b0bae1ab402980211d02001a00dc01b00a600843b383a913da20ca00dc0530042006c169405380420e8c2118053004209042ee801b0d5a1ffc53d86fb1dce0a44175820b20f9014e010801b0bba1ab44d798b50482254c0298231120e10fc1e442319b1a01ca029c6ad0752088200dc053074a006c16296bb058216b43568231129e3952118c42715a1006e029801b074a0824010823080a70e84133802120fa0e9435680210c46014c12098a105850ea60109366874b298c1d286ad00420e8433783a90bde278cb0c81b7036206f44ac956d15120cb21d4c3a500421d9c028866f0cc2008406983a794c220ca1d2c5dd04820e94b1f8e6e874b00841d1c671094d0e8601084a6873f1ab4110439b8d5a21f20cbc6ad032d0dfe98281a125750de620889c4851b17fc34d828d0aad016e34580cf00b50d9600590c886bf05dc112906c85570aac9c4418b824609f40c5435786ae08121aec3410c221eec3e58dec80bf0d1c1488208806b296c52f4031806a00cc01840298052017a02dc02900b500fe014803e86b700a41d440bf805202fa1acc02907c107ae01481ea86af00a451b401580520f7a003c015000d02660148015013103de01480f6822f00a408b410f8052043a0c1c02903050d5601489fc868b00a41e643438052590a181c02906050636014818c865b00a43c54329802a112a191c01514290c760148586808b00a402242e9802a2ec216ec0290ef90b3e00a8866819b00a406642c980522a8215fc0291c110abe0148dfa854700a450142a18052523214fc02927590a5e01495d2852700546f4428d802a27a213ec02913e109de00a85be84b300542a84253802a1062122c01506b9090e00a8356847300a41a1423780523c2a119c015055d08be00a82a0844300a422b420580522be2100c029160107d60148b2c83e700a459841ef80522bba015c015005507b60148b1a83d300a457541e180522cea0efc02915e507660148b1e837f00a457b41ad80522c120d5c02916c5067e0148af4833700a459b417b80522c5a0afc029167d05760148b20829700a45a3414980522d6a0a1c029165104fe0148b32826b00a45a5412f80522bb208ac02915fd04460148afa820b00a457840ff80522c0a07ac02915d103ae0148b1081d300a458440e780522d9a072c029165d038e0148afc81c3133c46c8dac81bb31a431d8ac281af4a9c4a940d5abde327a05ed07d048244b415f40958c72111c205408d82ea4de203cc3a127262662026c3970099017e01080f7004709fc4b68347072e0e6472494590525006614c802304820a7402f987700921ab422a84a700321bcc32687430d02048c3f282010486094c5698a012abe25cc30b8377067e2e3200cc29d00be129c01193672a760a7402f84a705324d9cc3b802300921fd435694830a0a02f44138ad315ae0914121961900321dec0a1405f853a1ab414c804920122b4c02f80bb035a090a02fc023053240241cb805f111a0124356856100f1017e356804915a6017c3fa837927da090c545815e80bf19fc055828d02d2057a011c6b3011a017c18380d500be1ab434197a52b2a0a6414e87b1158a1fd41ac808d060a1b340248455072e0d1c0b5802315a64f8c5db9643089a56e404a40d58d5a035402fc29d05321ab4aca80490f622b1402f987700aa2b4c05ecb9d053d017e02f86ad0f6e035c2c4808d0a16304c50482de80bf1ab406b87b72a6a0374356959505320a743d88ac50eea1edc06b85892cf21fd432a80bd011a012422a84b5089203844bc805f10fe32546858b2b19e234240f48c3a81c30e5c14e829908aa00543568013003604d4b21815d15a6017c64a40dd8d5a1edca9480d7817a023414e82990d5a565400a969f0f621dd43bb835b094e0e5c1a781ef03ea1ab43d8877708aa00543ba835b158a59e402487f515a6325400282df13b625bc07095b8817b1ab4665408d8d5a023405e80d58f6e1a0c2c497a50a1502f604686ad00d2048a046c29d05321ab4aca80490fea1a9405e81231b0626540168683220e1d8404640bd853a0a64356959500921fd4c1f87b70f62129c5628397068e2b4c22887bd012a05fc536914c812b272c8a6408d853a0a6435684a7069e2b4c0f780ea809310a435687b7012a023402482990d5a11546d4877b003e11441aa829d2ba6382425382092be2) (q (ReplayFast.packedGroup 6 0x7ae006835a83b3003418740f9801a03e207bc00d01ed071e0068326838b003462e41b5801a29720cec00d07c5060e0068a6883030034110416b801a08020a2c00d17b5050e0068c08827f00345e64131801a2e02073c00d01cd04ae0068c10823f003460e4117801a21f2085c14107e22dd2080c5570ad20f1207dcdad0a1237dc00a407785aa01da00fca610a161ee200cc10b22a9003614e838f001a114400c850b02010066006819c80231b64437400d803e1ab4006834b02ea0a74069838e801b1acc14e82630ff60a6483e81870032114400f86ad001a50fc00780112b4e1084108814515c9003600f907d04261ab41c780fb042200341994113802e2ff2086d61107e9042e3c981099f2e088c1444087819201b40434101803e3d1207dc01f0d5a2aaa062caa302d5007e359801e809301b403580fe806b00d4147401f853a0a64228801f01f60314356838f009257bc098896d1c0a056c32d40498852114400f80490d5a0404c3d81eb00d60322080d14d01f7007c228850a81db26fc86d40e59c9a098206fc2230011031600f8451053a0312065c3f1138503060278f86815f104c06f40a980aa142a052c7e70c2202943e587c712661cda052c7e70d32248448f893512560aaa04ec22322850266110840d25b9024e035835880ab005c049809900aa045c0ba8a0a81330d34049c175002e08c44c78a09021e048c029c2df0029005e1208093002e1bcc0298961002e1bcc0498053017658fca908d75051a006437586f101321d14174809d1bee06d41279638813b1bcc00a40998126005c6ba8dbf04d5024e14680170de21bcc05487430eae027413a8d3d1d6602649b381b10366024c66e84452f4e566c2068c9f23c2083405280251462032c13040a5851a02743ab87431a7a4d9c3788eb301263374bd38c9f0de609d400b80990362566c8f0820d0152034467e8c392d5a0d7a049c75726ce024a04ec7db002e07b2049c0190441005e37586f10f4e005c08f8113144e169c7e840178f4e024c12287d70842005c2d386f301525acc03940938ac2088200bc0af0182005c37980a90246024c020810b0dd61bc404e82430de60cfc0bb875706960e5c0528df6818302bc00b86eb0de2024c08f809d048619d429980410de602a436a878901ca09f407a812f037e08041bb80c10ac2045416485810fe25bb447d82f5268e230ca2f84c5086d03962b080170dd61bc4049811f013a14cc05480e516fe2e045b681d11f8a1602072c0170dd61bc4049811f013a090c0728bf3174e09cc5fa40e5839202bc1bb8041021a1bac3788093023e005c37980a90246027433a87ad0a661b543c480b701ca2eb460a81750b0223fc47d88d5268e230c251945f280210dc262821d20e5039605b80af0082043437586f10126005c37980a90246027433a853301da2eac3f892bb2ba2022c07240ed808252fc16340e5843a08940bb8757069651647cc40af8dd61bc4049811f013a010437980a9015e2dbc0f78bbf17421584a5f8bbc815f02bc37980a9063902be00b86f30dd61bc4049811f013a090c33a87df0a66010436a8109038e019c09f814303b20e54060856103e616043f888ff11f6231c46d88d511ca0f0425084590ab60394b4a8101025613340fa40178ac2005a052c0fb058a532c1a18e8a802f024c26786eb0de2027408f81b510fa1bcc375817501261bc404e87df203a047c12187f3072e03b400b8181015e02942ad8183052506063d6826c81db1bac3ef85f70ab658e2049c7a700821bcc05487f30aee289c2d3871726ce048c049825102ee03b4086821a8127156c3d38a27273607143f986f30152048c00c93670de215dc12987170b4e24fc3d6853300825e1c105823d01da0ae40498d17054e5b7468940938302024c0a6845b177207d468a81092041024e5dd80e51a32042404987f106fd06061bd824b024649f482e8255078e09f4b168109230a37945d9823f03010ae661a8c3d187e31042568580847b0b8c17083811fee086e79184d109d22dea105c6f30152048c3f987a7144e4d9c2bb87170e2a1f5c2d3893f0dd61bc410d82e305c20b347fb879f047a0a441058ea684375e1c37980a90246006402082b90522082c076821b063a0a9c13e8a95297e58b210dd0670436402a15cc1231932557c3cf96dd192d0a3637980a9024509de3f784688017002c7784131836204c2133c02d3085083e01689ba83db053c9b24063805a018a0cbc2650ec906563569780829f0ea400d413988ce00b6016801a81a7092c55640bf829e15da04cc7f30eb5021e03581ac80b7249c3dd40519f8a4ff200dc01b02ea014200dc05b0036092c05f81970042021c23e80508037006c028c50b00b5006e069801b00a219bc02d82bd017e021c3568021084e10441108ae506f20a3409d82b9013206cc21a40d380b602fc01080d3032e0652069c2bd1402034c0e581c903d9034e05f82bd028a1ab4193864501a632a46578cb3196a1b5c1b940d380b602fc0cb82bd028a133c356864501a632f45168ccd199e1b5c213929481a70c9c30996f480b7021c35680d302760e8413386610cde04e4120805b135a0b3a09cc08701a604ec09c81bd0d5a014410785ff0bf20cb2069c08701a65f1c265871b04ee0e82069c0210582129c01086610cde034a160c2c108d6) (ReplayFast.packedGroup 6 0x95c7674059805604540b5800101ea0f6c0d687f1004e038ca3a88fd268214e40a682c926da005402a80ff09ce23fc49a801b2b2a0cac36a810506761e62015c0c7035a07d40b587e9000203d41c3802701c614fca588949124601cc76780fe804f000407a816b005607a401380c7035a07d41c38447037e19dc03980ff1bc2247c49589a30409009e013800101ea045401581e902d60f6c0d6402b852204bc015811500b200540b5807301fe60a41e9811d0209016601381ad00560454148812f000203d41c2816b00e603fc1e986110db20d044908095126a14cc0b0873a805705ac01381ad052204bc00080f5296624044918fdb033d009e3bc855b03d9000601581150002005402c81ad021e03fc013820480b301644938903005605ac08a87f100c615fc2a0820480c700ac11b811480b31e240cf816b00b207a40fa977080b3067c0158115005b05ac1488fdb025d00ae03980c70002081400a81ad01fe1b64015816b033e13ac3078fa703d24d9c148833121ea04ba015c0c7035a1dbc1a480e2800300ac0d6816b2f5a03fc3f6802d130e0a44071812f040a1dbc29d86110cf201642b1982926ce35d40828331099e000202cc16b022a139c02c402d805607a40fa81ad2f5a03fc0b58611005a4d9c08a80ff02d6081427385412de900b60f4802b035a5eb407f8021005a012c17e820b040900b601097ad01fe00ac0f481f5035a00b40f781df06fa0284914402daf5a03fc1a381050e1a0cc40b5802b03d207d436a8334805707541338567005a0f9c10798770ff21bdc17e806328de61140c9979b0466045c06e80a3040e00aa050c6d70409009e36d872709ce06640528107004e116423880a1020602cc0a197a311fe24d40b940b38db60294083802708b21c9c0cc8471014202ca081c0b30221028616582d1025a0282013c10709ce1fbc098802703a2047cbd18583256e14d40954027814a044409881070e4e15f428281990206139c3f786db05960d04a6c893b11ba135407182130dfa1574013413191fe24d409880a50db6050c1a0862c8263041c052819909ce15f436d872703e2141408182cb30ee1bf45478421004d041e05281070db60a8c5bd83412a65029608384e70afa1b6c3938139026603d409897a311fe24d405281cb16e104ce393857d0332040c0998139027e1c1419281b7036233b209fc12d09ce1fbc36d87391276240c10985350afd04e6099813f0272018c2af94c2827304cc09f8459027205440e881a10256051429a965f11ce4b8a0a8c4e70fde077c07181510a6a1dcca4c8518834304b427387ef0db6074439a97a30562183430288ff11f6240446a893511ca248c39c82130f8a1f2c38385350a32145c34b849f2cbe068431489ab00f24aea09fc133020e139c36d82cb01ea04c4bd188ff126a02945b8813f265a4c240f8c33102e7184439d413f8afa006c05d95950ab605ca099c10709ce1b6c110811f11fa2404495892302662e1409881f114020a441398b6c82671c9c36d857d09ce066416586fd027e088408f88ff126a0294099813b0e46040c28584cb030210ec112855d2da226f2112c103059629cc4de42218332040c08384e7035a03d471781df03df09c4214898c827f1c9c27387ef0afa1b6c0e58133066e1e6449d8903023e06b42a0857e823f139c0e897a31106047a099c4e7020a04fc5e8854110d604ca0ccc2cb0db61c9c0f786fd082a048c2be801b09ce08940b581ad0332141408892930c9607a44c380e32b8a562a0ccc1ef044a06b411082cb0db61c9c37e84150246139c3f78231020a08e4134870d0f323d340ef89310332221418a82a5069e035a118c57d0afe23fc46a84a108b2072a112c6db09ce08840e892e311fe24d40528231027e235425084590e4e15f40e5823103a2088436d8225028504ce5c58273026508c6110823103a24b8c47f8901124624d41ae42318db6139c11081d125c623fc46a84a108b224d4052872703de15f45e881cb181a08961a0827684431b6c0f784e70a8206b45b5811e83df041c27386db03de14d4109813116d603d2109c13901c62dac09541ef8e4e0b2c36d84e7020e1fbc2bf890111fe23542508459126a0294491857d03de04b439c94d90f96621c39381cb0f76050a0f7c45902462dc40e5850516f6419422d855b16f9072e28592fc820f1c9c0ce810682670a445d141078db6139c2a181cb06821232052c3370f31025636c80a4812302c40ea94ad31623eac02382910e3a09b2043c1d519d901ce9b38053818e0d341a5804100e635d464584ff0e96021c65f8053020e048a043c447018e35d4645802103b6201404380910616265404a81eb008e3eaa048c1db17da0eb421289711325021e06380150246021c099943501ea01ac5ba4073818e15541a6880500e607bc22380910e2e084c0ba8e9884271c5cbcc80c713721c04363832283df13fca9a4073818e158c1a68589084207bc039808d120d07be1a6817503de084a047c015070a023a10dd2ad09522862109c0150423023c1c280c884171b5c437414990c6266207cc0f91af6367ca21814884032e14325813083eb06b4325816a83e70324325806483df1084483409187aa2574c1880911cd1052e1258116812701940a5936319bd003600680928133003404c4029801a00a2032c00d00c9)))) (q (q (ReplayFast.packedGroup 6 0xa0c01587270006092c1cc8397004e016c06e824702d21f640228347281a554406380fa808b092c1cc896900561c9c001834f017e1374022809500a607ca024c00320f9010e1fc818080570124021802b009e10940a7824b02ea00d4013807118d202ac041883d00b5013e0158049029e2b4c043804f02ea000c1258062810f010c0a7804900562b4c0ba832f07de000c12580a100c701cc3ff8063073a04340d8811700f600b4090828308ba169a031c7ff00e6092c1a5834d0eae1d2c08b829b002a026416f80fd0245013e0a780490086018c043804e80c7053c024804300c6097c0ba960880c7053c024804300c6021e1f78175065d00ae021814f015a02bc01589c307da013c031825f21c900ae02480ad015e02cc12580730ffe00ac01a81d512a601042148117010e063c870809a8167015412580b3002a0d3425340b384960e0c1ba838100563142057c4250086053c065808d065d02b6021814f015a1094065808d001102b6021808d2d65021e0018086814b0c0416980148143053c1b28fbb04ba4822024c0490087010c06380a081470b9c4b9404380860154050c1f3012b053c001808d22a9021e3c181808087357404380431ada04d4032814f27fa24044919379012a0cbc34a800904b610a488140958c06053c00191552e4e422c12f84291f39021e6b6813500ca053c00181f301921504448860322a9010e6b685350a8635a462f8779270a0602001c0030086053c569407d850a3b2a031c0c11f75010e125827f022d000e21280630482092c03e802107320e5c08b815b0672009c143828503ce25a4043807100860d34001865b028206745e989b309e5000e03e824b00860b2c0318241084a056c01080710672079c0a380272c9a2494455800300a7031ca9d4003819207ccb80838706fa000c03381e0808701f40218095138a0d3c0298180812b092c031807d072e045c14282870696080c18f832112d6070c04a80ad04b102561258027057e059469e86fc810f0be47e7407d8496009c54e806304824d9c00d8c79157d01ee17f820d002901c60a383ef136600248ca824d2c11018e1258117006a009c143828500b700b41cc8397000b001406280148087092c4cf841308222b4a01ec403030100d601a806f002a15e41319877007a03cc37e82d2807b37fc01acac10096098c08d811702fa0c2c02581d50086049c0e184a70a0a028c117402780560094560804303aa012c13180d706160624282811701e64b5c554812700fe08bc4404025822e00942148270804b0234013802b052e009401a80af085210ac223803d198e422c5728c13256900f601e83b71a2100f62ab9104806b00ac012829707b25f340138195272e41f41cb8399146600d483d838e806b018c1b489fa804b00ac0138425011600d4012804503e60324032803d06aa0e1c6298465039a2dd201ec18100e64d9c9bc80212e0100960458027038e28040128cb502f6329c0e48677297a02dc65780d900e620ac02d8cb2804b00ac212803d20be369c0128a31002a05c4214834701c9011601e802120be03b201ed367030100d634580cf097500ae015815700fa129c0d781b7055e058c01a83692eca00f41a680150e26289c16f403d8056058c0ab80352eca01f425381af036e0abcb6d81b9007a0b2c6fb834f07321c4c55c8dac807b00540158157094e058c01a9765035e06dc15783050e4a011401396db007901160158157006a0a5c1db4035804e00ac0ab84a7035e06dc15796db02c606e40a78045022e00d43ed8367051e01c402c84bb256a0cac00a80051bee1c9477a842900f613dc882407b802a071c5008cc705b60e143088cd280e35b6c1a592b50976060201ac02b008a045c0dc8157052e129c01a868b00b35b6c0c040458732129a015c4a700e200ac0138095008a0be437e404580e2018c03d8059036606f415780452db600ac01395bb029e42fc2ab9105010d02562de828106d501c602c8071054238541b5407180b25b6c015802700e20e5c0e1809506560c6c09d8c050029025639282bf136a609c1b582b3007901c60158071002a06a41a38059052e0afc08b8397038604f404a95bb06e21f643ed828f256a58e204ac059057e0a5c0158071002a0d1c1cb81c3027a0e6408b83052db6009c0a7808b068a11740cb829b0986130425d8a8f075e193c2b48557012a427407c409580ce0d5a043c7bd020101c616582df069e0c6c3c040638502045a02cc429062d00ae253834d00de021c253834d00de00541a587ff00e6053c15f8059022e0e5c0cb817503060a0402a839108a6609c77a8df70daa018c01584431de900ae006802b22a9018e500844317322e5ca268b9e80b30d3400a834b0ffe05d41b589b508a500ae10094e3005500b61728307002900ae0008381282e306439e8c0e804f1dec3fc83ca801b00340324001804e038c000816b005607a4102802d035a1fa43b78059022a01cc07f86d703164d9cc1482910662041409783930e1a184433c807080b30a440b5812f0cf2016400080f5033e184caad402d800203d40638055022a03fc3848901124600b40cf4059804e038c00080f50a7214fc08a80c7035900ae102816b005604543f8800101ea009c07194751202248c47d888f07b606b429c814d00aa03fc273805903be1dcc1bd96c306c2) (q (ReplayFast.packedGroup 6 0x234002800d2c22005e1118e44801b0054046800d01bd004e16a9198801b00141778076800b0014364800d002500160068005076602340068015034e037a009c005258a005ca38400d801a1094002400d811a0034001c003071d0036165808d04960a440a7800d05ee0be40148f73025207dc06f805b00223e7442c816d1eed00360a7826d05220034009808d20fa4d9c0168fa1009d00b69b3850a802700142f086c9011a41f4af793670ffe0e740d980132a923b8c1958cb8802706041218444801b0014046817900720a4483e95ef01be4d9c0a7826d04960b2c016812901e607dc42c8899004a00dc0b3838906a2003400983a6804b1ffc0c34019816a02e404b400d83823a142d6953e800b02340028003829e000c10c4005806600640028015072e0e6406f800d004a4ab450c82871899009600a82ed034e01f402d400d800a005406f82ed05de00640308397004200cc1378319007a4554035805b0212018cb87806f0d7e18ac7ce8351029208d2002c01900420cc4019826f05960be417b8061072e0e641a38063006a008c1428287000a00940068d211c42101402e400d8446003200cc061094e006c003801880a7014c031973e80c30a44019403d850224e2019c03d0066008403080f300ce08ec15b80f680cf00f40198061000e0ab41cc801500ce5c9c62681551ccd01ae10a809c80cf58fc10d406180660ab408b824b007a00540308241034e0bcc0318973131620e2030c033055a00f400a972705da016e111900e807b00cc1a6802105960be417b8063022e092c1a382ad26f200d6549824910b2226448d80312e4e4554008810907160d44a958e211a42085c371972919e500ce0198035007a4d9c1318007011a20cc0e98dac807b00b41208018806b045c031808d04960b2c01a401383aa098c9b38117002614144db815900c100d6b9f8052806700f49b38033000e00d495682412c7e016c4194035807a00cc0039367029e00d403381752ae2568c425936b2b2a4c9c0f19429225602f43c982ba80cf00d400393670ece016e99380a72bde29841044033807a0b2c17d808d022e092c0a78a93006607dc42d88a900c6318c029403d805a090401e8019802a00640bb82ed1a1d00f601e8116809f36b4419403d805a092c120801b80a60b2c0a7964d0492216c454806318c5006617080a2801b49440278fca8003006401d800d000214cc33c857d00364d74aee88fb268e087403540018afa006c218800d000201c400c8067007a23ec9ae80f70036552405d831700b606341a6834b1e9100f601d800d0cf215f400d803d268e01ae03f8278807b0004033800d000200ec0fd822d007a0d2c0cd403d801a000401d8071045a04d2000c03b001a15f400d8001007a249c48e882b268e625c9b1808b00fd00f6038800100d60a7c006800100761fc4998860328964ff4299857d00365e8c26781130696020c43c882b312e022c035803d081a06045f589c530f500f6006800100761fc4a2593fd0a6615f400d97a3099e044c218803d06c5020e0068001007602d42be801b26c64cbc114811701ee01c4041800d000200ec3f8944b27fa14ccbd184cf0afa006c0448bcf010e02ec08c8dac811301541a58bd1296602c45b8408781621f52041c34d068e2f3a038c071001901fe11480f680e3184401d86790032573c27a94d080c30d1c030402783aa52b4013945c80d30a4401d406181aa6102021d7ad002900ee031803b00ce057201dc063174900d600a89ef000e00b200cc1d1039e0002009c0130b12001c281808d0a16015423e826305f615a4984818120fa100c4e240138b12142c1a6800680230064b93400f8c220a7a003c0070b12001c09180110a0612e461884410301001e0098011001e001c00d80430162048a003c123018e003c003809080270044b0785a10026553c2ba40138022011c0c0844114aa07540914011824600442128619299203c4077959b0ac6075c0c84011801e004c008802100960184218864101122d0a008c01104c64de2008d877000e00d40098015215600441318a7e806b323c131809e8027005400980350482323c16c4035811a3212009c08d0026323c01a4013802600d69b383088027004c01080690192553c07981a5002a010436e81088027003c01a80130076162405280150a0604ec20b8b0c8077062400780a500c205fc0c28c310502158c285959b00763cac367836e806b519409280ef0b12566a008c7b716321e34064400f801e1c9c015838e801f142c01a808d018e076c37e800f0b12004402380c28023031c0038015190a03240388011005501c606380072f9210c422383f3038e3aac0bd870f194e06d40dd400f818e001c40281db006a01fc2bd80712992003c22381eb13f6149c519407f8b122b6a038c1db14a901b60d38f8080c701ac036800080b7039c07581ab019a4d72029c21f1791013e497917a80930e6425e4045829601240158727029e4de430a804f008a0cbc2128070809f00ac02486150e4e4de4004814f009e444c12d81dc809f0124015872726f218542128009029e0c4a024c02b012a07cc063818100061e0c3939379008a031c015872726f2000c0ff4045850200ac3938049072e01140278506808b053c0228049068e034a027c0030496292c1a74045884a01fc1408049007e) (ReplayFast.packedGroup 5 0x264414584e08013006400480a9000a0b2c00480070192322c16f800b0021006e00181f30706435a004c00300320014165800900aa048c0688d9d1fed002600282cb02460024393802b0696008c064801900ca001400d8649000610a40c08421081e271484297271f3a420403a838505690026064801907320e5c00282cb066201141c7834f00120a4446c80850dfa0042011c0c90032001416580810006023c86940098006011403280c900520024868802303b206d416e85330522014401d402985960c341c286d901d2316c7ec8c568047000c00490d303b215140e2401980e600141658123018e0b2c06880188037000c88490ff21ae3ff41c2810a80331bf406d401785960b7c00580032e4e01b4084821d05e23fa2006c0032e4e3bd462182d70019002e1568285050e0122002c015000a0d340318045071e002ca94829530f60322005c34d00c60194148803b0cf20d1c19881f9256a00a402f94590016015c42f84bb268e50044a0815e801b08747f4400b800601940078226800b0014022838e800b000c00a800505ee0bf4005803f004645348aa8f9d1886004408486bb001a42041a680630192031c3418dad0dd2011c5354013800618240fe908c801b1244115400b8006005400282fd05ee002c8aa97272e1e310c01781088017001400a826d00961ebc02f400584960054002826500464554148834d068e018c00580031f3a5c9c84089991156209444d800d210a55241a8838900ca04dc5638d88801b000c7ce97271ee654dc09b821d1b11002e8a68ab11b390016001824b002a09b400682f9000a59340ee803100160a441a3801321024554b878c43077218ac450931725aa61ec1a9841d2109004eb6d820928b257bc0c080570975002e001836521a2002c4b990a9071a4dc2006c003000a068c0204005884a09b2001c14f000a0234001400584960014006807b014a0904b08801b000a004c00a400d802e0d34125800d002e0b2c9bc80632e7e0a441a3842500d60134af79459037212ec02c834707320e5c5718506802f00340588265002a006402a817501be018c6c68f95002d0066006801501624de40918016801b092c002800d00320b2c05281530482014a00cc00d000a005405282410027343c111821f00250036006834d04da0034031824b0522023401182cb00ca08a401d86791f3a455401c932110b6208c00c827b268e247403283d3053d00360468063005a003400a826d04520a441988005007601cc34f80011a52024c06f8be503f621d416a8310805b0a4400a9379002e001c002834f01be236416a9379000a088c6b291b4802f001400b400d802a))) (q (ReplayFast.packedGroup 3 0xe74a6e800b0366001400382431452155c2b48ae4800300840468000801709bc0124009859629fa003c6ed0029001637a80148007000c861400180c60024000804507ce0e3a000c0050192006c1c780090192001c1a58399072e0a440b780110eae000c0648065000a0024003839707320d2c148816f22aa191c324803b00260044039800b0096086cb088f9d188642040f2807900020aa4694400b85960034a558eca800f001400480c9003600642b1800505960e3c148800b000e322c00b400b800a0b2c1a786fd0022002c0708f528033001400480c90036009c1cc8397000a0b2c1c7834f016209b4c3d81912556) (q (ReplayFast.packedGroup 1 0x1540ba8d0f00c60842002c001000a4de4031907d000600749b3806929ba007a001c06526f2003c001400580020154021936700d205d43ff907d0302) (ReplayFast.packedGroup 0 0x1141c78001000a001c03180090005001e002800104c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37402 : (runProg 6 (evenMask 217) (s37402,get4 s37402 0) p37402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3298 127),Z7055,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z4186,(R Z7691 u94 94),(R u20 Z926 20)⟩,⟨Z1897,(R (R Z5040 u76 76) u106 106),Z1897,Z1897⟩,⟨Z2645,Z6112,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3561,(R Z7178 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z4488 u106 106),Z7837,(R u88 Z1158 88)⟩,⟨Z2142,Z5189,Z2142,Z2142⟩,⟨(R u127 Z2837 127),Z6292,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3761,(R Z7286 u82 82),Z455⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4748 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5549 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3016 u106 106),Z6560,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z706,(R Z4022 u106 106),Z7460,Z706⟩,⟨Z1517,(R Z4918 u76 76),Z1517,Z1517⟩,⟨(R Z2476 u40 40),Z5828,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3164 127),(R Z6904 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7102,(R u65 Z28 65)⟩,⟨(R u20 Z985 20),Z4290,(R Z7728 u94 94),(R u20 Z985 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5074,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6152,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z281,Z3632,(R Z7198 u82 82),Z281⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4572 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2159,Z5340,Z2159,Z2159⟩,⟨(R u104 Z2891 104),Z6432,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3828,Z7329,(R (R Z507 u76 76) u106 106)⟩,⟨Z1376,(R Z4803 u100 100),Z1376,Z1376⟩,⟨Z2338,Z5584,Z2338,Z2338⟩,⟨(R u127 Z3062 127),Z6611,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4064 u76 76),(R Z7584 u94 94),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4952 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z5850 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3202,(R Z6935 u94 94),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R Z7124 u94 94),(R u1 Z45 1)⟩,⟨Z1070,Z4358,Z7757,Z1070⟩,⟨(R u104 Z2010 104),Z5111,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3670,(R Z7234 u82 82),(R u15 Z320 15)⟩,⟨Z1282,(R Z4658 u106 106),Z1282,Z1282⟩,⟨Z2231,(R Z5402 u106 106),Z2231,Z2231⟩,⟨(R u49 Z2932 49),Z6487,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u4 Z580 4),Z3868,Z7358,(R u4 Z580 4)⟩,⟨(R u20 Z1409 20),(R (R Z4861 u100 100) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2360,(R Z5692 u106 106),Z2360,Z2360⟩,⟨Z3099,Z6668,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z755 79),(R Z4100 u76 76),Z7632,(R u79 Z755 79)⟩,⟨Z1765,(R Z4977 u76 76),Z1765,Z1765⟩,⟨Z2541,Z5942,Z2541,Z2541⟩,⟨(R u63 Z3235 63),(R Z6989 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3515,Z7160,(R Z139 u68 68)⟩,⟨(R Z1098 u24 24),(R Z4444 u106 106),Z7790,(R Z1098 u24 24)⟩,⟨Z2105,(R Z5156 u100 100),Z2105,Z2105⟩,⟨(R u102 Z2789 102),(R Z6228 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3726,(R Z7253 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1299,Z4720,Z1299,Z1299⟩,⟨Z2251,(R Z5470 u100 100),Z2251,Z2251⟩,⟨Z2987,(R Z6521 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z659 79),(R Z3974 u76 76),Z7429,(R u79 Z659 79)⟩,⟨Z1471,Z4898,Z1471,Z1471⟩,⟨(R u102 Z2388 102),(R Z5774 u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3118,Z6697,Z3118,Z3118⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4140,Z7662,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,(R (R Z5015 u76 76) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2575 113),Z6072,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3258 127),Z7032,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7062,(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z4258,(R Z7695 u94 94),(R Z964 u84 84)⟩,⟨Z1911,(R Z5044 u76 76),Z1911,Z1911⟩,⟨(R u20 Z2654 20),Z6124,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3577,(R Z7183 u82 82),(R u65 Z239 65)⟩,⟨Z1167,Z4498,Z7843,Z1167⟩,⟨Z2146,Z5313,Z2146,Z2146⟩,⟨(R u127 Z2850 127),Z6319,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z3765,(R Z7290 u82 82),Z472⟩,⟨Z1341,(R Z4758 u100 100),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5567 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3023 63),Z6571,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z715,Z4034,Z7478,Z715⟩,⟨(R Z1521 u32 32),(R Z4938 u76 76),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u104 Z2491 104),(R Z5838 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3177,(R Z6912 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,Z7108,(R u65 Z32 65)⟩,⟨Z1023,Z4306,(R Z7732 u94 94),Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5083,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2706 49),Z6160,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3639,(R (R Z7216 u82 82) u94 94),(R u102 Z288 102)⟩,⟨Z1239,(R Z4584 u100 100),Z1239,Z1239⟩,⟨Z2199,(R (R Z5375 u100 100) u106 106),Z2199,Z2199⟩,⟨(R u88 Z2898 88),Z6455,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3832,Z7340,(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1389 u95 95),Z4818,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2342,(R Z5613 u100 100),Z2342,Z2342⟩,⟨Z3073,Z6619,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z737 15),(R Z4072 u76 76),Z7611,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4959 u76 76) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z5856,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z6943,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3458,Z7128,(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,Z4368,Z7761,Z1075⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5126,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2764,(R Z6200 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z341 79),Z3686,(R (R Z7238 u82 82) u94 94),(R u79 Z341 79)⟩,⟨Z1287,(R Z4668 u106 106),Z1287,Z1287⟩,⟨Z2238,Z5411,Z2238,Z2238⟩,⟨(R u113 Z2947 113),(R Z6495 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3877,Z7387,(R u15 Z619 15)⟩,⟨Z1424,(R Z4865 u100 100),Z1424,Z1424⟩,⟨(R Z2369 u38 38),(R (R Z5761 u100 100) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3106,Z6676,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z760 15),(R Z4110 u76 76),(R Z7641 u94 94),(R u15 Z760 15)⟩,⟨Z1788,(R Z4985 u76 76),Z1788,Z1788⟩,⟨(R u49 Z2545 49),Z6039,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3239 63),Z6996,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3525,Z7165,(R u4 Z159 4)⟩,⟨Z1112,Z4454,Z7795,Z1112⟩,⟨Z2122,(R Z5172 u106 106),Z2122,Z2122⟩,⟨(R u102 Z2795 102),Z6244,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3737,(R Z7260 u82 82),(R u1 Z420 1)⟩,⟨Z1303,(R Z4733 u76 76),Z1303,Z1303⟩,⟨Z2255,(R Z5514 u106 106),Z2255,Z2255⟩,⟨Z2991,(R Z6532 u94 94),Z2991,Z2991⟩⟩,⟨⟨Z678,Z3986,Z7433,Z678⟩,⟨Z1493,Z4903,Z1493,Z1493⟩,⟨(R Z2397 u106 106),(R Z5781 u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3122,Z6704,Z3122,Z3122⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4150 u100 100),Z7677,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u4 Z1828 4),(R (R Z5019 u76 76) u100 100),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2598 49),Z6084,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R Z7037 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7067,(R u65 Z20 65)⟩,⟨Z969,Z4266,(R Z7718 u94 94),Z969⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5048 u76 76),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u20 Z2665 20),Z6132,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z259,Z3591,(R Z7187 u82 82),Z259⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4510,Z7847,(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2150,(R Z5330 u100 100),Z2150,Z2150⟩,⟨(R Z2880 u40 40),Z6347,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z481,Z3810,(R Z7296 u94 94),Z481⟩,⟨Z1362,Z4766,Z1362,Z1362⟩,⟨Z2303,(R Z5571 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3037 63),Z6584,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4042,Z7484,(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4944 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u104 Z2498 104),(R Z5842 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3194,(R Z6916 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,Z7113,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1037,Z4320,Z7738,Z1037⟩,⟨(R u102 Z1975 102),(R Z5095 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2727 113),(R Z6171 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3645,(R Z7223 u82 82),(R u102 Z293 102)⟩,⟨Z1248,Z4632,Z1248,Z1248⟩,⟨Z2217,(R Z5379 u100 100),Z2217,Z2217⟩,⟨(R u88 Z2903 88),Z6463,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3858,(R Z7345 u94 94),(R u15 Z531 15)⟩,⟨Z1394,Z4822,Z1394,Z1394⟩,⟨Z2347,Z5650,Z2347,Z2347⟩,⟨Z3087,Z6627,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4082 u76 76) u100 100),Z7622,(R u79 Z743 79)⟩,⟨Z1712,(R Z4966 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z5862,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3225 u94 94),(R Z6971 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7134,(R u1 Z100 1)⟩,⟨Z1083,Z4406,Z7766,Z1083⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5137,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2776 u38 38),(R Z6212 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z349,Z3704,(R (R Z7243 u82 82) u94 94),Z349⟩,⟨Z1291,Z4688,Z1291,Z1291⟩,⟨Z2243,Z5415,Z2243,Z2243⟩,⟨(R u113 Z2956 113),(R Z6503 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3881,Z7392,(R u15 Z634 15)⟩,⟨Z1447,Z4878,Z1447,Z1447⟩,⟨(R Z2373 u38 38),(R Z5765 u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3110,Z6684,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z767 15),(R Z4120 u76 76),Z7647,(R u15 Z767 15)⟩,⟨Z1809,(R Z4990 u76 76),Z1809,Z1809⟩,⟨(R u49 Z2549 49),Z6055,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3248 127),Z7006,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z194,Z3536,Z7169,Z194⟩,⟨Z1141,Z4462,Z7811,Z1141⟩,⟨(R Z2133 u106 106),(R Z5176 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u102 Z2799 102),Z6263,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R Z7271 u82 82),(R u65 Z437 65)⟩,⟨Z1307,(R Z4738 u76 76),Z1307,Z1307⟩,⟨Z2259,(R Z5525 u106 106),Z2259,Z2259⟩,⟨Z3002,Z6540,Z3002,Z3002⟩⟩,⟨⟨Z690,Z3994,(R Z7440 u94 94),Z690⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4908 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5786 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3128 63),Z6711,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u20 Z877 20),Z4168,Z7681,(R u20 Z877 20)⟩,⟨(R u4 Z1838 4),(R Z5031 u76 76),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2622 113),Z6092,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z7081,(R u65 Z24 65)⟩,⟨(R u20 (R u4 Z978 4) 20),(R Z4276 u100 100),(R Z7724 u94 94),(R u20 (R u4 Z978 4) 20)⟩,⟨(R u102 Z1957 102),(R Z5053 u76 76),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2684,Z6140,Z2684,Z2684⟩⟩,⟨⟨(R Z271 u38 38),Z3602,(R Z7192 u82 82),(R Z271 u38 38)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4562 u100 100) u106 106),Z7852,(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2154,Z5335,Z2154,Z2154⟩,⟨(R (R Z2884 u24 24) u40 40),Z6412,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z485,Z3817,(R Z7321 u94 94),Z485⟩,⟨Z1369,(R Z4792 u106 106),Z1369,Z1369⟩,⟨Z2318,Z5578,Z2318,Z2318⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4052 u76 76),Z7575,(R u15 Z727 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z4948 u76 76),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2514 49),(R Z5846 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3198,Z6927,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,Z7117,(R u1 Z41 1)⟩,⟨Z1048,(R Z4342 u106 106),Z7745,Z1048⟩,⟨(R Z2002 u40 40),(R Z5105 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6184 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3663,(R Z7228 u82 82),(R u15 Z314 15)⟩,⟨Z1265,Z4648,Z1265,Z1265⟩,⟨Z2224,(R Z5397 u106 106),Z2224,Z2224⟩,⟨(R u49 Z2920 49),Z6479,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3862,(R Z7351 u94 94),(R u79 Z556 79)⟩,⟨(R u20 Z1402 20),Z4836,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2352,(R Z5671 u100 100),Z2352,Z2352⟩,⟨Z3094,Z6660,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4094 u76 76) u106 106),Z7627,(R u79 Z748 79)⟩,⟨(R Z1735 u38 38),(R Z4973 u76 76),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2537 113),Z5868,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3229 u94 94),Z6980,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z7141,(R u65 Z127 65)⟩,⟨Z1093,Z4422,Z7782,Z1093⟩,⟨Z2083,(R Z5152 u100 100),Z2083,Z2083⟩,⟨Z2781,(R Z6220 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3718,(R (R Z7247 u82 82) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1295,Z4700,Z1295,Z1295⟩,⟨Z2247,(R Z5465 u100 100),Z2247,Z2247⟩,⟨Z2978,(R Z6515 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z648 79),Z3886,Z7413,(R u79 Z648 79)⟩,⟨Z1456,(R Z4887 u106 106),Z1456,Z1456⟩,⟨Z2378,(R (R Z5770 u100 100) u106 106),Z2378,Z2378⟩,⟨Z3114,Z6691,Z3114,Z3114⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4132,Z7654,(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1814 u100 100),(R Z4998 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2569 113),Z6063,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),Z7027,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3542,(R Z7173 u82 82),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z4476 u100 100),Z7833,(R Z1151 u24 24)⟩,⟨Z2138,Z5185,Z2138,Z2138⟩,⟨(R u63 Z2815 63),Z6279,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R Z7282 u82 82),(R u65 Z447 65)⟩,⟨Z1318,(R (R Z4744 u76 76) u106 106),Z1318,Z1318⟩,⟨Z2263,(R Z5545 u100 100),Z2263,Z2263⟩,⟨(R Z3012 u106 106),Z6552,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z694,Z4004,Z7444,Z694⟩,⟨Z1507,(R (R Z4914 u76 76) u106 106),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3153 127),Z6896,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z917,Z4176,Z7685,Z917⟩,⟨(R Z1892 u38 38),(R (R Z5036 u76 76) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6103 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7049 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u96 Z3299 96) 127),Z7056,(R u1 Z5 1)⟩,⟨Z960,Z4188,(R Z7692 u94 94),Z960⟩,⟨(R u102 Z1899 102),(R (R Z5041 u76 76) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2647,Z6119,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3563,(R Z7179 u82 82),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z4490,Z7839,(R u88 Z1159 88)⟩,⟨Z2143,Z5190,Z2143,Z2143⟩,⟨(R u127 Z2846 127),Z6311,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3762,(R Z7287 u82 82),Z459⟩,⟨(R Z1338 u82 82),(R Z4749 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5550 u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3017 u106 106),Z6563,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z708,(R Z4024 u106 106),Z7467,Z708⟩,⟨Z1518,(R Z4919 u76 76),Z1518,Z1518⟩,⟨Z2477,Z5831,Z2477,Z2477⟩,⟨(R u127 Z3165 127),(R Z6905 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7104,(R u65 Z29 65)⟩,⟨(R u20 (R u4 Z986 4) 20),Z4294,(R Z7729 u94 94),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5076,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6155,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3633,(R Z7199 u82 82),(R u102 Z282 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4574 u100 100),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2162,(R Z5342 u100 100),Z2162,Z2162⟩,⟨(R u88 Z2892 88),Z6440,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3829,Z7331,(R (R Z508 u76 76) u106 106)⟩,⟨Z1381,(R Z4806 u106 106),Z1381,Z1381⟩,⟨Z2339,Z5585,Z2339,Z2339⟩,⟨(R u127 Z3063 127),Z6612,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4066 u76 76),(R Z7585 u94 94),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5852 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3203,Z6936,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R Z7125 u94 94),(R u65 Z66 65)⟩,⟨Z1071,Z4360,Z7758,Z1071⟩,⟨(R u104 Z2013 104),Z5112,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2750,(R Z6195 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3680,(R Z7235 u82 82),(R u79 Z328 79)⟩,⟨Z1283,(R Z4660 u106 106),Z1283,Z1283⟩,⟨Z2235,Z5404,Z2235,Z2235⟩,⟨(R u113 Z2940 113),Z6488,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u4 Z585 4),Z3873,Z7359,(R u4 Z585 4)⟩,⟨Z1410,(R Z4862 u100 100),Z1410,Z1410⟩,⟨Z2361,Z5694,Z2361,Z2361⟩,⟨Z3100,Z6671,Z3100,Z3100⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4104 u76 76),(R Z7638 u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨Z1770,(R Z4978 u76 76),Z1770,Z1770⟩,⟨(R u49 Z2542 49),Z6031,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3236 63),(R Z6990 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3517,Z7162,(R u4 Z146 4)⟩,⟨(R Z1102 u24 24),Z4448,Z7791,(R Z1102 u24 24)⟩,⟨Z2107,Z5166,Z2107,Z2107⟩,⟨Z2790,(R Z6231 u82 82),Z2790,Z2790⟩⟩,⟨⟨Z406,Z3729,(R Z7254 u82 82),Z406⟩,⟨Z1300,Z4722,Z1300,Z1300⟩,⟨Z2252,(R Z5471 u100 100),Z2252,Z2252⟩,⟨Z2988,(R Z6524 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z660 79),(R Z3976 u76 76),Z7430,(R u79 Z660 79)⟩,⟨Z1490,Z4899,Z1490,Z1490⟩,⟨(R u102 Z2389 102),(R Z5775 u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3119,Z6699,Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4142,Z7673,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u4 Z1822 4),(R (R Z5016 u76 76) u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2593 u82 82),Z6079,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,Z7063,(R u1 Z15 1)⟩,⟨(R Z965 u84 84),Z4260,(R Z7696 u94 94),(R Z965 u84 84)⟩,⟨Z1923,(R Z5045 u76 76),Z1923,Z1923⟩,⟨Z2655,(R Z6127 u94 94),Z2655,Z2655⟩⟩,⟨⟨Z247,Z3578,(R Z7184 u82 82),Z247⟩,⟨Z1168,Z4500,Z7844,Z1168⟩,⟨Z2147,Z5315,Z2147,Z2147⟩,⟨(R u127 Z2852 127),Z6328,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z475,Z3773,(R Z7291 u82 82),Z475⟩,⟨Z1355,(R Z4761 u106 106),Z1355,Z1355⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5568 u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3024 63),Z6572,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4036,Z7479,(R Z718 u94 94)⟩,⟨(R Z1522 u32 32),(R Z4939 u76 76),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u104 Z2494 104),(R Z5839 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3185,(R Z6913 u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,Z7109,(R u65 Z34 65)⟩,⟨Z1025,Z4310,Z7735,Z1025⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5084,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z290,Z3641,(R Z7217 u82 82),Z290⟩,⟨Z1241,(R Z4588 u100 100),Z1241,Z1241⟩,⟨Z2210,(R Z5376 u100 100),Z2210,Z2210⟩,⟨(R u88 Z2900 88),Z6456,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z512,Z3847,Z7341,Z512⟩,⟨(R Z1390 u95 95),(R Z4819 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2343,(R Z5615 u100 100),Z2343,Z2343⟩,⟨Z3082,Z6620,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z738 15),(R Z4073 u76 76),Z7618,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4962 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z5857,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,Z6944,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7131,Z88⟩,⟨Z1076,Z4370,Z7762,Z1076⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5128 u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2768,(R Z6203 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3697,(R (R Z7239 u82 82) u94 94),(R u79 Z343 79)⟩,⟨Z1288,(R Z4672 u106 106),Z1288,Z1288⟩,⟨Z2240,Z5412,Z2240,Z2240⟩,⟨(R u113 Z2952 113),(R Z6496 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3878,Z7388,(R u15 Z621 15)⟩,⟨(R u96 Z1427 96),(R Z4866 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2370 u38 38),(R Z5762 u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3107,Z6679,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z762 15),(R Z4112 u76 76),(R Z7642 u94 94),(R u15 Z762 15)⟩,⟨Z1789,(R Z4987 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2546 49),Z6040,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),Z6998,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3527,Z7166,(R u20 (R u4 Z160 4) 20)⟩,⟨(R u88 Z1118 88),Z4456,Z7796,(R u88 Z1118 88)⟩,⟨Z2125,(R Z5173 u106 106),Z2125,Z2125⟩,⟨(R u102 Z2796 102),(R Z6252 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3739,(R Z7262 u82 82),(R u1 Z424 1)⟩,⟨Z1304,(R Z4735 u76 76),Z1304,Z1304⟩,⟨Z2256,Z5515,Z2256,Z2256⟩,⟨Z2992,Z6535,Z2992,Z2992⟩⟩,⟨⟨Z686,Z3988,(R Z7434 u94 94),Z686⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z4905 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2401,(R Z5783 u100 100),Z2401,Z2401⟩,⟨Z3123,Z6705,Z3123,Z3123⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4152 u100 100),Z7678,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1832,(R (R Z5020 u76 76) u100 100),Z1832,Z1832⟩,⟨(R u49 Z2610 49),Z6087,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R Z7038 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z7070,(R u65 Z21 65)⟩,⟨(R u20 Z972 20),(R Z4273 u100 100),(R Z7720 u94 94),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5050 u76 76),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u20 Z2666 20),Z6135,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z261,Z3593,(R Z7189 u82 82),Z261⟩,⟨(R u88 Z1211 88),Z4512,Z7848,(R u88 Z1211 88)⟩,⟨Z2151,Z5332,Z2151,Z2151⟩,⟨(R Z2881 u24 24),Z6404,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z482,Z3813,Z7303,Z482⟩,⟨Z1363,Z4767,Z1363,Z1363⟩,⟨Z2304,Z5573,Z2304,Z2304⟩,⟨(R u127 Z3045 127),Z6587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4044,Z7485,(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4945 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,(R Z5843 u106 106),Z2503,Z2503⟩,⟨Z3195,Z6917,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7114,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1038,Z4322,Z7739,Z1038⟩,⟨Z1977,Z5101,Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R Z6172 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z294,Z3647,(R Z7224 u82 82),Z294⟩,⟨Z1259,Z4634,Z1259,Z1259⟩,⟨Z2218,(R Z5380 u100 100),Z2218,Z2218⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6464,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z550 79),Z3859,(R Z7348 u94 94),(R u79 Z550 79)⟩,⟨(R u20 Z1396 20),Z4823,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,(R (R Z5665 u100 100) u106 106),Z2348,Z2348⟩,⟨Z3091,Z6628,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4084 u76 76) u100 100),Z7623,(R u79 Z744 79)⟩,⟨Z1726,(R Z4967 u76 76),Z1726,Z1726⟩,⟨(R u113 Z2534 113),Z5863,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3226 u94 94),Z6977,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,Z7135,(R u1 Z103 1)⟩,⟨Z1084,Z4410,Z7767,Z1084⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5149 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2777 u38 38),(R Z6215 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z353,Z3708,(R (R Z7244 u82 82) u94 94),Z353⟩,⟨Z1292,Z4692,Z1292,Z1292⟩,⟨Z2244,Z5417,Z2244,Z2244⟩,⟨(R u113 Z2958 113),(R Z6504 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3883,Z7394,(R u79 Z645 79)⟩,⟨Z1452,(R Z4884 u106 106),Z1452,Z1452⟩,⟨(R Z2374 u38 38),(R Z5766 u100 100),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3111,Z6685,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z786 79),Z4126,Z7648,(R u79 Z786 79)⟩,⟨Z1811,(R (R Z4992 u76 76) u100 100),Z1811,Z1811⟩,⟨(R u49 Z2550 49),Z6056,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),Z7008,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3538,Z7170,(R u1 Z200 1)⟩,⟨Z1142,Z4466,Z7814,Z1142⟩,⟨(R Z2134 u106 106),(R Z5177 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2801,Z6264,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),Z3746,(R Z7278 u82 82),(R u65 Z440 65)⟩,⟨Z1308,(R Z4739 u76 76),Z1308,Z1308⟩,⟨Z2260,Z5529,Z2260,Z2260⟩,⟨Z3004,Z6547,Z3004,Z3004⟩⟩,⟨⟨Z691,Z3998,(R Z7441 u94 94),Z691⟩,⟨(R Z1499 u95 95),(R Z4909 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3140 63),(R Z6884 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u20 Z878 20),Z4170,Z7682,(R u20 Z878 20)⟩,⟨Z1871,(R Z5032 u76 76),Z1871,Z1871⟩,⟨(R u113 Z2623 113),Z6095,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z7043 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7095,(R u65 Z25 65)⟩,⟨(R u20 Z979 20),Z4282,(R Z7725 u94 94),(R u20 Z979 20)⟩,⟨(R u102 Z1958 102),(R Z5054 u76 76),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2694 u100 100),Z6147,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3604,(R Z7194 u82 82),(R Z272 u38 38)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z4564 u100 100) u106 106),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2155,Z5336,Z2155,Z2155⟩,⟨(R (R Z2885 u24 24) u40 40),Z6415,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z491,Z3823,Z7326,Z491⟩,⟨Z1370,Z4795,Z1370,Z1370⟩,⟨Z2326,Z5580,Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4058 u76 76),Z7577,(R u15 Z728 15)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z4949 u76 76),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2515 49),(R Z5847 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,Z6928,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7118 u94 94),(R u1 Z42 1)⟩,⟨Z1051,(R Z4344 u106 106),Z7754,Z1051⟩,⟨(R u104 Z2004 104),(R Z5108 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),(R Z6187 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3665,(R Z7229 u82 82),(R u15 Z315 15)⟩,⟨Z1268,(R Z4652 u106 106),Z1268,Z1268⟩,⟨Z2225,(R Z5398 u106 106),Z2225,Z2225⟩,⟨(R u49 Z2921 49),Z6480,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R Z7352 u94 94),(R u79 Z557 79)⟩,⟨(R u20 Z1403 20),(R Z4839 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2354,Z5683,Z2354,Z2354⟩,⟨Z3095,Z6663,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4095 u76 76) u106 106),Z7629,(R u79 Z750 79)⟩,⟨Z1736,(R Z4974 u76 76),Z1736,Z1736⟩,⟨(R u113 Z2538 113),Z5870,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),(R Z6982 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z7142,(R u65 Z128 65)⟩,⟨Z1094,Z4424,Z7783,Z1094⟩,⟨Z2084,(R Z5153 u100 100),Z2084,Z2084⟩,⟨(R u102 Z2782 102),(R Z6223 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3719,(R Z7248 u82 82),(R u88 Z382 88)⟩,⟨Z1296,Z4708,Z1296,Z1296⟩,⟨Z2248,(R (R Z5466 u100 100) u106 106),Z2248,Z2248⟩,⟨Z2981,(R Z6516 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z656 79),Z3911,Z7417,(R u79 Z656 79)⟩,⟨Z1464,(R Z4888 u106 106),Z1464,Z1464⟩,⟨(R u102 Z2382 102),(R (R Z5771 u100 100) u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3115,Z6692,Z3115,Z3115⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4134,Z7655,(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1815 u100 100),(R Z4999 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z6064,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z7028,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3543,(R Z7175 u82 82),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z4482,Z7834,(R Z1153 u24 24)⟩,⟨Z2139,Z5186,Z2139,Z2139⟩,⟨(R u63 Z2824 63),Z6280,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3758,(R Z7283 u82 82),(R u65 Z449 65)⟩,⟨Z1324,(R Z4745 u76 76),Z1324,Z1324⟩,⟨Z2264,(R Z5546 u100 100),Z2264,Z2264⟩,⟨Z3013,Z6555,Z3013,Z3013⟩⟩,⟨⟨Z695,(R Z4010 u100 100),Z7450,Z695⟩,⟨Z1508,(R Z4915 u76 76),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4178,Z7686,(R u20 Z922 20)⟩,⟨(R Z1893 u38 38),(R (R Z5037 u76 76) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2634 113),(R Z6104 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R Z7050 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u96 Z3300 96) 127),(R Z7057 u94 94),(R u1 Z8 1)⟩,⟨Z961,Z4254,(R Z7693 u94 94),Z961⟩,⟨(R u102 Z1905 102),(R Z5042 u76 76),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2652,Z6120,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3572,(R Z7180 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z4492,Z7841,(R u88 Z1161 88)⟩,⟨Z2144,Z5191,Z2144,Z2144⟩,⟨(R u127 Z2847 127),Z6312,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z465,Z3763,(R Z7288 u82 82),Z465⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4750 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5562,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨Z710,Z4028,Z7474,Z710⟩,⟨Z1519,(R Z4920 u76 76),Z1519,Z1519⟩,⟨(R Z2478 u40 40),Z5833,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3166 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z7106,(R u65 Z30 65)⟩,⟨(R u20 (R u4 Z990 4) 20),Z4298,(R Z7730 u94 94),(R u20 (R u4 Z990 4) 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5078 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6156,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3635,(R Z7200 u82 82),(R u102 Z283 102)⟩,⟨Z1235,(R Z4576 u100 100),Z1235,Z1235⟩,⟨Z2189,(R Z5353 u100 100),Z2189,Z2189⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6448,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3830,(R Z7332 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1382,Z4813,Z1382,Z1382⟩,⟨Z2340,(R (R Z5610 u100 100) u106 106),Z2340,Z2340⟩,⟨Z3068,Z6615,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z735 15),(R Z4068 u76 76),(R Z7587 u94 94),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4956 u76 76) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z5853,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3208,Z6941,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R Z7126 u94 94),(R u65 Z68 65)⟩,⟨Z1072,Z4362,Z7759,Z1072⟩,⟨Z2029,Z5114,Z2029,Z2029⟩,⟨Z2753,(R Z6196 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3683,(R Z7236 u82 82),(R u79 Z331 79)⟩,⟨Z1285,(R Z4664 u106 106),Z1285,Z1285⟩,⟨Z2236,Z5406,Z2236,Z2236⟩,⟨(R u113 Z2943 113),Z6491,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z588,Z3874,Z7361,Z588⟩,⟨(R u20 Z1414 20),(R Z4863 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2364,Z5698,Z2364,Z2364⟩,⟨Z3101,Z6672,Z3101,Z3101⟩⟩,⟨⟨Z758,(R Z4106 u76 76),(R Z7639 u94 94),Z758⟩,⟨Z1786,(R (R Z4981 u76 76) u100 100),Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R Z6035 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),(R Z6991 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),Z3521,Z7163,(R u20 (R u4 Z147 4) 20)⟩,⟨(R u88 Z1105 88),Z4450,Z7793,(R u88 Z1105 88)⟩,⟨Z2108,Z5167,Z2108,Z2108⟩,⟨(R u102 Z2791 102),(R Z6232 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R Z7255 u82 82),(R u1 Z414 1)⟩,⟨Z1301,Z4726,Z1301,Z1301⟩,⟨Z2253,Z5486,Z2253,Z2253⟩,⟨Z2989,(R Z6527 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z669,Z3978,Z7431,Z669⟩,⟨Z1491,Z4900,Z1491,Z1491⟩,⟨Z2390,(R Z5777 u100 100),Z2390,Z2390⟩,⟨Z3120,Z6700,Z3120,Z3120⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4144,Z7674,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,(R (R Z5017 u76 76) u100 100),Z1826,Z1826⟩,⟨Z2594,Z6080,Z2594,Z2594⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7034,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7064,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4262,(R Z7702 u94 94),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5046 u76 76),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2658,(R Z6128 u94 94),Z2658,Z2658⟩⟩,⟨⟨Z249,Z3579,(R Z7185 u82 82),Z249⟩,⟨Z1171,Z4502,Z7845,Z1171⟩,⟨Z2148,(R Z5317 u100 100),Z2148,Z2148⟩,⟨Z2855,Z6335,Z2855,Z2855⟩⟩,⟨⟨Z478,Z3774,(R Z7292 u82 82),Z478⟩,⟨Z1356,Z4763,Z1356,Z1356⟩,⟨Z2295,(R Z5569 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6579,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z719,Z4038,Z7480,Z719⟩,⟨(R Z1523 u32 32),(R Z4940 u76 76),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u104 Z2495 104),(R Z5840 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3186,(R Z6914 u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z7110,Z35⟩,⟨Z1031,Z4314,Z7736,Z1031⟩,⟨(R u102 Z1967 102),Z5087,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2712 49),Z6164,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3642,(R Z7221 u82 82),(R u102 Z291 102)⟩,⟨Z1242,(R Z4624 u106 106),Z1242,Z1242⟩,⟨Z2212,(R Z5377 u100 100),Z2212,Z2212⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6459,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3848,Z7342,(R u15 Z518 15)⟩,⟨(R Z1392 u95 95),Z4820,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2344,Z5628,Z2344,Z2344⟩,⟨Z3085,Z6623,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z741 15),(R Z4074 u76 76),Z7619,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4963 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z5858,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,(R Z6960 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3463,Z7132,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,Z4374,Z7763,Z1081⟩,⟨(R u104 Z2064 104),(R Z5131 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2774 u38 38),(R Z6204 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R (R Z7240 u82 82) u94 94),(R u79 Z344 79)⟩,⟨Z1289,Z4676,Z1289,Z1289⟩,⟨Z2241,Z5413,Z2241,Z2241⟩,⟨(R u113 Z2953 113),(R Z6499 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3879,Z7389,(R u15 Z622 15)⟩,⟨(R u96 Z1433 96),(R Z4867 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2371,(R Z5763 u100 100),Z2371,Z2371⟩,⟨Z3108,Z6680,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z763 15),(R Z4114 u76 76),Z7643,(R u15 Z763 15)⟩,⟨Z1791,(R Z4988 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2547 49),Z6043,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),Z6999,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3528,Z7167,(R u20 (R u4 Z161 4) 20)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4458,Z7804,(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2130 u106 106),(R Z5174 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2797,Z6255,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z426 1),Z3741,(R Z7264 u82 82),(R u1 Z426 1)⟩,⟨Z1305,(R Z4736 u76 76),Z1305,Z1305⟩,⟨Z2257,Z5517,Z2257,Z2257⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨Z688,Z3990,(R Z7435 u94 94),Z688⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4906 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5784 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨(R u20 Z875 20),(R Z4162 u106 106),Z7679,(R u20 Z875 20)⟩,⟨(R u4 Z1833 4),(R (R Z5029 u76 76) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2619,Z6088,Z2619,Z2619⟩,⟨(R u63 Z3269 63),(R Z7040 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R Z7071 u94 94),(R u65 Z22 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4274 u100 100),(R Z7722 u94 94),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u102 Z1955 102),(R Z5051 u76 76),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u20 Z2667 20),Z6136,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R Z269 u38 38),Z3595,(R Z7190 u82 82),(R Z269 u38 38)⟩,⟨(R u88 Z1212 88),(R Z4558 u100 100),Z7850,(R u88 Z1212 88)⟩,⟨Z2152,(R Z5333 u106 106),Z2152,Z2152⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6408 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z483,Z3814,Z7304,Z483⟩,⟨Z1364,Z4785,Z1364,Z1364⟩,⟨Z2313,Z5574,Z2313,Z2313⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4048,Z7486,(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4946 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5844 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3196,(R Z6921 u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7115,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1045,(R Z4332 u100 100),Z7740,Z1045⟩,⟨Z1989,Z5102,Z1989,Z1989⟩,⟨(R u113 Z2732 113),(R Z6175 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3651,(R Z7226 u82 82),(R u15 Z308 15)⟩,⟨Z1260,Z4636,Z1260,Z1260⟩,⟨Z2219,(R Z5381 u100 100),Z2219,Z2219⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6472,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3860,(R Z7349 u94 94),(R u79 Z551 79)⟩,⟨Z1397,Z4824,Z1397,Z1397⟩,⟨Z2349,(R Z5668 u100 100),Z2349,Z2349⟩,⟨Z3092,Z6656,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z746 79),(R Z4092 u76 76),Z7624,(R u79 Z746 79)⟩,⟨(R Z1733 u38 38),(R (R Z4969 u76 76) u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2535 113),Z5864,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3227 u94 94),Z6978,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z7136,(R u1 Z104 1)⟩,⟨Z1085,Z4418,Z7768,Z1085⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5150 u100 100) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2778 u38 38),(R Z6216 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u4 Z354 4),Z3710,(R (R Z7245 u82 82) u94 94),(R u4 Z354 4)⟩,⟨Z1293,Z4694,Z1293,Z1293⟩,⟨Z2245,(R Z5421 u100 100),Z2245,Z2245⟩,⟨Z2965,(R Z6511 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z646 79),Z3884,Z7395,(R u79 Z646 79)⟩,⟨Z1454,(R Z4885 u106 106),Z1454,Z1454⟩,⟨(R u102 Z2376 102),(R (R Z5768 u100 100) u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3112,Z6687,Z3112,Z3112⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4128,Z7649,(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1812 u100 100),(R Z4994 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6059 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3250 127),Z7015,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3539,Z7171,(R u1 Z201 1)⟩,⟨Z1145,Z4468,Z7816,Z1145⟩,⟨Z2135,Z5179,Z2135,Z2135⟩,⟨Z2806,Z6272,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3747,(R Z7279 u82 82),(R u65 Z441 65)⟩,⟨Z1310,(R (R Z4741 u76 76) u100 100),Z1310,Z1310⟩,⟨Z2261,(R Z5543 u100 100),Z2261,Z2261⟩,⟨Z3006,Z6548,Z3006,Z3006⟩⟩,⟨⟨Z692,Z4000,(R Z7442 u94 94),Z692⟩,⟨Z1505,(R (R Z4911 u76 76) u100 100),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3151 127),Z6889,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u20 Z879 20),Z4173,Z7683,(R u20 Z879 20)⟩,⟨Z1885,(R Z5033 u76 76),Z1885,Z1885⟩,⟨(R u113 Z2624 113),Z6099,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R Z7047 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R Z7096 u94 94),(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z4286 u106 106),(R Z7726 u94 94),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u102 Z1959 102),(R Z5055 u76 76),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2695 u84 84),Z6148,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z273 u38 38),Z3613,(R Z7196 u82 82),(R Z273 u38 38)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4566 u100 100),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2156,Z5337,Z2156,Z2156⟩,⟨Z2886,Z6419,Z2886,Z2886⟩⟩,⟨⟨Z502,Z3826,Z7327,Z502⟩,⟨Z1371,Z4796,Z1371,Z1371⟩,⟨Z2327,Z5582,Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6607,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4060 u76 76),(R Z7578 u94 94),(R u15 Z730 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z4950 u76 76),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2518 49),(R Z5848 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z6929,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R Z7119 u94 94),(R u1 Z43 1)⟩,⟨Z1058,Z4348,Z7755,Z1058⟩,⟨(R u104 Z2006 104),Z5109,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2743 113),(R Z6188 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3666,(R Z7232 u82 82),(R u15 Z317 15)⟩,⟨Z1274,(R Z4654 u106 106),Z1274,Z1274⟩,⟨Z2229,(R Z5399 u106 106),Z2229,Z2229⟩,⟨(R u49 Z2927 49),Z6483,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3864,Z7356,(R Z562 u76 76)⟩,⟨Z1404,Z4845,Z1404,Z1404⟩,⟨Z2355,(R Z5688 u106 106),Z2355,Z2355⟩,⟨Z3096,Z6664,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4096 u76 76) u106 106),Z7630,(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R Z4975 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2539 113),Z5871,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3233 63),(R Z6987 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z7158,(R u65 Z129 65)⟩,⟨Z1095,(R Z4432 u100 100),Z7784,Z1095⟩,⟨Z2096,(R Z5154 u100 100),Z2096,Z2096⟩,⟨(R u102 Z2787 102),(R Z6224 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3722,(R Z7251 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1297,Z4712,Z1297,Z1297⟩,⟨Z2249,(R Z5467 u100 100),Z2249,Z2249⟩,⟨Z2984,(R Z6519 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z657 79),Z3915,Z7422,(R u79 Z657 79)⟩,⟨Z1465,Z4894,Z1465,Z1465⟩,⟨(R u102 Z2383 102),(R (R Z5772 u100 100) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3116,Z6695,Z3116,Z3116⟩⟩,⟨⟨Z811,Z4136,Z7657,Z811⟩,⟨Z1817,(R (R Z5013 u76 76) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2572 113),Z6067,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3255 127),Z7029,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3553,(R Z7176 u82 82),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z4484,Z7835,(R Z1154 u24 24)⟩,⟨Z2140,Z5187,Z2140,Z2140⟩,⟨(R u63 Z2826 63),Z6283,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3759,(R Z7284 u82 82),(R u65 Z450 65)⟩,⟨Z1330,(R Z4746 u76 76),Z1330,Z1330⟩,⟨Z2265,(R Z5547 u100 100),Z2265,Z2265⟩,⟨(R Z3014 u106 106),Z6556,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z702,(R Z4012 u100 100),Z7451,Z702⟩,⟨Z1509,(R Z4916 u76 76),Z1509,Z1509⟩,⟨Z2454,Z5823,Z2454,Z2454⟩,⟨(R u127 Z3162 127),(R Z6901 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u20 Z924 20),Z4180,Z7687,(R u20 Z924 20)⟩,⟨(R Z1894 u38 38),(R (R Z5038 u76 76) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2635 113),Z6107,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R Z7051 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7058,(R u1 Z9 1)⟩,⟨Z962,Z4256,(R Z7694 u94 94),Z962⟩,⟨(R u102 Z1906 102),(R Z5043 u76 76),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2653,Z6123,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z238 65),Z3575,(R Z7182 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),Z4494,Z7842,(R u88 Z1162 88)⟩,⟨Z2145,Z5192,Z2145,Z2145⟩,⟨(R u127 Z2849 127),Z6315,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,Z3764,(R Z7289 u82 82),Z471⟩,⟨(R (R Z1340 u82 82) u94 94),Z4754,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5564,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3019 63),Z6568,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z712,Z4032,Z7477,Z712⟩,⟨Z1520,(R Z4937 u76 76),Z1520,Z1520⟩,⟨(R Z2479 u40 40),Z5834,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3175,(R Z6907 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,(R Z7107 u94 94),(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4302,(R Z7731 u94 94),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5081 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2700,Z6159,Z2700,Z2700⟩⟩,⟨⟨Z287,Z3637,(R Z7215 u82 82),Z287⟩,⟨Z1236,(R Z4580 u100 100),Z1236,Z1236⟩,⟨Z2191,(R Z5374 u100 100),Z2191,Z2191⟩,⟨(R u104 Z2897 104),(R Z6452 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z510 u106 106),Z3831,Z7338,(R Z510 u106 106)⟩,⟨(R Z1388 u95 95),(R Z4816 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2341,(R Z5611 u100 100),Z2341,Z2341⟩,⟨Z3071,Z6616,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z736 15),(R Z4070 u76 76),Z7596,(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z5855,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3209,Z6942,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z7127 u94 94),(R u65 Z70 65)⟩,⟨Z1074,Z4366,Z7760,Z1074⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5120 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2755,(R Z6199 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3684,(R Z7237 u82 82),(R u79 Z340 79)⟩,⟨Z1286,(R Z4665 u106 106),Z1286,Z1286⟩,⟨Z2237,Z5408,Z2237,Z2237⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z618,Z3875,Z7383,Z618⟩,⟨(R u96 Z1421 96),(R Z4864 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2367,Z5701,Z2367,Z2367⟩,⟨Z3105,Z6675,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z759 15),(R Z4108 u76 76),(R Z7640 u94 94),(R u15 Z759 15)⟩,⟨Z1787,(R (R Z4984 u76 76) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z6036 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),Z6992,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3524,Z7164,(R u20 (R u4 Z158 4) 20)⟩,⟨(R u88 Z1106 88),Z4452,Z7794,(R u88 Z1106 88)⟩,⟨Z2109,Z5168,Z2109,Z2109⟩,⟨(R u102 Z2793 102),Z6243,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,(R Z7256 u82 82),(R u1 Z415 1)⟩,⟨Z1302,Z4728,Z1302,Z1302⟩,⟨Z2254,(R Z5511 u100 100),Z2254,Z2254⟩,⟨Z2990,(R Z6528 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z671,Z3980,Z7432,Z671⟩,⟨Z1492,Z4901,Z1492,Z1492⟩,⟨(R u102 Z2394 102),(R Z5779 u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3121,Z6703,Z3121,Z3121⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4149 u100 100),Z7675,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u4 Z1827 4),(R (R Z5018 u76 76) u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2597 49),Z6083,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7065,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4264,(R Z7709 u94 94),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5047 u76 76),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2664,Z6131,Z2664,Z2664⟩⟩,⟨⟨Z250,Z3589,(R Z7186 u82 82),Z250⟩,⟨(R Z1181 u95 95),Z4506,Z7846,(R Z1181 u95 95)⟩,⟨Z2149,Z5327,Z2149,Z2149⟩,⟨Z2859,Z6340,Z2859,Z2859⟩⟩,⟨⟨Z480,Z3792,Z7294,Z480⟩,⟨Z1357,Z4764,Z1357,Z1357⟩,⟨Z2300,(R Z5570 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3036 63),Z6583,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4040,Z7481,(R Z720 u94 94)⟩,⟨(R Z1526 u32 32),(R (R Z4942 u76 76) u100 100),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u104 Z2497 104),(R Z5841 u106 106),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3191,(R Z6915 u82 82),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3412,Z7112,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1032,Z4318,Z7737,Z1032⟩,⟨(R u102 Z1970 102),Z5088,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2719 49),Z6168,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3644,(R Z7222 u82 82),(R u102 Z292 102)⟩,⟨Z1247,Z4628,Z1247,Z1247⟩,⟨Z2214,(R Z5378 u100 100),Z2214,Z2214⟩,⟨(R u104 Z2902 104),Z6460,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3854,(R Z7343 u94 94),(R u15 Z519 15)⟩,⟨(R Z1393 u95 95),Z4821,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2345,(R Z5634 u106 106),Z2345,Z2345⟩,⟨Z3086,Z6624,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z742 79),(R Z4076 u76 76),Z7620,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4964 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z5859,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3224,Z6970,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3464,Z7133,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4384 u100 100),Z7765,Z1082⟩,⟨(R u104 Z2065 104),Z5134,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2775,(R Z6211 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z346 79),Z3703,(R (R Z7242 u82 82) u94 94),(R u79 Z346 79)⟩,⟨Z1290,Z4680,Z1290,Z1290⟩,⟨Z2242,Z5414,Z2242,Z2242⟩,⟨(R u113 Z2955 113),(R Z6500 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3880,Z7391,(R u15 Z631 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z4877,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2372 u38 38),(R Z5764 u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3109,Z6683,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z765 15),(R Z4116 u76 76),Z7646,(R u15 Z765 15)⟩,⟨Z1808,(R Z4989 u76 76),Z1808,Z1808⟩,⟨(R u49 Z2548 49),Z6051,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),Z7000,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z3534,Z7168,(R u4 Z163 4)⟩,⟨Z1129,Z4460,Z7809,Z1129⟩,⟨(R Z2131 u106 106),(R Z5175 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u102 Z2798 102),Z6256,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3742,(R Z7269 u82 82),(R u65 Z434 65)⟩,⟨Z1306,(R Z4737 u76 76),Z1306,Z1306⟩,⟨Z2258,(R Z5522 u100 100),Z2258,Z2258⟩,⟨Z2998,Z6539,Z2998,Z2998⟩⟩,⟨⟨Z689,Z3992,(R Z7439 u94 94),Z689⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z4907 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3127 63),Z6708,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u20 Z876 20),(R Z4164 u106 106),Z7680,(R u20 Z876 20)⟩,⟨(R u4 Z1834 4),(R Z5030 u76 76),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2621 113),Z6091,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R Z7041 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7080,(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R Z4275 u100 100),(R Z7723 u94 94),(R u20 Z974 20)⟩,⟨(R u102 Z1956 102),(R Z5052 u76 76),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2678,Z6139,Z2678,Z2678⟩⟩,⟨⟨(R Z270 u38 38),Z3596,(R (R Z7191 u82 82) u94 94),(R Z270 u38 38)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4560 u100 100),Z7851,(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2153,Z5334,Z2153,Z2153⟩,⟨(R (R Z2883 u24 24) u40 40),Z6411,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z484,Z3816,Z7305,Z484⟩,⟨Z1366,(R Z4789 u100 100),Z1366,Z1366⟩,⟨Z2316,Z5577,Z2316,Z2316⟩,⟨(R u127 Z3050 127),Z6591,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4050 u76 76),(R Z7567 u94 94),(R u15 Z726 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z4947 u76 76),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2511 49),(R Z5845 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3197,Z6922,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7116,(R u1 Z40 1)⟩,⟨Z1046,Z4340,Z7744,Z1046⟩,⟨(R Z2001 u40 40),Z5103,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2733 113),(R Z6176 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3661,(R (R Z7227 u82 82) u94 94),(R u15 Z309 15)⟩,⟨Z1262,Z4640,Z1262,Z1262⟩,⟨Z2223,Z5393,Z2223,Z2223⟩,⟨Z2912,Z6476,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R Z7350 u94 94),(R u79 Z555 79)⟩,⟨Z1398,(R Z4828 u100 100),Z1398,Z1398⟩,⟨Z2351,(R Z5670 u100 100),Z2351,Z2351⟩,⟨Z3093,Z6659,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4093 u76 76) u106 106),Z7626,(R u79 Z747 79)⟩,⟨(R Z1734 u38 38),(R (R Z4972 u76 76) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2536 113),Z5865,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3228 u94 94),Z6979,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z7139,(R u65 Z126 65)⟩,⟨Z1086,Z4420,Z7773,Z1086⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5151 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2779 u38 38),(R Z6219 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u4 Z364 4),Z3716,(R (R Z7246 u82 82) u94 94),(R u4 Z364 4)⟩,⟨Z1294,Z4696,Z1294,Z1294⟩,⟨Z2246,(R Z5424 u106 106),Z2246,Z2246⟩,⟨Z2977,(R Z6512 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z647 79),Z3885,Z7396,(R u79 Z647 79)⟩,⟨Z1455,(R Z4886 u106 106),Z1455,Z1455⟩,⟨Z2377,(R (R Z5769 u100 100) u106 106),Z2377,Z2377⟩,⟨Z3113,Z6688,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z788 79),Z4130,Z7651,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R (R Z4995 u76 76) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2568 113),(R Z6060 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3251 127),Z7026,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3540,Z7172,(R u1 Z206 1)⟩,⟨(R Z1150 u24 24),(R Z4474 u100 100),Z7817,(R Z1150 u24 24)⟩,⟨Z2137,Z5183,Z2137,Z2137⟩,⟨(R u63 Z2814 63),Z6276,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3749,(R Z7280 u82 82),(R u65 Z446 65)⟩,⟨Z1317,(R Z4743 u76 76),Z1317,Z1317⟩,⟨Z2262,(R (R Z5544 u100 100) u106 106),Z2262,Z2262⟩,⟨Z3009,Z6551,Z3009,Z3009⟩⟩,⟨⟨Z693,Z4002,(R Z7443 u94 94),Z693⟩,⟨Z1506,(R Z4913 u76 76),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z889,Z4174,Z7684,Z889⟩,⟨Z1886,(R Z5034 u76 76),Z1886,Z1886⟩,⟨(R u113 Z2632 113),Z6100,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3293 127),(R Z7048 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7097,(R u65 Z27 65)⟩,⟨(R u20 (R u4 Z984 4) 20),(R Z4288 u106 106),(R Z7727 u94 94),(R u20 (R u4 Z984 4) 20)⟩,⟨(R u102 Z1960 102),(R Z5056 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6151,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z275,Z3620,(R Z7197 u82 82),Z275⟩,⟨(R u88 Z1224 88),(R Z4568 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2157,Z5339,Z2157,Z2157⟩,⟨(R u88 Z2889 88),Z6420,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z506 u76 76),Z3827,Z7328,(R Z506 u76 76)⟩,⟨Z1375,Z4799,Z1375,Z1375⟩,⟨Z2328,Z5583,Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6608,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4062 u76 76),(R Z7583 u94 94),(R u15 Z731 15)⟩,⟨Z1659,(R Z4951 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z5849 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,Z6934,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R Z7123 u94 94),(R u1 Z44 1)⟩,⟨Z1064,Z4356,Z7756,Z1064⟩,⟨(R u104 Z2009 104),Z5110,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3668,(R Z7233 u82 82),(R u15 Z318 15)⟩,⟨Z1280,(R Z4656 u106 106),Z1280,Z1280⟩,⟨Z2230,(R Z5401 u106 106),Z2230,Z2230⟩,⟨(R u49 Z2930 49),Z6484,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u4 Z579 4),Z3866,Z7357,(R u4 Z579 4)⟩,⟨(R u20 Z1408 20),(R Z4860 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2358,(R Z5689 u106 106),Z2358,Z2358⟩,⟨Z3097,Z6667,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z753 79),(R Z4098 u76 76),Z7631,(R u79 Z753 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z4976 u76 76),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2540 113),Z5882,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),(R Z6988 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,Z7159,(R u65 Z130 65)⟩,⟨Z1096,Z4440,Z7788,Z1096⟩,⟨Z2104,(R Z5155 u100 100),Z2104,Z2104⟩,⟨Z2788,(R Z6227 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u88 Z393 88),Z3725,(R Z7252 u82 82),(R u88 Z393 88)⟩,⟨Z1298,Z4714,Z1298,Z1298⟩,⟨Z2250,(R Z5469 u100 100),Z2250,Z2250⟩,⟨Z2986,(R Z6520 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z658 79),Z3959,(R Z7423 u94 94),(R u79 Z658 79)⟩,⟨Z1470,Z4897,Z1470,Z1470⟩,⟨Z2384,(R (R Z5773 u100 100) u106 106),Z2384,Z2384⟩,⟨Z3117,Z6696,Z3117,Z3117⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4138,Z7659,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1820,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2573 113),Z6071,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3557,(R (R Z7177 u82 82) u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4486 u106 106),Z7836,(R u88 Z1156 88)⟩,⟨Z2141,Z5188,Z2141,Z2141⟩,⟨(R u127 Z2834 127),Z6291,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3760,(R Z7285 u82 82),(R u65 Z452 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4747 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2274,(R Z5548 u100 100),Z2274,Z2274⟩,⟨(R Z3015 u106 106),Z6559,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z704,Z4020,Z7458,Z704⟩,⟨Z1510,(R Z4917 u76 76),Z1510,Z1510⟩,⟨(R Z2475 u40 40),Z5824,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3163 127),(R Z6902 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u20 Z925 20),Z4182,(R Z7688 u94 94),(R u20 Z925 20)⟩,⟨(R Z1896 u38 38),(R (R Z5039 u76 76) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2636 113),Z6108,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7052 u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37402 ok37402)
