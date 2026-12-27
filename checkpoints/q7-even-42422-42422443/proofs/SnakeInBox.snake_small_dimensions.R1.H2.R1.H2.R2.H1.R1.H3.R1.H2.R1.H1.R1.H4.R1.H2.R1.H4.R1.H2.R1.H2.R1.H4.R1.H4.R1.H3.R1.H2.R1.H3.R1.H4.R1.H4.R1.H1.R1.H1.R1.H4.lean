import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 6936804531906789441586) (lf 57349)) (node (lf 1319067) (lf 113260637323342) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 1116994970222854202) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 6567779555349635563528) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740205138888510980100) (lf 13086605328) (lf 972886383780216892) (lf 9740205138888510980100)) (node (lf 10994736881380117200906) (lf 1116992771199516688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852417093) (lf 8265123247394833252438) (lf 7852417093) (lf 7852417093)) (node (lf 8255266875) (lf 6936714439023520940044) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 8043699234030272217112) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 909808494965243924) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 6936777493816350752788) (lf 17249018081) (lf 17249018081))) (node (node (lf 119309428007061) (lf 981886984287633466) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107357) (lf 100063074762798) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 945860937725395004) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 7231952429390097743908) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3441009) (lf 7748524321546269409330) (lf 1335443)) (node (lf 4362346521) (lf 1117012565295038554) (lf 4362346521) (lf 4362346521)) (node (lf 59928551661581) (lf 136347495497792) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 7748434226463977652232) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 123156241842192) (lf 972886384317087812) (lf 11476787339)) (node (lf 12684927117) (lf 138546787188752) (lf 12684927117) (lf 12684927117)) (node (lf 119311441649815) (lf 738665112055087112) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227619436) (lf 972878683977482252) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946329093) (lf 13086752814) (lf 1946329093) (lf 1946329093)) (node (lf 9076653868811560468630) (lf 85766202310684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 891802892548751396) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 7231970434992514236436) (lf 3227913) (lf 3227913))) (node (node (lf 6107127827) (lf 117658683621440) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601568) (lf 123151745286190) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136355080093924) (lf 1062957271447494724) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440961) (lf 8560172045895129923620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 972880885953560632) (lf 13221568645)) (node (lf 1400995) (lf 702645106632753168) (lf 1400995) (lf 1400995)) (node (lf 13758931085) (lf 138546787516480) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 7748479262460251439112) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 107212584779800) (lf 972888583474593862) (lf 10537246859)) (node (lf 837769598262853778) (lf 83567715926040) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006220952) (lf 666609717040283660) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007735) (lf 945832895347048460) (lf 1007735) (lf 1007735))) (node (node (lf 3691175943) (lf 136347495284771) (lf 3691175943) (lf 3691175943)) (node (lf 136351858475160) (lf 8264979100320919928860) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990851) (lf 105014501474342) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 972888580119150612) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 112155286896675) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358017388738) (lf 1008926169741606958) (lf 125358017388738) (lf 125358017388738)) (node (lf 68727060930661) (lf 1044950569250971730) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 6789203551122010554406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 13086818339) (lf 8707773031077955321912) (lf 11208302727)) (node (lf 15637733541) (lf 1008892084880637968) (lf 15637733541) (lf 15637733541)) (node (lf 1835214) (lf 1135026961187029064) (lf 1835214) (lf 1835214)) (node (lf 141303956185273) (lf 118756383555592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 8707908153360427843666) (lf 9346855575561)) (node (lf 4094107669) (lf 9150422813661565763608) (lf 4094107669) (lf 4094107669)) (node (lf 16980336845) (lf 945832893937762316) (lf 16980336845) (lf 16980336845)) (node (lf 1958111) (lf 8560027921910960783380) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1008913531129298998) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 1116978477548503068) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 105015306780722) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 747687705881919524) (lf 3227941) (lf 3227941))) (node (node (lf 12684894365) (lf 927853684363739212) (lf 12684894365) (lf 12684894365)) (node (lf 963883583311200390) (lf 1135007169977516086) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 6789032397843495747592) (lf 16040911055) (lf 16040911055)) (node (lf 3473751) (lf 118758396821542) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8707691962986127622194) (lf 1106053)) (node (lf 1269911) (lf 981902377450422358) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 102262098165818) (lf 113813212455051) (lf 113813212455051)) (node (lf 16309182643) (lf 7305649318299359805448) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268778631) (lf 107214866432016) (lf 8560199080687033729084) (lf 10268778631)) (node (lf 1400997) (lf 112155286831120) (lf 1400997) (lf 1400997)) (node (lf 186922480205844) (lf 9150593986731289870426) (lf 186922480205844) (lf 186922480205844)) (node (lf 16980599003) (lf 8707601870102859120652) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 1116982328255512604) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9298077831044803428376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 118757188689940) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 972875385979420692) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 107214866874426) (lf 119309428007049) (lf 119309428007049)) (node (lf 138551150198940) (lf 918836583665713198) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 1044940129527726140) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 8560118002699601379364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3539313) (lf 7748542335944778924082) (lf 872488965)) (node (lf 6510092321) (lf 123156241973344) (lf 6510092321) (lf 6510092321)) (node (lf 15906480331) (lf 1008918473160097856) (lf 15906480331) (lf 15906480331)) (node (lf 8121147447) (lf 6936804508817045258248) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 136350381572112) (lf 909834884653596740) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 138546787516432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 860290892048072712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 7453331359479384997900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 702645114753925252) (lf 112163272884270) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 1008892084880785436) (lf 8120639543) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 945846088077295652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8707709960891962720276) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 123156241842240) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 112155286896686) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 1044943978019749958) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 1351813) (lf 83567715745808) (lf 1351813) (lf 1351813)) (node (lf 12322920488879339913230) (lf 981896874993221704) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 846751504521461768) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13758603405) (lf 963859940656201752) (lf 1062968272603676742) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 83570400280600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696389844703002650) (lf 765688908842614796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974943) (lf 1044912087149379596) (lf 974943) (lf 974943))) (node (node (lf 12282175639) (lf 138549404860462) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 85766739329052) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 882810541734133802) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 8560235087493820203028) (lf 3440925) (lf 3440925))) (node (node (lf 10478020867438799962124) (lf 119859854393416) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026932878448541828) (lf 1135030259721961518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429734148749317144652) (lf 129756868477023) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342667) (lf 972878685722312742) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 117660831105059) (lf 1044953873154637880) (lf 11208417415)) (node (lf 15637733513) (lf 102258474074128) (lf 15637733513) (lf 15637733513)) (node (lf 5839151123) (lf 136347495825480) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315186360) (lf 6567707499954620760076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971784716) (lf 85766202220572) (lf 127557845287016) (lf 1224996691971784716)) (node (lf 7852204053) (lf 927825091357048856) (lf 7852204053) (lf 7852204053)) (node (lf 15101173917) (lf 1062926485121916940) (lf 15101173917) (lf 15101173917)) (node (lf 8658067577) (lf 7231871355800711905300) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 1135007172595253302) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 918820093407363100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 891817741928415288) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 765702104391434276) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 1008918477656555596) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 1135007169977581622) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 630578722407284744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 801734199945347114) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 8560136024794692288562) (lf 1597573)) (node (lf 1564823) (lf 117660831318102) (lf 1564823) (lf 1564823)) (node (lf 8043708269824413548682) (lf 8265123232001670463546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958579) (lf 972868788104249352) (lf 958579) (lf 958579))) (node (node (lf 1006739467) (lf 13086818320) (lf 945859283626115132) (lf 1006739467)) (node (lf 12684976269) (lf 7516717072) (lf 12684976269) (lf 12684976269)) (node (lf 65426780905495) (lf 9298276029010826690656) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846250203) (lf 6789203536828359393292) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677893651) (lf 1135014318951071772) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957911) (lf 8265123213309972791320) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922144) (lf 105013293514772) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 6936804515414115024916) (lf 3293443) (lf 3293443))) (node (node (lf 7969822186296669536392) (lf 1135014320964337722) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516151) (lf 102262098051118) (lf 516151) (lf 516151)) (node (lf 62129454227529) (lf 103361878417468) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 972880884611383332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 972892980178993202) (lf 1409392645)) (node (lf 123156108116120) (lf 1135030262339436640) (lf 123156108116120) (lf 123156108116120)) (node (lf 13758980237) (lf 1008923970718318656) (lf 13758980237) (lf 13758980237)) (node (lf 7986667575) (lf 7748461248061741924360) (lf 7986667575) (lf 7986667575))) (node (node (lf 42332338626571) (lf 878287699444989976) (lf 945863681672626244) (lf 42332338626571)) (node (lf 3691405331) (lf 702645109585575960) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 945860934235734024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050861) (lf 7748515293456293724172) (lf 17249050861) (lf 17249050861))) (node (node (lf 85771907383428) (lf 119857706909742) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543129) (lf 819740898383806492) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 1044925280483532836) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 136347495432227) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 138546787188782) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 972892979239469092) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 8560172056890246201400) (lf 1543577607)) (node (lf 56628540203047) (lf 1008889885857349648) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 1135019264605519944) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259515448) (lf 882780301540491272) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973575) (lf 107212585173016) (lf 972892981789605962) (lf 1140973575)) (node (lf 7852204083) (lf 819738699897421848) (lf 7852204083) (lf 7852204083)) (node (lf 14698569883) (lf 828739303625916428) (lf 14698569883) (lf 14698569883)) (node (lf 2105591) (lf 6567779561946705330196) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 100066497396790) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1008892084880932892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 105014769909802) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186389) (lf 10939662408) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768226848834) (lf 7527109351664846848054) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676941) (lf 1062977068226936936) (lf 15906676941) (lf 15906676941)) (node (lf 3440975) (lf 846767997195878438) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 123156241842243) (lf 1062950674914705464) (lf 1122313)) (node (lf 1515657) (lf 113254932529168) (lf 1515657) (lf 1515657)) (node (lf 63227757748243) (lf 8265123241897275113548) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153058409375531192) (lf 7453151215494289850380) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1543675923) (lf 89620667236380) (lf 1543675923) (lf 1543675923)) (node (lf 7852040213) (lf 1116976278525181976) (lf 7852040213) (lf 7852040213)) (node (lf 123159933714588) (lf 860278798225293332) (lf 123159933714588) (lf 123159933714588)) (node (lf 8658034801) (lf 6567806583544469602324) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094462601) (lf 102265520717882) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 8265123215508996046876) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 118760075100216) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 7305712384087305895972) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 1117004868713644108) (lf 221207) (lf 221207)) (node (lf 1477237857281671176) (lf 9150593966940080570422) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986913395) (lf 6936642379230459625480) (lf 7986913395) (lf 7986913395)) (node (lf 3318163) (lf 846770196219133994) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 972885283597484082) (lf 1597575)) (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 117653516124224) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 6936777487219280986120) (lf 991349) (lf 991349))) (node (node (lf 5033517067) (lf 117658683621392) (lf 8707908141265799938108) (lf 5033517067)) (node (lf 1941669) (lf 119852807815184) (lf 1941669) (lf 1941669)) (node (lf 119311441748167) (lf 12818743391) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 801717707270930444) (lf 2072701) (lf 2072701))) (node (node (lf 1946361877) (lf 107214866432046) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 1116976278525575192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105569) (lf 860288694903832612) (lf 2105569) (lf 2105569)) (node (lf 3482023) (lf 972878684514353172) (lf 3482023) (lf 3482023))) (node (node (lf 1946378259) (lf 112161125400640) (lf 1946378259) (lf 1946378259)) (node (lf 70922862567481) (lf 112155286831150) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282196226605860044872) (lf 945863686705791044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1044932977870307378) (lf 4630683653)) (node (lf 352291) (lf 138549404860528) (lf 352291) (lf 352291)) (node (lf 1941709) (lf 123152819290176) (lf 1941709) (lf 1941709)) (node (lf 16712130743) (lf 828737106011947016) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797105876965343236) (lf 878304192119652376) (lf 8707908145663846449220) (lf 9887797105876965343236)) (node (lf 63225878437907) (lf 9150287705672744402968) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930329) (lf 1062924286098661384) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056891) (lf 891789699818504204) (lf 1056891) (lf 1056891))) (node (node (lf 1677910023) (lf 123151745310766) (lf 1677910023) (lf 1677910023)) (node (lf 12416639129) (lf 9297978754052024352796) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 90167738884132) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 882786898610257940) (lf 3522833) (lf 3522833))) (node (node (lf 8043618171440365453450) (lf 138546787123235) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5167980613) (lf 1135019264605519918) (lf 5167980613) (lf 5167980613)) (node (lf 15772246187) (lf 111063493148746) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 118758262603812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 107214597963811) (lf 972886383511781432) (lf 2617434119)) (node (lf 15503646887) (lf 85764994203664) (lf 15503646887) (lf 15503646887)) (node (lf 15101190349) (lf 117655261069384) (lf 15101190349) (lf 15101190349)) (node (lf 136905775456473) (lf 972892977360420872) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5301985295) (lf 1134996726496591896) (lf 1062960570519355466) (lf 5301985295)) (node (lf 3422855189) (lf 819738702581776408) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 882782499154460684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7305649324896429572116) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 918834390481076278) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393267) (lf 918820090991411228) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 891817741525762098) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 6789149506826970382372) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 136352529055816) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 927841584031465526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 129755190820972) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 972886382303821862) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133315338245) (lf 89620398407696) (lf 972885284268572732) (lf 40133315338245)) (node (lf 1400875) (lf 136347495284752) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1135019264605814860) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 8707529812508821061644) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950965997588) (lf 83570400493592) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 794719) (lf 860290892853379092) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 972870987932844052) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715631349909) (lf 927843788759089210) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362575901) (lf 1116978477548830748) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 105015709433912) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 8560090981101837107236) (lf 3326251) (lf 3326251))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 918836583665762362) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 972858892499451912) (lf 7986896947) (lf 7986896947)) (node (lf 3473761) (lf 882798993238163498) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 7231952437086679138354) (lf 90117)) (node (lf 1319063) (lf 113262784806990) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1135009369000771642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 6789140484234552836104) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205143286557491204) (lf 100066497314832) (lf 8560181066288524214332) (lf 9740205143286557491204)) (node (lf 12550758539) (lf 102258876825616) (lf 12550758539) (lf 12550758539)) (node (lf 5570600981) (lf 1008923971792142422) (lf 5570600981) (lf 5570600981)) (node (lf 8255135803) (lf 7231862344203410636812) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 89620667564060) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8265060162915189489688) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 945860935041040404) (lf 1827035) (lf 1827035)) (node (lf 141304157634784) (lf 7231925398996240449556) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101715631349897) (lf 1008908582051905594) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980091067) (lf 1116992771199516718) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 118760075132988) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 7305739405685070168100) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3457393) (lf 972886383109128242) (lf 1597587)) (node (lf 6509830169) (lf 1117012567442522202) (lf 6509830169) (lf 6509830169)) (node (lf 1495254455082844172) (lf 138546787188800) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121147507) (lf 972875385174114312) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624270987) (lf 123158389325840) (lf 8707755023276515573828) (lf 13624270987)) (node (lf 1062952877562298508) (lf 1117004865827602448) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 8707691942095406694412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 237589) (lf 4832215075) (lf 237589) (lf 237589)) (node (lf 1515577) (lf 85766739181596) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 909832139095752740) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 7453331363877431509012) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 117660831105088) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 7516717102) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 107764958265412) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 8707745998485074772004) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 8560136028093227171896) (lf 10000375941)) (node (lf 1466531) (lf 83565970915344) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1135043453861691456) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 972880882732335112) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 107212584845336) (lf 972892981521170502) (lf 112710479093899)) (node (lf 1089973376620322978) (lf 918817891967942680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354476007576) (lf 860277698176778252) (lf 136354476007576) (lf 136354476007576)) (node (lf 1007727) (lf 1044953870201847820) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 136350381572142) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 837755300114546716) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 91267250511910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244315) (lf 8707773011286746021908) (lf 3244315) (lf 3244315))) (node (node (lf 85835946946058649289785356) (lf 112163272884296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 112163408068740) (lf 119854284357678) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129722662989) (lf 1062964968028889170) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195211) (lf 6936777503711955402790) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 112163272884259) (lf 909828287583830072) (lf 13355786375)) (node (lf 1515687) (lf 85769423388688) (lf 1515687) (lf 1515687)) (node (lf 1835212) (lf 123152819290184) (lf 1835212) (lf 1835212)) (node (lf 141303956054201) (lf 1044909888126124040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143082815497) (lf 878301993364799516) (lf 1044950570056351826) (lf 18143082815497)) (node (lf 7852236857) (lf 9297996766251510611992) (lf 7852236857) (lf 7852236857)) (node (lf 14698520733) (lf 118756651819020) (lf 14698520733) (lf 14698520733)) (node (lf 1958079) (lf 8707601874500905631764) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 100066497790006) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 1134992876326420508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676901) (lf 860290895269298232) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 6567806592340562624548) (lf 3309861) (lf 3309861))) (node (node (lf 10537312397) (lf 963882483530252364) (lf 10537312397) (lf 10537312397)) (node (lf 1035941177349128326) (lf 1008906378532159542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407344877774) (lf 6936606350433440595976) (lf 131407344877774) (lf 131407344877774)) (node (lf 3490135) (lf 1044926380800540710) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 828760195756130354) (lf 1138821)) (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 1116994970222919738) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867123) (lf 972867688592605192) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268778629) (lf 10939269136) (lf 8707773033276978577468) (lf 10268778629)) (node (lf 1548459) (lf 113254932676624) (lf 1548459) (lf 1548459)) (node (lf 186924762021908) (lf 9298167939321234718810) (lf 186924762021908) (lf 186924762021908)) (node (lf 16980598971) (lf 738667312487628812) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 1116978477548462108) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8265069170114444247064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193522637217886) (lf 1044940126843371540) (lf 193522637217886) (lf 193522637217886)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 1116994973108994106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 927843783054671918) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 1062954528037240892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 8707691955289546227748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 972888582132416562) (lf 1409359877)) (node (lf 10805813401) (lf 123158389456992) (lf 10805813401) (lf 10805813401)) (node (lf 13758980237) (lf 112157702848576) (lf 13758980237) (lf 13758980237)) (node (lf 7986896983) (lf 7231952413996934955016) (lf 7986896983) (lf 7986896983))) (node (node (lf 7453250302387237781643) (lf 136352529055760) (lf 972892981386952772) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 702645107840745496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 882810539452432392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025498824900668) (lf 972880883000770572) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 702645114753925252) (lf 113262784528430) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 85769423536156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 118760074936356) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 846758101591228436) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 123158389325888) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 113254932742190) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1062958370959122502) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 891802893958037540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7453367412465659838520) (lf 13221798021)) (node (lf 1876133) (lf 918817891967762448) (lf 1876133) (lf 1876133)) (node (lf 13893198023) (lf 1008918473160097864) (lf 13893198023) (lf 13893198023)) (node (lf 66528306077753) (lf 7453367386077380771848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095354028164) (lf 981874339165716504) (lf 118760544305222) (lf 918820095354028164)) (node (lf 4094107699) (lf 1116976278525034520) (lf 4094107699) (lf 4094107699)) (node (lf 12765696389844702937114) (lf 860285394758287372) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 909407) (lf 1062926485658894348) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 138551552344110) (lf 14429659287) (lf 14429659287)) (node (lf 67623924883483) (lf 918820090991345692) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 1044953870738718740) (lf 3473693) (lf 3473693))) (node (node (lf 10478020865789331144716) (lf 123156241842248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 136347495825454) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 14496464959) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391821) (lf 828753598686363686) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 119859854393379) (lf 1062968271664152632) (lf 13355901063)) (node (lf 1515685) (lf 4295344144) (lf 1515685) (lf 1515685)) (node (lf 7718264915) (lf 138546787516488) (lf 7718264915) (lf 7718264915)) (node (lf 1153058410315055288) (lf 6789068428839538032652) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1224996691971784712) (lf 89620667170844) (lf 129756868542572) (lf 1224996691971784712)) (node (lf 4093943829) (lf 963853888912883736) (lf 4093943829) (lf 4093943829)) (node (lf 16980385949) (lf 105012756643852) (lf 16980385949) (lf 16980385949)) (node (lf 8658067569) (lf 7305658332095684329492) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 1135014320695902262) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 9150503880653881835548) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 909832140437930040) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 6789203550022498926628) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 1008918479804039244) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 918834387058524214) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723052) (lf 6051198663690790535176) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473755) (lf 7231952432688632627242) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 8707709977384637136946) (lf 1138823)) (node (lf 1564815) (lf 1117010366271782998) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 1008908578629353530) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389599349) (lf 6789167505832317108232) (lf 8389599349) (lf 8389599349))) (node (node (lf 2885787659) (lf 112161125400592) (lf 1044953873423073340) (lf 2885787659)) (node (lf 15906201741) (lf 136347495432208) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248672278) (lf 1135043453861691504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 100066497314862) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 1008889886931681304) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922144) (lf 860278799299035172) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3318163) (lf 7231952420594004721684) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 4832362531) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516143) (lf 1116994970222805038) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 891820491177246788) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 8560136017098110894116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 8560235103986494619698) (lf 2483134469)) (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 1679557) (lf 117655261069376) (lf 1679557) (lf 1679557)) (node (lf 16712130803) (lf 972878683709046792) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 89620398587928) (lf 1044953873959944260) (lf 15944059559941)) (node (lf 7717969971) (lf 7526974227183351070744) (lf 7717969971) (lf 7717969971)) (node (lf 136904298930391) (lf 945830694914506760) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249050813) (lf 972885281047347212) (lf 17249050813) (lf 17249050813))) (node (node (lf 85772108734596) (lf 119859854393390) (lf 85772108734596) (lf 85772108734596)) (node (lf 8120705081) (lf 819740898920677404) (lf 8120705081) (lf 8120705081)) (node (lf 1876131) (lf 1062954526426628132) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 972885281584218132) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 136350381572160) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1008918473160097838) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 118760812568650) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 945846089486581796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 8707746009480191049784) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 83570400100368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 113257214492744) (lf 13893165199) (lf 13893165199)) (node (lf 13872496543863466164280) (lf 972886380290555912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154255887) (lf 1116976278524944408) (lf 1044953874362597450) (lf 3154255887)) (node (lf 4094058533) (lf 7527091320773662916632) (lf 4094058533) (lf 4094058533)) (node (lf 16846119115) (lf 860290892316508172) (lf 16846119115) (lf 16846119115)) (node (lf 2105583) (lf 6789140490831622602772) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 107214598045750) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 85769423683612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693605) (lf 93466273767466) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 1044916485195890708) (lf 3408159) (lf 3408159))) (node (node (lf 10537361557) (lf 7516782659) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 8264979114614571089974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484301) (lf 1062977062656868447) (lf 16980484301) (lf 16980484301)) (node (lf 3457359) (lf 7748515307749944885286) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 10939662403) (lf 7305793462074738245692) (lf 13745036271623)) (node (lf 1908921) (lf 119852807602192) (lf 1908921) (lf 1908921)) (node (lf 63228026183699) (lf 9150593979034708475980) (lf 63228026183699) (lf 63228026183699)) (node (lf 2056315) (lf 7748299120674179547148) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 107212853280796) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172407341076) (lf 1134990677303099416) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 138553499271324) (lf 860280997248581652) (lf 138553499271324) (lf 138553499271324)) (node (lf 8658034785) (lf 6789167512429386874900) (lf 8658034785) (lf 8658034785))) (node (node (lf 119307280507017) (lf 107214866546746) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 1008892085954936860) (lf 4094124061) (lf 4094124061)) (node (lf 6912794663) (lf 122610043519032) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 7453286336677250744356) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 1117004870861127756) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1116992771199991862) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 7231790284410349322248) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 7305793452179133595690) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 8560172053591711318066) (lf 1204363)) (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 119852807815232) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389566565) (lf 7231925392399170682888) (lf 8389566565) (lf 8389566565))) (node (node (lf 9597722763) (lf 117660831105040) (lf 1044938475428446268) (lf 9597722763)) (node (lf 1548429) (lf 123151745351696) (lf 1548429) (lf 1548429)) (node (lf 135804250415315) (lf 860264503768612872) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019261) (lf 6936804511016068513804) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677893637) (lf 4295344163) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925158) (lf 1134990677303492632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843361) (lf 860290893927120932) (lf 1843361) (lf 1843361)) (node (lf 3383707) (lf 8560117993903508357140) (lf 3383707) (lf 3383707))) (node (node (lf 3959660571) (lf 112163272884288) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 113254932676654) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860028488) (lf 945863680263340100) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 7453367401470543560740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1062947376379822130) (lf 4630814725)) (node (lf 417827) (lf 138551552344176) (lf 417827) (lf 417827)) (node (lf 1679501) (lf 1117015860944044096) (lf 1679501) (lf 1679501)) (node (lf 16577880279) (lf 7231970428395444469768) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474236461066) (lf 83567178965016) (lf 1044942873474957380) (lf 9887797112474236461066)) (node (lf 92487031319406406267060242) (lf 9297861658262689251352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136354476007638) (lf 105012488208392) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056887) (lf 972888579582279692) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 123158389325870) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 837755296893321244) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 972886381095862292) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 138549404860480) (lf 1286173) (lf 1286173)) (node (lf 6778593349) (lf 113257214492718) (lf 6778593349) (lf 6778593349)) (node (lf 9224444023324234301610) (lf 111058459811914) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 8707908128071660404772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 100066497421366) (lf 8560181064089500958776) (lf 4765048839)) (node (lf 1035927981061849222) (lf 85766202163216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034073292) (lf 1135024762163740744) (lf 15034073292) (lf 15034073292)) (node (lf 136905775456441) (lf 945830696323792904) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 1044953874899468370) (lf 13892706443)) (node (lf 7852154917) (lf 9150404799263056248856) (lf 7852154917) (lf 7852154917)) (node (lf 15101288653) (lf 891789698409218060) (lf 15101288653) (lf 15101288653)) (node (lf 2056383) (lf 7453223277486374420500) (lf 2056383) (lf 2056383))) (node (node (lf 31337759301641) (lf 918841538581725238) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393243) (lf 981870486714122268) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906709733) (lf 118760075051058) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 6936723459416915230756) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638229) (lf 138546787188771) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 1008906378532094006) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 129750157590623) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 891803993469665318) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 107212584452112) (lf 8560172059089269456956) (lf 40133852209157)) (node (lf 32438747488267) (lf 138546786975760) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771729391762) (lf 9298276018015710412876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 666609718449569804) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 981874339434151964) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1116976278525247512) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 846758100181942292) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 8560054943508725055508) (lf 8657838145) (lf 8657838145))) (node (node (lf 119307817394325) (lf 927848738104918074) (lf 119307817394325) (lf 119307817394325)) (node (lf 8389140541) (lf 1134992876326748188) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 101162855161912) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 8707664933691781955620) (lf 3359023) (lf 3359023))) (node (node (lf 778263) (lf 981897979403911246) (lf 778263) (lf 778263)) (node (lf 99740291233317385855918146) (lf 981886979388473402) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 8559955857719852957704) (lf 8255332435) (lf 8255332435)) (node (lf 3490145) (lf 972886382572257322) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 7305739413381651562546) (lf 90119)) (node (lf 1319055) (lf 1135020366734786638) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 918836583665827898) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315731) (lf 6936714436824497684488) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205143287027277830) (lf 107214597963792) (lf 891816088097570876) (lf 9740205143287027277830)) (node (lf 15772115115) (lf 1135009369000722448) (lf 15772115115) (lf 15772115115)) (node (lf 7852417045) (lf 9298167937122211463254) (lf 7852417045) (lf 7852417045)) (node (lf 16980599027) (lf 7453223273088327909388) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 107212853608476) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 918817894384107544) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 945837291984273428) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 7305712375291212873748) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394313) (lf 1008913531397734458) (lf 119307817394313) (lf 119307817394313)) (node (lf 139100906021021) (lf 102258876825646) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 118759873044540) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 7453313358275015016484) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8560181060790966075442) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 1135026963804553306) (lf 4362346513) (lf 4362346513)) (node (lf 13758980293) (lf 963882476215304256) (lf 13758980293) (lf 13758980293)) (node (lf 8121147495) (lf 8560090965708674318344) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476885643) (lf 10939662352) (lf 891820486144081988) (lf 11476885643)) (node (lf 25841409253391) (lf 1135024762163740688) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 860285394489851912) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619388) (lf 828739305035202572) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86321931657363) (lf 4832387118) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 918820090991198236) (lf 4362543159) (lf 4362543159)) (node (lf 942147) (lf 909817291058266148) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 972880883537641492) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957988797898440714) (lf 119857706909760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 136347495432238) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 107759924928580) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 882795694703280164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 8707709980683172020280) (lf 13221601413)) (node (lf 1351717) (lf 819738698689216528) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 927853678659469384) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 8560136001704948105224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 918823944382414872) (lf 8560235114981610897478) (lf 10537246853)) (node (lf 1089971177395601554) (lf 927825091356901400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 738667311078342668) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 1062968268711362572) (lf 1007711) (lf 1007711))) (node (node (lf 10268893331) (lf 136347495456814) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 9150422815860589019164) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 860285396771553322) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 909808496374530068) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 113262784528456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026932878448541828) (lf 123152819290158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 115461539659858) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 6936804525309719674918) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 112161125400643) (lf 972892980581646392) (lf 11208351879)) (node (lf 1368201) (lf 1116978477548142608) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 1117015860944044104) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 6051198665889813790732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 1062964968565866578) (lf 10035172900632860393480)) (node (lf 3825508373) (lf 83567716073496) (lf 3825508373) (lf 3825508373)) (node (lf 16980336797) (lf 1044940126306500620) (lf 16980336797) (lf 16980336797)) (node (lf 9445859000902036996286) (lf 738671710534139924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428896601853558792) (lf 107214598438966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 7896125283639350624284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 882806686598291512) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 6789167521225479897124) (lf 3326245) (lf 3326245))) (node (node (lf 12684861589) (lf 981896879892283468) (lf 12684861589) (lf 12684861589)) (node (lf 1035945575395639430) (lf 100063074910262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946281) (lf 7231754255613330292744) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539287) (lf 6789203553321033809962) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 7231970451485188653106) (lf 1204357)) (node (lf 1564827) (lf 1008923977362178134) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 1135009369000837178) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389566579) (lf 8560027915313891016712) (lf 8389566579) (lf 8389566579))) (node (node (lf 83572078723204) (lf 13086752784) (lf 972892980850081852) (lf 83572078723204)) (node (lf 1400973) (lf 119852807749648) (lf 1400973) (lf 1400973)) (node (lf 186924761907220) (lf 1117015860944175200) (lf 186924761907220) (lf 186924761907220)) (node (lf 16846315739) (lf 6936723446222775697420) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 193520556818464) (lf 1062954525352886292) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227907) (lf 8707664924895688933396) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 1116999922454822970) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532543) (lf 981886979388424238) (lf 532543) (lf 532543)) (node (lf 62129454243913) (lf 1062952873400983612) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 828752499174735908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 8560199075189475590194) (lf 2483101701)) (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 13758980293) (lf 1117004865827602496) (lf 13758980293) (lf 13758980293)) (node (lf 7986896951) (lf 7305739390291907379208) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 138549404860432) (lf 8560235113882099269700) (lf 1155085)) (node (lf 1466419) (lf 6715317487938654404632) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 891817738707189768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599021) (lf 8560136003903971360780) (lf 16980599021) (lf 16980599021))) (node (node (lf 85772108734610) (lf 117658683621422) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023607) (lf 1116978477548290076) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 118758262431780) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 10939662400) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 123151745351726) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 108864469893190) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 972888581192892452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7748515317645549535288) (lf 7231862348606289805445)) (node (lf 1368103) (lf 963853888912556048) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 112157702848584) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515496) (lf 7748515291257270468616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1044943972986585158) (lf 1171471)) (node (lf 3825623077) (lf 1134990677302951960) (lf 3825623077) (lf 3825623077)) (node (lf 14698569931) (lf 801717705861644300) (lf 14698569931) (lf 14698569931)) (node (lf 115457138689183988937637950) (lf 6125057704176870785044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 963856087936139292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 1044940128319766570) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1062968269248233492) (lf 3490077) (lf 3490077))) (node (node (lf 10478020867438799912972) (lf 123158389325896) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 47834058006599) (lf 138546787516462) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484331) (lf 14497079412) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 7305757421183091310630) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 119857706909763) (lf 118759604781112) (lf 13356032135)) (node (lf 1351817) (lf 4832215056) (lf 1351817) (lf 1351817)) (node (lf 6107586579) (lf 1135043453861691464) (lf 6107586579) (lf 6107586579)) (node (lf 1121531562716496056) (lf 6936642381429482881036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1224996691971768328) (lf 85766403784732) (lf 1062977063193772136) (lf 1224996691971768328)) (node (lf 7852236837) (lf 1008889885857677336) (lf 7852236837) (lf 7852236837)) (node (lf 16980222109) (lf 76973599350796) (lf 16980222109) (lf 16980222109)) (node (lf 8658067553) (lf 7748380189865518874644) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 102265520652346) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575931) (lf 9298077833243826683932) (lf 4362575931) (lf 4362575931)) (node (lf 7047274535) (lf 945860937456959544) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 6936777502612443775012) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 112161125695564) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 9150503894947532996662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723048) (lf 6567707497755597504520) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490139) (lf 972878685990748202) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 846774594265645106) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1135024764781297750) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 9298167921729048674362) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 7231889363602151653384) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033271307) (lf 112163272884240) (lf 1062968271932588092) (lf 5033271307)) (node (lf 1548453) (lf 138546787123216) (lf 1548453) (lf 1548453)) (node (lf 12618104422856248573974) (lf 105014367084580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 972875385442549772) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946329107) (lf 107214597963822) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 9150593950447406153752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 860280998322323492) (lf 1843417) (lf 1843417)) (node (lf 3326211) (lf 7453313349478921994260) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161560200) (lf 10939334720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564859) (lf 1135009369000722478) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 909834889686761540) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473723) (lf 8707709969688055742500) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1044953872751984690) (lf 4630618117)) (node (lf 303139) (lf 136350381572208) (lf 303139) (lf 303139)) (node (lf 15906480325) (lf 1117010363385823296) (lf 15906480325) (lf 15906480325)) (node (lf 16712130791) (lf 8560117987306438590472) (lf 16712130791) (lf 16712130791))) (node (node (lf 42332338626565) (lf 107212584632344) (lf 1062968272469459012) (lf 42332338626565)) (node (lf 7718002739) (lf 8264843990133075312664) (lf 7718002739) (lf 7718002739)) (node (lf 123709622509721) (lf 1044940126038065160) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980484285) (lf 882782500563746828) (lf 16980484285) (lf 16980484285))) (node (node (lf 1237015) (lf 123151745138723) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 7527091322972686172188) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 1062939679261450276) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8560172037099036901396) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 136347495456832) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 112157702848558) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1062960575552520266) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 1044953871812460580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 10939293712) (lf 882806689819557944) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 1116976278524854288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 1135020364117164104) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259417144) (lf 891787500795248648) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301739535) (lf 1116982327987077144) (lf 1062968272872112202) (lf 5301739535)) (node (lf 4094058517) (lf 7600878297068635340824) (lf 4094058517) (lf 4094058517)) (node (lf 14698504347) (lf 846753702135431180) (lf 14698504347) (lf 14698504347)) (node (lf 2105535) (lf 6936714443421567451156) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 100066497462326) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 1116978477548437532) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 860288695843356722) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 1062930883705405460) (lf 3440927) (lf 3440927))) (node (node (lf 10537361549) (lf 13087146056) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 100060390490166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930598604) (lf 127556167565416) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490127) (lf 972885282792177702) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133315338247) (lf 136352529055779) (lf 7453367414664683094076) (lf 40133315338247)) (node (lf 1908873) (lf 123151745138704) (lf 1908873) (lf 1908873)) (node (lf 133605361344659) (lf 9298167931624653324364) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615731) (lf 972858892767887372) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422773267) (lf 918841536836894748) (lf 3422773267) (lf 3422773267)) (node (lf 11363716799950966112276) (lf 918817891968155672) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 138553096503452) (lf 860285395295158292) (lf 138553096503452) (lf 138553096503452)) (node (lf 8658034753) (lf 6936741465019331723284) (lf 8658034753) (lf 8658034753))) (node (node (lf 119309428007063) (lf 918836589504331834) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107771) (lf 9150593952646429409308) (lf 8389107771) (lf 8389107771)) (node (lf 16040927463) (lf 1044940129259290680) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 7748434241857140441124) (lf 3244331) (lf 3244331))) (node (node (lf 516123) (lf 1135019267223158860) (lf 516123) (lf 516123)) (node (lf 50033081294923) (lf 9298276005921082507318) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 7305577260705321746440) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 7748515309948968140842) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 882803391284674610) (lf 1335435)) (node (lf 6509830173) (lf 119857707090010) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 123151745351744) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566565) (lf 7305712368694143107080) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 119857706909712) (lf 7453376426261984362564) (lf 10403029131)) (node (lf 1941693) (lf 7516782608) (lf 1941693) (lf 1941693)) (node (lf 119311441748119) (lf 860268901815189512) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 7231952416195958210572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677893637) (lf 10939269166) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 9298275989428408090648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821465) (lf 882810541331480612) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 8707691946493453205524) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 113260637044800) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 117653516058670) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 118760409915460) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 7748515306650433257508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 7231970454783723536440) (lf 9463472261)) (node (lf 1351843) (lf 1135043456478969976) (lf 1351843) (lf 1351843)) (node (lf 15906480269) (lf 1135030259721961536) (lf 15906480269) (lf 15906480269)) (node (lf 16577880247) (lf 7305757404690416893960) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474035109892) (lf 89620398735384) (lf 1062957271984472132) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 837753097467314200) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159866687640) (lf 74774576095240) (lf 123159866687640) (lf 123159866687640)) (node (lf 1056879) (lf 909804098328018956) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 10939662382) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 837755297430192156) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 860290894061338662) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 8560181044298291658772) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 138546787147840) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1117005965339246638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 118761350226002) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 1044925281288912932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 13086752803) (lf 891813889074315320) (lf 9597689991)) (node (lf 1368229) (lf 85766739034128) (lf 1368229) (lf 1368229)) (node (lf 1687756) (lf 1008926169741606984) (lf 1687756) (lf 1687756)) (node (lf 136905775325369) (lf 1044953869933412360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706439) (lf 89620667023388) (lf 1062968273408983122) (lf 13892706439)) (node (lf 7852154901) (lf 9297978751853001097240) (lf 7852154901) (lf 7852154901)) (node (lf 16980386011) (lf 909832137485139980) (lf 16980386011) (lf 16980386011)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 981884785264377910) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 1008892084880998428) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 1044940128856637490) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 7305658340891777351716) (lf 3178789) (lf 3178789))) (node (node (lf 10805813397) (lf 138546787188803) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 100063074844726) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 5460866824533992112136) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 945847188998209574) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852274697) (lf 89620666875920) (lf 8707746011679214305340) (lf 40133852274697)) (node (lf 58827831894059) (lf 100059853537296) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970752647314) (lf 8265123242996786741326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332443) (lf 6567779557548658819084) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403094675) (lf 1008895937198424092) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1134990677303164952) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 765693308298412052) (lf 17249050873) (lf 17249050873))) (node (node (lf 101715094446217) (lf 963872585778118714) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311901) (lf 9298275991627431346204) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 801730901410463780) (lf 3408175) (lf 3408175))) (node (node (lf 778255) (lf 981897981551394894) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 1008908577555349562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403)) (node (lf 3514795) (lf 118758665257002) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 972878686527619122) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 1135020368882270286) (lf 1564833) (lf 1564833)) (node (lf 129206509478091) (lf 1008908577555415098) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315699) (lf 7231862342004387381256) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740205143287027277828) (lf 102265520603152) (lf 972888582803505212) (lf 9740205143287027277828)) (node (lf 1053944578863022218) (lf 4832362512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852302357) (lf 1008926170815397978) (lf 7852302357) (lf 7852302357)) (node (lf 16980599019) (lf 972867688861040652) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1116978477548199964) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 9150503878454858579992) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827023) (lf 118760074805268) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 7453286327881157722132) (lf 3187075) (lf 3187075))) (node (node (lf 119309428072601) (lf 102265521045562) (lf 119309428072601) (lf 119309428072601)) (node (lf 16980091037) (lf 102259413696558) (lf 16980091037) (lf 16980091037)) (node (lf 9076870068535266164902) (lf 1044938474622804028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 972878685588095012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3506545) (lf 891810590539431986) (lf 1089541)) (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 1679563) (lf 981896874993221696) (lf 1679563) (lf 1679563)) (node (lf 8121147479) (lf 801715508247674888) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 13087146000) (lf 972888583340376132) (lf 13624369291)) (node (lf 61026049810471) (lf 1135030259721961488) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 860288693024784392) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227553852) (lf 7231970430594467725324) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86321931657349) (lf 13086818350) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655833) (lf 927827290380156956) (lf 3825655833) (lf 3825655833)) (node (lf 942115) (lf 945860936114782244) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 8560136008302017871892) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 119859854393408) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 138546787123246) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 972886382169604132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 846777892800528440) (lf 11074183301)) (node (lf 1315106069256880132) (lf 83567178874896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 963882476215304264) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 13758472325) (lf 918841536568459288) (lf 1044953874094161990) (lf 13758472325)) (node (lf 1089973376418857106) (lf 1008889885857529880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694811) (lf 747674510333100044) (lf 67626072694811) (lf 67626072694811)) (node (lf 974959) (lf 118756651991052) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 136352529055790) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 9297996768450533867548) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 860288695306485802) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 972892978165727252) (lf 3391773) (lf 3391773))) (node (node (lf 10478020867438799962132) (lf 117660831105096) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125357547602052) (lf 1117015860944044078) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824881924623630630988) (lf 115456506323026) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293515) (lf 7231952430489609371686) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 113260637044803) (lf 945857084602859576) (lf 13355835527)) (node (lf 1908903) (lf 1134992876326060048) (lf 1908903) (lf 1908903)) (node (lf 6107619411) (lf 1135030259721961544) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186392) (lf 6124985642184786214924) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1224988445433233416) (lf 878304192388087836) (lf 1062977069904658536) (lf 1224988445433233416)) (node (lf 7852204069) (lf 918817891968090136) (lf 7852204069) (lf 7852204069)) (node (lf 16980385997) (lf 1062954524816015372) (lf 16980385997) (lf 16980385997)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598984) (lf 1116992774085738550) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150619963546) (lf 8265060165114212745244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1062977070777794724) (lf 882810542673657912) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162407) (lf 972870989006585892) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 981896882039767116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 1116992771199664182) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084186217) (lf 972854494452875272) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359067) (lf 6936777505910978658346) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 972880885550907442) (lf 1335429)) (node (lf 1237135) (lf 117658683834454) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 9298077849736501100602) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389566579) (lf 738665113464373256) (lf 8389566579) (lf 8389566579))) (node (node (lf 1138699) (lf 10939334672) (lf 8560235109484052758588) (lf 1138699)) (node (lf 1941675) (lf 123151745286160) (lf 1941675) (lf 1941675)) (node (lf 1761367) (lf 1135030259722092640) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 765688910251900940) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893651) (lf 1134996726765027356) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957927) (lf 963853890657894424) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922144) (lf 1062930883168428052) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3252619) (lf 801722105317441556) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576596) (lf 1135009371618508858) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516155) (lf 1008908577555300398) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 105015977869372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 7231970443788607258660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 909824989048946738) (lf 4630585349)) (node (lf 15100813465) (lf 1117015865977405536) (lf 15100813465) (lf 15100813465)) (node (lf 15906480331) (lf 1135019264605519936) (lf 15906480331) (lf 15906480331)) (node (lf 7986798647) (lf 7453313342881852227592) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944059559947) (lf 138551552344080) (lf 8707809066472044118084) (lf 15944059559947)) (node (lf 3959873587) (lf 702645109048705048) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 909832137216704520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598973) (lf 8707709956493916209164) (lf 16980598973) (lf 16980598973))) (node (node (lf 83572884127876) (lf 117660831105070) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136281) (lf 1134992876326207516) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1044940127917113380) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 7453367392674450538516) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 13087146048) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 7516782638) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 108859436556358) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 8707773020082839044132) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3473791) (lf 972885284000137272) (lf 1105927)) (node (lf 30239724199943) (lf 981868287690473488) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893197967) (lf 1117004865827602504) (lf 13893197967) (lf 13893197967)) (node (lf 113643749955258445950943288) (lf 972885280778911752) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140973579) (lf 89620399128600) (lf 1062958371496099910) (lf 1140973579)) (node (lf 3825623061) (lf 819738699360550936) (lf 3825623061) (lf 3825623061)) (node (lf 16846119123) (lf 860288693293219852) (lf 16846119123) (lf 16846119123)) (node (lf 2105595) (lf 6272631656766815633428) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 878304194132918326) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 981870486714056732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 1062954526829281322) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 118757188861972) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 7516782627) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 1135043453861691438) (lf 56630151028807) (lf 56630151028807)) (node (lf 16980484325) (lf 14496464991) (lf 16980484325) (lf 16980484325)) (node (lf 3408207) (lf 8560136018197622521894) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 123158389325859) (lf 1044936276405190712) (lf 7305658333200028598407)) (node (lf 1908901) (lf 112155286683664) (lf 1908901) (lf 1908901)) (node (lf 50033618214931) (lf 8265105227498765598796) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445854497302006923448) (lf 7231790286609372577804) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1204243) (lf 107212853215260) (lf 1204243) (lf 1204243)) (node (lf 7852236821) (lf 83570400428056) (lf 7852236821) (lf 7852236821)) (node (lf 138553499271372) (lf 860277698713649172) (lf 138553499271372) (lf 138553499271372)) (node (lf 8658067521) (lf 747678909788897300) (lf 8658067521) (lf 8658067521))) (node (node (lf 119307280507029) (lf 107214866481210) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798663) (lf 118759604346936) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 7231925407792333471780) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 112163273179212) (lf 778273) (lf 778273)) (node (lf 1477220814650114056) (lf 1008906379606097974) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1990771) (lf 6789068426640514777096) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 828755797709619242) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 7305793456577180106802) (lf 1335431)) (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 112155286896704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121131109) (lf 6789203534629336137736) (lf 8121131109) (lf 8121131109))) (node (node (lf 2885902347) (lf 113260637044752) (lf 118759873216572) (lf 2885902347)) (node (lf 1351821) (lf 112155286896656) (lf 1351821) (lf 1351821)) (node (lf 103367511432038389123694614) (lf 107764958093380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298289549712696230074) (lf 8707664920497642422284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946361877) (lf 102265520603182) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272225) (lf 860285396368900132) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 7748461254658811691028) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 4832387136) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 4832362542) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 909834883244310596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 846766897684250660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 118759202127922) (lf 2483200005)) (node (lf 319523) (lf 136352529055856) (lf 319523) (lf 319523)) (node (lf 13758931085) (lf 1008926169741606976) (lf 13758931085) (lf 13758931085)) (node (lf 16712130775) (lf 8707691939896383438856) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143965709) (lf 819744752580083736) (lf 118760410087492) (lf 42333143965709)) (node (lf 7717937171) (lf 702645112269930520) (lf 7717937171) (lf 7717937171)) (node (lf 136903762043033) (lf 1062954524547579912) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153060609606910140) (lf 972886380558991372) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677910035) (lf 123156241842222) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 8264961085922410414108) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 105014367256612) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8707745989688981749780) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 136352529055808) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1117004865827602478) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1062960569982378058) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 1062968270321975332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 107212584542232) (lf 7748524324844804292664) (lf 2617368583)) (node (lf 12282290311) (lf 1134990677302771728) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092016033906830) (lf 1008923970718318664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710125199416) (lf 972888579313844232) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239495) (lf 1116976278525206552) (lf 118760812740682) (lf 3154239495)) (node (lf 7852236851) (lf 8264961083723387158552) (lf 7852236851) (lf 7852236851)) (node (lf 16846119067) (lf 882810539720867852) (lf 16846119067) (lf 16846119067)) (node (lf 2056439) (lf 7231862348601457147924) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 107214598111286) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 1134992876326354972) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 882810542271004722) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 6567788577942053109796) (lf 3473695) (lf 3473695))) (node (node (lf 12684861595) (lf 136350381572168) (lf 12684861595) (lf 12684861595)) (node (lf 98531217821732469624815622) (lf 918834384642506806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 127551134302303) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 882796794214907942) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271621) (lf 136350381572163) (lf 7748515319844572790844) (lf 13745036271621)) (node (lf 1044936279761125512) (lf 7516569616) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1089990970954113218) (lf 1117004865827897420) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615723) (lf 8559955859918876213260) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570256915) (lf 927831143905607708) (lf 5570256915) (lf 5570256915)) (node (lf 11363716797751540088852) (lf 1008889885857742872) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 138553499156636) (lf 860288693830090772) (lf 138553499156636) (lf 138553499156636)) (node (lf 8657969249) (lf 7231889370199221420052) (lf 8657969249) (lf 8657969249))) (node (node (lf 88520954912905) (lf 918841538850160698) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 1062954527768805432) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 972875387053162532) (lf 3309867) (lf 3309867))) (node (node (lf 778267) (lf 1135019269370642508) (lf 778267) (lf 778267)) (node (lf 58829979639883) (lf 102259413745722) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 7748299118475156291592) (lf 7986896979) (lf 7986896979)) (node (lf 3440993) (lf 972885283060613162) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 7453376416366379712562) (lf 1597579)) (node (lf 2214797329) (lf 119859854573658) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 7516782656) (lf 59928551710733) (lf 59928551710733)) (node (lf 1024117) (lf 7453286321284087955464) (lf 1024117) (lf 1024117))) (node (node (lf 13624254603) (lf 119859854393360) (lf 7748524331441874059332) (lf 13624254603)) (node (lf 1941645) (lf 136347495497744) (lf 1941645) (lf 1941645)) (node (lf 135804250415303) (lf 860277697908342792) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 7453313345080875483148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 204821) (lf 4496818222) (lf 204821) (lf 204821)) (node (lf 9076653869361651826838) (lf 837755296490569756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 891817740586237988) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 828743703081713684) (lf 3211529) (lf 3211529))) (node (node (lf 3959644179) (lf 113262784528448) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268288241696) (lf 119852807749678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016101) (lf 1044942878508122180) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 972885282657959972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7748479288848530505784) (lf 10000343173)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 15906480325) (lf 136347495825472) (lf 15906480325) (lf 15906480325)) (node (lf 16577781975) (lf 7453331357280361742344) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474236461060) (lf 83567380529176) (lf 7748542346939895201862) (lf 9887797112474236461060)) (node (lf 133603213631667) (lf 83567179055128) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570648) (lf 860268902083624972) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1056863) (lf 972892977628856332) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 13087146030) (lf 3691175955) (lf 3691175955)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 945860936248999974) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 891794097865015316) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 138551552344128) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 1135020364117164078) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930667) (lf 118761349439570) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408201) (lf 1062939679798427684) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10134560903) (lf 10939293760) (lf 972888582535069752) (lf 10134560903)) (node (lf 11208532105) (lf 918820090991050768) (lf 11208532105) (lf 11208532105)) (node (lf 15034073292) (lf 119854284357704) (lf 15034073292) (lf 15034073292)) (node (lf 141303956185305) (lf 1062968268442927112) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 113259295359110) (lf 107212853067804) (lf 118761349611602) (lf 113259295359110)) (node (lf 4094107685) (lf 837753097870065688) (lf 4094107685) (lf 4094107685)) (node (lf 15101288605) (lf 909804096918732812) (lf 15101288605) (lf 15101288605)) (node (lf 2023615) (lf 972867689397911572) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 85769423749148) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 1062954527366152242) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 972868789983297572) (lf 3195173) (lf 3195173))) (node (node (lf 10805813389) (lf 138551552344136) (lf 10805813389) (lf 10805813389)) (node (lf 1035945575865442498) (lf 1116992771199598646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 6051162634893771505672) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 1062968270456193062) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 107212852920336) (lf 882808888842813500) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 100060390408208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 6789140486433576091660) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7896125281440327368728) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 6789203541226405904404) (lf 17249050849) (lf 17249050849))) (node (node (lf 119307280490633) (lf 963877535123947578) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 100059853537326) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 6936804524210208047140) (lf 3457327) (lf 3457327))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 102262098100282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 666607519426314248) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 1044928579823796266) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p33098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e48b1906b0ac2413c027801b20da10748c6d05f22eb14c4297848122e945e68b1906b22d71514836804f0ac2413c8b091590f621c4c3b185631f0e467487e5163809e41b42a291af1f0e1594827918d22c245643d5870722c6417c054809f1fda3a8401a916aa2b30e9c1de80351d4202748ac51638b4a013c8d78f870aca413c8c683a7011e006c009906d0a8a1f0440083ff088646c482c856b0a52458c8bc904123671a7c2e551b18a6214ac1f15179847208ec7f69179200d458e1d3808f003614c429788130e0e1f0420084c50902458a8d7c5bd009e162412291650acd46b64098837100146ae1d585a50a51468e2f985f520ca042c803404f809e41b413691a31f0d46a61328fc8a34f10cc27a51a58b4a17228d1c5330a620bc416d8f19200e00fc07f8024a33f467c83651a1890e3c648cfc481020241928cdc5a70b910a86115818e809f013c8cd9041233e1594827803505423a828cfc04f1f0e00cc750919b053641028cec5630ac23e1c01d904ea337013c8cc8f870aca413c01a82971d414666176906ca32f15141de87ab0e0e20042b1906b0a5217442fa869f200e45e482045d1877a172c1e1c7af048f20ac40b404f809e457c0308fc9046e1514123404f80c6416402780150ba2413c1e191958aca3e1a1e1c015009e018c82c85d1209e1584835875d0e0e20043b380611f9208dc2b583a920da1514299852f04aa0bec1e18fed0b4e465429445d18eba1c1c3da856b075241b4298852f07ce0f5c247848108f641921e1c06320b215ac3ae8707009e1d8c38987b10f6a0ea42a283c320d6158414985d1209e3a841f383d5077a110c20e915120bd0f0e03190590ad601847e4875d0e0e1d9c027823704aa0bec1228801075200242c485450a6216f42b391970a52169482f84250785465e00a906d0a6614bc8cac5f523270b1480351878076461a8b7d16f0ee146463d88713231f1d8c87e518d8836108482f809f1d41462e0f1804301954626221844b20b215ac02a83d4a30f151487e51859f0e16f483682350a8a14cc29783b70842159c8c282f1200e3c6417680ff058e41041a183551fda024c2d382810ee21c1c409861f0b9546162af91839f0e460616d906ca2ff15b48bec25d1f9145ee3218155063945e6299852f06aa0b1a8adc09d22b545868b0906ca2ef1f04383875d21f94586297801f003635c46b9848709023c64832847d036a45dc82c83e922c238cc8ad8ea0a2ef007c297801b08fa06d423d852b0026002c6b88d7307c6129406d821503ba04c28b0c3e922c238ca8bad06522db133423e516b8472023c2b2855f0ac6413c834906d20d60e9c2d3916d1d42027c82f9175077a1eac38387c108020ffc262844322d545d604e8d711ae60fb47199173a2b6121c78c51718f8245be41b87aaa2db157c8348565209e14ac00f801322da0f9c82c83e30896004c005855f20d21594827916d0a56007c1f3905907c6114c056906d04f2006c24380ab1e3206a4098516d8ac641ac2d38565209e0e9c83683bd0f5e1c3c40b85cb0d3e0a54820516b8a56004c00f83e320b214bc3d587071002006c2af906920da15ac29485f322c545a622583e2a2cf09d47195165803e002c21983c2a2c711f48325161836a1314009800b011a023c6b88d7302ee05ac10a80a30142417c7f683ab047216a48b0904f22c615142b0856520d63e1c20f80330802091c3e088370eb9458e00f800b078d45862d483ab083a10043e087070eba45748afc26d1f0d457601a82390ab2091a8adc0130016026c8ab808ca2b30e9c2438f190036002c6b88d73077a00d40178ea11c66078c04d812b22af05dc0b58214a2ab190c0aa84aca2a71f0441b872682671d043fe8832825b04cc006812c8cbf196432f86e4a2a30ecc2dc80a90825453e07e80fb042945362cb913da27a1d9a87ac43522711dbe0e781d90182085407d823f019600940e781d921e91c5e38b876ea2971db43ddc7f10f75452636685ed108e451e424881ca28b20dc3e05143875e0f228a0c7070f6944fe3da913d906e202a89dc29f1f6d44e61d783c2a26f20dc3b85135803604c2899c7850f8544b62d3912ca263052c10a512f8ad60f523dbc70b10191e1638587b68ed31da441c8784a25b204c2e5512b87fe1f1c3bb51298b96449e3e088371025449637585eca24720e43b451218aba447e1d784370789447607f81308f8f1c4c3e3511b8ed220e43b95119875e0f1a88bc8370ecd44564158774a2270404098511181da443e3fc910d904a1cd2885c14f02a600920a6c151029a0092884c147028a009238dc0d301d50e861c683a08e33176c37b84fb01a6089c28887f30ff21c6c38c87e70e6a208c26580e9083e17aa5efc0ff05892b6e56d8bdf066a0ca45674bdf95b62f7c1938af095b70ccc192833115b5441e11581490325418688390610842412a883c41f083a414a882c42120e9440e1f383ed1ca543f611a8246a1f708fc29b82bf04b543e687d90f921fa3e5c1669014a2031b54367828306cd43ee87d82e305960b7c7be50ff88ce278a87ec2d105ce3db287cd0f921f743ec16b82ed1ed543ee7c682d3201543e67bf900105b6411a87bc06521eb01a410a50f3808604c2878d0f121e600a40168e64a1e743c46f580331bb943c60158031006e377a877c229073d) (ReplayFast.packedGroup 6 0x3e042438f8c8ea71d4c0ff47e38ffa1f8a3c6c8310f193f760d581e69ddb3bb47ee51ed872e18e40a4831ca3d713e437d850ea20306cc88051e98df604648e8915923c9479e1b791da9fa73f4c24284811e653f4e7a38487215511ee1da847a9ddb479c77684871fa5479e24284811dd1479610d836f23c7066c0e350ad890e121485651e18de613f48ec84670fce1fa4424883f0fe61f7428781eb0925477e37991dda3a208743ff81c70e9f1ea43a751db845247228ecc1a30d06119c26451d78d160d8a289c4f90a250f1e02083c6a3ab0e5c0a48318a3a71fdc417c831105d474627c821d0a1d473e20d84211d7911ee304847aa39b06a406081e69fbb3bbc7ee84831fad472e7959091090641fa23dc10b08f5472627c86fb0a1e1ed41d04365872a0d928e3c2010412062a3bcc79b0ef10f2602583c8a38b040423e457f8b0615fc37251c38456062a8e0c3b5020211ea8dfc68b06c946f61da847a901f15ac02a85970106203c391c7f10e4546ee1d8857907c5451e2f6877ba28e1dea8dcc0d3055546de2b885f9060a14a412a871710110d9e1ca8366a36b0e543458366a36713ac8d8c4ed08c546be37491ad8c2a1a928d5c54b0b2d468e11c80930501431e86390b307d64282863c3ed07d2431a8d0c0470251467e36b86cf0cdd467637586a4a32f052c256512b875616a48959192a32b0804104818ca32708e404c82808f631fc43d8518d840208240c951898a6a14dc34b47758246071a39ac2270dee13e42ed839301a60d0c3f987f9109220943a8877b108e1cd44119187055603a407585eb0bda09e42b68053012600a42d3854705021ddc3ba87f110561c44402876b000e14a412a813f0c5a07fc36681970ce60d9a8c3c5db0726034c15451858dd619e42e286a70bd645fe41e883f103d45e6377839ea2eb13e437b85108edf0324060876f00ca00928b9c54f236545b689b875c8cc31a1c37e86e48cb7196c33086e4832b06542ab8553217906567d1854f1f4906460c8820303290c2e1c8830aa2d70a443d64767871a1d9a8b4c02f077945963ce916390921dea8acc7f51ae720fc3a348398296064a343c6870d0a150a40bc1f301d120360ce84ca8ff7176c2f647c1813e10523dac7a50ee31ff43fd476784520e8a38fc68303460d3a1e2c04907891c4e304810b05891c3e29491ad0b951c1e2b9805b07ad158e87e855f810214863af829190721c7a027c521009e41a42ae904f0ab641ac2b1804f20d241b438790410eba1c1c3e0855d209e157c2ad906b230a3a841d385310a5e46842408d7320ca417c23e85a5098a100404c82911fd91c3e3b0870f102e013c834855d209e41b42ad906b0a8a1a7c38985cb1ae6169482f4713809e41a4836855d209e156c835841b1ae6417a2b1c41b0ac6417a2e3c03d0195158e02790690aba45648274521809e41a42ae904f0abe461c7c344a5883a4672027c04f1c66158c7c3823522c6148482f906d0a8a14cc29784a50ac241ac2d290fd0eba1d84383870f0ee2205c2e385cb083e3a84146829b1fda410404c8281068a0d0c803871303c63c6424282c702164192389c04f1c66458c290905f094a158483585450ac63e1c87e87610e1e205c2d285c70b96107c750804508324594065470b82ae020a2e3c04f1c66158c7c391630a8a12942b0906b21fa1d8438787290eba1c1c3e0852120be41b434f90410b8e0a6c75045c78d3216941d58095083e100405e84c50376469a252c04f1c66158c7c391630a8a43f4385804f1c66413c1f685890ac6159c8b1852120be0eac83685450ec61c4c3d883bd0832107424384810b8e3a8478c90650086078c8cf84a50256064c11785cf09ed1c2e827906d0a6214bc24384811e3241948cf847a8b8f013c719904f07da41b42a290590ad6171c383870a8b8f202c2e3470b809e38cc82c8055209e0fb48b1852120be0eac3da912f0ce3110c22e45c78c32165a2b1c04f1c66159482783ed22c6148482f83ab0a8a158c835841b077a1ebc38788170b4a19c43b385c68ce31514836804f1c66458c290905f0ac641ac2b2904f07da0eac20d83bd0f561c1c40087ad0e1620348be82370ada46ac30585968cdb19c4368866c8ecf45ac2b1906b009e38cc2b2904f07da458c290905f0756151420d83bd0f561c1c400876720da14cc297825d22d23f242c5805304aa46ac17d85f52346464a8b5c23722f945a62a2804f1c66458c290905f0756159482783ed0ac641ac20d83bd0f5a1c2c406917f0b2d458e017802d232a413a290c5210a6214b48b183a70752413c82c84250896104a8b1c521009e38cc2a285310a5a456482785651f0e109420990fd0eba1c1c3da918908960fac82c5161848e1d828acd06d1ae7121c2408f1920ca04048ba4521a0da006c2909175209d14860278e33013e3a8401480a91fda08e400d801320da1514298852b0aca15847c3906b0b4e43f43ae87071002148483283ad0be614a42b5916920b11486298852f22d9013e027852122ca413a290d06d009e006c290918c9ae345043d54521a0da013c2908ea1013a35c46b991728a430edc83691630bea401c29385250a461484027808f003616242a285330a5e10748b0916b22b2159c3d587070ee245e47f6828106860b1a8bcc035232d458e8b1906b22f2467614f8ea0a2f3)) (q (ReplayFast.packedGroup 6 0x2e439687b2a5a70a0402987110eed493e089924ea4db0c9c93652d18b2e4b3e3db87aca59b1a4c1428366a59700fc8978024a593425c792848720f14b1e0209138a58b1cfc3d083a2a58716041f252b585064ad28ffd1ff088d4b0608c81c4a57f1fa43fa52bd8742072495dc74d0f494ae641884caa56f171494352b5857a0092959c1a703520092958c13b02cd4abe18a82c48ea344343a852ad849a0c7a3e7c7e90f9d4aae40e85eaa553499407552a7835646d2952c51323e205a2951c0e9254344343fc91f88e33068c3418718a53f1cb440d529d850e0a8a94dc3f50f9a111a94cc63b0dc94a5e1fa92958bba111a949c6030dc94a462ee82a8a51f165c946c7b70ebd4a2e3e38754a51316dc143528781a6176c429523186fa48c28ffd1ff01d14a1606980e8a5071bb4289528186fa494a93fc73523f149f610c91c8a2631414898527b8dde49e61d086a724ef20ac3cf5275824e049401244958fbe1252939c4b5107149c603e80eaa4df08a41b591c8a40b48142f5526d844e01f428991f102cd49ae2ed9242a4d31dc42895267808a44e2921c6f92485499639f8732a4c707cc9225261a21e144a92fc0e9230e49768b1872ea4b7083c0c552598d060fd42655257829a0c7a92ac0d90891494e10d91c8a4a31a5426c524f8332071a926c63102861252925c1490639484e2ec9212a493035422483eb0bd9491e0699245874248640745243a43e490690485eaa4531714375819d0cf20fd43539229099548fe3f38744a47b1d3c422523b83461a0c1a85239839247ee8fd80e8a46f0814107818ca46b052418f51b9a372144a40bc817039148ce2b083c0a4631bbc1d0522f8bb2111a916c58507c948ae0ce8679099548a63cd8842a44f45842e55215843a4852912c4090155488e8b182a8a44304640e3521f8436487637c83a0a4371a9c36185eaa4331cdc3d252178df60e8290ad1f922b20722909c0d5088d484688680eaa41f208c2f6520d83924564289520b8bb20f3422452098f4e20a23a0c7410f49481e0ce867908ce1322902c51324071dc4413520190a203aa8ffc7cd0e5d47f62ee82aaa3f744343a551e18cf213228ecc20f032546e635391b790561fd28bcd1f922d3443c07547798ef21d5a897c05d00be0852895c7110ea9444688891f8a1df07fc402485381d217ac428c7391051213e06a80ea909b042c30482c69097002400a8130909320ac35548478d4a153c3534735872a1cd23b7c0430edd17461d385d0907f189c8f0483d846e46da407c3eb101d158e01685628a1f1bcc287483789f64762418c099225520961c991b8901b0e348bc47fd874e45a23f8c4fb10191fb61d4912e87470e341d142a987260aa2140c239050109fe11c827e88070eac201471b844a1c6a1e8c3a907a10f5e1d483d6861b0e441864255846e0952129c23704a50aae1c982aa87ff0eac1ff430987220c221a6c38f06990aee11d82ba8f530e34877439f871a0e7a1cec38d07390e6e1c6839a877b0e9c1de43d387520f4a1eac3a907a90f661d483d8899713ec265444789fe111a3a3c7a90e8d1e9e3d487a68f331ea43cc47838f521e0a39cc7a90e7107fe3fe81fe8e9b1ff43a647d58ffa1f523cdc7fd0fd91cde3fe87368e831ff43a040078f36001a3b2c79b0ec91cb63cd872c8e4b1e6c39247118fe21c42395c7f10e55208e41288228fa720943e9477f904a1dfa3edc8310fb51e2641887888fbf20c43ef482b907e20f23f4c83f0fd11f6641f87d88f9720fc3e54791907e1e42400c84910011c5642487148fcf21243f347cd90921f323c7c8490f1d1e2e424878a834b20ac0d247c590561f12394c82b0e511d6641b87588e0b20dc38246cd909e1b32404c8530d99201e42586cc900b21443664803909a1b32400c8470d9914a640285288eb7200c2944759900214a23abc8090a511d56403852883ff1d640ff47518eae07fa3a3c75b03fd1d0e3aa81fe8e2b1d440ff41a58e860692003c715000d1c4638880068e1b1c3400347098e12001a382c705000d144610e84f90a221fd441f87470336071c41e867b0d4a1fcc424878f05ba0d3a1a9c38f06a50d3e1c7834e86a30e3c1a844c989f61322249c4fd0925125e27e8496892b13f424a444989fe11221fec3ab07f910061d5840087f70eac1fd450b89f2142a286c4f90a1947ae11491eaa3af0e548eb43c7875e0f1a1e4c3af0791465e2829196a37f0e548df51c5876a47128fcc22722e91d9e37d8766a32716a48c947c187661f0238fc38f0e3d1c1e1d48706878b0ebc1e2511f808a447a8fbc55d22312f7e024913888af141c22b43c1875e0f0220bc3b3082d10461d98410881f0ecc207450384862f7a18dc39706350c7e1cb831e86430e5c1904477876a11da1b4c39506d10d8e1ca836286c30e541b0425b847e096a160c24305810b1612182c488ff0ed423f4479876a11e21f2c3b107c912c628284b0895f141425744ad8a0a12b218cc39706310c761cb831c8593090c16442c384860b0a163c243058d0a1e120828687c70ec41f143df87620f7a1f0c3b107c1104e1d98412882b0ecc20a447d876a11f2254c505095112ae28284aa89b3140c26c51ed867a47b28aac50522a91c4e1218712a2f70e5c8bd5121808a44828fac1e5025947ce0b191f18fee1cfe418873ea3df) (ReplayFast.packedGroup 6 0x4e6c1f683e91b510186678826700c14efe01d802f193d4ef629e82869b2b078c0654d49812602546a493af1b290186678825d00c14eee3dd87548ef316a43bc9192a75b00bc3d987ad0e4a1edc041832f235532b61f383ed195901869d6806127734ee42a6854b1a394ee66cf85591a5d01869d6806119e14ede29a85d4a76b0fb48d553b384ca33c29cec03f02fe02329b5c13d034e04ce0998162a6ab4d443bd882499df33bc2438d369b5b06ec27b40618bf201826bcc48719dd355602a80828fdb024c9ce45f99aea17e468b8d3705ba0b5c6778d1b0d6a1fb264ac15726d51fb61ca93548bf332542fc82d305b20b343f64d158012005409747ed9b1e34446bc81e525be37322fccd751ac101860308d750fda17e469782db1ab917e66ba939b192a347c6998d170bea17e264acd7505b60b9c1318d548fdb347416d8d568bf3099464f8c950ad608ec1d3838b0bf2348c9d78d150b4e1fb43aa406180c237549cd8dad1b4635d468b8d5f007643f48ff8ca584ca32929cbd1ff21f935d61ca839705860b0429b801504b52f461f383ed17a101860308d2f04c6349e1668d74995f024c05c4c998a2a118a030cc99272e018415ac265195501860308265196d018615a8caf275e01842d393b280c30ad465780610bde17fc6934caf84ca32ba693c03b27360e5c1328cad19620f9c87e87630f620ef42108d271935018601d83a700c208ec9da42b580760e9c030823b0836169415a93b5a7621d5a030d39b072e15a42b5825b00c232b25e8c26519590ad61ca8397056a0acc5e853b384ca328a9cbcc9904ca327a64cd39b193146468c883bc8bf300bc2b583eb00aa0ea411d841b0b4a0ef43d587b30f5a45043ac87250bf1349e266809f08fa105400a853504b51fb69d78d150b4e00bc2b583eb00aa0ea411d87bb0e461fb41eb80830886123c0ab93971a56133428a8d27097e17fc323875910164d828ffc02f07d61d8c3d887fd0842106c8ff53b18eca43f28ffc56b07d601543ae87630ebe450439187b70fda020c0408595043e03542f291fea75f0e549b8c5b901520a1a64cc3950716368c6d68c991a6e37641d3803b07da01542b593af1aa24ec43fe8421083633ac6dc809f26e14ec61cb87b30f5a1c943db80830b2e055c19a8647068235e29d7c56b00aa08ec2d390fd0eba1d8c3af91410eb21c8c2fcc7b70fda0f5c2ff85fd0bf2020c2ca85970bb24ca437887e310094eb667883c1072e14ac12d800922714b6696c8596a757169c3ac53a984ce33c29d3c5a907fd4e960069142a74714d420945218a4243f29d0c7850e114e7e8a087eca73b1c443b1539b872e4e662c2806d04b54e5e1cb840f082214d4009825aa72b10dc5ef5393811a4e4600980caa71f4aec0e3538d812a1d8c39580bca717112c8a843d18ad60f423e0c4cd0f814e2603183e4a70f02642d48400a70b025405e5383801a006c06553818a2a13da9bfc06301194df62ae83c0a6f70e541cb93798216182416453778b5e17529bac55d1a8301048a14d3d8a2a130a69dc04923ed344e3c1880899e334ec6788d131a7a0bbc6a04d3b9a820e5c1ca92f11a76344c16b8d3ca6e7024c05e4d3f8b4e468a689cd3f052a344a69fcd3f1a760b6c6a053718b720a1a9b7c1e321e54db636a86df0ccd4dae3238340a6d3145425e53678ac210fc1e0536587d615ac02a83d6a6c71b5436f8668a6c30f9c2b591aaa6bf12648e0535d89324d6e2bc83e4a6b30404097535788660f0269fc395072e1c4c9788d3f19e212146a0535583ca0e229a9c55d078d4d462ed85eaa69f0dec406534d871e19ec400534b86ea0dec5fb53498df249161129244951708a41138a8aa527181c94943098c520abc1948308a68f19ec35353458a2a116a9a1c6270c994a5606c9294a6831084799533f8296063299ec6790dda0874941837f25d54be611380d525f2144a99dc2232673058c39f87f70a254bb637692eca66f1c043355335844601f49525333a4320e8a998c19b0cf60d3a997c38323694cb637d932b844e144a186c63102860c32994c13d0c4e124a993c78d0f251e463c88806a64b1d943ab51b7a36e1aaa991c5d90bd54c86411874aa63f189c0d388330ee21f8c28981eb092546e60aa84b0a1ab19e48dc41a78c4e1942084c1a703cd0416084810504293b1686a8ec5083a42d298ec67923394c6e110837b0dde0cc41cf5319872a06ac10a531783560d9a958c07d25614abe87d92aea44b06a406d9224a5d3050c9745315a5e243e2989c049025d4b4696883bca54f0e1495352178452485a540c1ab237d1df61928a8086a7461c3be8352a62306040bf8276a61f08948c386f922c61e741d1530d833a1dd2985c2190dd602dc95b52ab90024aaa40bc2190e6e1d3440b5309a21e03a23a8c75101d14aa610c811700fa4aa40b4530780a60952982c07d02cd4c0e30f82f4a603045c10b81c6a5ff087494152fda5c2071a97dc03f01194be622392f78fa61fe297ac0c903cd4bce157871ea5e303fc16052ef829612ba976c51325d746dc35251b98dda46e2974c63106154b9e00a8128892b12543e852e58e8e1f5a971c07101d54b863a687968efb1e443be47438e7e1d0a96fc18102594b76029856d22554b6e0ce84c8a5b31edc3ad528b8892111c2b5928b08014b5e0cf834ea5ab))) (q (q (ReplayFast.packedGroup 6 0x1eec3b15453805a4f7aa28d3b11021513e0ab812ea89b00b4029944b8a42020aa24d1170e39511e39287bca223089c88853ab8472151c9d5544582c64b3e3a0839ea3574b3c8d55443837604c2a20c0ff025150fe8a287eca87b0fb43fe543b82fa04b2a09c1bb282550e621992c6a86f05f409753ad87da4eb2a1ac56d0b294ec62a693b0a86717cc2d48758a86308a437d942f87461ed48f5541fa83e0ef2025c56500964462239c70508e61d62972d2e5088d49863ea84468a0f498407545018a02141c230542d81fe0b1a901d2030bd550ae01990fc900719344178802a853016c2b983d4a84f1c343e287eca84b474c32a5423808e04baa10c13d04461bb499c541f8f661cb405e541d8092446221fc43f283715841e2541986d20e22a0bc1e509e1505605485b9082d504e34c84f2a82303fc097529181b24a42a07c21d281b500c289540b8e521c82a04c6f90bb20894a03d20f0745501637b91f92807480c2f654018e521c323c8c6830f224bca9ffc6f90739483e90787a2a7fb49dc35253fb8a42021a9fcc0ff23414fde0808478a57b018c1f05263816e0864375837d24c64af29fac695036e0d9a93cc6ef0cf249e2916c06d24594fce27c86130a1e474c32853f186720c7a9f7d2cf0b294fb602d8252a7d74fac16d82dd1bd54fae6f682f11c014fa61a18d3e8bf717ec2ff834ea31f1cac8c753e5886615129efc54d21f94e862d784128e1716e420a454587820efe022804100960124013800b001215841df855d0e1612141878c991cc10c3e004800b004e1c2c242830f19323b1a187c0090016009c3858485061e32647dc430f8012002c013870b061e121464c90ea861f002400580270e16121418785452742009c87e875d228a4f8464c90d6a743009c2a290fd0eba4504242852d0016104c22193db2796326486549c188861fb2187c0f30a5e15141d68fbd1d920c3c73140b9812a107c05c470b8e1632647a5470b8e1632646fc470b8a8a14ac9ef89c10a5a15149d08edb0826110c76f870b0886202c8a093db08963b62385c5452796145476c83eb00aa4f6c9ea87bd0c8e1c9438584c2a7434e849f253e7835a13629f2cc991e814f8e2219344a743104c87e875d2282110c9ed844b19323cea9c0c4c30c6e12f24e0c9c119323d324e0d3e31dbe27043e491450e5a204c20f85a5012a172c05e869903764e024e0c41f0b4a02541d687ed0802110c233846d07c63b642b583eb00aa0f5c4e093a0a7c743f43ae914527c319c43f653df993239d29eec56d00a6094a3f6c0950b4a1fb29edc56b07d601541ea53d98ada4c1a9eac56b07d6165a7ffd3c321f93f8e89187088fdb107c1ff430f846a009c00682d905d60b949ea9039213641bc18782c71fc60d540298fff0fda43f29ebc157091e191c260516d8b4e43f48b691a2a7ab0b641629038a7a710841de53d18dae1b4435b53cf814e02a41b351b98c8646e29e5c52d0a56112c1f193c78026104a894c0950b4a107c89483fe9bcb00cc0168de4a78b0a0c0d98360a787448c3af4cf9899a471266bc8350ca132fe67c8cbf0536335a65fccf9053632fa673c41b19cd4ea691887150f394e6e10d92bca7271d949bfc559007643f267cd37f1afa33e42438d8e997f4e4c65f5397883616942e55393890e33aa9bfccc3192e4dfc64b82d31aad4dfe1698cf5090e358241ac7a71069330e64b8cc31a36345c16b8d36a2c300f49bf47c188621f026e2c6f50ca236a641a87a70745367e37a83a299870a6c6614d9985a234da38bc7170f65364e225845c9af334dc6bc8d1c9aeb0a7c35b4d5984d6333a6a4c5370a5e168268fc03d2725340e2ad85a099fb0e541cb92f099e317144294cab80c2093413b4c97872a0e5c9788bd126f6325c68184811a21325e5e88487192d329600680150119325e9bd8c96993710ec64c4c97890637125e8d37b0bf336641ca839725e2368c2428cfc80c34f1c68f8bd1005a01846cf854d19e24e6c2fc8c971ab2357c9cb8d568bf3347c12285f919e1325e6ba8cf097a333c46ba8061194a33c23f2d1610b910e2e1f58d54856b4ec440d4061a78e32ac64d8d1f1b3e153411a8cf127360e2c030807121fa1d743b1875f22821c8c3d887b71b52325c6c98cd727864f041d4856b1aaa35241eb80810b2e087c09e870501c203d407c87470fca4ca2030cc9b1a3e367c2a690fd1936347c6cf854d00c21064678939b0ec61ec45e882b519e132ae21d806097a32f441de4c9b99e2099468f802d006600ec0308cab086e326a6cfccf104ca4ea49e28dd11b3e4ea468f824500c210d49dc4d9fa7524f146e88d1f196a00b487e93a900c21d8c3d88da9086a367a6d4cd1f005a018420c8da8a78b4ea468f8cb5005a018420c8553278a1d8c3d884331b3e36a66d483bca78b347c9dfc553276700b487e4d1f99e209949d98d1f278a327c0148cc2a7674f149d98d1f00c24efc9e553cda79a00bc0148cd6a79b32ac01a8c9aa79710dc68e4d1f99e2097468f53c98ad6165268fcd1f1a3a4f1e2198060a78b097467853c3995601546c95133a2660ffa9e0ccab07d6364a9b0c7770e564dca68fd3a919e2347c12e8d2e9a3f152c030841919e24e6c1328cad077a1eb43db87b30e4a0e5c12e82631a3e327c68c80550ad64d846aa93ad066e2f526d4d3a919e2) (ReplayFast.packedGroup 6 0x552603383e2aa8f0abc97454858dba12d4a61857d290955162bf825aa2b308748ac5527933e268c477896f0dd2184c27f86272a4d550e0918ab4aa83090412189a5227a25b2a9fc33729cd54cea99873aaa7b06740ff553b9f36194aa6cc13b0c525362a6ec37926194ce63769338a98b1f543d254ad8afa5312a2fc119043e01f428694ad0fea07c4a2f5485a9ba5212a9cc21b06f20e7aa7ac33329e954de10d837d101a54d641a94d4aa67067438a55318a6e14f42f154e7823208841be880d0f421e9439f874d29cd04ce09d86290265335e19b931b0c2a335aa97c62726993cce08c83b90a2a3ccaa96c19b06e61dd299cc223023e4ce2a95c23f04860c6a8e9d1d30ca554a610b85130fee1fd439f8d7329cf539c0b15527a69a19ec1bb883b0d49201e27e92070cf21fa440352fda6620ddc0cd92fcaa4b145478c546d8aea16822afc02d0abe514a2f0c5e128d952b608c850d23e347c40b0508ba11652b483e5523a98652949395521a0d6413c2108ea0a88b0884a22551f864a53d2a8cc5932a31511608b837928895476021812a89530ed41d884a8aa37090c1da86090a85546619680baaa2f0bbc7dc534185ba3dda7d4c6830346132235dcfa907d23e8232bcf4d268239d2329c6570d76194aa85d50b174d5216a5283df07c64cfc00a948503a604c28d6c3710cf646b2a8ac21d14b5544e30f81230915544630c8c6caa1f186463d545f9ae6517a24ac1430929543633c819d247b1a9491e81c6aa17184c5d2434d8cf60d32a7ec82f105653f2a84c61f0d5553f630a94fc892b0f343188494aa030ee408f861f2a02058aa83c37b2969108e1dc8422aa0b14543335503827a0582a80c48d0fb21cf2a00d401017904ce09986508f2313ec3c854ff822e4562a3ec7f70fb6122a8f9d1f30a19511e0aa8320a2b30dfc8ac50c78286124a3c8c3910f213de6a3e90c71ef23ef2731c05526ca511c04041cd839a398aa7ec6a30d821942a7dc11702c53de616e82f11ef153e63dd93ec892b125422443f187720fc2a7bc20906411c261488708a9bb00241f153fb8e8251e2967c6f70a15431ea3e8ee0a04f409ca6e4e5da18e39727ccc3ed07d63e62830c02d27f51d0e3a181629d47088408b8379259e0592424c8490f3d3a7e8308ea31d3a106c74f54f586f252d2a79c57307b153c60db81af08f953be0aa831ea9db12cc33754eb883211728c8c03b23214fb62b993eca9b7041ca6d54e9a1ce3b0c21090b2a7d71fa43cf518f8066463c65740038066463c00141e99cbe42d41f490c8839b09149f58dff05b2389a0e5c1cb03d207320f5c03721f905a636c86d30d6d05960b481eb02c9477e0cd812323bd539e0f881c69d2f0b6c74b54e58c3e047c7875159a5fe45640e645118dda1442a71c32914f953865778335187d11062209138a9bf0b7476754dd9f563b6416e8f709f5f3e8c744841d1f5d02fe37980bea27b06dc1b45103906a0e7a2cac56d27ba44f42ca4e63a7d6383a72ece5d2206393a72ace551cc60f9c72841a5834a1c32a6dc357058d49b609d926ca9b31cfc3c6882f2922058c16e8650a9af047c30c82f8a9ab1ba430a8650a9a718a409d90eea9a31bcca67c2230a2552f67c094bd1c053d5e16e8f56a99b1c8c3bb54cb88361ff2a64c67910011eee3b687bb0e0d531e20f8446a98b114403683e2a957002ca5554c3896a4bbaa60ce0f07d23eaaa5fce0b1f3e0fa47d354bd87d23e0aa5dc02b1c0d52e608f8162a96f453c09454b5a3d61ed43d454b38c9643aaa12c51508c102fea128512817718a432a4003817e000c05d54b1805e02048b5d16b0ff952be8e985129f3720bc4104ea99d52106c7534e859d0a3e6c20f8e829d0b108420d8e84a95b107475754ab80260232a54d0bd21b2107476554a782060b12a24d4490101529603183e2a7df4fbc1de547f905a19423b7c23f0edd01fe016807e8ef30eac3bc52a584464a922e8c5510ba14fce112947ea7831ba49f951ff8aa247fa9aac5db26a94abe03492aea563087c9585247844a491a288c3750a2116ae2ba85aaa547089c95153978aa24e5a656ccad27814a5e06c9296a4b3068c92c54a3844a4a12a50c2272391143e27c850ea9031564a50415182a252029f8c14927e1379601d8de4a6630ddc9985231843648c2939c22f24e51ea637d87a8a94300ec1de549f83560da2a1ec54b287909fe04985a704fd52762668414a937011ca4cc1e50261525e8a78130a92b00fc0bf812ea92715d42bb86e4a92318a4185548f8a264bdc22451b78dee17148db92fea91b10ec00d800d03be032aa45c2e505d2383a29cc5390a621682a44c06b07c116ae2d5855b0a85521e2be83e2a90b1b8c36e850502a612bca41c0670429520612b831ea8ff0e6c8b28824a04f409c16d82d91e7d409e78282f1204d51f6a3e903905e23c2aa3ec2db05b23d4a03fc52100fd51ee94982c6a8f308840b15477843608941108a40a8eb047c55c54738246047c5575471855e0bd2a37c5b9015213b42728414a493176406a87a50f461cdc3ea8823249203aaa36c5df0a854a8e06992a2a8d703542ec8448a8d3109ca33c0a709aa1052a32c6fd0ccd518e2ec9404a8c320dc95f850ca8bf08740e3545d843a0722a2dc6f3034d516623c93a58a5e4e921e4c5650791515e2199138a8ab)) (q (ReplayFast.packedGroup 6 0x595e34484d8a4a306dc92846918d1a1a442a15171806a0ff48b883bc813313fc27d80990b52100ab2ac6370ccd594e3b295eaaca3169c91343fd89fe13ec1fe564f813e0092b26c0152379592e27f84fb0b4a0fea1e8c4ff09fa0f42b24c26f1a710ff604a83fcac8f0404012564584ea375ab21d137012e0a040cf8704ac831694200563f80520202b1ec7bd0eca514a9d6c56d00a61eac9d69117260d58ee25b8086ac730e5c31c86e4ac6f200434d85ea8e1702a43854e0d80da383287bc6370cd13e6687b825a9c1358dc17882db1e0503960fc80e48d7738247cc86ba9c1b16141f14e099c1a381c1f38e08ac6f3b5c16e8f6eac6b4a4c16155118c3e5442300c6050c021b92b19c55d26ad069e11286f5034e0e8ab18c6790d414bae376861f0cf64bac28551fd81b247f2b17c7a50ee24caab16c1c72c5735cc3cf839aac5318d4319854290a31be438d88510ff5589e1d181f90f421cfc98252c5844a0cac96292b0ab1b1734ac65333844a4ccab12d06520da120482756238c720cf499b56218c4e1952b0fc33d24694cce99980eaa60b087c98247418e8256ea6d4c6f3066636a4a2d561d881a115ab0dc2750cd95866378932b0fee1fe441788230c9a537e36385eca3070cdc3b34e7d9cca0b7473e4f63a9be3d8a23ad183200d021e31b84ae810b11d426c4001810e00040424ea386623a8ab0bc3df2aaa582e2c086e4a6974d2cb055581a16e56047305587ab0e4172afbc2632bed585611295e6ac271be43758c42ac2314ac88c560f8bb656fab06c339220d4d0e11283a09f37164c2ed8f9b2685582e611836d1819582611286f924920e823bdc5db05561decadfc6f12b7d344e27f83930bba344c155553baa7617b2b03d33301d158160a4818aac0709d4139818aac03164c32a50e3a1c642eaaffc5d92bcd57f606a9348abf752240c64f9b9f3617b2afcc37b0dde4ff498d440f8b6a103aad7c7a10f3a1e343c795af0615500e3789402abef09940c5542f8dea08a4a1755f5a5224a543ea8780a4831be4920839ca81f1bdca0755f3a1d20fac86555f1889a4542af7c6f70dda3102af6cf9b0c994abe08192aeabb31564aec55c98b7a5722ab9c6f32ae5566610f9598aacb1bc4ab252558bba4952af5c553285553be32194ee95030e1454051778aa645da239c3ad08e54b9627f92e4a90f1144a4351f1844647c22f1ca1108ce287a2bac5750bc50f1e2b083c6abaf059c967c74107353ac62428eb0a1c7438c2418f529dbb3b74aeb8ee49dbb12042438edca4071bdc90192cea4134824add51f3843a04648f955e9844647caaf3d209243957961f683e92199482690495b4a74f02649d3544980a65122af1c05b225557862aa8fbcabbf014c02a8f5cabbb3c4c78f84811e2d576e2a690ecabb315442a58fba9cb715342a985592171393672684870906419a726d055090a41326fbce4d1be637dc2408dfe9c9b393424384831cb5393672884851c99575e2418fb29f3b3e7476b84851f495756029807eaba7130c25d814b0961571e1b795c6a81b1bdca0655d19dbe05747c355cfa212064a86ed0b521d6120486e410b8c12042aae6c0371be5572e2ac918eab9315440ca520f8df2483c90f55c783364e6aae2c18b0322052c25d4133865e04caae1c221066e56eaae0c10508f1500e8ba8593280556fe2c985ecab7b15348c755bb8df20e8a8c8c5592321481637b9204a583085c96055b98da61b7433455b7a4124872adac6f90bd555fe36e957e90930dec4249538a5c30dcc38f92e1261951c63c49470a95f1bcca57945aab67082410780ab221156c62d8844d081d5246a4895af83e20d3a906c227241956b630992eca4b34fac92c55ab86ea2fe2ad4c6152b524c6a930d2610f49483605b920cab5320d432955a786fe2a52ad2c84d2371568e02d8254ab4301f40b24bff86f62ffa9a3c5c5268d2d5e1b9837516ad55ce37a9572ab3f1854374822506664d3c0d3c835034d567625a818eab37145487555998442085c52d559786522f82acacba706ea2e12ac9cf1120020b647bf55918452144aac7c1ab07020d925ffc37517fd56362e78542ab1720ac3505589866a2b92085c10b08f9561e71c83e920a9538ea718a93066a291aa71c331066629525c1c32517051df63be94e315251df6199877ca9e7016ca795585807a0232ac1c6ed291d299e1bd837914cd01be1ee806eab030fa4865557f88a2530aabecb990b8a2e9aabdc5a50e1d55e6007801d01954e460049390aaef3adc1f58ec2aaeb169c2e855738dd230f2ab8d05920d20f9c827556f86e630025fbc37317ed55b614180aaaad7040409550879d56421c20e9078aad3107479b55679dc60b747bd4b4396862ffc1b98b52aacb1bcc37a8c38a8eb048ca3a556385b63c32ab0c029005639d22b1c0550ac53f6602a80531fb1557e60f8c69066e2be2a97c4fd2a5d557685b82db2031556e1bf8c42aab3424c83c83ed1c85555e2d98286aaab15f41ef536b8dea08849b55553955e0dfc5794b4786da0de41bd8b46a88b04f4a224f3b87d63cea5f3c33317cd55462ad946caa8b1544a584b7d86f20dec5be4b4586f20db45a24b4386f20db45a14b7b86f20dec59746e386f20dec5bd46e18dc61b6437086d32a89553e04e809b04295536004800b01bd552e08383570581) (q (ReplayFast.packedGroup 6 0x1f4e3a98491136e1ba4b55892107260ecc1da84f9043a144c3f98771100a4d34b5347539242176c4d744a99242034c4464491892226ac10e86ed07660ed4254925112de1d3e0cd83770cf648f2254d41309235b044d784a91346136c4d3888d0cf2067427d82191242034c2ed86eb2d8210641c983b107660ed49038467100e1fac3f4874f0ea61dfc3e983770922461ca358831217d5b064cd89af12424c2c44656bf897a4e042585601ac0254f2b5ec5a52bc55aee1139204ad730ec41da84b509555ade1d983b512e649444e456b592c246e450656b3a372256a44dc8852372226ab58c6f30a155abeb578a2f0dee28dab57c6f10de628aa910c8e3237223e23a7c3af076a1fbc3f3874f107648840e3919d118204343098fd3097226da3e7d22f0f9e1fc2b56c14b09555aae1d883b50c52189c4a991b913455aa633984d8a47b048c30f923c895318dc25984a8ad4f25bc33c9251134d5a961768f769f5f17149024e859d0a3ebaad6c3712b595a8e006800b03ae06e2b50d6a105da54f2b50d6a11dca0b5c76856a185aa0bbc7be569f8d621ab437253a188964e82b4ec3811fb955b60d9956c99cb37442108ce49b6b108420e8db4a797160431b93889ee710947b943ef87720fba704ce0927955a6e7a78edf05b63c22b4ac2e705be425ab23c11f02462adaaecd647064e5a527d1cf9f1f62120c76f4e5b9cb657647d185471f415a667da864b1f7152cea5990e6ad2f2bcc1ba8adead2b0c945774c0386fe300ab23cad906622f72b1ecf4d090e43aa75fcebf09023b1a9f7c54b0ada4fba217c42f26ed587e426917a8a8b151489c55e1829618dc25b84aca88f19f496d52f7a5ee47e26b8cd7129011a86113850e8bd31a848bf85e8a7c7190ca2351ab87da46aca1e53cbabc23e929b0c4cd021540a69b08d3e9c43041426695c11c42127429e9028a29701541d691410e0a11c49b2514380aa15ac1d680290a8e08e404985a70eb61d543c2871108d24d92819c515205b1064231502ba7b6452c9ee5029a8d20852810c5b509a6105280fc44b1c190c3e20c8421061e326480c4f758c0211f2783c0a3089e1042782c4d3081d387e26a81d309e10c3e20c8bdf08320c3c70f937d1e15387e20f84191c3e106418783c91e0a3c1c768963d27b64f8c7844f0788322f7a782c30f083e10647838f7317be3c12783cbdf1e0d3dce9e5844b2286002400593a307c50efe22583e2861f1064187800d22710c3e810961f083e3dccb0f8419021a107c2de80ad26fa0c3c1e0852d08320f249e5913900160efc209903308863dd2187c071079240a41e0830f22713dce20c83c9237a407c24c8f731c424df4816501f9c4240aa7b9d1bd091e38847b9901f2c7a4d92810c4190a5e0f027bacf75204258f49ed561f8832107c70f4e21899a11f270fc3c1258e44e42968e1f00160efca4e8e20ac030b6c17682f11e0154f6a9e82d905d64052a9ecf2b05a63c3a893c0d504360e3427f95bb28121e94a9e9126ab4b18e4b0f51278f46208c3d287d50e6e1be411293230bb203542a3844701d2169405785cb224e590290cd21901cd4a1e3139600a28f086405b92869b9b176c8a391869b7b0dbc90f4d83ab4a45ea15ac2b52ce534ae2e596531035341e6838d831b9a0a546de8d2aa53310cc5ef4dbd872a0e5c94c4d5b968e2d5c59d4d079ab6341c1778dcc9ab736f42fc8d5b009634aa6adc395072e4bc41698d5a8bab156c2ea4dbd9b9a12042438dbd1a0e4dec08096471ab55a4e080936eac8f0b6c16b96471a555a46021809f1b29591ea4d8d82a5330bc416d8d0725e2356a282c5052531537e94982c899e31bac67841ed8a5e1752076c03f2c8d039e07381ed01d9195637887a10f4620bc41194df0ca95a3e1c8813b0e8d4e6e289848d0fb21fd295fc6ef033a4e6a265c513257e132ab46c6c1069d4d1e3759346a9230dd4a48522383da488c40e568b8c7219bab44c5db28095a1e2678476abbb3934aee550f8c3e543ab42c10b2371231e4cd89990049231646388c500495a0e1998331160d5a062d78414acff2b9c1938bd6892b176424a567d8b3a167c2a1567b848208f415155e1848a382480e82d91e7143b62ac854d20a1432e2a8854b0aaa43b27f1c54b2bc114fe86590a08a6314fc29885d49b4714d429685a09afb0ccc1bd861505e9359e31c831c9aaf4acc0f342539fc6094a68ec44b084e4d125e8cd3f226e1d74af545f98bf22f4468e82db1b4517e61ca83970bf2355a5e8cbd11aae09ac6b38295059635f22fcd3790bf159e601881c101791f962a987e52bd559de8a7803f292e04bc0e99156aceb08841128a50ac5f1bccb17558dab1a1adab39c5a70b9559c611c80930e09578e11b95e2a5ab4b543fe54fd8dde0ccc40687a129fa1e7a865d0cb0902430ab37c04f20da41942408485209e0f1478c528d8a9a514c94693d4a9230ca415786290cf6524441694d4a9231e2c3c79490acdb0abc998812328e351c43c947b5a3f21ed4add566b80fa058291fd30d247e20daa99c0d30ea11f763f487dc82c754cc0b1565b8af20f7a0dac1b52cb5593e01e964eacd3028c209566782965996115818cacc72104b30c82f29a954de1969536880b0e24928840509ed597e0db869506c9597642287a70741596e0d88024acb3367424084cd1b7d) (ReplayFast.packedGroup 6 0x7c00880ca9aab14c4290cec50a42429c20f8eb2911b22344d787f0936f4604803488d911a0ebc83c83b5211a120484b488d911a0b7c17682eb03d2008c0088f4f286e41b2446c88d136e3d9c7088e531f220ecc7d683af1f3e008c0088e571d0e02546aa9679017a510c76f4d558e5a1ecc6aa83bc9caf26dc1468f669ca70ebc7cf8035051a3a1a708c9b705163d9a6cac44308c126de44683b507663eb41d78541004636543bb919306860b1c7bb8345136d36561da83af1f3e008c3d88d55077a00d47d1936f1d0d35562aa8fb893b3007c008843b1b29269e7d884811f71148620d852093470bb485b485d9f5a1074743452188423aea17ec5a5083617220f4c3af07620ed429f81e905f60ebc1d885211cba099c1398541004635541f4904f1faa0bf4162901883d30ebc1d885211cba09bca5f82671346269c70881e913b22172708c9a713460ebc1d885211cba09bca5f827310ba0a741f489aba0f20b7c82749a787620ebc2908e5d04ce14e44d581e9134e35561d783b5137f393c72c84811cc126ae4d183af0762148472e826f297e099c139802307660ed44ec8e4f1cb2395c7198e111356016c4df8de705ca4dbc6fc49d98aa60ebc01683e91faa3ffc40349a3875e0ec42908e5d04de52fc133853907660ed472990c12142430c0178fd91346269c86489bf1d6e10ec146845d22ee3fec22193a6937f08d41d280952bd645dcb20875d08da1c124d3c4390046006400f801112b65694462807d1129268e1d783b121420ecc8608521083610740f4829f1d6d267e12d82768e334eb4a1e4521875e0ec41da89a30a42393c7cf87192372271c1da83af21560ecc85383b1214221841d281c513aa2244493899f21664a34a29854d0ad60ccc0d3875d28664c3a4cfc3af04e6099c4d3904e8e330ebc2a08023058a5572290c9a30a82008c1d783b50a421c64162899f136f3e447d189af80460044a4c499f9eee0b5c7dc471993460ec42908fa7135e26ac4cf81c50662269c19982670e323ed24cfc3b513463ec424089a31f0e0ed47d88483133d14864d189af135626dc4df8521059a0b6c16c899f20d926fe1d883b5134626ac4d789b72372271c2a08023058e0d0cb5b855907660ed48c890fd0ec6119c4ea81c51122249c3d890d10df2089406985db299610744294521937e0ec48118023002214824dbc541004600441d882c5136e408c4df85218a42513c6aa45218ab214824dfc3b52062120c78449b78a82008c16282d92d360b4c16d80230022526484b49af8a82008c70589af058a388c16d8e60935f382c4db8e33135e388c16d82d9133d26be1d883b52372271c72c854100460b1c1a189ae936f0ed472c854100460ec41668e23058a0b1c8dc8343138e26be23396b6935700bc01d8e0a93470ebc135825d052a0a5c14c89d5038a224449386f901a6269c750904f134600a499949a786620c9419988c312ae56944ec49a3875e0ecc835952120be41042d2837b0ba1267e19183b1076a46e419d8339138e27640e2936b1185266e2a894ca92df3b1c20e90d692a7176c49449218bb6251a477d16b0105230636b86cf0cd522361d783b31f3e3eb420e841b22763a1a42ec3af0766393c72b841b083a397c14f8de6900f15ccad147f1875e0ed43f4cfd3216e3d3c24190de8e33152c407447392d646e450b41c5911a11cc4df87191356071427384eb100d071638c89ab08e626fc26e89a71242223406984eb11de08640ce80e90e6235cc09181c48e3326bc44689212546223423989bf0e32269c27284e1100d1c6644689af044e24842ed92050fd247e423994050a8e44a43f99163104a15b48c385a70fce26fc42e83a50e321064276870f11de19f43f84719898a24844d7888d23f21fcc8b1918704f2142423989bf133613c438c92a712dd201e4cd80b711dd1fa64468227135e1bdc49085db01a611cc4df885d0046006400f83a5002248148fc9405291e1fcc3fc85470ad6458c3e687e7221a461c91780eb012616a420f80290e1e231c2e584ed09c2204c47789a72296511a3a9c3b3076a595a254c0d30923089c0744473892223bc3a9847309c6266c2e289ae88e7269c25489ab0dda223411385130ff244343f9878f22c62484069875308e6153c34f84f909221fa41c983a5135e176c2e285bf2546461c0758801104a00a4029883d0e3e40a23f5c0ad01d111ce25489ab0dda1fa444682270a261fd441586a50ff2208c88687f322c62484069875309f21244477839310ba008c00c801f075e00441da89af0bb617142e085bf2546461c2f6963701d6209446380930ada5aac014805309c646ac9b989a7216211cc39347538ea626ba3e9c2272612144a3a9c4a9135624842ed96bb111912a624888ef09d2266c34c89af0a62171428a83af076a4372248c49104322232248c921072612444db96ab0dd21fa4b6087530fa626ac4608809100e066c254874712a61fac1a181bb2a4d254e3e989ab08b25b02460c4ff08b2267a403c7d31356254c10b88c1100e268c85fc14b2d71201e24889b70dd21d4c49083932d560ed41d9896f24a2201c4d349538fd20ed41d9896f24a2269c0ce8491136e1ba4b55892107261d4c27d88090fa626ac25487470fd6201c4d147eb826a0ec41da91b92d72254c09d88c08fd30ecc1da867b2d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x10641c780ad003e004414680cb09d64a9c4c2888925462462235c41910ea0ebc1d983b50a6211ac30985c50f5242f4872848313b23d52235c419071e0ecc1da899124a213bc3f884f4871f21d4239846b071e071445594330dd222ac8d6896110820cb4b3047a9a952473c854841f1d690e3e235838f08e621d430987a9107e1454416483f8dd2282c47181c5065a598c8d6446ba9960ec41da91b9071e11cc43a8613083211ac27b84bb105b395c4b7473b8a2a435a1c7c87508e60ec41da883f1162137c46f89e70c260e3c8dc89e308ce145486f438f91be11cc41f88b10f5221d426f89e712b618a439d89e3217e13ec374867b071e3f6419794d5105a20044a989ee91f3087c09948df907e13a4458c83f10ea11cc37487a9141607141b888df11620cdc110910329a9237e3d488df0f5223cc85f88f908e621d430986e91f36241241fc83f0f5221d42398921120120fe41f887508e624844f5483f89c621d4239883f124322ac0e2490d921a3f5449548ab8cf608a4ad6483f88e621d433d8a1b09f6200e51586130dd2200c4e6473b90d21f7441b44738f5211ac43a83b1076a244423991b9142e1cec4fb84e9146620fc2718a268e7711ac1d883b508e646e450b87a9122221d420c873b144e20fc51987f19aaa078c3f1c5150fe111ce239873b88d61ea4488887509be28cc37984f911564dac1c7894b0a161fcc497880088e711ac4b587a9122221d44908a33144e251c27d88ab26d60e3c4a5892f10021cec27d88ab26d60e3c40287e310d2285c85f88db13be11cc1979305115d24862358a2709f61ea448888ab10ea4dac1c786f32d6224cc3f948ab87660ed4339868327ce289a3d4c1c510ea11ac49088ab1466087437985130fe61ffc3d3895f0ce60ecc1da8683144e136410482010fea35cc1d8836f23d21ea48f2832d11b60c8c086896b031e46e425d495f8de613e49b5838f126720044a5892f8bb628ea455c87508d622ac4908933125e251e3788a3a92671a0c26d8a26925f11ac4558921125e1164503492f88d6248451d846b124222bc27f887508d624849b5838f0bb220143ea819b04320354877847311b642fc50b920b13bd2486235887506ee184c0dd8343075e0ed449083892395248633d88750dd20ddc30986a510861d3408691e5038922ae23588ab0cf624844fb48ab925e22aa490c921115524be2358875124227dc37483770c261a9442287a721812486490846b1aa924860dd8e10915736b4235c46b09c2227e26e84628e131c24041489b89ce1172440c44329d521ae11095ba8d9b119c4fc4681ad66278a235d4cb10ea0ec41da846308d628ac50f883f142246e44b281c5065a52d41b784ed120911ae23184192d5e1a641c78875074a11ac4358a1b115613e4499889f0bb6089c8fc96890fe648142c5858f100219fc340870e88d75abc1c7887509f61a0c23586cc90d3119c863446bad5e11ac34184fb071e21d441f889b0c5217ac40087f32d6117ae2ed888088d7068c341838f044e518443a91f90fe61f9c11384fb08321a6426584c908d6248443485eb0c5220042ed892e8bd747e43fc88230fe60e944a388010bd6501431285a50b1e1c3a490d1f90ffe1fcc11383b1076a24844a388010c4212c409a874701a648824a3c5db244124868fc87f30c5220042ed91f90fee20bc493951903891b36a1990d10d9a208cadf89cc921b17642ee893e91570ec41da86270c52257a43ac947115621d4a658a2f044e14343fc8823038a1bec9a88a3690eb22ac51b94cb145e248443a89f3128e50142e186f7044e14343fc910d075e0ec41d992a301a6108420f80eb25f242749ed913f27a921d6b2b94cb145e13e41d883b5146e5abc4908a3f0fe658dc4868a230d06263451f94cb145e28dc43a8947038a476c1b588ab074a1cd2b2bc393128d28fea658a2f2d5e142a486ca3f09c6243251fd4cb145e138451f83b5076649444c6867b071e28dc49096af09f20ec48e887f32c6f200431095d31119568e00c80112b171454a2755278a2a430aa65c515111907a628a81e8a9331cdc38d4da9845236a2a27c08d03d1511e3788f9a90ff085c10f887ea6d70ec41da862726d5510e7678ef105b63bf2a1bc37b06661ea24abc9570b2625928b5c3b3076a20049a6867922d5200ea19917721a2164c401543387620ed431386292d6935561d783b30a2a3552a09c0d312754eb628a8520a3c70ddc8f1489b87620ed444d447387620ed409e813b08e54dae3148472a4430ec41da8915237224ba505c3b1076a189c314922092bf282c8dc895ea613562c3fa52bb864a4d3a917c37d257d481e11581e70412063a8c0c6ef266545de1c9893aa2d7286c9288984a2771be42f650d18bb624ea864c0d31251430691881c4a1430df498092bb26353ffe0ce91dc9ff74e3c9a14fd98046006400f8011116213a44624fd58bb6280a7e9c6390cd525fe4bf925114153eb610d819d038d3e8e33c86ef0d4916a604a85a905013b1675f8eb29d7718e418d4eb7a22e201a446c1e904da22324d7c1ab06c126ae84083e7212522364d5888d03d209d41d783b1076a14fc1f390db090243a24d5c3af13563e7a201c0070f92100a4d5c7f103d2008c1d78011025e26bc0be89aa9caf078c3f8496f875e0ecc4b790b69ca70bb41758f4e9c23) (ReplayFast.packedGroup 6 0xcfc0f483af07620e942338a1b09c228cc30f9586803300640e2402387d64122008c02313aa00440f48965114e4ac439f87f7299628ac99681c480470714446801f11a212e4515801983d250c2008c01f06760ecc00c8011114e02340e281e9004650c45154023876623441d883b5237207a401183af002227541d2807d0bc638ac26f8483025654922a0ce2d07ce38d2298c3e907da416a1d9c9d50766007cad2833d076207a41d7853104d255c2298c1e9075e0ed4235c17f2bb9100e25c96228767007c8f6833d07620ed48dc854100460ecc4ea83a50bc6494416343a583d20ebc1d883b520ae41341f48e3083d3007c1d783b10c9a071444681e909720e945158229127e229c99687f92392443438d807108d614c44b243a5838a1be4201822922ea1fe441185eb121a0e942f645eb880619340e2822922ea1fe4411910d23921be40f4801f075e0ec41d983a50bda175c2ed85eb08ae0334075807108d62454298d5a504ba099c29843a5874a19342c48403038a08a48e483af0762099412e853185be1aea1d2c01f03d2569420181c5045247241b59175074a11ac48a888510b21cd41b6894e88d70c940e244038806223400f81e9097243441da95e1141a071437c893b11461fec410881d08d61f7c8b18a1b104a0934ad2896108d318c44344403911a007c0f484b921a221bc1da95e1141a071437c864d0c8e0e941d783b10766163449d88a3044a504c230846308861064366824d055614c43c0807900ea46ac1f58737213e4274074846708d2025420185a526a91b36446801f03d212e40e295a5064a2582235c8290f4e207c415888d003e07a425c8a2b038a0ecc1da9251130a36f448084e509c628cc4f58371268d07a600c8011011a11ac0f4846088d722342218515038a11ac43d822511a222d42ed86f910ae193400f8647074a0ebc1d883b3119a118c8e495912d12481420c836b0ff216342c88735221a22e438d94a306e246ac1f5912921391a068b4932c8c9b11ac46181c5003e223425c89cd1122089c8e483b52bc2271c326837b13bd1936448822723920dac37d85130d022724b5b84e50c991a06448822710c20e94a308973124e1cd44ea464da3ce23ca222c5db088914fe36786688a731bf4334450781aa141a298c71b24ba2092239d10f0e3511ae19881c4888b0934155438f871a06749d443858c720c7a197c6190666069a0b1c02f11dd007e00f844508d60e3c43a83a502c60cbc4bb886313d622541c286a112521cd44f7432f89da11120b1c01f08d60e3c1d983b502c625dc92884f082c7007c0b184bb1119058e0b1844507620ed40a584b10da21b5c21c832f079b0e0c35b432f803e0e3c43a898512e62624444882d1231058e00f80190022130ca27401f888a11ac0118019003e00441e690bf02c6139c462416387620ed41e691b9088a11ac43a84e709d619344ad889510fe23d427d839102760cbc864811902c50f362358875076a0f3423989ef0a72270c2c9851521b50f361e6844509ba14c422c86cd13f90f3622283cd09ce14c623590ff0c990f3623583cd138611ce2738444879b11142358473079a139c4f14473876a0ec4a934445871e21d41d883b3076a14c4222899124a2289c2398a1708ce28ec29c89df0b260f348624473888a0ed41d9838f1322494451384731222067441f8a330a6213fc43a83b1237242fc4b588db072204ec197821702321d0c06a88ae88e720fc2228a3308d613a44fb4445888a200c29f84731209111640187e310ea184c374853109fe11ac1d883b50cf258c439d853f11ce20ec22288010c4e18a434088750c26200c3f184392b35200e3f188750c261ba441f853109fe11ac1c783b107660ed44f5898522ee50cc9288a1b2c62237c41d916b088a10e486c47e39006238cad188e30a7e42fc48286790fc52416298838f120a0f34b5b490587660ed44bf47e391c621d430988e70e7614c429f84450dd213fc352883b0fc62002473c5151b951f8e85f846b10ea008c008862713c613a409887e28a7f0ebc1d883b50a2a14fa471c8750c261ba441f853109fe0e3c1d983b5130a45dca199251143619e4352883b22d6177449d480390ea20fc29884ff0d36532c40148df8872433a458c6770cea1d6a41fc875107e5ac43ff87a7286e0712455c629065253523f8c5d92b7d14c643a87f10a62184c41f8a328a631fc41c7887507660ed4298898522ee50cc51992510dd228ac4e68a1b21a2164c27d8679229114c6298883f90ea252c4578a3b13be20b62c996888c9b11ac1c783b3076a25dc92889e68a6321d4b5887f7105e1bcc3f8888d10ea0ec41da95d3097618848dc864d29aa14c44ab449388ce124c0f891e08fe31fc443a883f08b2280c29c8a070b26184c416483f8fe211ac43a89f70c2627bc29c8593105b145487447f188d6270c22c89c48e770ecc39d47538c520cb43284531865a0712235d02d076a0ecc1c7846b1312494423985e3075e27541dc8515215511ce00c8011217e562a235c419071e0ebc1d983b508e614c4290851508d613c492888e7130a246443a86f123a21fe4886821d071e222405b928488d746cc235453188d610641c785bd051e223428a853109e24a9c4c292030bb62462298c3b107660ed49288753130a082c90185d70bb2115c4bd447388d6)) (q (ReplayFast.packedGroup 6 0xe7c1c9821d03921c546b981350f3e0c6490b8339134204f445e47458e8a1e74a2e88849113176caf34885a42e23aa3a8c39f01a60e4c121823f1d1a3a4c181875090d3221443489a911fa0e7c4508a29230e45946de4869910a0e7c11e82411112222c47589ad01a6086437b91870f02458c39b881d01d221a49a84889873e08f4120822923ce21f448180d30bb6461c3c091630e6e207407488692b692216121824101ea475c1cf8983110e261c437d1870f02218e3b891f88d971e941cd40f5873e221419180f5137628e445685db0df2089443740f5910a218c07a821b044a088443e8879107e0ce419f88871106524445440f590c61bbc4428323048609041d180f50ce61b0c33d8363130e22bc44340f590c61bbc442832307461e741cf839301ea0ce419f837b0d9622e44598889115122e61cf823f0482176c51a86151fe20a9c7e848b38f3a1bbc1cf8393115e28d4444c6290c2a364440046cb8f3a1bbc1cf86cb12c61da62ed88ae81eb218c377888506460e8c3ce839f01ea1b2c3b485db064621be45783a28ed31da44b146cb873e090c11f88a51106176c9f1886f10fe2264443952f115103d643186ef110a0c8c1d180f50f4a1b2c459887910aa1e743c787a50e9a218c442827304e20dec4448887107e4c0443e48b3874622bc1cf80d3119e4ccc03e89d08d970e7c1c986cb0bb6229446780d3027607fa07ac79d0f1e218c442827304e20e7c1218241032e0d8407a85db130e229443983710ed222244b14769848608fc9f1887f141e567c51a40f5848609040cb836103ee07cc3cf882b0f3a458c43186ef110a09cc138839f07260aac15488010ae222cc45c86310c4e18ac1bd80f505760d1c70c93072786230a15dc94d10fe262a07ac243047a38147b693070ed20d1c07a82ba91871bbc01690fd06f6154c30e86a2917322644578a0e91671e741218241032e0d843c7823f27c622e442a88871166220a45cc243047e4f8c3ce8241032e0d843c788af12c6261c43988b386e22222457c7a310461e9439b839f047a0904ada88692945218e442839f048608f4120888b135a176c45788b3032e0d844b6819b034623ac4d288630546137c2de888c9167221445789ad0dd60e7c2ed888b01a6229c1c98243047e22cc4a893e310fe0ce44d089b3117a13f4313813d21dd22ce44288af135a1bac44588a704e609c445988eb116b0dfc91e48b38dd6229c42f839f047a090441f886312da0a8c1ba85bd11121e544119350915f222c1d7821f11d622f441f8339067e25b44a894911365229e33986790cf6550241ec78f0bb619ec1a7934d04fa1a8c2e0883c91471e748b187a50726034c1128825112b0c1c0ff48918dde4d0c918887c908b25a4448884511c122464a68fa307622572446d2051351218e375839f015a032495b899886a30d3c431835091130e7c121823d046608fc12082af1fce3db47e19011069e386413e824f28a600b4b21875c910b090c11e90f890ff090c11f833b1d7521ee3d287d5252921d601a937290df090c11f824106c60d8436b94f690d316f405682a290c709f441e4859829658ea42bc5ed00e2162413b430586920c0c18290ee86df222c443836f10f91af61218241293d130611295ba888f4f8c26043f5847a0904151836b10ae229450089ad1206035411280b701d2491439786bd0dde1f3451c844709ba0fd450e4857847a0904151836b10ae137442c8897115a21f444585d90b8a490a42cc85911ee243c47585c510c30894aff4859816e086442c85d901aa57f467889ba90b32814931899c90af0dac430838310c6215c05b821910b228144fd92bf1339218e44b88ad113a48a443e486190c2225c44e887d1116221c1d792592439218642b80b7043221644ce89790df2571a42cc5d901aa57f407489a525361cba42bc8f711f623ac2ec80d507ea0894930921c8d5710ecabc439f8d56203448b839f11ba216448e836d09d652d449b439f824624741bc821b127a1be442c839f0f4a1d34355880d23ca245a406c24304820e0c8eb46ab923a252442b88dd04360df440687a50f3a1d343c7886312620ec448b83892662218408682dd0d55218e48e821b101a1e7c41587a50f361d343d0878d10b20df411f819d0cf23e8c8d790a1038e13244a188b305ba1194ad295e112264ba44964861a3ca247242bc85710b3247411f833106660c9445989432b4a244a42bc8570f3e20ac4a4883f122e24f433d891d06e2187c8ce48579292247441f891706e24ffc49e4845908a1e9c918480d923a0dec121823f101a4c6c191832511664754489483f848609041c089ae905b174c064967a9053090c11e8eff05b63b4a401d68d06151aae121823d2a7a3e5a1d8c1b707611aa635586b90d5111ce239932c8fc70af41b44743893248b239dc56d0a9a165a366c6dd0da6199a326c6350b0d17ae37793fd0739178e1bd8b6c88d70a2c1b443b5805e17421d9c21d0436086454743b18486090434a8368875f086c10c888a874b136434484f683d31be4a0341c5838a38ec1f5907a838b0fa41f38e44825738ac00fce31090238e200cc2210e8251e2008c88d0a2a223400c89cd0022007c1d883b5025628348dc95e112c223340e288a30df24b12095c1e9075e0ed424784bd02560624235412b891e12f44e6801f08c6) (q (ReplayFast.packedGroup 6 0x458c41588010d4a1a9c9278847245649548fe85710be25af2355c95b00fe1ad427386ab07ea27b24adc4e908b9255e486818c92a701aca41494f816e205a351c6eb0c2a0ccc351927727fd253611591c703cd252e16390f8929351c497949479f2e0b747b6494381ba009249fc1f902cd132e0ce821d099524f611391789277081402e883887ab4eec1ea435b86b60e22344c6890d6d24de08f8331027a4fec1cd493381d603a402a8029012a020ca0580bc8f77087c03e92012b7d166e02493588b331eec403451f8b36147c2cc49318afa582a076c3332a6a4d3a008c01101d924be008967c925b0044b27492b80225632348c0110d2106d600881b4925300446ab492780224aca490c0112c512476008925692330044ae74917802256ca48ac0112569178600885e08b5700442d54913802249d2488c01125951dbe008876e8cc30044330468780221a1a0a6c011029924360089108920b00448854025802200922a1c0110a85200e3d0879d0f1a200a179c19b055e0bcc3c3878b10071e3c40149019cfa3a2a472c07f101a0e1c472484592a201fc1b583890686211247ac243047a08fc1788f568393090c11f81c912a123ce30f86a491cf04c40c848e38442575a46fc225074523761be8fa291b7176c89d48cd86d65a8245cc41d22e11ed611487b48fd71bd43f54779845e1de23f1c1af0fc522be3029686911b15647f141b1845259d2042c1b1010921a637d95ee90a70e44a6948498dde2122416c32929b11fae19b94448ef355fca4247698dde335a3a8c21729fd1d161f58e628b870cd4a6b434784721de2181c6f3263d0a9e1b68b5681eb086ca6e407f8ea201fc44587eb23b6228203fc2a700fe03d418184eb068d0d26010800f025d0d1e3a891db14510c0e11287510e890a9e181807f01ea26b415382270ed10c0e03f882d01e90a9e1cf85db047a090415382a30b7a1fac44642a793320e7c06980f5015a0a7c074872f0f1e0a9c2e18347060613e427d89a909ba26921a3c8690ea201fc07a871f09ca2692181c39f0bb6458c41291870f1e217c06988690ea20e4c1a383490e2a01641a888010fd61bdc4d442a7873e176c06980e90e5e458c412918710d21d441c982431b1a404c42983470de21c544d98303054d22168b188248ea31d441b688698ea2090c12080f523ae0e7c4438987044a176c45795bb06660c9415d4751935a222c3a887eb13511d4611387508fd701fc27580f48ed313ac4d44751873e176c069823d048247e490287f90b7a44343f582a286df0cdca1843058c6e5192152c5db03d101fe03f887d054a0e7c48185db11d608943a842a58486090407a91d700fe23941b688ea80ff01fc121824101ea475c44388a5111636f43ce839f0df20dbc2ed82a50336215411e81230ba60c147808ed504e20b34ac945d38042003c09843058f1e0e7c1c98243047a08fc1208ef519f63c047738ed51e4e37c41a4854d00a60d4440042a5854a0e7c03f88a50bb61624907888a80ff174c15280f500fe0c143b48884860b090c11f830527c60e7c2e982a50432034c07a824123ae0e4c27d819d10d2176c37c921d0f421e943ce882f03fe04d418c83210646188431c88010d06262c4be928712e121a61cf80d3048608fc434934307361bd41918ebb146921a6121823f27c6283c27d839f07261e940ff8135027a0c6419c88ce8ea322bc90e43058ba60a9407a807f060a16f43a88869110b137450e4869a4d60e7a3a8c3050b7a0e7c2e982a524d6258c0ce84fb054a086403f80f509ce55e44f680b70ea10c1603f80f5047a090427383048ed308643a2d21d0ed20e7a2e9c2a501ea01fc121824123ae230c4d685d309ce55e22e9c21901ea0e7c11e8241054616f42e98999228e02dc35f86f10ea226cc153c87f12a10a96121824101ea475c1b9837912d901fe152807f0486090407a91d7135223744d6839f047a0a9c15180ad25460dba182d57905450a9e1cf85db0b7a4812152c07f06f201fc121824101ea475c1b688e48393475445e407f83921d1403f91db12a101fe3a28243048203d48eb88b9048608fc03f82af1f8509ee90b9165055501fe434839f04f61d1446e82a5054e0c1446692170f4a090c11e8f6d073e093c46e84f901ea0e4c11981ff027604fc17f900111b616f42e9829f1d2609cc1388033202238642a6945300fe1d7444288650e09236e121823d1eda404c2a98241054602b437d82711c32491403f4305848608f412080f523ae23ac461888b135a1bdc90689990ba60a8c0569214854f0e7c15282a709f20e4c1a388db06092376114821d11d5236e37d86f713591d1647e8745073e26a44508a2901a64d223a2c0f5047a090405682a30ba627a405b88a083931d144508745135223f40e489e90486090407a91d7130621a41cf823f016e55e474682a7145222bc6de41c9848608fc10d824101ea475c4c1819b047a174c15180ad114207243d2934307361bd41918ebb145907263a681c88e8b23343a248d189c22602466c243048203d48eb91db118725b40cd88ea910b1bec92280b7110922e68ed896c8e8b0e7c3a280d31167476c445470d848e1c323a2c0f50e8a174c8ed88eb135a266437b920d11152216114839f1112240a3a2c23d04820a8c0568745110a23aca50887c910b13e4121823f27c6) (ReplayFast.packedGroup 6 0x1ec45486f1073e176c03f836b065218a43c8888700fe0dac406888b115a185433c85ea87f301ec4548309048608f411f83b1110e0fe4234815723aa220c19482af20163f047b5861705e25754414817f1c2d11a6184807b11520ec44438243047e21e423483351106183c18d862108eb01fc1c3888b0ed222b21fcc243047a0fe443c833508e90fe6121823f23aa220c19482af200d01ee1848021001e21fc441807b0762221c23483f90cda09d40c881310322079403f4469855e01fc121823d10f20c9c307900b1ed60bc40f2882887f301fc1b5850680f70c2403f836b113a0fe4234807b0a0f12e445988a080f721e4184889d07f221fc441885500fe0dac00b800f111e023441f888725e64c9c09d8327073e090c11e8233047e0904157900b1c2e3f947e08f6b061601ec13e82510aae43f4316932488d321fc441807f06d6090c460866d0d7a09d444382af25e61e4c3ef846910f20c9c8034469845620e4234889887f3227443f8883061222941fc858904ea15c43078507118217da307c87d0042003c43c8129022e20a478f45f780fe0dac121823d047e09040ab918d03220da40868887055e252470b8fc11ed6155caea457190fe220c010800f064e21e4473850790fa0e7c2ed84b9281e22821fcc87d10fe220c18488a5047a08fc13b866d00e2222c03f836b064a1be49ff8ea30f4a21e43b884b923a22282184c8a500fe0dac191827111164ffc3d087a50f3e1e34417874d10560c24454887f067e220c43c83f9110e0ec41c0889d10fa067498043f990f204ec03f836b0486008400782af1006066c43e8387115a0fd609794e48613222c37c8323073e01fc1fa8339110618a41fc88ad0706221c1578309049e1864121823d0c9e3df471385930abd0fe603f94910c2a221c1d88381113a237443e43f58c8e222c03f8243047e21e41a093e31132189c3f5876907ea21f21fbd3e306810ebe4d989950b2626b21a3c0d31279044e03f836b0ae20d1c1d792f723b615c408983af133a0d1c113839f0bb6484ca358507252e48141cf886f07ee0fe41d580d3046647e449e92a328c61fcc01480550a8e15ac3f385cb0e1e204c33e964322961322283c3af0ae2044c4ce9213068e0e7c37b85db10c61e04413918726a217b42a38507083e4a8a1d7c3af1115141e9c391452259044e1a3807f06d622cc2b88347073e176c11383af240a26741cf80d30a0e24f42ed92ff0fe6458c15580530f1e089c37b87710b8213e403f836b0726523c1d488a7100a044c0cd83508a0f26741cf80d30bb6089c7d785f70f020aac8c385bf0b821bdc27c85070fae1ce407580e900a6217c3074507873e034c2ed82271f5e17dc3c082ab230e16fc2e086f709f2484ca3583ab00b6141c30792a28a0f089c37b85068c1f1e5c03f836b073e0e4c119802920524dcc33d8727100a590c1a845f7844e17c63b892828adf218c3d243af8d4a0d1e1cf85710bb601fc1b5839304660d1c1d780d30be215bc4ff8871135228c427f86f92c2a4d2411293432c1217142df87a50f3a1cdc3ea91630e36484ca359187055624cc0148053012a132c05e85f703fd15be1d78571068e01fc1b5860f0ade23da307c5f10ae20ebc1a3807f06d6008400b801d001e0e0427486a70dd6183c4ce88c70b8a4c8c40f882b2a111a9e1cf80d30bb601fc1b58a05137627d437c961526924d0c20f887a8c1f1bac1cf80d30bb601fc1b58393046658549a493430b8a17042df87a50f3a25d44f088650e6e1f548b1878f0cf613fc38d9213230e0aac400802900a6025405e83510bef590c39345f1868e01fc2f8838711ed17c61d78571068e01fc1b585f10adf23acb0488f0875f0d1c2b8807f10fa22841d783f5870e22b21d7c88b0dd60e7c2ed83af0f46208cada85c509d2224a1d7c07f06d6090c11f839d26360c8c192887923aa220a1a3c571068e0fd4443819b00fe0dac1d7888b0df20e84091938e87eb0e7c06985710bb601fc1b58243002e08f411f853b0ade1a641fa920f0df258549a493430b12151c05b80b30f4a1e7439b91630e36461c155807100a6169cb39856d04ee204c40c881b102a44dc88b87230eca1edc8d182552bd60bec2cc83eb07c60abc7b845998b2e325404143f580fe0a6c14e856f0376008400b801d001e26a427383f5118d15be1a381bb071201fa265c13b027a16621a3c57100fe0dac1a384cb101a04844dd86f926861e943a680f4899701fc1c188ac868f15c437583b106860e7c2ed807f06d60e4c1d784cb112e227444584ff01b2067433c927907421f3c2e087a50f3a1e6c3ea91631002478492a92910ade0d1a265c6eb07620d0c03f836b09962694453819d24790d1e2fb834689970e7c06986eb0bb601fc1b582332c2a4d249a185bf015e02cc3d2879d0e9a1cdc3ea9163249e1c6c8c382ab00a6468c3bb8711075251ac4334113844e13e41cf80d300fe0dac1c9885f133a25b42ee83b1101a26944dd819d25fe1bb4453811321a904861d8880d1449044eac1933d0fe6132c8ee85a51002187430788f507f20484089856f2bc51a96937807e8be30e1c03f45718ae228a403f836b23b626b22b8c95b14021aac51c88a5120608641cf85dd09fe21cc03f836b07260e244d683b10dde224450e92470f4a1e743cf8679015e02cc3a6879b0faa)))) (q (q (ReplayFast.packedGroup 6 0x1fc1cf829d0bb60adc0e4807b0486008400b801d001e08cc4a882af0346231c18383871376171430f903a860f0d0c1cf80d300fe0dac46188eb043202dc91c41a3855e0d0c03f81a3070e230c47584e104322694341831883470abc1a1807f071226ec33d83070632068c27189a486330e7c069807f06d60e4c1a787930f2e1e543cc878d0efe209418c81fb0d920c2a18cc89510110c1e11384e9135108ce090834300fe0e7c2ed82b7039201ec069836b072608949ff930f27e61e943ce879f0f461e3c415882304660c1c1c4831910b625a433d82b112b2138c4ae84fb034607fc9a6805906a2187441e431980fe04841a1807b03920adc15d839f06d64ffc3ce878f04660c1c1c487a310461e843c687890bb64fcc987829b0486008400782af04a2093c97983190636138c512886d0cf60d3c13e833f07ea232a18dc07f06d60abc0108017003a003c43289f50cf60d3c13e833f118a047c981431980fe0dac1cf824326a20c3c923430780fe0dac1c388e125e623ec26e943111f908ce0e4807f06d64ffc3d2874d00f608940cd807f06d61dd2090c07f039201ec1b58121070623944b6831927fe25d446887a50e9a086403f836b261904861cf85db05760adc0e4807b01a601fc1b583930486090411989bb12d2263c11286f927fe20fc09087a50f3a243c27d819d114607fc400813b028619cc46c8a1506d20cfc25b961b231908ce1cf81c900f601fc1b586eb046625b41c493ff03761e8c411830705631bac2e2935084670adc0e4807b0226110c1d8883f056208cc18d89a5033a23aa18dc31b11f60c6494089e508b2286218dc6eb073e176c03f836b033a4614183c39f261e176c069807f06d6491cb0a9333005240a2158c07f06d60e7c4a8895d11c24ffc98783190f4a20c43cd922a846720fc1d886eb0576072403d807f06d608cc45388eb043248f2119c39f0bb601fc1b593ff04661b24451423380fe0dac9ff87a10f1a0e7c2ed93f304a21e743d2930f0dd6034c119830703f613ec18588fb10da491cb0a920f266617041584307844a1bac1cf85db01a60e4c0ff88010276050c33c8a09119623ec31b84b7067e4a0499b8a1885770adc0e481a700f601fc1b5839f072628d44b385db05760c1c4c583b1144213ec4d9880d0df24ffc51e879d11465322183c2bb056e069c4b38a35039201ec157839f0bb601fc1b589b30df24ffc9f9879d10061e3c0fd830725e64d345108a3d070e242418c84e113e10c6637c807f06d60e7c05b924685770e7c0d38a350bb60adc4b38877039201ec069807f06d607c44d986f927fe4c3c9f987a10f4609443c688230576262c157819b061624243168387147a275c3fd92472c2a4ccc9d585c500f20c06393937285770ec441f8a21033a242213ec09703e20e7c121823d04660abc0cf827d0616402c7b58e910c5a155c019912a856f07240d3839f00f6034c089844300fe0dac1c98243047e4f8c43f82b7146a284c4d985db09fa089437c93ff261e1e943ce82bb03fe0d2c400862127e224dc46a42bb847e090c9f1887f142604d409e83190672235215bc2fb00fe0dac1cf887f057628d44d983b1107e20349ff930f1442242451e87a5033a4c2c33c879b257107260d38243047e0c8c0e48ebb23aa235419889b283930724193833112a107260e48323034e01ec03f836b073e0a7414d82b70776141c2ed831b070e14cc4a889bb055e1bac45385710b121fec40e91630f1e20941a7830103ee4d322b8c39f01a608f411f82770cda01c425c893d135114ce1cf85db064601ec03f836b047a08fc11286f9243a1e943d187371046215c38d4507935a0c944b143bb917a0c9445b431b863601fc1a183890d3201ec1218021047a14cc0079119026238242838243047a09044a88995055e048c1dd8ef11da23c341fc8e688a0f0e7c2ed821900fe0dac192921d241e25543d283ed29310c6e475832511c10ade4b38325136507260e4832500f601fc1b589ad12da0ec441f880d134a23ac4dd8219033a1bac453923c856718dc33541c9834e0aec0e4883f101a21120e4c3b112ba0c8c03d807f06d6090c11e82e705a20ba414e883f101a3dec0e488e112d21a74112819d1ff5069e0d3832306660ca419a81c8834f01ec18d8619034d0ac602980290126169c15b93d905620acc89542b78eda448c38882b70eb511d6a29802d0eba1d8c3af91170e460ebe3db93d905f616620d3c07f06d6090c11f83af135a1bd49a181a70f42283c41793e30ea6258a1d7c39f0bb61bc4a9d86470b260ebc378864700fe0dac121823f044a4ffc0d387a10e7e20bc32887530c4211d41a093e30642232409a94b888eb0ce44aa431b80fe090c184831b0c2a185c23a8507053a11a2283c29b00fd11d603f823d08ea0a6c73f4475863608f430b861500fe11d414e8f8a88eb08f41218f6b05ba20a411f8f590612044c22191291f0a11d44099137222e34fc157880708963e0a23ac5a7047a14cc2e5841908420f147c0446985b6402474883f9861e5944af5431b8612044c221807f048608f411f900b1f1a3f2c14e829b20e23a94af5875d226e445c8a28d3f0fda0abc831880708964172184c243047a09047f28f6505b63fba03dc243047e0c2403d88a907f2220c18d91d50c4221e419a84750c1d0fe61fc889d114a) (ReplayFast.packedGroup 6 0x24524d4cc2d0c2630ba4d2c2eb05da3c7a4cad379050a546a4c8c99106f626524d0c31d2a5605324cecae5022e2d224ccd55b16a923de47b8c1b16924cf4611499586fe2d424c8cb7706f230f24c7c60929e2213248ed52b123926361988afa912322441928be6931326244c58bed185a547c5b5498b86660ca45eb498998e60ccc61442f385e6261e198832515ad2616192833115a1260e0838214930338ac2108e3692ff25fc1bc837317f925fe5a8836d1681235646a8c66854f0a9c6014905920a12b24bec1050da525ee37693090a251416282851e92f30deca7e497786b20b0a208c0a7082125d6379861923a647424b9c487090a41da4b8c6f5073925be40a94db23a915fe030857e92db1ce447840ab841202ac0a6496b88f61fa20d7c367035e20fc1b1496981b2344a4b3c03b1cfd259601c8e648ac315846a04963872a08524b0c0430c5d257e48680250a66063a4aec05500a63f324aac9551d5121b6280886d042925660ef90f70ce5255620f910492a741f472383ed213125468228e9b084240f24a4cc4b23b6305a4a3c5770c8924de320924a9267047c0918aaa926315542ac95c91f7d24868138e0907d20732349cb5506522cc2347c68f0d2624ba484c6d7121124464908666921f05cca5549098b761902481c103107d23f634a913c91f718048de48f79846185461048d5980e23545f148f5ac3e4552478c50107c923ae00d80de8d6718a4a9b46af8d5e1aca473c6d706b20c72472cf8d1ed60b74769463f9cbe42d41f690e685e70bcc57645ad8b5a1a3c2a145058a0a18fc2a1485790ae30ea470c62906524f0241ed69b107a4d047dc48dd890e3b1a46cd5771bcd2356a488c6491a3307403e8aec919f088c52348a38a6a228a465cf511e6e0fb46fe48c9897a1bf487b48c78906121c76048c58c02230e08291bc917b39bc73d84811ce51ace359851e916f55a47a145179cde39e420d8e708463145c11848b38e720f8a456c8ad1e6a37ec1f48f3c915b22b41f683e71be922b66f983eb1e591906320863d0a8522a62da851e914f47c4a6748a5ac7a42d2451c53d0c8922867c08f8907ce3e0a44ecfb51f3e0f9c7d348999c163ed41f68f9e912f38240e683ed1ef1225608f81649127185c281465d8cba198c28f489197aa0ca461048739d5a21cc75344a780d6129a447c0a101bd222e11581e6910f17e465483ed1b1121ee0b7817b042907160e2887b20e5220e29f86d70a7121fe31c8668874b0e94278453f8dfa1ada0efc6d70a7d07560ef81d5042921f62b68fcc90f7420c1f68e3c90f308ac8984877a08e0bc4788487387da378a438c9210ae521b625083e090cf3e4c1f68e048307060c0b88214830b1a3c1b2417382e6061410a486585d23e5a431c9270429217e07f802490b7047c0918a4085432434150485786522f6a42ac9050961212617282e91f71211e48284aa86af0d5c1ae82a2908b0bc484b483f8c2e0b1241ed69b05e20b6481b41b3836606bc01248298cd618cc16244a7894e4b0a402ce4307d242020e7c04302d605dc33e88050196073c2f5481f8ab610ba40dc20524b520561cb81490429204606d8460901b58044a38ed4900f047c19886fb06f254a2402c0170cfa010c48980ca8947128c26784d10a3e1404a434803845e052cace406980d2019410a447f898a11fa3e7c01b025d1e563178793839e08523c8c4ad232e053c097477f8c6e12dc3354775814a08523b7c33f03211da6ae88e0a8a0314044a947398a0224c2372c5012c691b4e2808f748d931404b4f465f8a02197a35ec50129bd1aae2808e208d4f1404b3b46a58a02570234ec50128f519f6280954e8c03140430046738a02585a330c5011f31196e28096388c5f1404a4b46218a02455a30ec5012925185e28092928c1f140498c41058a0204122fbc501122117ae280912e8aff14042bf45d38a021dba2ccc5010cb515ce28086608ae314048ad45338a02453a28fc5010dc9085628082148a0f086c1bc962b01e9124e490866a88d714040e794b688d314044a983e287eb1c042599654877700cc0188ed2876315cc3ac439f8be64eaa1b4c3ab2af50d4e2198544869f10848c8434d8d3e174218dc00925cd0c665228325148d0c2601f8130860f3adc3ae42f3864e2f6a094c03f02510aee2358388856f0144384427dad0630b419a8ae6847b04f499d4233866a56a20e4c6dd0da619aa0d3c8430f3621043ef8492834718c48634113aace0bc4ab1407b866618542e2884880431c4c928401780f6005c0d1890304320adc4b182bb0392069c089844300fe0dac121823d135a0a7414d839b0f421e943ce87890f361e3c010830904660abc998900b1ed6155c2344233930e0ec44068a1d147248bc91580b710610086481807f06d6090c010823d0482003c1388273067e233c094813b022e07347bc944300fa147c4058811226e1d94a2982f92ace24041798d3e83470adc00b896310e60aec0e4807b00fe0dac1cf82430042003c4d6829b07020e1c112839b130e28e43d0879d055e19ec3c6878f2b5e0d341a786c70c5e4fcc127827d067e0fd44674121a64a57aa00ec2f11dfd005e15b807b073e01fc121823d053a0a6c0908343002e1ae437c86eb12a226ec1578387118623ac2e9835302463c347348f0f1da2153c1fc40178242)) (q (ReplayFast.packedGroup 6 0x6be117807f0b9e173435684eb09ba14144b68739035e465407e81b8942f33ec17686ba8ef3285473746c99bce3a9c055829d051e0a6428c82730d92199c9b689e30d9a18dc0d78a1725e23632364c27304c609c41478299053a3884055834104e6098c6f38ea704e20a640b686c92a223b02364c4390a320a7403f8299053e173c2e686ad09ba1b247518779188d2176a338c7a8ef3363442e92f1279e5a02364c4dd238a4fdc31d87791a0e1b22751cd570959084e457821312da134435249a39d66063242ed08710ba268c7cf485d9d7e217420e82ed21ad3a5e04282c09c4320347108e9681573a9c1cb8271053a01fc1478299053e379c1398eb704c60ce47518e5d1132379473890fd0872117428c851b0eba11442258453222e02ac09681d309d627cc47840ab872e0bec02680ab042a3aa42688b569d6f379c7538271051e0a6414e826306760ce47518ec12a2213ac75b4ec1a1d23f8473090b71f7215b4029888d08e93ade0968a169d6707740e982149d63305c1bd8c509d5337dc68993d91dd93a9e28a8de69d474f8c71091548f9f002c3e74e979dda344c6fb8a0f0ada014c73884749beb3fdc80c83451be93a4e2bb86c89d2354447374e89a5e2140c73ec607262d39e630c8fd0946f07b422e8453146d111e22383409ce705341904e71911a155c2a690ba9cdf3e5c8c8907e9cbf0b0437282c313061154a984c158c024702508ca1106f60db460a4605829612b43688e5e86c74fd4085836306c21814a784e638d161b9272fc6d70dba141272bc503058a05140c64e219c42042a72ac5031206063271ece611f7242dc8748e3587da4642710d3f51099380670782d71c0138661c995329c2302dc0734dfd816e48626fdcee105de3ef26fad0a71fee16a47594de78872118a6e5cfa505de3b5a6dec5af28d136366c68d919b220b5cb524d91a06e0b4c7dc4d8da12e403c16d8f909aaf1b5c36e86df0a09258e4b182c4942f25ac4064949942e25226aacba5066a2afa1e1c3c30b9124de29585350a6e50b449b4c8399062532689d0e3215a3d242408f3499f73954af290a507d642ea348c69109b123be017805311dd231eacb8c42917b22f44638eb11d69084e105821312d933c660b8333189d335e6328333183932a621384f6991b028443d4bf1845e5812343c6870d6d11a6280821508d2036c012485790ae0c941998bf08c83190491a4c87844a25e2623cc17152e313c1978c4699070314060890d2385262e4c58c2c8eeb02843ba4bd581fe1a722a0c63729d906e61f288f1002606e2298c3df07c214d49e34023804614c42a040dd9c6603748274987a3b6261a515c635145526164c28ae5064e2f5263dc44f042921f68de95dc8b6f15ac43e435f86be16da037c15300dd31ce6548cbb0d3e32da60dc2272505303ea7784bc931b303c199898c982737e42438e6091bb237473a40dd87d24162037c0dd00dd299e53395a714b526064c08de0981f56246104023a0a2008c71543c387860ef2603c20f01552fb66038bed15d9301e19a83311875103e98b93f5081d300e023941097db0ccc58a4be7a70654725f1c0c5018224725bbc67d01952db671c82f11bdd2d5e300847695f70b9cac04ad79ede0b447d24ad195a20b9c1688e0095a3389c1668e0e947f425c83c8481211928f68018f8105b6415251dc2850a85201640290789473413c8c88f868d2f40f48c88f7e8b6f16dc34b4a2d9c1a28b251bc9830589288e024862e9443288c5104a35894e115a519c5a70fc928c610291d8945f15e4478427b8bb609ea516d4ef07be52242c0831e945718dc1f24a299c160fac7d346458a3e1ce43224a278af252fa512c5db2409288eb4a8f9105c63ee243bc8771efd28867c391992081287eadd83a32aca323250ed5ab185d286e1b6837b181d285650a8c2306fe2d2245bd443116e0b641788fe894330e2450984f2942f314460b837d16b128561bd837916c5281e50383e4942723f4145965e94232ff41ba8c3c941f3b747ce4a0d9d963a5c7444a0b9f623b7c2428fb88bff3ec42ff8f769413048c08f8ab2919b20ac8ce480d919a20322f1c5e3185e0dfc5a545e386f2178a503d1890e71274610489d0940b07840eb8214836b06d426c49098dba2422501d685097d280601289838206260a4ffc7012d1527f674282e50a2d22de7b18f688a2f145c45b841f08423cba4fdc54d251e43f24c7c98f2371258e083810312c60b0a4fcc415115316c445449f7990e320c4d98c1293eb045c0b2473ba8a21cea4f9c52b276d27c666784211aed279601d89e493df1b0c93d49ed88964e8ca5249eb8e0254124f4d1bd0fd10b261ae93bd0591279e810845692cb00d44b249e5806600dc73749e38dae1b3c33349e18e16597c9b849df840e079a4ecc6d70db2161a4ebc6411239275663d8c2d06fa2daa0f6c53d03d9274610181e691e70dfc47949bb8dda23ca1c7c21b071d25de30f89ba925301fc49449038422240a44ac33511291d4e2a996728d1b1bd43a944418c0e25da022c045088110c62189690810b1a3404249cd899a10b42968415003614bc23e49c9802e00922bfc24d0afd271e10c8ffa8bd31bac2f44253846e094a4e2c02f25a90e3e27d838e8a4f149c8a549c38472590a4ddc3772cd926ce1b9923e935b0dd497549158486) (q (ReplayFast.packedGroup 6 0x407421f8f0f05ca07aa235c1cf20723fa47be912126fe40720f5c2732015073e7f48f7d0a9a35849bf945327be50ac0f5901d1c4e009c74c8f0f086e073c235808ca10f00fc0bf956aa10b15341f58055124d3fa614a8fe9052e3a6280ac90f0f5d3fa68428fe9061e40527f4c2891fd1405614c903a9fd33fa40149015053240ec025901d0aa2243c3d7943d04de40e2842c26d1c4d11ae18d805d001211ac0ec85ea921f024c88a8729048e34fc05e83772ce5029e053890ea103398485b83ed21d141f642693e2a0ef27e400d86d2a0e748642604d559aaa0ccc1988acaa0c71bf443f505b852e548282bca5115da2b1c9878b128d0f01fc37e859d0b3e1a1a824c26f054540fe2a88ce681d303a42488a1c93bf0324231420d841a277a327c6f50c9d03de5448b99185a30ac07b8ae6a06b047c5235027852e09da811c42517bd404e38584592829403e253887aa01300cc9c6942a9f874dcc94f9672946b083c51a47bb9fa23d6c16d8fc2873f0eb41cf44c78972118a1a5d63307e90cde7bb84c0834b1fe40fc921081ef034c2ed87ba812f0cdc37886270bb6034c10f8393027a13f4ae1930f0f421e943ce873f0fbe07fc40081672652025c26380f7069601cc03b81a4a00f087c03e86f5066e589c9995001a4121e9439b87d5298e03a27fdd62f230536d66319431183d02ae1e380aa8503169c1404ce7806a507a4b2c9e512c9238e19888e291b756dc46d4cdd9b6a339c66e4ff7883a418a7f8c5f9199e3464ae58d4690ab18dc42a4f85a6b63e121dfc579077d1b9628f83130dc93236044918c924f00b4a254025824e04941208025124e32326cacd950fd93fbe02e80de9cc7392483f83ed213502fe36380be9c431bf40b48e630a7d2c462838b109ab738847c74cfb9ab633ea7f3c5150fd10d7e30b835f0a3d3f962b682549fc7244c0c749a7934e3e7a7f0c273032134ae2a98d2a97ef1a2c37f86b68e731ce41f241b997ee0de40dc4fd980fe159c343491782da245a7eac0531c513f36345853e9f830f841ef80092c213eee04a964092635a148bd4113822640ec7df82d91ea9065649881948b5b01fc2d64fa1983e476c6314f9d98ce476c6114ca9a9de569425d46958d2a32a2725ce4b16b9263e4c7917a9c97476c5a44ca99952136248bc04d122d355e6ab84b08a93432c2a490bb0a9e42e22a4c5470a9242f25fbcbf71691380670082d305da389a5f9c32506662fca70ace152326392a7cdc0230d760b9c67d441189aa10427ccc9550f520bb4742495592aa422a4cfc5370a5e16844cf4f85a45a09da7bdcf7b1f76153c7de4f7b8a9a15242a38fbe9c4739c47118f791f69388e51482db1c460fac8114f7985b640d27bbc5930ca9260ea188c22814b260c05248cf850624320d8c1b1119d28760d88f77043e2a3a16ed07f201a0b747904a1b943628727bbc1b1119e2bb270ec76522b9233e11388ce907f387441f4f75a8ee2aba648c61919213dbe82a82db20053db67308e2305b6382a74acec71d2a0b6c743457f8afe096a7b5c32717c13d8e09285d29e5724b479590f9072a185a23ac54d08e911ae106846a925b4c54432440fa72224b2164d151081d029605282c88187030c9124f578a1214122a0c7010a813d2621493a090bf090c42f43518d820d427a1c21924710f561d483d487f3154c1fc4959a6c625623cac0430f2911ae100846a8d470dec351492b80fe24aa797c63b23893cb6432944121f13cae432850321f13c7e064951c9e03082c8df49a5845a24a2083c2c50586041c8da45d3849a01842e948779f1a464482a486590ee3c044d288651da9269617182e11dc921de43b89a51f1a0bbc7694d578da2355a786c2272a2916b62d683669e1302dca514f0185ca0b7c1738f2a9dff40f48238481207d3bd605b8b209de3099ca774edd808e18ba729c983058121164228e532a2e3b7a765c0ab086a48cc0554ec1a7ca396275fcb1b156e0df45774eb78d864902754cf25211a121484b4ea3929e1e92422cf25108a3e426eecddf1bba0bc46f44e73845e260a738d5f31cc11e4631d8790908f040442349ab935641e20edc1db03a217aa446ce71111a3e942a48fa09c7b0c4c1ac851e9c433c84178907e9c3b0e541604df580c6521a1adc389072a0d6a496c017270624b250bca170389356e17888ac99270f9c70e435b842a0d6c28f4c7ba0fe42141f48e488043008416141e7857e079a501c6f11b990c865018320968f1b0c9024ae395c6425c7a782d5206d2cf68748fe127b23982571cae305de0b748074ae39e120b5c79246518de61942475c84b0c5e23ac09849118e02244251bc02f007237aa060c0c1018a00924f5c0c1018a08ac4898956933348b48aa939887ef126423d432187ee12fa0f3d3c51ce50536105820503cd04be3e7812f029a03fc190496d872a0a9a4a1cc1f18d60df45af46c996fa2662356d69706da0dec57142a79ab62d1c1534505aae61bb437b8c92894f036c4a1437396960dcc5fc41b986da2cf20d7cc1706f22d62055c6c91d4e09c421c80ab04e60cfc6838de708ba1c0428d89eb0c6e397422984a704261fa4759812c815702ac1a086c91d4e09c41478299053a0a7c1398de70a3208bc21c845d2ab2341c44c8e5d1bca39c487e844b08a21d7489b81af146e37d41dc950f1c79) (ReplayFast.packedGroup 6 0x35141fc8875043232ba6a8ccfd19d6332c1688cce9a2f10848cd827f1a7e21d4b3986eb23c64c843fd43f98ab200ec87e876308421cac3ae91371a8a0fe469f92fd10e9343667582db199528ce103821119fa0a746af82cd1aed0846103826f19fa345c1398d991a31081e103826f1af1081e14e85f904de32fc79b8275279a081c108960304e60dac2c48d0d14660a2c6a84a338ab250ac3b082470ec61cac3ae9137074e21d47a28a3304fe34fc3a985db0dd63cfc2f68487104e1d343e091e29e8b3d140304d0d93e210841728d0c9e7f1564a158761048e1d8c395875d226e0e9c03088751e7e3d1665b8d0d00a60454b384f3f946609fc69f87530bb619ec37585ed22fe46726a8c5f919e733cc2438d509e7b37642438d0c9e7317e44f88ff09e6f02b44b6826f197d3c3637c95389dfb4e2c3d44eef883e4692772c4cd0e153a660578073000d25ce4b991ca915f22bc3f44e979eae144a744c4cd084e56c483b43b187520ec24e2c1f10fea35cc96043c3a3424fe407d8d668557176c1554051812615441d385a7037e06f401485d107861ff44e286eb0f56038489b827f0bb617b441381ff01e20144b384e7b883238d47448e9717be39ea74bce35090a3dcc86289cd939a4d5a744cf73219939ee7b98f3c9c6b38d420f8e7b083232647614e7b9c6a106c73d8c9b216539ee20c92669c6b106464c90d2967f09b40c8468989ee13c426193810dfa1abc344479592da1e52449ccfd112516ce03f8b3e8aeb16cc2ba42fd8aa20bf22b8c96d0ae10c4e36e8312946b079496f4a1f8dba28d24b2c3b712c9287606d961c8f2728740d8c509036107660ec896d0f2524de1148f0c86931d9c50f41e780fe079a097c349025d2176213885c878715441e1453b8a7624da3eec4c90fba4ca26ffc7f322c61ffc1c98747055604d49564a7f864a29fa111c2232505344619f866c98f310640b14beb8092444a3e0c2170432086c52346fba1f6150c12c82c4895712b4255858107c51bd637d86f30dea307237dcc650df630822f3c5e70df21bbc63c45e798561bac61745af985631dc1968bea898f0bc485d41058f82133429e8f0708fa523408240ab9e9e131c79c80ab1eaa16bc2108e968b5f16bc7728d11098e3ce40558f551d1237fc0998f530b5e09bc772413380a600bc2a8943d07da15b43d593ef2962058c8d591170bce087c09993d88e2f0fa49f687170ff934ae2d389c28b5f16bc7a28e9701563d542d284c71e72154404a942b1a5640243ae8699037614548a284f3098a59022d7ce891bfe131c79c85af07d23cfc225842708b916be2638f3901563d542a894810f661d942d7842b285639ea2d7c4c71e7252043d591411d1237fc71a8f5308ba110c2258f3f285216ba744ce891d2f326c73d4e898a2a3a247a2842708c53a260558f5504da3b942638f39007609d47a9875f1b29344612e8eee81570a64055829f1cf502ae0558dff1dca10e42638f390ab200ec688828f1dfa43f43ae9141228a131c79c845d04ce110c7448eef1e7e0fa4a144d11815637fc7728439098e3ce46888f5307da4644231841d1fce10bc7a24e35898e38d479c40ab81563a4e14e88649d13131c79c844308963d1420e93a6898f10cc26346b184ea3f82263d37d098e011473d44c7898e37fc3588f45084a4b1a358c4c71bfe09b477283c71eaa57ac3ae91450d61396613888028ebf4ec43e444c7898e4d9c7aa44c79ea6011473d807100963b94a29875d228245147a7875f1e7e131c94693d726c923e621283c883ab027c00b803d081e35d448681d48ebf3dcc7a286b188664f8212ac56d00a600b49ef875d222e09543af87b70ec61c8c2a683ed276a0204a1a944d0de223e22d7c2671ddd10b627b84f3085a0086389802124a23a5a043c4b3010d10be2d784cd293a56c400d847d0da614bc358842e9c4f430c72c83eb21b5363e20f8f409b03156caa885a11d2627ca6bad5851a3e017402f81d48f5b10949be47258662295a1d7c7ab0f661eb488b8725075d233e467836093d740f480682d120fd25b614d81e3272a17e44f584812d2636040f1896c93d71b6c1ca86d51b1e0a7c35b82a692db1b6c36a8d7512d919fe8a693d8857319fc15c92d6919f0e54100820b03563b723c8c2590c81131e6ff90851e7d01a61158069098e0cfc0c7822b002e0e04b4e91cd018a2432121d665028e08ac00b89eb2d3901a619f80688143005c2fb891880d3049c09284c703560e54115801703ca01a444788c106ca1c4c16287910cda072405084a70c1e28bc0a3824308ad02860f2888f024e08ac00b80a1119e183a050ca3101423fba447c1ab1d120d82034c127024a131c0d583950456005cad29107102a01a4253888f04d2467c98b44c7898e06ac1ca80171d32389c11581ab07024bd2787d0af217a121479b4e9989721182713c125024e403a6b0cfd51f89280671c82db1c2d090e12193af0152280259fc1b323690c4e3688313107d03de07b8c1691071a1c441437386e60de41b68b3e980f02b413c82a296ef0814107818e921305ec0b78b7688d7301c484831e83d71084aa241cf839e1d748a281eb207611ac6b0902f206e10ec28a8d951d313586213846b993240da21bc437258d10fe819919083d73a9c81b41cf839e40e47f48f7d08d63a64af5903b26fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c23484ab0a6e47122d5c1ed0b5619b440f84568d4f129c4ad463b89be005c115814b1072200c09281270d4e24ec25384ab238a14dc31d952282cf01f410f87f70ff21cfc886816719ef07e46564cf58aa6489c87e48e5859a0b9c0e7401d91ca00740558cf385b2073a00ec2db003933be2a9854f1f1933ae13293f10119339608b896c99bb1bac45a406180c23a22344c0610d1104160308104830701840c1442f80c210ba050c0610141075603081d499a701846ba4ccf80c23602484c0611211076e03081da814f0184053477580c21dd2665c0611c411b9603086e48e73018439c402580c20092052c0610149288e0308a2292c301844b04cc380c23b721afc06106bd268e03089a2997f01847294cbb80c238f2109c061042530560308c14996f0184759460580c21812475c06111d532d60308e5e90bb018442e4bd580c22f525abc06116ad11a60308468940f0184503464580c2191247dc06111f528be0308a2e93f301844fc4a0580c22812461c061118522a603088a892fb01844be486d80c221b2357c0610d5d23c603088f090f7018443d417380c205ca459c06111651976030865c90f3018443c44a380c2128a438c06110e1140603085008da70184369465f80c2197a35ec0610d791aae03086aa8d4f018435346a580c21a9234ec0610d3919f6030867c8c030184300467380c219ca330c0610cc118be030862e8c430184310461d80c2187230bc0610c2d17de03085f68bd701842f5459980c216622b9c0610ae514ce03085328a3f018428f421580c20852462c061118932c602a8162995f0b9c05542b58aa60ad2656c21f24e1041e08391d69957002c89a4ca7807e4472651c22f009e38cc0c8819324e650740a3904f07da0fa4834935b20b1327e11285d901aa40042604c9d85aa073c1778f031bda0fb478542d585aa0b5c0554c9780c2049409381d3201d02fea018593017d325610c821b151131ce1928ad297c30cc4b3f495f80c21dd44af486380c208ac4314b39837628224d0d67106010af600682bd134114c6225853094670d0c8d149f18416113c34846718ce24f6a4b6c96d0e331c640258f208e331c646f8826d12db27c476a4719946625b47948b391cda10844f887191da92ce64f882971da928ce79389f104de3b524f8cf2512da3ca428a8c9b08c2118c7368443084e57ac791943f0eb9158e1f485628e3309ac12e8f110e323b9a4b6cea71e49221e02494408e9702240c547498e920dfc1bc8be08e932cc41bd8b3881cb08640e587490e961cfc88680e502c11d0610f8741260916ae2d595b88f830e0c5fb46dfa0f242541a78f908db701847398ca48dab5a647c3467f8ada19fa328c089011606ca2fcc64b0155152e161852f26ad0186683806108eb14541cbc43308c50e561d58095284d0d363e095991ee90c6e3148650841b05fc23a42078ab200d487e876308421d84123872b0eba44dc8c78d7910e902f60dd887480c3081c05e8061196a09b4697820d1a1633f41388d271ab908362fc8061040e121c6ea406180c209c410680bd0bf232742438cba841b01841068a351a0d01861cb8061072a0e5c0308d19017a329c2fc831b1aee0d3caf583e70eba341c6b4914500c64e7467b84831ada126468e92bd138235aa18dc29d04190186106829d072e083414d806119860b9c6754061872e0d3418d85f91a0e05fc677834d072e0c6c2fc8035040e01842b6820d1466341c0bf828b0a960e9c36f93df0eba1d848a282471e7a1b549bd936319e63f9ca1296732756574c221844b0c1a4e9c6dc46d5859a0b9467a45f38a964b4223acd1527390e5e14a820c817b083414a80bd192e330c65f896d1a1902f62fc82072772083405e8071063601841f6856d00a60e5c14e84751a6610848d58c9502c511d603083ed07f315b408ac05308e902f6056806100a600bc1d38d2f07f2038c145829d285635346728dd10eba1d8c3b08093226e59c43958247017a045468b43f9815a0a2c14e8d4d19ca463a106c20d1d4e341a1caccbf12da333a1a6c207072e4d8c56d431b840e32aa106c20d192e0c6c14b8ccb19d60b446ac431b998632fc4b68cd305da33aa106c207072a08349b8828906360d346998dd905da362a1a6c5f9015a337401a834d07f2221c8c843f980c20bac1768dd504aa32ea1a6cd2f1a46346c69b8c9f07da16941a6431b841a0a24138831a841b02b4151826d015a0a8c2fc8035040e432c36a86db0d6e0e9c0308237041a10841fc8cb5194632ec639856d0b4e121c2e8870f193a341c65685ef0be64d7c65843f9884200d41ca83f91a9a37546c4869f1f8606ec15343f9884200d4030943d0e321ebc1358d63121e351a106c0ad0546432c36a86db0d6e0e546e88dd9196e362c6a783ed01260a9c0dd820d19ce33f46af82d104d627c2103c26f1a0e145410383f9195e346c2fc84631bce11842138d330886348c2a891290d3e34da657c3f904de330a519c4191932341a1fcc273040e091418dc397072a24b2108c31b077d081e2fc82110ab200ec103827304de09d487e8761048e1d8c395875d226e28cc67e810d1e6e16241458d5108420fe46a28ca310ea32bc6bcc2191a2d35162fc8559007643f43b18761048e1cac3ae91370b7a0b346a38f3901c6345a1fcc4210ab200ec87e87630e56) (ReplayFast.packedGroup 6 0x312c1f483e7196609d46e043fb89fe109c1fd442989fe347424c83fa84d313ec27e84f918de32142708c8083fb13fc27e94f283df016c24383fd06a607bc214851503f6016c215826908a211540fe442b8a2a13f427c8463085612dc37e8c84885713e421584e1192110ae27d84f90c3232220fec101002e325c0988047030213ec27c887b09a231749fb91c5096e35247cd41ef8a2a07ec9b481ef093a32dc09641fb89fe13ec27c845b18fe138463e41ef8a2a130c0f781fb03fa13e422a82690dfa319c58b8a1b154d10a6843817f007e07740e985eb01190ff630f805a878f107c2108d9686a7016c30f805b07a20d4c232854f00964a6427f843326ae1454b1989cd22724b1c297800d237a12641e382f107b10f1e27c83c71a623484650841f07d6312a1a9c05b00964a641a9848505e234a21a9c3531a090fee8948db087b344a468043d184aa0f446d08255009634d402d843317be0bc468743d184aa372402d825507a236ac1e98dc30932121c68791c127ee14dc9b484d102f623c21e9c48100b50f4612a83d31ba60f441f483d887a3095402d8555117212046db83d11b850f6613a8cb887a313ec27c83d087a7016c2aa825509f613e41f388b9090236dc6e183d18a2a133462e43c79a4a2734694429389f613e42668515084e31c2134c601182a471424d84cf0a3d095614c829d04aa3a9c6c2425580b60bb47538d2c813312cc38082b280b7016c6ed80990d7d029e22d8f050a3222ca04cc099014e34e204cc0991aa6016c1478dda81330a4c6dd8099197a0f1c6d282691b8e120c12a8daf07b238743de4255813232f402d8ddb203e3d242258d43002646ec12a8dd684d3016c6ed8269085d0f1e134805b2466376a149c26900b6376c14992331b490a4e04c8cbd00b6376c20e83fd0f9245143b287ab287a375c137828f1a7245746a9426980b610e46ed4099813209b469c80631b9e09c49ce8d7b05ca02aa04cc3fb1b5e016c6ed83c71b4a13fc27e8099083210f42148ced1b760ff41e987c307ce1e146eb826929e6350a04cd6451b5e016c6ed83c71b4a0f9c1e887b90f8a10ac6dd83d3013233b41498d528d7f0a7c676442b80b6376c1e38da51b9e13ec27e84f91b7a4d1428a842f089a113c62b8c5d1396371c0b98a1d0906130c055803f10a90f4e2ac88b8814f016c14c8dda80b7029c1e98dbb1ee6369402d8d39052e33b4210844b085613fc2138c4487a710ac02d8d390d7e36942a888b907a51afe02d804b1a7110ae02d8d3904de375c02d8d39085632f41f686be814f016c69c8daf014e1b146eb83e70d7d1b1602d96488d7f012c6d24437806a027a053c0a7197a10ae02d83fb84da34e2053c05b1a72029c1e9c29719d9029e27f84fd00aa0f4c8a087ab0f721f1402d8d3900521fb46dd809f11f2369204fc55127a5016e02d80a71b4a027c676842107f636bc1f48d7107b10fee04f8ced09fe0fec2158dba87f734746e7409f814e027c6d243d989fe13f402a83e907a507de20d964a814f029c0228cec814f029c6eb84370f5a36ea053c05b09fe514c3ae9141228a4f6c3f68daf1ee636ea02dccbd07f633b401985530d8a13fc0fb81ef0d7e016c20c84271b761fb489487c90e5a22d49c2405b997a591465e83fb19da016c6d284212bd61d743b191450f620ff4a408dbb07ce36bc6e789ed0146029a02dc3fb19da00cc2a993751bae341c6dd8f731b5e016c1328d4280b715ac27f84fd00b643f4a2a83d89a0f0fec676843789fe10ae3f696530f910fee04f84371b49027e1fd8dbb013e10ac8c581050156120c6e343fb89fe13ec2d2841b07f64e4c3e447cd806645b2264c7cd0fce112436184c8894712d48cb92ef045e1c042514a1b80fa32b49328160940f0d1418749a39c564644701495ba9823e924abc2c1274a0b0a49dd45908ed24463528b5708aa117202ec51500b9207e13582a28d4f0a6413b463b89825314a3542c98456005c8e6895684870894b03405d848609c412184e90592017422e42c984861a9c06d822b0592137c31d86a50fd11a9e00b80090026051c65b82a081b7005c093816b10c501761158017041e017406d8fe28b57005c045808910c50b2612184e9258d0a0e00b845300c6218a121c4df0486052c40f893a84870a0c0c8833f0506090c11584df12b613ac274951121be15143f44283848613ac274822b002e049409381e303ca2f7c353828302da268c253833f2a22311c85b8ec7212e10749a582c921ad0a0e27584e9045606ec00b8a31220e2464047828300d24d2c22e90791d5616ac84a8421207d1a9e0e9824309d608ac00b8d0711e228bc883852b0a6a2444141d511112241b2121c4eb09d208ac00b824303c6074c5ef828311e228bc295853513e6244484085310a42543a141c4e904862f7c27580171cba1a9c518845d050627cc2d58d02850713a41218bdf1cba079440286a7002e08ac0938919220e078c26f82830a42404c824428389d613a450d8283111d090e11584df12b613a412191951a163f8472e4243acca051c28c84df09d6090c5034d0b87824df42a2852b11e2389a353c125024e005c115816d0d4e268a683c22b002e05b4092812703a632dc2538cfd8a020f824add3f7246e1a9249dc4af2d5a3cbcb33481f8296005c11596651346049409381d300ce)) (q (ReplayFast.packedGroup 6 0x17942e488190f6250f41da40ef883e03bc75044719ade0e2c1dad04f049a1624038804b04ed0e2e2b683ed23560ff41da40ef88361d1c82740d98a8e08dc1f58d6f0052025420f84710c0203642ee838b01de202c40993d507fa172a077c5ef00aa0ea48a091450e0a149c9b2964101de4194247847e87fb188c33a860b0dd20f44a3f438b883e02540148547046e15ac02a83eb07520ec429492dd0eb64b64387871d0e4e1f1489186e9071658fc9c296411fca087c0cc867907f9068e02a9141222e149c9b281a31fc911c604a841f005208dc2b580550752151c9ee94f904a61db43b5911722461c8c39587c7048e202c3ad838b270a59042e593d508e2066433c87dc8e8f013c88f473988662734b374715a8a60f247c346c5924e155c67790708d7f280470146bd807628da01cc039006e52ea355c22511b5155617882e50aa91a3e07f9312868b114c1a246638cc61c0a28fc2c11cfa0b121acc51f06b21a72344c2eb05da02aa33ec23725b91976347865e8bef154c8044555886615549638e388aab58cc837843307923e34836913926ae1514006852f28a6419c8de875d091e12648a0936520b904160828f130aaa4d9c78e4555820a3c4c2aa804b1da515562fb81051e26155478d81051e2610cc9638def28a61d748a293e11e2a27342a28f168bef0414b198f12820b041478e8ea71e3104160828e6b19363c622a7c4432849041621083b70a9e00d41378f1b020a0fb42fb4601a2664f6a2fbc26d1bdd14d600b852b0a6a1e42082c299052a0a5c1448f1d1e2239ac7798551020a108480a41058aa20ef420c81050a8a3c5c4e68f15083e15560228e6a820b106478995dd0842106c73581051e29153e0558ed31e26153c77985a70076187c67a454f85162192298c61f015513fe96f880c89fb00d4017803b1bbd13ee27d82e516d913ee701948b1bd513e608f8123156113c6574832717b1133e10b833529f50cae2678b4b09e20caa267cb4b06660caa259c68f233d0cae195850908c50cae5b38b6b16d2297c5ac84b30656133c5598b4b0df20cec27c432b86562c9227cd2c516690cae2678ab300fa2d2c37c80d310a24ccc2c4832b13fe2cd2259c4cf15662d2c2598b65027a0cc43a044cf899e2d2a278cb6914be0cdc5ac44cf88062cd41928b5909722da452f84c10f4a1cdc592871b00e20cfc65144b188f653bc389446991861fa2187c09b061e1f3a22dc6d70c6e1ce2208cedf090e3ee20a9c531077e112c004801502a6116c208851b08d1032e02180cb17cd00b601695cc89470314026449d9ff23fd42428ef685cb0b94657449b845e2052241c4512aa910f643d8173009910be55c8333155d02860048013002a028468a405b80b637fa028c05b00a110ae02d8e188853016c877440f80b64aaa206c05b2d1d0ff602d885287f7016c9a641ff80b607fa1f3c05b0e290f6602d874687a7016c40443d180b620021d7c0530ada0eba02fc05f25f50f1e093886286c705244314353894e0174230434589560f82187c16d02f21e52149d34b135e2852141c33b107d09a633486390589095600b9161007a24342e3805d0506116a0fbc43b03ed07f643c8127094d07ee3ba82a283df18dc25141e19096017468a414fa79619ba053c4270896018c053405b80b6053c0f081ef03f6330402582f1198907ee0f0843317be07820f7c04503c1032e065816d02f219f20f0c1ef03c236720fbc04303c624245f341e1993607820f7c1e1193607840f7805b09025a4c6df41ef80b6121c68441d599a6103c0ea805d089e116a0f0c1fb029e016c66c81e1090e33020f0c14f04aa33a40f78cc507a63384671851503fa337c2d2841b03ee451440981e083fb1334a0b81fc83df053c02d81ef090233820f7c14f03ba07f40f78cde83fb053c66a84fb09f21334772936119f256c46648363199a18041a28519182107be0a7825519d2169420d81f70f8645143c2881303dd07ee0a7825500b6106421d842719d2336466f85a503ee1f0c8a287851026121c66081ef829e0954674805b0902338467181010a2a0784662949b19aa1a7c134849919b609740fe8cc683c3053c12a8ce900b645cc66a8a3505ce33420eec1012935053e0a783d100b607740f08d9d009610cc5ef8d2d05e234220f0c54f09fe121c684810103c2109c6d987ed22521f2434f87651b0a4dfca4d8d2c83c3121c6848101084200d41db854f09fe078428c861f225236cc26695b10da507862a784ff09f613e463896591b661fb43e4872d22524e1434c8dac83bb07746ce84811b7d077621985451b7d053e02d83d10a9e095427f835307fa14540fd81ef03c2366c2428cff029e0f6428a81fb09f613e4213844f089a387c63a8c7110f61394344414f87a2016c2a7851503f6078412a84f908320f1c68e844f089a387c43d936909864e0434484b103ca07740a7807f052602a4a3788550bee408463380470cba197c7cd429383ca35fc03f91b9078e02b427d84f91a960a4c645840d0546011c42a429389f613e437e84e5254e1af45038c1083c3145427d84f9052610641e384cd26c23b9422784ef09e20c3c5408d4b0d5630440f083451afd0a4e27f829307b344a46cb41ef87fa145402d83d10a9e13fc2108481090e09a421483e7052607bc1ec43e7884214546d383fb09f2) (q (ReplayFast.packedGroup 6 0x4fd44c6831509de32dc06f851508a639720c2c00f001a00242a186fb03091566231846d23ea14a6191803f0a4f05241178515032511b62318323007e092413b800904b6160c37084fd0a52149c357846d15b514a612d85370a52149c1458503070223f427a45298dfe1a2c2bf45278a6e140c19190f88a4b18d429c44fd88c6145427e4523970a2e9c4d68ba089fb0c8c23187011fa6003419184630e0220a402482490646072415988fb099723944d344c98b3e19b2252c56f268511feb3f8be118e511c655c833116a911b6093838888631c0443f441d91ca52fa200c6390b3e15ca18ec6d711ce2f5418e43ff82da05e410a43d989fa379470380291d050f567d282e31f1d0eee138961a80bf05ac02f4037820a0eec01b8e7e8063279474180311dad0ed62b585f28717089410842fd865604b459c8718854318e448e427f827a006212ac3fd0eb1090637e90f724590846377965d1f4507568a885b910b9068e0c8807f240e00f415041a188324dca0a9c149294d036606c80ef8d6a46cc096829910c903662e781490d6a01fc2e6864104ca379c753822f032502f609684f90209027e2618002811b24dc1d98b50809f3a9c001402f8da21b5c36e93170d39004617182e10155000e001843b0101000e040802f009e0a2c820828f1d4202f47c3906b0482000c719809f00c6036404682eb020a05dc0b5877512be00441a240d9883202f47c380031c6600fc08281c10bee109c82f409f883202f421980d8809f000c719804f04ea41a2027cfed01de027c75080031c66013c835815308323504a9041538b4e02f43f28f8681df3a847f68081013e41ac2d38419017a3e1c2a6803300064f7cade875d0ec61d8489b872b26e60864219890f19ea34fc13f904f147219ec06983a70b1a03ac9d587310c1a233205ec00304da38ca04fc4390103000c719804f01023504827845d013e03bc835802f2ae2112c252905e813f02040018e3308ba09d402780031c663504827809f088641a4ab8844b20be054c835829f051e0a747508fed20824e9c41887c906861cb405e837282a7000c719826d1f0e16943af83ff0fda023c12a8ea0810302048278153000638cc22e81a10ab2457a0d0c443013e0ef43d59141228a068482f93a71fda0a3c146906b27c23a820d0c0031c66110c2259059285246a204fc0350076027a0a9c0031c66013c0a98d41209d054e231804f076e03bc835829f1d42107482f845d0a3614649bb844d089e13744be962481df0edc0018e330b7a106ca9081d520bd0366ab88a38813f3a8414b8f868103000c719804f1a8100be8b38003800600bc8349121005e41a4001826f1f0e413c2ac829f20d6005c9d980810eba0fa48a290590af210ec22e81530886417c20d93a7051a3fb2040c02f20d2000c137829f20d6413c51c80030836417c2188105090e41b2001c02f20d2000c1338fc901023e1c9b3904f26fe1d743b1913722821cac3d8809f20b20fa4a1488812901027e9b3904f053a410403f828f1fda3a84027809f10ea03bc0dd905f087216a41a18372800700bc834963320d6548482783a701023e1c11a8ea1005200bc834804f2bd628e43ae87630ec20fa48a2824704ce41647e4805300060384077905f0b4a025417e93970fda100438885d9224a068406c40ef8af2168422584610132596a06cc46d09922072001c0811f0e3a8483595eb0ec61cac2a98029005e41a4aea80b902ae417c3d6904f2a42158c001811920b206ec1088104813f15e48278ea1083210740a9905e810300bc1379068805f027c83580811f92013c01783eb07da068c82c904f20be383488f84431d421fb4014875f01b100be077838b005e012c827402f813e41ac2a3802f287a1ebc14b8289052a3a847f6890f20810e2e077809f076a416a077c09f20d602047e48f8728a61d8c3d8838b076a413c8ff899b01dd0ed604f906b009e447c750841f0e72417a1c5c0710102013c51c911f08663a841e28a970322038460b8ba9189a2bd4155916510d503be82c901f20bd036612e8f86813f027c040917c813f4d9c82783ed1f0e02047e4945314721d7420c9141094a417c80f867120b102062c48071049a09dc04080d9053241aa040c24d0b1201c404086a720d50206126858900e202048138ea08103020407080e3013d0206014905f0346014c0778081076a1c7206cc5a501b1027e014854700a635bc82f81a307160ed438e875d0f56202c0419453013e3e1c8278f7320b2132c14493c91fda17941d480290a8e15b402982370126169c96e852907aa4454972819f1a7d0ed682f81a30ada450488b93dd076a413c7b9905907524f6c9d595f4876b0e9c1a793ab1f0e0a247f6438b805202b42de8d6f0a460ed4827952127de17941c543b5a0be151c0298f7320b20ed42f294350b2a202c2ee939e876b417c7b99059084a35bc1da875d0e290ed629285230052014c8a0911727b64d947f293dd2bea050c4e192e483470fac1f690591ee6413a077c02920be014c04081eb0e3a413c8a091171ee64f7482c93db2bea4a5404987d10fbe068a06cc0ef0756151c2b68053046e35bc1da85290eaa1d6c39487c5048e1ec489185c9287a3f942f2904f0e8e3a84014809501b21fb49c287110172590406a84490432067409f83d90fad0ed6077854708e2) (ReplayFast.packedGroup 6 0x36c0618f9b03fb030c092812700ba005c025825d1cba11840b784bb094e01bc43141d3824a049c00b806d1c1a129c1e340db80ba005c04489131022036a061c1e504de01740e9822b08c603246f38017024a049c23084a7042a243406180a92ada0ffc0fe8a2f10f618848d991f705be201436f8eaa85bf4d2c06e82df297d15fea5980028af723944db41d5884e0752292c57b0a490ec60a3874a807708dc1d8403192ca00c2016c03b00590af600d82bc814b082c0524535867214d211fc23f0df505c60b889168ae7185c72a41b7836e1a522b1c8e51edd079e31e81e6814b08040524359907e0c5c1ac455b85a20ba476845298156073c167801c8a47193425b83e089fb1714236c9ef2bcd0fd68f989c50a190bf603e918103f21d0207ac0f516122b9c1bd808114962b9ca508b02825f0ab4509408195ea2b9c5258225160a03d45848ac301020dec46d408194962b0c0698ae7044a2c1404080eb221a1e8c1fa921c810302045828593160e01c423f8ac301020c8c5828a4b15ce03d458486eb0c7205441fa92470a8602b4124829504ba0bf409789a487eb03d41bd8b0881032c145258ae701ea2c2437584c10f421e943d187df0e6e208c561871b2c1e1fec583858907ea145404043f595862b9c1128b0501ea2c2419d8ad306f6236c1f5924d07ea2bfa22dc07501a24cca222c32b025a111207acae701ea46cc52582fd960a0cac1bc921f0f46208c3ce91630f4a1cdc37c8ac30bb620943fd871b049a16240388277052a0bf207ac45b15ce0c8c58284eb06563c343d2874d01ea1374580445b95ce0c8ca188b02888b2ce4082418383224d4c336409d88b6199a04dc5c70136027468f818302e6000a207c2e905ce3b8a0c2cc2106f22d82083c3bd22de34fa02dca7f150d003e09391b308da016c0f8800f06622e9a007c3310492037c0078127020e103c23681b100b646cc0f886f7299e1fd441587ff0f4e111427e836b0a120c8c29181ab259a0b8c1938b7f12f616f40c28267125e0afc75d418583560dac01f804904ee09640c244fd8d861a6c9024445a42e2e9c30f931d09c62e7a0f8cabf159a05861bd91da80b7092401f80df024e103c23691b30646058402d80d70362476c30f92ed0cf2138c546416186460584392832301ad058654a80d781a6111202dc0df024e103c2ed846d0dee06c420c810d00b607e406980d706f60b8c52394cf0fee5034901939b0e7e05841f6954480b7092401f80df024e041c207846d021a13f41bd85db0dee06c41918445148e533c19382e3281a29f49cd863900b60fb40f888a689fb092401f832301be049c207846d06f62a1c222d68923f2162422287f288db11b4124803f0646037c093840f09fa46cc29485430662156a0c2c5670309156e274837b162d150e06982250df24d0c46d879d0b1211168b1844504ed14a611286f906622b1c566837b08b24d0c5609249158913f623680df024e0cc42748a5088db037c23684e9151d11b606f846d09d22e82236c0df024e11b42748aec88db034c124803f01be049c20791b3064611b41cc86eb09d230f2236c21f01a603ac27488d08733176c397873722c6209c1cc82aa881f46cc2078aef1746310423684e9187111b654880d304461fe48868cad183d103e8d9833114a62c6c20786ef06f64d0c3d2877109d2144c5894107824e041c21ed4e106620ccc58c4399849a09dc2c485ec820f049c6aa94e301a6037c191803f0492041c2c48277049a0aac3c0877109d247e45f64107824e538c6aa80df09d25a245f640df8646010c12484fd01be16241338107024e46cca718adb04fa3554a77843d07320e040d592cd0baa0a8c13c8dcd1406584a1ccc5db072611b41cc83351886300430f85c50cf617a2236c22511b60cc4356443da9c20cc458c832f161d103e112821f15dd0e6656f8af315e22bac33d86e90b8a189c2074107820e037c1338323025a0e6491a83bfa3aa18f4a16439981be162427e810d0efa15641cc836b077e0f565f98528877f034c35586931316086405b91fb03950e6627e8107001a037c19182491a92252a083c0df04ce13f401f8107070604b41cc8d490a06284c27a439982920e6428a832319510e661918193045e13da083c0df04ce13f4191803f0092010c124800908da04b41cc8107051e2554385915113c20efc22781b7096210f440286df1d89041e151854313e6352429a8106873311b406f826709fa0c8c024804304920e6491a85350da21b5c31e892b142a0ee416f83d48a87340c15143998b121df42ac839904f20a8c68189f31a92041a1ccc3990a86086434945598ab20ccc5c1455996fe0ca45d2454381a60e6434980b724be14a65ee8329187d0e661cc8dcd17e511b627e8cf1065613f406f8267025a32542368589064600fc024800f0012368c294854329de190491a935b0ab631ec9e8950e8a87262c46d85ae8a53099c2f185290da21bfc9f889888a5335242f1868b0c3a24aa236cbb706662e6206fc46308da14a406f84efa36604b206fc0df09fa00fc124832304ee0934236855909de538c6aa83230e061e4c5f68e970fe6458c41285d717aa43e2277c323007e01241248009131a145447a83159f0a397206fc4fd007e0124124800b064609dc2368559025a096400481ab259a06142b3828f06c2)))) (q (q (ReplayFast.packedGroup 6 0x4dca34ec97312d91a563578a0509e51a366098e4e8d0747bc082441188223e7a338cb4712f5199e27c896c8c9f2afc08b8b208c9b0e0c7e6464b825a17ac082463d823e0062313cd931cb9188e351837b1d6d183e1498a1526964abc307461d86fa11b2306cb1723b62bca305c639266d18265148fb4834b01f40d241db83b628ec163457f92e21e84417868c83af000ca74857f0c96075a111c61f28fa088a2d0c5a12ae1180620c8c9900050bbe226845c85bb047c29842d585ba0b540e782ef1e0506de0db84f28bef17dc05582ed1bd517de17582ef1c1d11c62388aaf064a2ab2238c331064e2cc2217c42f066a11c22f9c6f70bb617b4911940c84bf034c46f824304be1e722f5c11f2a8517a631485ce8bab253c36545cf8c9e20d46cf403980723b5a2e6cc651842302c8f38b608b93176c37885ec8b8f0054425887c8a6704b40bd8532882704b420945af88b213d22d4c2191bfa0e6a2d0c27501b90afe25a814b01160afc1b180a08b3712f400141a5844e533c0d288a68b2b04b4b2381048b0700048e145778d721b0c2f6455b9976224a251c00110c616ac12484a28a87544405545298b3600045f545058932069a266c1b306cd129e5cb94311759126e2b685f288372d245b1927916b5104e1bf8ce487bf0c8c27d82e512b60ba476c83e91dad0ec6000822b076225340458928878f04b442d8104877f1bf419f877e812f1fac04b43a9845e12d499f4363909618bc098810106890d4e9c4918d11e10b7e16f8c931c490b7e1f483ed204908e63048238859300043b741a3800208ac8e681a2857f000418442af83fe1e5a148c7a50a861cdc971425fa2c6301c154408180ba020212bc5d90dee4be211cc4992c9a4d720fed11d000250420edc53d057e0a1a094cca525f6076c09441d79d8e108485b41d38ada15ac7ed41d18aa6576a0d5c36713b216b20d3c3df07c214dcb2641338aee340a093c0ff262604960008130821309cc77840db809e1ada00ec01d0a520b9c2ad40c5a31a28c424d40c3a4624fac91540a3904a4b4c15440858002320a00dc05d13be0174051836b010a1fbc3cc80c300d22ff40628c3709ca30f430f801a818b1c7c97982ad23da2f6a061c05d187602143f3883b01460dac0618c3d235e19ec062408580ba028c04283871879021602e861f021201a45fe8127186e006e271806901b6000411580170156049417282cf039e213400d95a52c0a097c9638a0e803721341608cbf0586006c29b853d0a5e02144f88412824f20dc7d48c3108ca5782092c001015601740348bfd01b604945ed82af039e1c4c4ab95dc824b01a4000822b029258146b392c7109a3932084c05d0c3e036c0518001045630ec055810909c630a41c08bfd29222f6cb0292c7024a39347529055099a3fda092c0db045600040a4818f2c0a02ac02e82e5059e073c4268ca904be283a084c05d1876028c0eb836b186e19e48d78841105e04246188627034d042602e8c3b01b60004115814b238617ac4558bdb0c86022c67540db814601740618c3d06722f6c19f8c3b292203161c08bfc81870e1c051d1b300ba000444581ad045604247ee8a1101464654a1c92c88147017461e861f142230dc5fe8001014612dc618847908ce4242051cc3d0c3e1a0c61d91af108620ec3cd878f1f521c7c23282ad2396012c40640a18036211a048c0010456063416480c513a1000600b8125024e00040b68353196d00961df831e8003030c00081d11a2100163308c8d04b5000602e91b3000a06ac000824d014254440128c2318ce023e1999430804b00940478a87172e306c11387f312f6458c3618824811f08a44bc4025983a321c54d4005814246cc02e8c2118ca058463640018356001400081330142036c2de81570c3e417471c805504ba1b147c64005814246cc61180a1236601746339431000302848d9800118da0ccc6114001802e06ac00282571226049c1b180a3024a129c06d9107004a3d8c1268133014246cc02e80010122141430f801704ae244c093836301463d8c2de808f08322f7c3d4408f802e095c489808f018604340dd81d3091a1f6c3fb850a83a716f48658ce6812301740508cd68003017466b80c3021a01740ab850503a6187c0488eb91d9237a4747822915160ea42b58547000208e45498a6b05221924458896883a7043411380918c3e3ae47648de91d7a4e6c02a85470836058a002c5bd014246cc061810d00ba1df442b82270a0a074c30f928327361fe4865910d0ab2034c248877d00ba215c21082270376055c67380050122058c07541d3918e0c941998bf48357030c8d980db014204cc13b86a7052e074c0ab94ef2a22012c448905d20e23a942a490551c72015421081628267028406d91b30186043411581d3029620e424f951103560c7c13b86a71122012c14b90711c7241bc7e590551d4a108409941d38142036c02e84bb2c1a06a644880028143036c8d980c300ba08ac0d481ab04ee012c38181d3097658348c680a11462064c8408003290e231416889032032120481841d381b608ac41c81d180ba005c64b8460835748b40a581d28353036c061805d03fa0b7ca0e852f035212ecb0685031c4506a616f941d0a5a14ac5ef812721ea036c06181fd04ee08ac7b183c70cc207440d481ab25390f1e271893085bf) (ReplayFast.packedGroup 6 0x4b43f445cb95b6000a18cc31906620c9c53e4595814e3e3a2bfc32d0afd154e2fc810481fb000442f89c901fa50622a6c4e7053613ac9c184dd0dfe05a4369851524ce4e0c87987e88a0f2854063425f844a298201cc5db04bd00b635e802d0071076e0dc80c6802f005c0ed44a3802e128a050c0170141100600b84008967005c2594493802e124a268c0170cb9030600b80c0810b005c04244cd802e19420d9c017036511ae00b846a891f005c6ab4171802e05c20dac0170369120600b860488df005c320442b802e1a4220bc01713ad0efe00b89048757005c438438f802e24621b0c0170bc10c3e7c082f120a90b7e27480bc857f55f45d1428d85323a4a10bc33b067e2cc49368aae838722a420b845913f101fe03f8e3b08ea390a03fc07f038609ac702407f80fe0afc0e18e05008e444c72084811c9107ae02381fc80ff070c702828d12da011c03f80851c9212049ac8e4083870edc16f8de303d600ec0e18765042e10648c895590872109c28a8e4701c638fa10bce4305be07ac01d81c30eca378c1db85151d4e391c1a780e3042e071216fcc9b1c850afe4b6828d890e39220f5c1eb04de38141738e48842f364c71f41eb84e638a20e1c54d28a650ac6f1414185be406c80b83eb1c3504fe113821f0d72307402e8ae4818f04b433340c3983e0504635861f01862be40e180c706620dec2ca813f208d050660f81c309d6030c57c80c706621652061c1c3028201745af8a9d183e07ac635894324621e944a78c4d08b2136c06141eb838601745af8a9d0432050427384dd189a317c05b819d077e31642018be5028610ac5d741c39b6a070c57c8331183d070e0a086cb183d0506634814116be307c0f581c329ea318a0f5c141018e557c2ca41c382822d7c60f8a9d045e31a4063801702460ccc197810518b20afc9394141828201746da889102820174063822b000205240c795f719510506aaf8c69236631ac60f837b0c262be44b882211b8a1e7c360882b235d031e063836b1f42307c063813f16be0dac191821b07361e9454e8507129e317c26d8c4c827f0174275838115f231ac60f8c09019719ec30f95f8818f0c8c0638b5f183e032c02e943118c5032e0638b5f15f2307c09f80cb18d504fe19184eb1b69032e110861f06f6476c63184df09d6317c1088c6a818f031c1bc8c1e818f048c0dd896d025a060454e80c7016e313413580cb009228fc6c6810b09c20cfc74840cb825a09ac0c0911d1b19031e0dd812312da50ec0968157018e050409f40c78376048c4b6812d153a08640bc884b061e258406580c7051a217c066820b06c230240cd91fb038505066f1826b1d963abc2a38e81289a098c746413f84e607aa061cc5f0186085c57c40c396be19e40ce8c530d32273c4e98403153a2f9410c80d512863d0c05780b3183e030c108838f24f6186c0a0813f0e1a3bba10bcc5f18a6307c5af8217033a1bbc1be92310f4a2a7439b80d5138e213c0ac838e86172324261429f827618b41e885fd061509562df8254817351249ec40a788ea3e4201dc29f1c8a07ac01d90431d9642641ca8f93014e41ec21093bf0dbe1d94aac81c50a2a34740719088812b108401a8551012a59049c280b91dde4e5c33c8219033a3372028c093084215440288ce6872b00ec266429f80761b820f5cead1936424a092c1e30195038e3e48d948077029c83d803b12da121c84d40a788ea424a01dc0a700960a7c84c80e31c6a42243748e45014e09747e78053046e0a5c7568029212600eca12844308a60e5428a8125202203e4847815b89324fdc25e84d110f500ee83d85510b4a02541d58e4500a608dc0149083038a10dc3d59141228a1c1401d87072c8211bc2f7848f2382423a071c6e91c8a029c14f909904ba3f3c02982971d5a00a46c383f303d60384071902320f60e9c2a884212126154c21b81630f56056c8a085cb21061c5ca1485dd2bea34ac97245cb8646112c51684610a3a256444845538dd2408c2e541eb814e07ac47c907a83d71ba472280a7053e426412e8fcf00a60a5c75683b70b9607aa14fc299014f154c14f80a68acb1594a0e46e9841a424a370c27120851b7e8c88f92814f029c0fb9092824b03fc36f8047024a300a36fc0ff26de154e0538f9321363b2c1739042814f3ab40868f932132154c811907b069e172c053820d1355172e0e28d1d2ab1154eaf58761048e1d8c395875d228a154c01990891c6a02542d280b9270a1fb477785cb2c8208640ce85d9038e4c8489244cd84d6410a01ec017007a0a3426641278092049a365cc630d962d7c03491b32696476a365cc6306f2476a362c37123b5036e37f80da893b12746334291844a034c14844298dde08941d087a50faa1cdc2ec95fd10c2213ca35920f0166170440743d38cf2067406983d308521e0c17f88248d7308641128b488d6b02dc21746ab8a6e096428146a7853a43e2148c2912685157652e8a871542030c54c455781fe000402481308aab155408241d18aae07420c1c33f0d4e19b4353855d283a060a353c4b9072d1a8e09b81390e21127660e8a9b18ca567c62b41158976000a018c295053a0a2c14d8a0f032a22f401882e52bba098c77690fd0eba1d8c88b872b04e209cc6fb8d130ada4f6408a83ed1e1e12747f385a70f9a118c20c8cf512ee)) (q (ReplayFast.packedGroup 6 0xc02140c40d07ce4f64351876c8147034c051419980a6085a051c19b0332028a10bc5a7012600a404187090e3a1c8489b8759121e0ae4140416781ca305a0b2c2bb06c90516000822b0316051c0a280c08237437467a89a681cb03948d98167025a059408d84e1086609cc37e83050d9a2d5c3f440e588c6059c0b2811b01ca46cc096821709ce012c9be913928ca0034189883c842f46cc0968ecb09ba1bf47f384e70a9a146c48880f50c6e018429041cd8d8e07a20b3c33f0235059608d833f0a2a118c07284ff02360c8c0ed836b296a05942708b108237046c08784b902ce060c37e86690c66418c07284ff02ca12dc8d98123039a0c9408285c702fe28ac01141cd897205940ed836b01ca13fc09191db17de1be44e3819b07062f4a0b3c0e5021e046c25c84ff0972040c23184e10cb216240b291b3011a12dc0ed836b0d5e175c32691db241e27da08dc10f0a2a043c07281db06d6059427f93810616162435785d70236483c589411b81ca081427f410f821e059c37e866b0c6619b40e482b3236604b408d91b3025a4df437e87e9113e2d5a0b3c0710dfa19ac0e491b303060644518884b145612b422b80dd084e118c11781cc821f1bf408781830cd619b48d9816704ea0644518884b1456118c28d80dd039b037c31741678dfa043c0c1866b0c6618e415984e108ee589423b87e9137e140c13684ca821f1bf433586330cda0acc8d9812d021e046e270847708661fa2087c12d042d03968d9807d01ca046c087866d04ea055c096937d0d19043e0ed91b300fa043c08d80e50646055c1b5812d02be51cc2d48b38823703940b3807d02ae46cc25684590236055c2f5812d02bf09c46fc411b8dfa23040e4865b05e6192a087c1cd09c210640b391b303b60dac1c184e700fa56645b98b5111fe2d045b886f9243a0cc4999845b0f421e7483981f90e7e1e3c0af923b0236043c4d041cd81ca01f40ed829b2366055c09681db0706001423191b306561bf410b866d13c61b343728271067a012c0e6433d8c4e4eb210bd37d04ea1a3209ec13d0729039628a816700fa46ccacc81db06d605940728331259e27d20b3c1db06d6517c28481db06d6476c19e91b30dfa2d4c0ab91f90dee059c10b8fd308e10cf619e80e589fe059407283232552034c5d040e589fe059408b807d02ae46cc04681db06d604b40728105015602dc1688c2909c20e0c61b92e117f913fe0b2833d15da12dc61891b3011a076c1c18bfd1366144c61b433d82ca46cc04681030a1a1fd46b9952d0c9a076c1b58123261a072c5fd80b709c22fe20b2d1b3011a076c1c18165067a2d2452d8b3b09fe01f455784b7169a51845a7851389c2118a27fcb5314b60e6e1a38b20867b0594102d26f03b505968d9808d03b60dac5ae8b5114c205948d981db06d608143c5879d243a2dca102d1b3040a0c8c1928b371952099c8314205a36612dc5b781db07062d04aa38b370c720cf465482670a71059655a807d06620e6c3d0873f0bd605920edc4ff1d964f44343946523664b7c29f868b0676332c19f81db04e20c7c025820489ff040c44140398df200e2266c4e707810ad67a68edf056a3be2256c89b08c1128e198943089232bbc5768a47157e22ec45f8adf0dee10e639a8512886b08ac02e95c48803234454743f590ce1652111c11f044508c62ad8bd4830f061c118428f9d96207a107c6cf051d019e1078066827f089409f40a1801a02821e3c00111150ece0028520872b087c50d436780ee3a621a2c0ff1051087610e83f4863f13fc87c431d80823b02149c36b05250b5620c8efc858f327c893428f8db20c72033c06706890a3656886be84bf07ac46741898b3a10020a6c26b00ba118c115800101925a740c4814d000220f20c4c271029a08ac0009237067232fa0a6c14d00ba46c20a6c33f029a08ac0008c9b2d3a0174231843308c21c0c0c48175140a09ac2298339196a24820a6cc9b067e01742318461086612ec000814d031205d4131806f094508261bd8aa6840b203464e82d5072a0fb403f4203800206420f6d2a1092102361d9808c8357289c44c408d926e097c04641038206379a077c00d01be03ba081c515000903be8de8fe681b711ec507405fa9c60f1a002c2991d961a9c14c8ecb00be1c4c07782c50582180c0d58de7266e099c00281ed051e040c20c829d041210d4256922d04160804132918d1cba183c56d8696800b379c0d5805f01de0b1429b8ecb01b608bc00241038a5e14dc08141ab9bce06ac02f80ef058a180c76593370b95036e02f80ef058a181c7658603266e2b6c2738ecb03da0a7406d41ab80be03bc16286030a5e14f429b82c10e263b2c2408de7266e08bc681835304ee1334297828f053a06aa081c28f053a16b2077c00d21ea03fc02f87130fd1036642482e51dbd017e02f8ecb0519017e7658de701b2031402f84390bc227fc08180ef03d9040e14e828f283603fc16393f5020639748e2899882073b2c4c6800281b3099402fc05f087203640f68ecb1bce17841008203040a0c7c36b82770db60b1c147829d06cd017e7658de70bc209dc765843901b207b4a7785610bba040c02f89e88bbb10e42b08de71d960c7c76584b1031e1774652828f053a00ba0c7c05d031d036676580d8831f329c0c745e19d96182c21c8cce8bbb) (q (ReplayFast.packedGroup 6 0x4442101caa10186080c03883471761080e10183231305080e1018281984628548ed427f84fe22444c1419983320aaa13fc2fb1542030c63686a10ff2208c88687f322c6089c5d880d3055612a42e480eb00a64f64014876d0e46308c7fd808284c308841d187a10e7e24fc9994257823e0cc413f423b8cca007211ac2570bb20fccb5483d08463109c22695b109ba117a10ac2d3039d084e1458ece841b0b942078fbe81bf037c0c841ff9c0201fa0fbc0d101d507be83e915483bb39d46c78f4c80372afc00d8b20827f08bc09f41bf84b643ec92541b5824a08bc1d495fa81531ad4a71409b9cba030a02cc3310005015e04682030f25013e01a8966806700cc13a801e8067063c0da8f8103de041401982d9200500ce0c781b51f02007c027905303ba06ec04d8e9d006641340f78105038240f41458feb0b4e015c8d183431099015e82687770f8e0b64801810b26c213140544033831e007c0da8f8121da013c82981dd0376026c74e81ef020a07040de81bf20a203cc1d6903d05163fac2d38f81006608d46b2826528563f1c5e8875d0ada1d64b3885fb00ae016415741ef83de007a04dc43b013507760c781dd1d3a326c00141dd831e007c0da81dd03df083400141dd9f02013c082800303ba0a2c175903c83bb14547c080331fd6118c213854f015a414c8258e9f0fda454c9b940a98152412a0dac26d003d06be0da84f2831f50e400f412b85e2041200fc01f1c5604ac9b38e368257007c715812b0096380a095c01f1c5604ac0228de08257007c7159457003e38acaf5875d228a063c9f2812b1c61063e00f84331c5504ae4e693e11c5d02a620f8fba803f007c0278e36812b1164092401f803e06bc2a885bd076e0e9c080812b1bc2260471c80a9000638bc2d2809503d6526c70b807f047617d40ee869f22521c3c22183cf0a0a38b204ac12b015238bc6f08e03012a57aa095c1ef035d02a61db818f015216e4213949d025502563b082470ec61cac3ae9145012a37820eec3b70b7a26044d1825d076e07720d7c3b7035d077613781dc835f06bc08241ef83ee000a0eec277052e09dc144818e835f38ac2438e38831f38e40f7810503ba380c0c781ae83df121c71541af9bc2384c71581af04ee121c08281dd825607ac0ee8e1705ae01fa0d7c58904de380c2438206831f3784715834f2bd61d748a282670046407c70689c11c5d04fe0a48125031504be4279409210a18ea092c0df025e04fc0928bdf030207ba09fc0df030205b409f818f17be084c11781af0c4e0bbc2cc41af8c4e368c0f6413f81be3b2c117805d035e07fc09f84dd1e0e0ffc31787c12d4504fe28c81af00ba037c1c4826b02da07fc1f9836b024a04bc7658323045e07b42d882311426157409f80c3042a17145b185d51845085609f8a0d016e106a109c22f0b6a07b20ffc0df03022f7c097812503df3b2c29041d58bbe16ea0d7cbdf01be04bc092816d1d9608bc02e81af1d9625540ea881e83db519c42e9669042906be0dc8bf7142904be0f681af2a1e04bc06f8181031e2f7c1399080835f04bc02e832b01be06040c7810d095a2f7c0c9845307fe065c19180a3192a0de4b16412f81be07b408680c300ba0c8c0d7832b01463c343d08789189e066c0ce8c0518921374628812f1af907b619f80de835f028c19580c3152e06bc37c89c6832709cc72e41678a2a397206fc51501bd046e166814081df0374137841c81bf03bc02e80df031e11749398bdf02ce16ba077c0df045e063c0c98147146249cc02e84dd17be18bc66193f701de19b418a8c4681df1bfc34c80270016001422e96250236168c20a8a1f0cd6352407740df845e063c518805d0c5e037c30041c38386228c20a418f84da08bc02e817f02fa05ac0c7830902022f7c265962482cf059c0f68519045e28c40c9918d08ae287c36c84d9238214bc335946d1cba311a0f6c22f09ba179c28c810d00ba0cac64a80a309aa134c226844f102a18842b985e307421e943a691e503da0aec40241ed942630120b3c519045e059c33984d719f9059e02e822f09ba112c109925106e60e2451f8bdf1d5102ee1a985790b0219ba051c0a3184a305c05d8c2d173230ac30c944681ef30ac05d8c17135202ec61680a3184a511c5cc40bb982e118c05d84b9067e1c0407b81198b3a18d433740f79732118c05d8c2b0bb62a2407285e7014630942018bd70c620e4402e832b192a060c19f84b9045e30bc38083530b420f4c613874f17f2284c1a2896a81772a2407a80bb17ae2e640698cad0e661cfc23f92b081772e6431c833b1512039423180f50bce30ac38080d30bb632b439b88270bda162433440a388c62a240518c170176100c072833b01ea179c5cc8c2b29de1504069827504c20e6465640bb982e028c3218a89185a03dc9f8824d1732034c3bd8c2a8147305c5eb84630146020409d8a891732034c08f8394814730ac23180a30176137461340bb865606740518c9515122e640698bd70722046461686f1182e164cb07877b1042209c41781ff05fe02ea08cc1671511028e05184f506562a245cc80d317ae118c60b81ef01ea04ec08c839481472e642f38bd7185a18a44d48c170b2657b4b0740778bb6034c1c9822722ea24f4512968903da1fcc3ff807300ee458c8c388250b4e024c14089c30146) (ReplayFast.packedGroup 6 0x6c61818a4c834f0b3c0e740e38de6038c99580d50c3229346d48a4681c7191c06a86190fee20bc0d380e3149a538ca2d41a78c8e035430c8b0f087a516a071c6470a12035425f8035021a18640e18aeb28b61fa4025884881ab03548d98035031a290455b81c328e5035601a818d036a06c43ff87a701aa2aeca1b947281ab191c30c8509006a069c0da81b10fee20bc06a80e302aa190c08684c3095e118c2308453140a138c0858ae2836b295cb5887ff0f4e07a20d3c6470de6142430c81a701c60ca418d88330ee2142a0d8c22723f24a0c58d40e3948a2b640e18ace806b18640da81b10a1e1fdc3ff87db105e1e9c24580d508ca038c01a41e9a86e291a071c5090c8e038ca1b81a7159d038e0d38adc806b06d432380e303d2191c28484bf0c3202ac09681b10a1e1fdc3ed848b08ca1bcc9cd81e30ffe1e9c0c69437006a2bba071ca57148e538ca834035876e040c8758ec50b8a00d407a842721ae038c396938483d32c6c57981c386661ed20dac61909de02aa0d3c4c322a906360918619037604b405540d586520c6a039c0d50bb21be4112838d0f4a1e743d187370faa208c4278449264601cc2b585c10b7e4b642cb867510160f448a0862b07ad05c6191808504ee538c18c829702bd05a605b87d282bf0e1475d827703d6274209fc5db044a1be41d0888911b61e742a3867f1109043e9e893f08153345497d4061845a097c7ee405f80be139c0da405f827e043c054810509ce017cb1981690a2a001437f8fe70cd601840af851704f9057e28a800509ba139c27593830f8211e447a8ada827f02a408784e700be58cc0b48515000a137428d86ff09d61b747f38b5712fa1b4c04c8f072706145c101410f80be09cc27581692c8e146c26e86ff027e24cc2ed810b09ce244427c805f0b1214548bd9647069a51cc0878adb03d104fe02f96331fcd02a6139805f82d2145426e84e70dfe13ac054813f09f2017ca1c84cd0a8a44e42978009001a11f471384f92c8e00141e5809d28ea164c73d90e080bf05a427580a909f204fc28a800500be15341d9851509ce09c431340a98a2a00142a684e70152195c0ee8545139a3d1a054c515000a017c2a684ad0886137434c8f4b1e9a057c73a85472ac209ac15a912920263d0202fc1690a2a139c3368171020a09f40b48171020a145433684eb031a017c217843d01521be41bc8ea3268502a60b4851509d6263421780a915e23ccc0228e74831b05a40b88515034d05c628a866d09d604fcb23947509f2164c00180a9077242cc0228ec282d305a472c8169287205c426e86ff16ae3f9a0b4c4dd02d205c4357851b0a2a06342568a1f267e1bfc2738191029248dc352833f0386002c1278fe682e314540b8826d04d606420b8c23102d2145428d825104a606440c6829b051605c2129c2510dba14546fa92ef09ce137428d86ff12223f9a128d4390a2a05a4273851b031a05241c18957107905a628a80050dfe1adc342816909ce0f2428d826d246e4cfc23441698a3614541289439267e48dc8ca80050dfe1adc0b4851b09ce12b426691390a56002c47889e684a314543588515000a1bfc7ec8515000a4f4412894c307b612b2128c515000a1bfc45786b6849f139c89c41b589d606d208dc11b0d75085e7bb8ab6840713ac13e844483c3048c8ee41b5824a04b20d6c4590145069e2a98f4a8287131c79a413f89ce282207cd58705b64012077ce5d08661172068c05d01a20f847e081a710963f9a068c14b096a09c41d481b503c212ac13883a90202017406883e3001204c2068c3a90a6e136c8e24097867e08bc25c8701080600ac08c809724e60d4c0c18e5d03220d1407740978972586a015c14518ce025c57e8c2300560344201832517d1004e004801301120e3a068cc2300560ccc636402b98462a84061814518ce00aca048c5508b200ac6118aa1018613043d287370f4220bc0d686f9028a319c04b8afd00ba2d8c0928c511006384462d8071032212e4b108c6c8057308c55080c309821e9439b87a10f1a1f7c0d686f9028a319c04b8afd00ba2d8c4ee8143024a31444018105193e02dc7088c5b0056528c121807103f2033c068813f01f22fa20a1c589035a308c0a28c67012e2bf402e8b631542030c1018c6d0806150422c8be918b631540a182c68407308c55081ad028a319c04b8afd04060cbc62d4203896a000a0d6c1ad176103e6186863125d215b4815825301f2125a0d6cc231542030c19184c10f3a458c3d28737028a319c04b8afd00ba2d8c2ed930f104a0cfc19c8c6d17d22854128824f035a163c1018f0918a1080e611814518ce025c57e805d16c6277455089db018610643ce878f0f4a1cdc38d94a3042e49aa0d6cc6d18462a840a28c67012e2bf402e8b63043254442f44097812e0cc46114097812e2a840618c230df2098204bcc2301862ec42ed8aa109821e748b188250f421e3498786f90726087c4ee89db03d248242a3856d0b4e025c323867f053e4b6204bcaa1043e030c37c84c10f4231b44168be91762176c3ce9163104a09344ee89db012e316c9f182ad29de20bc3c49511023e194c1fc82f6828b308c0a28afd0662260a0a2c28104fe080c25b8c5b1542030c1138069181a518463081ad22ea1ffc3d3850918463e743b3836b06460f1c0a280ad00e2))))) (q (q (q (ReplayFast.packedGroup 6 0xe140358f848027145400c812d002612f42508cb708a6118200cc0190002212c00982b70afa16142bc802508a6148a012c4bb07b6118200cc46308c2004c0ad887b000205ec31781030032010c20284f2803305ec000896110f618bc661853302de0604151831f06ba0294012942d0a7614bc08d4013802600640239359027203ec05c41398026508c00c413385ce43f47eb8307214902e628a96be80cb074487e40198032004c8fa402f81ae2fb200cc0b921f203fca4a80b921f2049c07f8013021a13bc09980650f9e07f4007801f21f2040c133802f03260d0c25882790a2a5afc09a82052bd2100477f8019027100be824851f005e2f8a099c0b921f209dc355812701fe004c081856702663cb4a8e811b054504ce05c90f9024e040c2b382770d5603fc2e982a303fa046e004800b002e096a05cc06504c6004c05c805f03b61394190834081734a64765806503c60a8c131827304e20c8c009810d0ace285c08d80b90a2a04e46208aef18722ffc111942126720a142328133186504e61bd9431191d02e605c837b286214541048039179102e615183d90a2a02e45d08ba7157e5654434822328424cec1428465173a04ce09a848e817309e460e886f017200d208dc3d9142e01fc01d85b701fb3b2c07e83f91cf227ea07ec5951f2e3a047ca84210c3246aa07ccbcd06f62e8a068ca7b06f629aa05cc86926764a9411e85f3027604e43a280b90abe3d72032c0130259010e1c184e12d45004e0bf818100261594a0e8d3b024e060c068852b21f209dc105816f03020004032917b041e0aec02f84ba8027004c133801303020004425825d01f212e4081856701fa010c292906304b5010e08d829b0086094a08dc10319560e2408d82a3125a03fc355801681fb0604009825d01f212e408181df096e0004326811b01fe43cc1ab80fd10f5046e50c90f881fb082c0b2847b036d03e6009825d01f20604000811b05360a7407e805f070612ec6c18891050e18642e640fd8026046c14e856705160a6c4468001109632ac07c816f030254441438389112204cc10784bb0e061f8c07e917b131e0d6487d887b06c25532099c125083203e4a88828b0002212c655801302fe05bc0c081570712224429a820f01fa04cc18b828d036a23940b180551f5504ce0c081bf2496536c15c887a823703e4000813300be0494a88811a826700040c090f901fe43cc65580f90026040c2b382a302664f44ae986ab002e1c4a099c0012a2213dc08dc4190ef103e60c0817f0026099c08d81eb1f35004e0bf81810266004c08d826f01f1046e011814102360a5416581c4802705fc0c082af058a04cc0c0817f02f609bc6a48503059a049400982cf03f904ce14982b5030205bc01282c51a92140c91a86d10dae04cc1e68293056a0b146a4850304de06040bd8001142a0b34092951103fa106473782cf857225ba166c18119510b1615a826f030205bc01280ff00025694268810321e6140c1ab953108aa21ea15ac1eb2621009601292f0852705fc0c082b504ee06048ea817f05120a54162801f00fe22440ed8292858b00040c082b5052a0a2414c8157058a12e40ed829312ba15244f58c7909ed0b160008181056a0a541448299052e47540ab8891058a475c0dc803b12ba41144a8903d058f151c0b142c583020ad48ea8891052a0a2414c829702ae0a4c2a489eb12ba25440b142b584de06048ea817f02ae0a3487c81b5053a065415a805f097204944489511083221da15ad02d05690ade229954881f30a340da83e9056e239407c42b988b2553208dc11b00450ade4ad94bd05a23dc215ad1912bbe058a159c12508c50abe0f58276853f43f4493876100aa091c7f9875321450a1e752907120aa0d3c7c6427fab0e21da0c9c2872512555c32f8da281a300040bd8a22812b034404a826b0a2a2cfa068c22f001a004c137826b01a22cfc40d91c710da22b401182e1038903460098047045e0a7a009c10304fe049422c800d055e0a8c28a801301a2064a009c27f024a136c28a851908b208bc02f9273231a004c0628cfd133e03bc2ba894706be43e2157c27f0876049214fc05d11d509fe02e805f001a097c13f82819cc625b417883f484ff1b2412885930dc62d4c1bf8c4084bf09cc1378864801b4a64219804b078244e4432852f001a0ce4162880c84a707f487c41af88c2112c1ee81ae839b07342e742518d1237ea127c2e50aa901ce039940884630e6c5a9415998820d1c5d340d58dd6171406a40f19dea29aa070c0e107ce056407882b6819f033ca00420d843e33dcb3542058f26415ca18849084072994485890724fe2de20f4c4251db5073e01d83ed009640f20daca3d0ac62b5a0d8ce6305d225b20d3c07d15e25824586419d88b22ef2095c20d1f1604ac838406580ca096a071ca0f0d121a7206ac94f104e210c90d403581aa290401a8a4f033a294c523834d0df2038c02f8a570cf222d2071c0e314a100d606a8a41006a295c1bf80e314a2294c5218a4724d6171426d80f481c700d452b80d514824a04523403580be29445238205006a295206ad1b314ae03545298a430bb6038c27480f509be461452740e381aa291c8ed8a5081ab0dec52340358c3200d406a80e308ca11ec0d381b1036a2c3c0e18aea836b186406a80e308ca00d423d81a70605) (ReplayFast.packedGroup 6 0x13043cf882b0f421e241bc86f90c46073412185bf0b82162c0de91af05f219d409040eb8666032c37c80eb2a721e943b891eb066e29d2075d42f1651033e00380cf00ba03ac07dd1b301f304445e440eb80ba001c065815b178e29d404b8bac819f001c065803515960204563805f159a2b0404bc22502d1020609b8110800f032c0038229010246cc08e8069012e45d43ff87a706f64c6ca508034812f020400391b3023a01a42518acc8103001c08180810c9a03e40038103010219345bd94a08103032c00380810df2039c08e81db01ca0dac52c819b03c10206003810314da02045919281028a19340dc927c8103001c8d9811d00d2128c5604007800e058c0408bad09d22ea2040c0070376032c0c08163012e020449c893501d62b1c98d87a50e6e1e8439f8225041a033c17e40eb800e058c5d98181012e05ec03484e31782284406cc61f07150206003816301b213a404040d98196060437c807d02c1001e065818102c605ec5bd800701b20cac591960908b22c9a06cc00701960604112817b16f648743d188230f3e20ac3d287d50e6e1d343d087db02c6025c37c81230c3e23cc06c86a90cee19d40e581c70b8202bc0f986c30aee03ac0c48ba91246249494580fa83130fb4246400781960604112817b16f648743d188230f3e20ac3d287370e9a025c37c8939126a2eb459481230c3e23cc35486770cea15dc40b924f038e17042c680af016607cc3ab80eb00ea001a0c0c16314de29d404b817b01a2060401a818909d229620c4c33129cd060606586f900ba296426d81230c3e086ca868a7282c7025c0b18a75019617140c08a5900ba00d4110837b08d906062e2821b0c39058e04b80cb044a0dec27e409782f6032c0b18a7b179200ac112921d012e1e94566873700fa32b40fc88e282f7017c53a80e51759058e1b581db17920dac0ed802b14f6025c566807d01961be40b0c33104c103e60b18a7a8197032c5e6805f178a29dc07c8b2b29ea2f2c07280c281f3032c8d98bcc819705ec5648181165603e41c080cb01cd03e60bd8ac90d3205845e5861301f2047c0558013212d05860b0818116561a6453b822503120cec5c092bb01f2187c3cf882b09be3e8c5e1418982f62b2408f833102c905860b08bc483030df40c092531789060691887a50e6e0df40bd8ac914ee0894061807d0302253c5da418194ee11644278bba82f71a640c08111178a01740bd8b2a830306045c08699080606220c0c18d03022f2a0c6c18d09720cfc1928002831b1a640c4c18916564a045e2418980d2017408e8bc483031a6432386b302222cac02e8bc482f72f2c918879f10560df453b8225235e1b0407641698b26185419981cc823b039c08e8ba706da04748ed8ba682c74a0452c411d81ce04743628a6a823b039c08e86c517450476073811d06e2528208ed1f90fea20ac073867b2b2a26ea088c16302d103ee22c8baa81cf039c5c980fb02c62e3c0888b1f00ba2af45348b85200e2e1a088ca69172203ec5ca8b8524c62e241be80e71726058c0c48b8e81f72e440738b9314d2017c5c781c31709039e0c080e702f62e52073c0fb23662c7a067c15d0222047407580e703ee033a0c0c05f172a06340c08b1e831b2e145c88a6906fa498c5c48189970e582422c8b8a81f72e14534805f01f62e3a0c0c18102f646cc5ca4181970a2e4402f805d172a2af41bd931b0c3e1e7c415931d09be2e320bdcb8f02c22e120b4c15b179d05265d28149165a023c1bc94a082932e940478bcb026e0004a1883230292156209bcd5502f6023c11381810de62e8c48d891f157e53443fb873f23662c8432784cf13ea4cd40fc81370c3225d410e858f02d24e6c1b387b30ff906065d2817b82f646cc5968807159505ee8d9836f031a2aaa0b1c08f02b62e9c0e18bcc8293058c0a4416f822e0cd40b2c00300260412047ca79011e29aa0adc15b14f229ac0b294370be21e920b2c22914d5056e0ad81611749056e0ad816515920dbc5d1416582b6089c2848d55017e129a0adc15b044e00040b2816f02c647e43ff87a7029205ec2ac8d9e82f705244708b7e8293000411581490b5658120b7c165064605343da8b9682cb2e8c0b2814d01850596000822b044e05945c081492c0a01c42d580cd0d0105961138629065a4f020b1c0cd103601c449e415b82b62cb45958b21071a089c3768613250650c48ed86712c321fcc324869b0bca0f420adc15b25022e8a0adc69925022e940ad85932a1658620add281172d050699e8b9e82732884080c01310c9038e406871301c503ee0ed836b24f9036691887a50f361d341be867904223eb424292da8173171401540a581b2000a02cc2730392230413782750b120624305865b0dce02943c980590172000c424940d066206942ed8a6a8173000c19884011c160b9c73040598172016461c40b98006212419881a5152102960528b1315de058458d40a5806a029458b8aed158e0dec14840a5806a5a240f8405584e607242c480c3130a0624305802b0f2601541bd921d066200d42b78af680ab030c5438b972d123072012c8592b4a040c01280130002060c46081c9231a065402a81010e2643e415d86fd11f501560c18157008726fc4d382e7124e513402a8fda804b56940c8801d05ca1c4c23a8a0e803309bc13382750212)) (q (ReplayFast.packedGroup 6 0xaca88812d050e055c0628cd700ae1c0c7d7801b115246448308e14812f020c122804104ee1aac07f81fd002600142b3811b1bca043402a8e5b109a26640f2812d012e03148c881d70b99025e0098005008204b41c4815705661a6420c829f1c9d0156020908105ce0592021c083002600140208245012e099c2cf819500aa140c97887130a7a02bc0fe8009070204b40ab848126b6010cb1240af8106004c04b805525e2140c3018713015e465c1c0812c815f020c04b801303fa0024020935b15f6037202ac26729de182cad2805900aa166a04bc097010502b657291db15ed020e14d80ad015e02c47658083015a10fc05840ad815e02c413980410166420424380ad07da3d2a059c0b501660fb41fb8d12816701041fb8df6816302bc0588273028602cc1fc82631fae0bc477440b3815e050c1228041005a3b2c0ca90fd0eba445c058826301660bc475a8fd700a63f9417d871321620a2c1d680f32ce23fe2059c26302860914020802d1d96065487e875d0162232c05580b31dd102d60208cfa8167445c029856d1fca0bec3898f3105160e7c77b40b1808237cc1788e50815f010412284fb05ca040c082812b05e20c3c75280a508420104122834f04fe0fb4aee823920dd02b6020868c811f0bc4679408391ba0d3c4524081927a2fb2020c0830082023c038808102fa063c0fe88e4810309c4041807105ca063a01fc08102fa00fc044885f21f1020e047808302fa004c01f81fd0af502a613a817d012f004c336408fa87202a40414087abb20c641a382f2810709941388245003a0b9425895dc810315c40fd407b814601ec2f38aa318ee2754148407b8666028a039c803003a11ec7f340698402082c5119194801f176cb5d800f2545008601083770035008637b80d307264bfc00d83470fa61fcc0cd80b3015e03848ee401b8bb6034cb5d8347254647e42df80290fe6458c15582a900a6468ca668082801f034c2ed91f9280a0d1c3f985470b16458c3c78199230d001e007805f000e29ac5d1806900e6028c0108ba52a16006c5cb859300fa0ee41f8848d0fb21efa010c00700e6028c007805f174e29ac5cb801b043e01ec040832306762dfc09d95008037003c00380730146017c5d38ba314d61424010801a80f7001c5cb87bf0e7a001c5358073014601a4007821f00fa59ac1f7807b026a0f2c0438b9c8103001c5cb80730146003c02f82bf00d21f2c3ec83b9084603c426f8b9f0912119c04c8b9c80f7087c03e950280e7001c007805f174e187c0348ba30dd629ac2748b2104320dfca8684db173d01a608f8007001e1424091801a80430dfc06a400f800e01cc007836b00422e94088838707062c848ef80e68043001c5358021174e03945cb402180e6001c0078699023a0e04590812300e6001c5d186f714d6003c34c811d07022c841b591dd03ea065c7ff8b9f25fe1fd441587f70fb61fcc4dd86c12a26119420282351735003e03d8073001e001c0568699023a056c0108abf00d22c8409191588043001c0568699023a056c3a88b21011e18e419d8151057a0302007c07300f61a6408e815b0042020419d8097001e27441c2825d10c9003e31c833b02a2043400984b3262e563c48a800f02c9025e0038abf08262c82040c07300f600840038081157d023e003808196fe0c9c09d9338804301cc03d815b0d32001c19f811d07622c84040800717461a641bf861f236e050407b965f084e0082040c07b00e6001c0ad833f07622c845d192ff0ff2208c3fa882b0fee1f6cad2826506fe26ec30f812300fe15dc0c48b9680f7001c5d3807303b6001c0a4861914d62e8cb0c8593172d01ce5d08007800e01ec039808114b22cb48038b2281030204274800700f60cc4065886b011e29e47bb8a6c811f020402f807b000e02c404b808e8163001c5db90071751025e04b807b0196088427e40978102017c003807b06f60344047cbcf200e2ec2040c073000e01ec19880cb10d61e8439f815701020514594808f112a025c1bd80b0812f1e840038097016313b407c4097800e01ec0ab80810196051449a89390f120cc4110838d01da08cc4bc86c70c4a163c12a875d28a6170a047c073000e01ec0ab808116522ecc04b80cf14ea02c405a80cb066224d449c814510d61e843c4873f011e1a8c2e188950caa1d8ca2940cf800e0dec07d4097800e01ec0ab808114ea032c198886b0f4a1cdc07481f9011f01ec198863d019501ce003807300f6055c04081bb01d60512039c379000e01ec19880cb10d6017c0478a79128225145e79263176e11645de960900e5023e02f807b022e0cc4065886b0f421cfc0478a7b2b422ec2047d53f00f7033c047805f16f6058404b821b00f5025e02f80cb14b22cbc04b8b2280f7033c047805f16f6058403d81211772017c53d80cb08b22efcb04802a8243017c53d80cb0df20ccc751839c80f7032c067808f00be2dec0b0807b024229bc04b8ba88243032c37c8333073a1e8c4118459024229c43f88a6c8243032c37c8333073a185422c87a50e6e1e843c4879d071a025c4918925175657f4427812f024204da0b0c05f000e032c53c8b2d179e498c5db84290339023e003808f028b2f1c0a48110811f001c0658333028a1ed40474145819e03ae0758bac826f02bc05980e105f104860f986150666) (q (ReplayFast.packedGroup 6 0x3b8c7708ecd1cca011c1094015800a182400a883c808f4f642d3911b23450106002826b005a010432384f91bd63b8c7708547008e1a6402f84630156106430882631d9a08dc2b691ab06d207a476b4047800a13e413580c30a8e0a6c1c4802b1cca0d0c10985bf23461dcc3db82630b2e15b47664041800a09ac016834104c60bec27c8deb1dc63b8476693d90a8e1dac123800b0a861a64b398212805b00140168041002605b40bc8067001a226472e804706c5019e19f826b0646030c01680410136023403386f502f2055c13180070072027472d80a103720de4058ca871326265c21c8c1c8143001403f85951f2a3d6c00588ee813b00140538049144606e40fe8f008137017c19f8067800a2854a88826b1f2d0106135802d001a019a016c00504d600b4009816d02f2010444c860900920d8a020c33f005a0a6c009826b0082396c1ec8045205a098c02a4045800a0a6c02f812507120a2ca88841906863efc7d28f69020e3a2a020c02d02f205b414d801304d614a40248a23283a07f4098820b0a560a2c02083630141010600288f11c163ed47db8e871ece3ec42ff91431f4d00b619f8005005a09ac19c804511321aec0ba809b0976118424f845108a6010204dc0050d7622641d4851d0906225c30b84410c89011619c826b008a11d404d883d0706152a04dc42d10790116016833904d60ea41178475000a465430480b5107900b6016809b04d60dac131829b015e01a2016c26b013600b41d4829b0516001406d804481370cfc04d836b0672027472583830246173430c80aa815f048c725409d885a286204dc00504d6017c1d481832a223efc00b8433188d015602a83bd000a3ed470583af1ebd025e00284df1276282a047c37b06da2a12034c0051cb643c46f58ecd1dc63b847328ed7075e10da033c33901c501962f5885b2c8e1ed4a394045800a24047048113116e011421b86990f560e2489b93e8808b0014022890080ab00147cf40459c12044c45b84212ae9010e00284108083061c357866306b500e60618a5d00722d22013c0051f21006e01a80f5016e2abc8ed8ab48017106400580178172030a004c46308ba059c22593ac800b005c0098009000a15ea00bc245000a0074004c01b04c609cc0028041048a002400b804300260a6c0ff80270075010e002829b2c01009e3dd955907f1005e76582730012005c00980411bca098c03287630f623b2c0e88005008209147b68e952aba009c21094e90c7e0fe47ef4027800a01041228f6d2aba1ff41f68f792101005e002808f0082091408980ab1c12225c16d834f1cd1002600282450012005c0098d8c803700141768214802f00248fa8009000a000400b8a130706469a00bc009000205b40bc8529002601041c4805f00d210cc1e283a50a5a07b2004c005048a11d441e4005800a011400b80050012049c1228844802f0014093801700360bec76580052c66010412290f100ca1d7488b800904c62cf400b801b06220bec76580052c66010412290f100ca1d7488b80090516098c1788043109a0d0c02a80b1004e2f4477c404385e23b2cb198041048a43c403280af0686025c30c80670085025e04b806780ce0e5c02f8a050711025e020963305e223643b1872b048a43c47658ef9086603bc231805f071206ec5029373089e0772021c0431e95006e00b809b0682002400296330c8e0a2c00382630646152c1a18381015e006c00a8701012d00563668283002a027200dc0ab069a010412290f11ce2030c4ce801b054902be76582f10165026e00285570136005c19c954b00120104057822f075202d672b85010a6e0f92059cef901622f4473a40b185e23d3204bc0970009026e004828b06d60014057805f00ba0e241a181270082005c19c822f1cae14bc02e805f067e1c4c00b8ecb000a58cc0209119016202ac738809a816358cc178951100aa3cec18e40af802e0ce400280970a95026e0918b61166615fc5a4409787060e042164083a8ea591c42d9473066e13e202ace771df62f447a84027808209140138ddc80871cec4fd856b1dd5009e9ec8e668037074c4fd4017800a049c127400b80be118a004c475000b002476580050036010c02a80ff26de002c3898ec5147e4374176834f216d002e02a81fd004e002c00480ff06264dbc021801b04e6098c7658005048a0a3c2b380170ad2020c17690b72322106416a8f992be2161a041c041048a01fc07e803a80ab001400d86892591010e00d800904e60014020955905da420200dc009000a006c122804100263b2c1398e5b04c61a246ad807f12da121c7e88053023e249a00dc013001209cc0028041048a1a241404009800a091409c40058106006c28185372a961c4c9788013000a091400482731cb603fc1898323021a0dac1568041000e0e041c1812d1096055c1ff8d11232e03341f2809b1cba544417a878722c60aaca2689be8037002419c91f501050026041801b008600246a485028013006c13394ef05f6020c0fe800900820a6c6f284b10026001412281950b12010c0868d4926b650b4b1290dd1d8a0d541738133040e3ff200dc08303fa0024122804104ee1aac12d8245008209dc0418013000a396c14d8de521fa1d7489b81fd0012043402a80c30ace1aac02180ff062e001c08d85db012e0d0c11f83830702) (ReplayFast.packedGroup 6 0x586c005401581520002005c001001e060c059846108962884000800f0306032c0e480b30032167c06882c9231a2304081828b0b760eac06c82ba8003002c28a80010016017c02e8a15004e0054045808900160174117805f0002003c14d8389036600b45bb8815035100b602e805f04ca00ac0618071020600b44488097006617041db804f008900b602e8ca723a9002e01680130002005413a8071001e099408080c3000e176c1c986f50206003c1b5829b0516039c01f8097014e00cc041803701420244005858f0b160e9c21b82370b4e1eac12a85d0805b000400a80710206003c0448007007200b401381a3142a06e40c2868b007e00f4072403f8186335c1998347150d00e600a810302ee05ac01f802d802a000437a800704ea003c01c4001802a003c000802d287201ca016c001001e2194026801504ca001c038800f015e063c654802c815f0134000801504ca001c13a8071001e32a401680c1003a1184229954b02e501360078001014900b642b83d5068e1df2000c015000205fc0b58177011609d494c8363018d005600a8013009a58cc01680b3001e46340748001000e099c00996330166000c425935b29de215c1ea80d70ef900b60269633020606540078015002646340ab80af018a037c0748891083200b2057c00f002a004c51080150002013404686f5000e030c2ed858906d617b446d882724d23072026c0150026003c02680cb000a14a44cc8276809b0054009810302ae003c026805f018a0382026c00f002a004c000804d004e033c0c2404d802a004c00780070dea00e61b580cf01cd0056007819101de00e4b19825f1a92001c133829b003a054c0268583002a01b425884bb19520b0c2208383035d01b61ef80c8802b036c00a4039801e2194007803904ee03bc40d91c70322040c25d814b015e02d403687430b0a127ca43901f0ace10ac34a40af88ea064201cc0ef001e040c00380af010a036c08281230071036e0618cd701b6035c54f40af81de1bd4003800f06d6039c06d8105086a02ba06dc0c319ae0ccc06d40ef801e206c1178bf1003a062c4b18147133d03b606180eb8bb6236ca068c1c81d308bc9398a2e81c34a6407040e7818630841488a9e81c3396c13b9399016a22440708017012d0396003800f020a02840e0803881c712dc02040e1912200b206ecc1d01b7035c543400f9d9609cc00740d98e26033206ad55306f60de455d405384da012c0294005800a1822068c0050355033e00286d4819b00144d340cb800a2262064c0052979031e002889c8183001445040b9800a1da205bc0051d0902d600286ba81670014a5f40ad800a3e0a055c0051f01029e0028f888143001473f409d800a3dfa04dc0051c05025e0028f8a812300147b24083800a3d62040c0051eb501a60028f9480cf00142ca4055864a04fa029c01f007641144a8903d1ac20b1a024d4e301a6020421e404795d20c9456a402f800610f401794e2808700d40698b15163209ec5784041800a036c00e402d800a007c7c18cb11f0100560028682801f09c40168041001e09ac002801307ea09442fb83ed08ea372a007c26b000a0104009802d001e00548d9802b0c3e0b747cb837b15c90106135800500822264016800f108a1a3c6c6404184d60104231800f005a00548d9802b0082010c72d84190192098c1ec8054808700143c980c30dd60edc053837b15ca307430f811f273501060028015236600ac06184e909be01042e28fb6808300ac7588a97182e0364624402d800a003c1358041005a004c02186bb0a2a12f424c8a0e808711d4016c041002a00b4007800504d6226430480430f9e3454a0e80490a5228ac29583bf07c9010e1c0826b000a0cec44c854b10790106020826b06d6003c14d91f5015a0e5c08f826300d1010628a8015005a003c8fa826b008613a41a58096805b09ac007801503760d04131802d05360a2c261800505f6382c7da8f5f1d0e3d9c0298fe500521db4231872b034100b600a800f005a34f4002826b113218240028263068209ac1c081ef1f82116426f854512763ec2016c00f04c60d041358015064600b41c3838109860014015879305f607bc7058fb51f6e3d7c24e85470cfe50c430a94af183100b600280c3001e0d0417d826304d60054191805f00560a6c145802d000e004c7bd83930bb643c426f9511088e042c2a18fbd1c1e3d847df8e8b1ed23ecc33f85bf01260eb407983fd0cf900b6002805f04d654447dc400f801e005413583390122000404d400f867e00541c38005002a053402e826b04c6001c19c838111aa00ac0618157064654447b08fbf2a0e08dc00b8c21150e265c007401584d60054020802d008e019c19d8083013711d40714047802a01040ed802d0a0d010600a802d04d60104023805f0986020e0338844808f00b400a826b0082011c033c00507ea004c44c88871b21011e002804107ea1b2453385f704a201f42c98ebe80830c8c06180c7142a06e402f800700720de45438993132e49fc60e4015805a04b4002826b005a0c8c020804700ce00540328deb1dc20fb423a8ed6802b0cec13580830dfa0052041ca19000a10b444c406784d6010402385150e020052023c00504d600b4191804700be130c0418ede808f0014016834105f6098c135832305360e241a180831bd6)))) (q (q (ReplayFast.packedGroup 6 0x2c14b824b04920a64144846b0012017c137807f00220354009941d09d2189a005c331066a01f461a807f05c204f2004c003000209bc14a826d001e1e4c004801f000a002c8d980190036100457880bf15dd006e1bc8349042e2ae200cc79300fa0064549816f14b500661bc834914ca3ddc531400b800209b4007800b00131e4c001800700020a5421e804929c62fb42ed807d28062bc446988d724fe476c1b68ae080070004003826f05120a5c14c829504da003c0ed800301320054004801f000a006403e801b152a2aa412b8aa48033035400c86ac80370dd41bd8a6715060066116888f1fb900260ed800900320cc47b5401995e60c9456e4009abb2176c18c80d304da002403f803b00fa0fac00c8acf15d6125492684f10fc2208c15881ac80330c64136807f00fa5764b049615008e171422c80f4801309b41bf837b08e2012c27480090145005613784308007000414a81db04da003c001800b803e002c00a8af328622c5a00ac07d154e50c454a400b801e000414a826f000a09b400f800706f6002c356840115de22ec45f927f0069002e1bd807d206a0592002c26d039e007a001c001052a076c1248007049609bc12e8289052e0a64136800f00060014005801515e60c940af8adc802b01f41988a9480170014000829503b6001c0058035002a0dec356840115de22ec45f927e802b0014005803500ea01e400380d3001e000414a8299052e0a2412e826f0496092400181bb0f26076c01d801508022bbc45f886925061f4c2ed8faf0b2221bc51287f3205226848b1878f07f6067c1a882aa802b000414a826f04ba0a5c136800f02be261a005c005001e000414a8299052e0a2412e826f0496001c124800304da01f40b8400580020a5400381db000a002c01a8af308e62c5a005c331187a056454a400580020a54136807f05c2003c12e800703b60dec1ba800510d2002c01a834715dd002e4538135070a021a002c001049209bc12e8295001e0bcc5fe863905423aec15e81e7220209a2001c1db04da000c005807f000a1832005ca671322035417088690349000e0ed826d0006002c533807d01a9002e13681db00061e4c002800b15da2abc2888490801700d43c986ef23b6261c923934316260a84235801b24921024585400580fa057418c83c312d9000e03f837b14ce26441bf823080030004007800500be000c0818015131a025c00b801d0006030c002805f0056003c0818001002a263404b85c10b7e005c00c829b05160284048800b015658cc06782df189d005600c8103000a017c0018001001e182c4c28097002e005400ec09d05be3ac200ac00f000a006400080030c162614061805f0056040c04b85c1002a16fc00b829b051602840058090802b0094055400b812610dc67387ab037644dc51983888007000c94c800f00320292001c005000e000400781030032005406580b30006034400e8adb021228b41f2845308b2112c035827d014a002c0ec80b6803b040c002800f0e02182c04c88c10392167cb2d8f2b0926112c14581d4802b040c13a8003018e018c00a958525f62b6c516844b08b227f413e40198a2a0012005c45900164e4405b40158e02053a005c05f08b201ea002c001001e002c002898d013d00160058015000e00040078005020200ba002c00b002a001c000800f06d60064b198277049a130c00289990a52033c05c80428033130c06580030b1210f45f6968929c5002e00a8007001e006400e81db0016030c015802706f60372012d6330cd9002e00e800f0002219487c846301fe3c7c00c801d001658cc00790f9000201642ce84c902060a8c4ca80cc803b006400a80010f26001c007836b003a00cc012858900060bcc18c96892bb1009613b9399000900761b5801900021e4c003800f003a030c012800f003219b200ec0590cd9006600781390026191c00a8103000e0e4c000800f05360a2c00c802d012e026c0b280a1012200742c49633047602ac22080510cbe03242288460803b004c8788277273211d400e402d85e60c6406b95d8803b02d481689850156029c1da80ac80330dac0008793000e0064061801d004b1624075401d802a003c13b8259000200741c084bd02aa360c15b8a04803b004c007801900020c2c01c401980260054007801d2c660064036401d801e000400e8381097a45ec4268397002600c200ec015001e09dc31c8001097a05541cb80b508c252b422987430482101434a4015800e00040078071003a00540248002803b09d4007866d002b00540078100802b01c40038001001e0054024809e802b00040948265194a003c1dd801507020094160801c804b00040078c0e802b00041328071000e003c00a8c0f010d005603281648017003c3364001801600040078015005a017c380822f09720174305809901be285408c8183017623043b7918d068a198420c82bb004a1a5a016c001005a00da01cc02b06d6392c0918530806f005400580c30002040c0ab800f059200dc0ed802b142a01fc0348067002e1704477808104ce19b2019c0330cd900de1b580150002003c02b800700163444019c58901d900560008015001e00cc25b8183008100ce007961b0001002e000800f00161c0411784b9013202ec0c180c704ea02ca005c001001600b60c18013001e038a005c001001e) (ReplayFast.packedGroup 4 0x26c493f401580020a540ed805f04da003c0018085000e0ccc1bc8b4504062dd2008c05f0d32000414b8299052a09b403f803b038a254caac887307da11842a38d1d088644a483a4009800209b414a800f00060214003826f04ba00241538011001608bc04a9273001a12e438080bb1cb9002e046800b13210046199832516fa56943a4400b90d2299c005837f188226e44de843880172d4c47688e908710026137826d001a556400981b08007001c0008295001e000c004800b236602f2005c00f00020a540038003001209bc12e8289052e0a64005934b142a01843c98010801700ac0058615208d0046061802b0dd6001c000829526960dec058400b84da007c74d803b208a3f140258029002e126c81e4009818626144c681db00560054375800914922b9457b837b094900263c980c30bb60cc460e8997150e264c7d78076800700041378289052e0a54136800f0012017c001801f000a002c03e80d500c21ab2005c05f14ce01840478a9506ea2a0a001c001049609bc136800305c60044009941d2101000e00c800104da0a5400194e3001e097456d94ef000e034c005843d0bb60a5c125824905320a24235800900be09bc01d8593163a2bc40d396150b8a5a0c2048407082d0066000826d052a000ca71800f04ba2b6ca77800701a6)) (q (ReplayFast.packedGroup 3 0x2cfc655838e800f000414a826d001e000c0428005142a01fc01580070186176c124824b04ba0a2414b8299011a002466b88911f5e11ac23789490816476c47b4009811a030c0ab86472b4a016c02a8c1d132e264c0108b48800b00041368295001e000c0428249000e09bc12e828900120014006808d0016076c230811500de16cc5a1897f0bb6500ca18956f16a90036136822f012a49cc00684b90e0202ec011400b80020a54007826f001200141368003010a0a9c00389912862002a004c00104da0a540078003010a001c137825d0532002402f81db011a00340088015021e215c1ea86930bb61df4a01956f136a) (q (ReplayFast.packedGroup 1 0x14c50a81b9265e463400991c6800f0014000826d052a003c00180850492097414c8009000e076c0878890801309b4004852711210026117826d0972) (ReplayFast.packedGroup 0 0x105120a5c14c829504da003c12e826f0006055c0428005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33098 : (runProg 6 (evenMask 217) (s33098,get4 s33098 0) p33098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z7567,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4638 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R Z5661 u96 96),Z1896,Z1896⟩,⟨(R u113 Z2952 113),Z6751,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z3992 u72 72) u87 87),(R Z7700 u44 44),(R Z164 u20 20)⟩,⟨(R Z1048 u22 22),(R Z4836 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2144 42),Z5853,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3139 63),Z6906,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5024,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6139,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7096,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z607,Z4494,Z607,Z607⟩,⟨(R u86 Z1534 86),(R (R Z5440 u87 87) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z6510,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,Z7228,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,Z7599,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4702,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1943,(R (R Z5715 u96 96) u100 100),Z1943,Z1943⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u72 72),(R Z7736 u44 44),(R u65 Z232 65)⟩,⟨(R u86 Z1119 86),(R (R Z4867 u72 72) u100 100),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2224,Z5963,Z2224,Z2224⟩,⟨(R Z3198 u46 46),(R Z6977 u44 44),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4328 u87 87) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1393,(R (R Z5091 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z6199,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z631 15),(R Z4530 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1630 u24 24),(R (R Z5460 u87 87) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6563,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3616,Z7254,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7638 u44 44),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1968 110),(R (R Z5751 u96 96) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3062 127),Z6833,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4080 u96 96),(R Z7771 u44 44),(R u86 Z281 86)⟩,⟨(R Z1282 u90 90),(R (R Z4956 u87 87) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6031,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3237 63),(R Z7026 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4361 u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5134,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6290 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z7147 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z688,(R Z4553 u100 100),Z688,Z688⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5499 u87 87),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2764,Z6663,Z2764,Z2764⟩,⟨Z3661,Z7320,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3934 u100 100),Z7665,(R u65 Z117 65)⟩,⟨(R u84 Z1000 84),(R Z4764 u72 72),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z5782 u100 100),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨Z3115,(R (R Z6877 u44 44) u122 122),Z3115,Z3115⟩⟩,⟨⟨Z354,Z4138,Z7840,Z354⟩,⟨(R u26 Z1300 26),Z5000,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u110 Z2382 110),Z6079,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3260 127),Z7050,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4456,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R Z5155 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2573 113),(R Z6446 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R Z7187 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u110 Z713 110),Z4590,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1813 u100 100),(R Z5607 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),Z6719,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3721,(R (R Z7391 u44 44) u122 122),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7576,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4674,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R (R Z5669 u100 100) u120 120),Z1901,Z1901⟩,⟨(R u113 Z2958 113),Z6755,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4004 u72 72),Z7709,(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),Z5864,(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R u127 Z3153 127),Z6915,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4182,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z5028,Z1363,Z1363⟩,⟨Z2454,(R Z6151 u44 44),Z2454,Z2454⟩,⟨Z3319,(R Z7102 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z611,(R Z4504 u120 120),Z611,Z611⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5445 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2647,Z6522,Z2647,Z2647⟩,⟨Z3566,Z7235,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z7606,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4710 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1953 104),(R Z5721 u96 96),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z3025 63),Z6818,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4042 u72 72),(R Z7747 u122 122),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z4902 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R Z3202 u46 46),Z6984,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4336 u87 87),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1398 26),(R Z5098 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2524 49),Z6211,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5464 u87 87) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6590,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7262,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7643,(R u65 Z70 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4741 u72 72) u100 100),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z2002 u40 40),(R Z5756 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,(R Z6838 u122 122),Z3080,Z3080⟩⟩,⟨⟨(R u86 Z293 86),Z4098,(R Z7789 u44 44),(R u86 Z293 86)⟩,⟨Z1287,(R (R Z4963 u87 87) u120 120),Z1287,Z1287⟩,⟨(R Z2318 u46 46),Z6043,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3242 63),(R Z7035 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4366 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R (R Z5138 u96 96) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6310,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,Z7160,Z3454,Z3454⟩⟩,⟨⟨(R Z695 u46 46),(R Z4572 u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1763 u106 106),(R Z5505 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2776 u22 22),(R Z6683 u44 44),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3670,(R Z7338 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R Z7679 u44 44),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),(R (R Z4801 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u42 Z2087 42),(R (R Z5786 u100 100) u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3119 u122 122),Z6888,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4145 u96 96),(R (R Z7847 u44 44) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1304 26),(R Z5004 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u110 Z2389 110),Z6095,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3265 63),Z7058,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4466,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,(R Z5162 u120 120),Z1499,Z1499⟩,⟨Z2594,Z6458,Z2594,Z2594⟩,⟨Z3500,(R Z7201 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),Z4606,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,(R Z5616 u100 100),Z1822,Z1822⟩,⟨(R Z2881 u24 24),(R Z6730 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3735,(R Z7422 u122 122),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7585,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4684 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1919,Z5698,Z1919,Z1919⟩,⟨(R u42 (R u26 Z2975 26) 42),(R Z6774 u44 44),(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4012 u72 72) u100 100),(R Z7722 u122 122),(R u1 Z195 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨(R u127 Z3164 127),Z6959,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4188,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1370,Z5047,Z1370,Z1370⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6166 u122 122),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨Z615,Z4512,Z615,Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5451 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2659,(R Z6531 u122 122),Z2659,Z2659⟩,⟨Z3591,(R Z7243 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7618 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4718,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u110 Z1959 110),(R Z5739 u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3037 63),Z6823,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z251,Z4052,(R Z7758 u122 122),Z251⟩,⟨(R u26 Z1238 26),(R Z4911 u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u110 Z3217 110),Z6995,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4350 u87 87),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R Z5116 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2528 113),Z6223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),(R Z4545 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5472 u87 87) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7278 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,Z7649,(R u1 Z90 1)⟩,⟨Z935,(R Z4747 u72 72),Z935,Z935⟩,⟨(R u104 Z2009 104),(R Z5760 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3094 u44 44),(R Z6847 u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4112 u120 120),(R Z7803 u44 44),(R u15 Z305 15)⟩,⟨(R u26 Z1292 26),(R Z4981 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u110 Z2328 110),Z6055,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3249 127),Z7040,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4426 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5144 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6346 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩,⟨⟨Z703,(R (R Z4578 u100 100) u120 120),Z703,Z703⟩,⟨Z1786,Z5589,Z1786,Z1786⟩,⟨(R u86 Z2798 86),Z6702,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3683,(R Z7352 u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,Z3959,(R Z7687 u122 122),Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4805 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2099,Z5807,Z2099,Z2099⟩,⟨(R Z3123 u122 122),Z6893,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4150 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1308 26),(R Z5010 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6106,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨(R u63 Z3269 63),Z7069,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z599,(R Z4474 u100 100),Z599,Z599⟩,⟨Z1504,Z5183,Z1504,Z1504⟩,⟨(R u49 Z2609 49),(R Z6474 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7218,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),Z4614,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5648,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2914 49),Z6737,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3756,(R Z7443 u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7592 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,(R (R Z5711 u96 96) u100 100),Z1924,Z1924⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6807,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4026 u72 72),Z7730,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z4863 u72 72) u100 100),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2217,(R Z5951 u122 122),Z2217,Z2217⟩,⟨Z3177,(R Z6970 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u42 Z472 42),(R Z4324 u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1388,(R Z5054 u120 120),Z1388,Z1388⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6186,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3335,(R Z7113 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z619 15),(R Z4518 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1619,(R (R Z5455 u87 87) u96 96),Z1619,Z1619⟩,⟨(R Z2672 u20 20),Z6546,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3596,Z7248,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7631 u122 122),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4726 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u127 Z3051 127),(R Z6828 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4076,Z7766,(R Z270 u22 22)⟩,⟨Z1254,Z4919,Z1254,Z1254⟩,⟨Z2287,Z6023,Z2287,Z2287⟩,⟨(R u63 Z3232 63),(R Z7008 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4355 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1428 84),Z5126,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2532 113),(R Z6231 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7136 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z669,(R Z4549 u96 96),Z669,Z669⟩,⟨(R u42 Z1723 42),(R Z5480 u87 87),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2745 113),(R Z6626 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R (R Z7286 u44 44) u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R Z7655 u44 44),(R u1 Z102 1)⟩,⟨(R u84 Z952 84),(R (R Z4753 u72 72) u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2058 104),(R (R Z5776 u100 100) u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3105,(R Z6869 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z320 15),Z4118,(R Z7817 u122 122),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R Z4988 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,Z6063,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7044,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,Z4434,Z567,Z567⟩,⟨Z1480,(R Z5148 u100 100),Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z6414,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7176,Z3465,Z3465⟩⟩,⟨⟨Z708,(R Z4584 u100 100),Z708,Z708⟩,⟨Z1791,(R Z5600 u96 96),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z6710 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,(R Z7365 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z154,(R Z3974 u72 72),(R Z7692 u44 44),Z154⟩,⟨Z1023,(R (R Z4811 u72 72) u87 87),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5815 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),Z6899,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1314 26),(R (R Z5018 u100 100) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6126,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7077 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z603,Z4482,Z603,Z603⟩,⟨(R u26 Z1512 26),(R Z5190 u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2623 113),(R Z6490 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z7224,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,(R Z5654 u96 96),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R Z6743 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3761,(R Z7452 u122 122),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7568,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z4640 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R Z5662 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2953 113),Z6752,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3998 u72 72),Z7702,(R Z165 u20 20)⟩,⟨(R u86 Z1057 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2145 42),(R Z5857 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3140 63),Z6907,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5025,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6146,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7097,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z608,Z4498,Z608,Z608⟩,⟨(R u86 Z1535 86),(R Z5441 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),(R Z6514 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,Z7229,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7600 u44 44),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4704,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5716 u96 96) u100 100),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z3019 63),(R Z6813 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u72 72),Z7739,(R u65 Z233 65)⟩,⟨(R u86 Z1127 86),(R Z4874 u72 72),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨Z3199,Z6980,Z3199,Z3199⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R (R Z4329 u87 87) u100 100),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1394,(R (R Z5092 u87 87) u100 100),Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6202,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z7120,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z634 15),(R Z4532 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z6566 u122 122),Z2700,Z2700⟩,⟨Z3617,Z7255,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7640,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4736 u72 72) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5752 u96 96),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z6834 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,(R Z4084 u100 100),(R Z7782 u44 44),Z282⟩,⟨(R Z1283 u90 90),(R Z4957 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6034,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u63 Z3238 63),(R Z7028 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4362 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5135 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6291 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3445,Z7150,Z3445,Z3445⟩⟩,⟨⟨Z692,(R Z4556 u100 100),Z692,Z692⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5500 u87 87) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2765,Z6667,Z2765,Z2765⟩,⟨Z3663,Z7321,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R Z7666 u122 122),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4765 u72 72) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R Z5783 u100 100) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨Z3116,(R Z6882 u122 122),Z3116,Z3116⟩⟩,⟨⟨Z364,Z4140,(R Z7841 u122 122),Z364⟩,⟨(R u26 Z1301 26),Z5001,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u110 Z2383 110),(R Z6083 u44 44),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3261 127),Z7051,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4458 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,(R Z5156 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2574 113),Z6450,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z7189,Z3495,Z3495⟩⟩,⟨⟨(R u110 Z715 110),Z4600,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1814 u100 100),(R Z5613 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6720,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3722,(R Z7396 u122 122),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7577 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R Z5670 u100 100),Z1905,Z1905⟩,⟨Z2966,(R Z6759 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4006 u72 72) u96 96),Z7710,(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4851 u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),Z5865,(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u127 Z3154 127),(R Z6916 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4183,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5032,Z1364,Z1364⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6158,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨Z612,Z4506,Z612,Z612⟩,⟨Z1553,(R Z5446 u87 87),Z1553,Z1553⟩,⟨Z2652,Z6526,Z2652,Z2652⟩,⟨Z3572,Z7236,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7607 u44 44),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R Z4712 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1954 104),(R (R Z5722 u96 96) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z3030 63),Z6819,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z244,(R Z4044 u72 72),(R Z7754 u44 44),Z244⟩,⟨(R Z1154 u24 24),(R Z4906 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R Z3203 u46 46),(R Z6987 u44 44),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4340 u87 87),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,(R (R Z5099 u87 87) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z6214 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z7127 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R Z4540 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5465 u87 87) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6595,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7264 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7644,(R u65 Z71 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4742 u72 72),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u104 Z2004 104),(R Z5757 u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3086,Z6840,Z3086,Z3086⟩⟩,⟨⟨(R Z295 u72 72),Z4102,(R (R Z7790 u44 44) u122 122),(R Z295 u72 72)⟩,⟨(R u26 Z1289 26),(R Z4964 u87 87),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2319 u46 46),Z6050,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3244 63),(R Z7036 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4368 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1467,(R Z5139 u96 96),Z1467,Z1467⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R Z7164 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R Z696 u46 46),(R Z4574 u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1765,(R (R Z5506 u87 87) u120 120),Z1765,Z1765⟩,⟨(R Z2778 u22 22),(R (R Z6685 u44 44) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3672,(R Z7342 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R Z7680 u44 44),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u42 Z2089 42),(R (R Z5787 u100 100) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3120 u122 122),Z6889,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4146 u96 96),(R (R Z7848 u44 44) u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1305 26),(R Z5006 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2390 110),(R Z6098 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3266 63),Z7059,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,Z4468,Z593,Z593⟩,⟨Z1500,Z5163,Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6462,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,Z7215,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),Z4608,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5622 u120 120),Z1828,Z1828⟩,⟨(R (R Z2883 u24 24) u40 40),Z6731,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3738,Z7424,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,Z7586,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4686,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,(R Z5702 u120 120),Z1920,Z1920⟩,⟨(R u42 Z2977 42),Z6781,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4014 u72 72),(R Z7724 u44 44),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R (R Z4857 u72 72) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2212 u44 44),(R Z5872 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),Z6960,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4318 u87 87),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1371,(R Z5051 u120 120),Z1371,Z1371⟩,⟨(R (R Z2479 u40 40) u44 44),Z6170,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3326,Z7108,Z3326,Z3326⟩⟩,⟨⟨Z616,(R (R Z4513 u96 96) u100 100),Z616,Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5452 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,Z6534,Z2664,Z2664⟩,⟨Z3593,Z7245,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7620,(R u1 Z41 1)⟩,⟨Z811,Z4720,Z811,Z811⟩,⟨(R u110 (R u104 Z1961 104) 110),(R (R Z5740 u96 96) u120 120),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u127 Z3045 127),(R Z6824 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,(R Z4062 u87 87),(R Z7760 u44 44),Z258⟩,⟨(R u26 Z1239 26),Z4912,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2274,Z6007,Z2274,Z2274⟩,⟨(R u110 Z3219 110),(R Z6996 u44 44),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4352 u87 87),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1407 26),(R Z5117 u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2529 113),Z6226,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z7132 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z658 79),(R Z4546 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5477 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6611 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7282 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,Z7650,(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R (R Z4748 u72 72) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),(R (R Z5765 u100 100) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3095 u44 44),(R Z6851 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4113,(R Z7809 u44 44),(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),Z4982,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u110 Z2329 110),Z6058,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3250 127),Z7041,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4428 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1473,(R (R Z5145 u96 96) u120 120),Z1473,Z1473⟩,⟨(R u49 Z2548 49),(R Z6347 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7171 u122 122),Z3462,Z3462⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4579 u100 100) u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1787,Z5594,Z1787,Z1787⟩,⟨(R u86 Z2799 86),Z6703,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3684,Z7356,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,(R Z3963 u120 120),Z7688,Z146⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2102,Z5812,Z2102,Z2102⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4152 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1309 26),(R Z5011 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6110,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u63 Z3270 63),Z7070,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z600,(R Z4476 u100 100),Z600,Z600⟩,⟨(R u26 Z1506 26),(R Z5187 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2610 49),(R Z6476 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7219,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),Z4616,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5650 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6738,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,Z7444,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,Z7594,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,(R (R Z5712 u96 96) u100 100),Z1930,Z1930⟩,⟨(R u42 Z2982 42),Z6808,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R Z7731 u122 122),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4864 u72 72) u100 100),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2218,Z5954,Z2218,Z2218⟩,⟨Z3186,Z6971,Z3186,Z3186⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4325 u87 87) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1389,(R Z5055 u120 120),Z1389,Z1389⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6190,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3341,Z7115,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z621 15),(R Z4520 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z5456 u87 87) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2673 u20 20),Z6547,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3613,Z7249,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7632 u122 122),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z5748 u96 96),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z3056 127),Z6829,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4077 u96 96),(R Z7767 u122 122),(R Z271 u22 22)⟩,⟨Z1261,Z4920,Z1261,Z1261⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6026 u122 122),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3233 63),(R Z7011 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4356 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1429 84),(R Z5127 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z7140 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4550 u96 96),Z671,Z671⟩,⟨(R u42 Z1726 42),(R (R Z5485 u87 87) u120 120),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2750,(R Z6627 u122 122),Z2750,Z2750⟩,⟨Z3649,Z7290,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,Z7657,(R u1 Z104 1)⟩,⟨(R Z969 u87 87),(R (R Z4757 u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z5778 u100 100),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨Z3106,(R Z6873 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z341 79),Z4120,(R Z7834 u44 44),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),Z4989,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u110 Z2376 110),Z6067,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3256 127),Z7045,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z573,Z4436,Z573,Z573⟩,⟨Z1483,(R Z5152 u100 100),Z1483,Z1483⟩,⟨(R u113 Z2568 113),(R Z6430 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3467,Z7177,Z3467,Z3467⟩⟩,⟨⟨Z709,(R Z4585 u100 100),Z709,Z709⟩,⟨Z1808,(R Z5604 u96 96),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6711 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,(R Z7369 u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,(R Z3976 u72 72),Z7694,Z156⟩,⟨Z1037,(R (R Z4812 u72 72) u87 87),Z1037,Z1037⟩,⟨(R Z2133 u106 106),Z5816,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6900 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5019 u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6127,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7079,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z604,Z4484,Z604,Z604⟩,⟨(R u26 Z1513 26),(R Z5191 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2624 113),(R Z6491 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z7225,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z737 15),Z4630,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1892,(R Z5658 u96 96),Z1892,Z1892⟩,⟨(R u49 Z2929 49),Z6745,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3762,(R Z7456 u44 44),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,Z7569,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,(R Z5663 u100 100),Z1899,Z1899⟩,⟨(R u113 Z2955 113),Z6753,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4000 u72 72),(R Z7704 u122 122),(R Z166 u20 20)⟩,⟨(R u86 Z1058 86),(R Z4848 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2146 42),Z5859,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3151 127),Z6909,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5026 u120 120),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6147,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩,⟨⟨Z609,Z4500,Z609,Z609⟩,⟨Z1536,(R (R Z5443 u87 87) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R Z6515 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,Z7230,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7602,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4706,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1951 104),(R Z5719 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z3023 63),Z6815,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4038 u72 72) u120 120),(R Z7740 u122 122),(R u65 Z237 65)⟩,⟨Z1141,(R Z4893 u72 72),Z1141,Z1141⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R Z3200 u46 46),(R Z6981 u122 122),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z486,(R (R Z4331 u87 87) u100 100),Z486,Z486⟩,⟨(R u26 Z1395 26),(R Z5093 u87 87),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2521 49),Z6203,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3359,(R Z7123 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z643,(R Z4534 u96 96),Z643,Z643⟩,⟨Z1659,(R (R Z5462 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6567 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R Z7256 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7641,(R u65 Z68 65)⟩,⟨Z864,(R Z4738 u72 72),Z864,Z864⟩,⟨Z1989,(R Z5753 u100 100),Z1989,Z1989⟩,⟨Z3068,Z6836,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z290 86),Z4086,Z7784,(R u86 Z290 86)⟩,⟨(R Z1285 u90 90),(R Z4958 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,Z6035,Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R Z7029 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4363 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,Z5136,Z1452,Z1452⟩,⟨Z2541,Z6298,Z2541,Z2541⟩,⟨Z3451,(R Z7151 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R Z693 u46 46),(R Z4560 u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1761 u100 100),(R (R Z5503 u87 87) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2767,(R Z6670 u122 122),Z2767,Z2767⟩,⟨Z3665,Z7332,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R Z7673 u44 44),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4766 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2083,(R Z5784 u100 100),Z2083,Z2083⟩,⟨Z3117,Z6884,Z3117,Z3117⟩⟩,⟨⟨(R Z375 u40 40),Z4142,(R Z7842 u122 122),(R Z375 u40 40)⟩,⟨(R u26 Z1302 26),(R (R Z5002 u96 96) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u110 Z2384 110),Z6090,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3263 127),(R Z7052 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4460 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5159,Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z6453,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z7190,Z3496,Z3496⟩⟩,⟨⟨(R u110 Z716 110),Z4602,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1815 u100 100),(R (R Z5614 u100 100) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2860,Z6721,Z2860,Z2860⟩,⟨Z3724,Z7411,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7578,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4680,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R Z5671 u100 100),Z1912,Z1912⟩,⟨(R u42 Z2971 42),Z6761,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4008 u72 72) u96 96),(R Z7718 u44 44),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4854 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),(R Z5869 u120 120),(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u127 Z3162 127),Z6921,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨Z1366,Z5034,Z1366,Z1366⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6162,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3321,Z7105,Z3321,Z3321⟩⟩,⟨⟨Z613,Z4508,Z613,Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5449 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2653,Z6527,Z2653,Z2653⟩,⟨Z3575,(R Z7237 u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7609,(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 Z1955 110),(R Z5723 u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z3031 63),Z6820,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z247,(R Z4046 u72 72),Z7756,Z247⟩,⟨Z1235,Z4908,Z1235,Z1235⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨(R u110 Z3211 110),Z6989,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4346 u87 87),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1401,(R Z5100 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z6215 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4542 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5469 u87 87) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6598 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7267 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3883,Z7646,Z87⟩,⟨Z917,(R Z4745 u72 72),Z917,Z917⟩,⟨(R u104 Z2006 104),(R (R Z5758 u100 100) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3092 u44 44),Z6842,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,Z4108,(R Z7795 u122 122),Z300⟩,⟨(R u26 Z1290 26),(R Z4965 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u110 Z2326 110),Z6051,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3247 63),Z7037,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z5142 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2545 49),Z6338,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7165 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R Z697 u46 46),(R Z4576 u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1770,(R (R Z5507 u87 87) u120 120),Z1770,Z1770⟩,⟨(R u86 Z2788 86),(R (R Z6686 u44 44) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3680,Z7344,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R (R Z7681 u44 44) u122 122),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2090 42),(R Z5788 u100 100),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3121 u122 122),Z6890,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4147 u96 96),(R Z7852 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1306 26),(R Z5008 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u110 Z2394 110),(R Z6099 u122 122),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3267 63),Z7062,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R Z4470 u96 96),Z594,Z594⟩,⟨(R u26 Z1501 26),Z5164,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2598 49),Z6470,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7216,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4610 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R (R Z2884 u24 24) u40 40),Z6735,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3739,(R Z7429 u44 44),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7587 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4690,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1922,Z5704,Z1922,Z1922⟩,⟨(R u26 Z2978 26),Z6783,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4016 u72 72),(R Z7725 u44 44),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R Z2214 u44 44),Z5887,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6966 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4320 u87 87),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨(R u110 (R u104 Z2491 104) 110),Z6174,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3327,Z7110,Z3327,Z3327⟩⟩,⟨⟨Z617,(R (R Z4514 u96 96) u100 100),Z617,Z617⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5453 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),Z6538,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3594,Z7246,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7624 u44 44),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4722 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1962 104),(R Z5741 u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3049 127),Z6826,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z260,(R Z4064 u87 87),(R Z7761 u44 44),Z260⟩,⟨(R u26 Z1242 26),Z4917,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2275,Z6018,Z2275,Z2275⟩,⟨(R u110 Z3223 110),(R Z7000 u122 122),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z512,(R Z4353 u87 87),Z512,Z512⟩,⟨(R u26 Z1410 26),Z5118,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),Z6227,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7134,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4547 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5478 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6622,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7284 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3895 u72 72),(R Z7651 u122 122),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z4749 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),(R Z5767 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3096 u44 44),(R Z6855 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4114,(R Z7810 u44 44),(R u15 Z309 15)⟩,⟨(R u26 Z1294 26),Z4983,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u110 Z2330 110),Z6059,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3252 127),Z7042,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4430 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R Z5146 u96 96),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6402,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7172 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4580 u100 100) u120 120),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1788,(R (R Z5598 u96 96) u100 100),Z1788,Z1788⟩,⟨(R Z2800 u120 120),(R Z6706 u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3686,(R Z7357 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z148,Z3966,Z7689,Z148⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2128,Z5813,Z2128,Z2128⟩,⟨(R u63 Z3125 63),(R Z6896 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4156,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1311 26),(R Z5012 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6118,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u63 Z3271 63),Z7071,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z601,Z4478,Z601,Z601⟩,⟨(R u26 Z1507 26),Z5188,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2621 113),Z6482,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z7221,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z733 15),Z4618,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1873,Z5652,Z1873,Z1873⟩,⟨(R u49 Z2921 49),Z6739,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,Z7447,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7596 u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4698 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,(R (R Z5713 u96 96) u100 100),Z1931,Z1931⟩,⟨(R u26 Z2983 26),Z6809,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4030 u72 72),Z7733,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4865 u72 72) u100 100) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2219,Z5958,Z2219,Z2219⟩,⟨Z3188,Z6972,Z3188,Z3188⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4326 u87 87) u96 96),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1390,Z5056,Z1390,Z1390⟩,⟨(R u104 Z2497 104),Z6194,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3351,Z7116,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),(R Z4522 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5458 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),(R Z6551 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3614,Z7251,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7633,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4730,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1966 104),(R Z5749 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3057 127),Z6830,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4078 u96 96),(R Z7768 u122 122),(R Z272 u22 22)⟩,⟨Z1273,(R Z4954 u87 87),Z1273,Z1273⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6027 u122 122),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u63 Z3234 63),(R Z7015 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4358 u87 87) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,(R Z5128 u100 100),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6250,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩,⟨⟨Z676,(R Z4551 u96 96),Z676,Z676⟩,⟨Z1735,(R Z5486 u87 87),Z1735,Z1735⟩,⟨Z2753,(R Z6654 u44 44),Z2753,Z2753⟩,⟨Z3651,(R Z7291 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3930 u96 96),(R Z7659 u122 122),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4758 u72 72) u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z5779 u100 100),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨Z3107,(R Z6875 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z344 79),(R Z4130 u87 87),(R Z7835 u44 44),(R u79 Z344 79)⟩,⟨(R u26 Z1298 26),Z4990,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u110 Z2377 110),Z6070,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨Z1490,(R Z5153 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z6438,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z7179,Z3488,Z3488⟩⟩,⟨⟨(R u110 Z710 110),(R Z4587 u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1809,(R (R Z5605 u96 96) u120 120),Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z6713,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R Z7387 u122 122),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z159,(R Z3978 u72 72),Z7695,Z159⟩,⟨Z1038,(R (R Z4827 u72 72) u96 96),Z1038,Z1038⟩,⟨(R Z2134 u106 106),Z5828,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3136 63),Z6904,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4174,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5020 u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7081 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z605,Z4490,Z605,Z605⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R Z7226 u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z739 15),Z4632,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,(R Z5659 u96 96),Z1893,Z1893⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3763,(R (R Z7482 u44 44) u122 122),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7573 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1900,(R Z5668 u100 100),Z1900,Z1900⟩,⟨(R u113 Z2956 113),Z6754,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4002 u72 72),(R Z7707 u44 44),(R Z167 u20 20)⟩,⟨(R Z1075 u87 87),(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2156 42),(R Z5863 u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3152 127),(R Z6912 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4181,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,Z5027,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z7099,Z3318,Z3318⟩⟩,⟨⟨Z610,(R Z4502 u120 120),Z610,Z610⟩,⟨(R u86 Z1546 86),(R (R Z5444 u87 87) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2645,Z6521,Z2645,Z2645⟩,⟨Z3563,(R Z7233 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7604 u122 122),Z35⟩,⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5720 u96 96),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u63 Z3024 63),(R Z6817 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4040 u72 72) u120 120),(R Z7743 u44 44),(R u65 Z238 65)⟩,⟨Z1142,(R Z4900 u72 72),Z1142,Z1142⟩,⟨Z2235,Z5982,Z2235,Z2235⟩,⟨(R Z3201 u46 46),Z6982,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z496,(R (R Z4332 u87 87) u100 100),Z496,Z496⟩,⟨(R u26 Z1397 26),(R Z5094 u87 87),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2522 49),Z6210,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,Z7125,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R Z4536 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5463 u87 87) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7260 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7642 u122 122),(R u65 Z69 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4740 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R Z5755 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨(R u86 Z292 86),Z4088,(R Z7788 u44 44),(R u86 Z292 86)⟩,⟨(R Z1286 u90 90),(R Z4962 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2314,Z6039,Z2314,Z2314⟩,⟨(R u63 Z3241 63),(R (R Z7030 u44 44) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4364 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,Z5137,Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6302,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7158 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R Z694 u46 46),(R Z4568 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5504 u87 87),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2774,(R Z6671 u122 122),Z2774,Z2774⟩,⟨Z3668,Z7333,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R Z7677 u122 122),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4767 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5785 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3118 u122 122),Z6885,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4144,(R Z7846 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1303 26),(R Z5003 u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u110 Z2388 110),Z6094,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩,⟨⟨(R Z590 u44 44),Z4462,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1497,Z5161,Z1497,Z1497⟩,⟨(R Z2593 u122 122),Z6454,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3498,(R Z7197 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z718,Z4604,Z718,Z718⟩,⟨Z1821,(R Z5615 u100 100),Z1821,Z1821⟩,⟨Z2870,(R Z6726 u44 44),Z2870,Z2870⟩,⟨Z3733,Z7412,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7583 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4682 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,Z5679,Z1918,Z1918⟩,⟨(R u26 Z2972 26),(R Z6763 u122 122),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z194,(R (R Z4010 u72 72) u100 100),Z7720,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4855 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2189,(R Z5870 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6945 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4186,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1369,(R Z5044 u120 120),Z1369,Z1369⟩,⟨(R (R Z2477 u44 44) u46 46),Z6163,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3322,(R Z7106 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z614,Z4510,Z614,Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5450 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R Z6530 u122 122),Z2658,Z2658⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7611 u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4716,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 Z1958 110),(R Z5724 u96 96),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3036 63),Z6821,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z249,(R Z4048 u72 72),Z7757,Z249⟩,⟨(R u26 Z1236 26),(R Z4910 u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R u110 Z3213 110),Z6990,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4348 u87 87),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1404,(R Z5101 u87 87),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6222,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4544 u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6599 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,Z7270,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7647 u44 44),Z88⟩,⟨Z934,(R Z4746 u72 72),Z934,Z934⟩,⟨(R u104 Z2007 104),(R Z5759 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3093,(R Z6843 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z302 15),(R Z4110 u120 120),(R Z7796 u122 122),(R u15 Z302 15)⟩,⟨(R u26 Z1291 26),(R Z4980 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u110 Z2327 110),Z6054,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3248 127),Z7038,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4424,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z5143 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6342,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7166 u44 44) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z702,(R (R Z4577 u100 100) u120 120),Z702,Z702⟩,⟨Z1771,(R Z5508 u87 87),Z1771,Z1771⟩,⟨(R u86 Z2797 86),(R (R Z6687 u44 44) u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3682,Z7350,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z3958,(R Z7686 u122 122),Z139⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4804 u72 72) u87 87),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2096,Z5803,Z2096,Z2096⟩,⟨Z3122,Z6891,Z3122,Z3122⟩⟩,⟨⟨Z406,(R Z4148 u96 96),Z406,Z406⟩,⟨(R u26 Z1307 26),(R (R Z5009 u96 96) u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6102,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u63 Z3268 63),(R Z7067 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z595,(R Z4472 u96 96),Z595,Z595⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨(R u49 Z2608 49),(R Z6473 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,Z7217,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4612 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5647 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2912,Z6736,Z2912,Z2912⟩,⟨Z3741,(R Z7433 u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,Z7588,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5708 u96 96) u100 100),Z1923,Z1923⟩,⟨(R u26 Z2980 26),Z6806,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4018 u72 72),(R (R Z7726 u44 44) u122 122),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4859 u72 72) u100 100),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2215,Z5915,Z2215,Z2215⟩,⟨Z3175,Z6969,Z3175,Z3175⟩⟩,⟨⟨(R u26 Z471 26),(R Z4322 u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨(R u110 Z2493 110),Z6182,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z4515 u96 96) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),Z6539,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3595,(R Z7247 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7626 u44 44) u122 122),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1963 104),(R Z5743 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3050 127),Z6827,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z262,Z4070,(R (R Z7762 u44 44) u122 122),Z262⟩,⟨(R u26 Z1245 26),(R Z4918 u120 120),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2278,Z6022,Z2278,Z2278⟩,⟨(R Z3225 u122 122),(R Z7004 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4354 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,Z5123,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6230 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7135,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),(R Z4548 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5479 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6623,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7285 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3898,Z7654,(R u1 Z100 1)⟩,⟨(R u84 Z951 84),(R Z4750 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2029,(R Z5775 u100 100),Z2029,Z2029⟩,⟨(R Z3097 u44 44),(R Z6858 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),Z4115,(R (R Z7811 u44 44) u122 122),(R u15 Z317 15)⟩,⟨(R u26 Z1295 26),Z4987,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 Z2331 110),Z6062,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3253 127),Z7043,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R Z4432 u100 100),Z565,Z565⟩,⟨Z1479,(R Z5147 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2550 49),Z6410,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7175,Z3464,Z3464⟩⟩,⟨⟨(R u110 Z707 110),(R Z4582 u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1789,(R Z5599 u96 96),Z1789,Z1789⟩,⟨Z2806,(R Z6707 u122 122),Z2806,Z2806⟩,⟨Z3688,(R Z7361 u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z152,Z3967,Z7691,Z152⟩,⟨(R u84 Z1020 84),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2130 u106 106),(R Z5814 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3126 63),Z6898,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1312 26),(R Z5017 u100 100),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u110 (R Z2400 u106 106) 110),Z6122,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨(R u63 Z3272 63),Z7072,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z602,Z4480,Z602,Z602⟩,⟨Z1510,Z5189,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6486,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R Z7222 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z734 15),Z4620,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1885,(R (R Z5653 u96 96) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2926 49),Z6742,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3760,(R Z7448 u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,Z7597,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4700 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,(R (R (R Z5714 u96 96) u100 100) u120 120),Z1934,Z1934⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6810,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4032 u72 72),Z7735,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4866 u72 72) u100 100),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨Z3195,Z6974,Z3195,Z3195⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R (R Z4327 u87 87) u96 96),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1392,(R Z5090 u87 87),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6198,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R Z7117 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z630 15),(R Z4524 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1629,(R (R Z5459 u87 87) u96 96),Z1629,Z1629⟩,⟨(R u84 Z2688 84),Z6558,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3615,(R Z7252 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7637,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4732,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1967 110),(R (R Z5750 u96 96) u120 120),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z3061 127),Z6831,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4079 u96 96),Z7770,(R Z273 u22 22)⟩,⟨Z1274,(R (R Z4955 u87 87) u96 96),Z1274,Z1274⟩,⟨(R Z2291 u106 106),Z6030,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7022 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4360 u87 87) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1440 84),Z5129,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2535 113),Z6270,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7144 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z682,(R Z4552 u96 96),Z682,Z682⟩,⟨Z1757,(R Z5487 u87 87),Z1757,Z1757⟩,⟨Z2755,(R Z6655 u44 44),Z2755,Z2755⟩,⟨Z3653,(R Z7292 u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3931 u96 96),(R Z7662 u44 44),(R u65 Z116 65)⟩,⟨(R u84 Z999 84),(R Z4759 u72 72),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R Z5780 u100 100) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3114,(R Z6876 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4132 u87 87),(R (R Z7836 u44 44) u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1299 26),(R Z4991 u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u110 Z2378 110),Z6071,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3259 127),(R Z7048 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,Z4452,Z586,Z586⟩,⟨Z1491,(R (R Z5154 u100 100) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2571 113),Z6442,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3489,(R Z7183 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u110 Z712 110),(R Z4588 u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1812 u100 100),(R Z5606 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),Z6714,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R Z7390 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3980 u72 72),(R Z7696 u122 122),(R Z162 u20 20)⟩,⟨(R Z1046 u22 22),(R (R Z4828 u72 72) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨(R u63 Z3137 63),Z6905,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4175,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5023,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7095,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z606,Z4492,Z606,Z606⟩,⟨(R u26 Z1519 26),(R (R Z5432 u87 87) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7227,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,(R (R Z5660 u96 96) u120 120),Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R Z6747 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,(R Z7487 u122 122),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33098 ok33098)
