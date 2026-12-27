import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 8560280160873489334360) (lf 57349)) (node (lf 1237135) (lf 6715317487938654404632) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 16643981408) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255332435) (lf 882782497342259212) (lf 8255332435) (lf 8255332435))) (node (node (lf 9740061028098951421956) (lf 3539325) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 85767141785628) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 1004400583371014164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185305) (lf 6789167512429386874900) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 94568939520044) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 102262098051112) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 972885277557686308) (lf 1958111) (lf 1958111))) (node (node (lf 101715631349909) (lf 981868287690473488) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 765686706262540296) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 8707809052178392956970) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 12953329817) (lf 1134990677302902808) (lf 12953329817) (lf 12953329817)) (node (lf 1810629) (lf 138546787516512) (lf 1810629) (lf 1810629)) (node (lf 1675407239156768882) (lf 6789167508031340363788) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13624254603) (lf 10939531280) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 837755300114546716) (lf 15906218155) (lf 15906218155)) (node (lf 51133398278219) (lf 122607894986788) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 9002893894868871446548) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891726479364) (lf 107214866874426) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524279136281) (lf 16912449576) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 1004413780866187334) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 1044956066809085988) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107144219) (lf 5234819088) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 12483035194) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 9002902918560800620594) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 9297978751853001097240) (lf 56628540153895) (lf 56628540153895)) (node (lf 63228026216531) (lf 122604673597448) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 8707691942095406694412) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246859) (lf 878304192388087836) (lf 10537246859) (lf 10537246859)) (node (lf 12953444525) (lf 10469769244) (lf 12953444525) (lf 12953444525)) (node (lf 9224371956933029675162) (lf 1004418176765280294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619436) (lf 1044926379994693668) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893331) (lf 13087146062) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 9150404810258172526636) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906709733) (lf 1062972121699680338) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 7969822193439333613606) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 100062001020944) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834057990151) (lf 963875879816708160) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 8117396129536604045320) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 7969885253729721565240) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 136349643374616) (lf 57728185999399) (lf 57728185999399)) (node (lf 48934106488855) (lf 122604942032908) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024345) (lf 9003056020057410568204) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9346855575561) (lf 10939383848) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515699) (lf 963864884028997672) (lf 1515699) (lf 1515699)) (node (lf 778331) (lf 1004403883919212594) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 945853783786012708) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 1597552) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581229) (lf 963864884700430380) (lf 1581229) (lf 1581229)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 9002812842170206535722) (lf 3293461) (lf 3293461))) (node (node (lf 14832345237) (lf 786448) (lf 14832345237) (lf 14832345237)) (node (lf 15637995657) (lf 119853210615886) (lf 15637995657) (lf 15637995657)) (node (lf 131407344877742) (lf 9003074032256896827400) (lf 131407344877742) (lf 131407344877742)) (node (lf 3211591) (lf 8560181070686570725444) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 9003074076237361938520) (lf 155655)) (node (lf 1318945) (lf 8043483061248158040088) (lf 1318945) (lf 1318945)) (node (lf 15772246155) (lf 138555109113976) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 972854491231846412) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 85769423487004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882073) (lf 1004413777510744084) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 9002812830075578630164) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 1116987273641484332) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 12885426216) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 1004423675531460664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098986069003108388) (lf 2105473) (lf 2105473))) (node (node (lf 119309428007061) (lf 819740897712504848) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441222253865320504) (lf 9298122883533751631926) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449976939) (lf 891787497707962376) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 8560280135584721895466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 1810573) (lf 122605479125012) (lf 1810573) (lf 1810573)) (node (lf 16712114419) (lf 8117333081340843999244) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 138549404860432) (lf 13624369291) (lf 13624369291)) (node (lf 15906218125) (lf 8043645193033766928412) (lf 15906218125) (lf 15906218125)) (node (lf 67626072694859) (lf 122609640030244) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 9002983966861419020308) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 12886237248) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279021593) (lf 7516979240) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 1044957722384859206) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1099005860212703268) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 7516520464) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1135009369001033786) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 7969759126551875895304) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 9002983983354093436978) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 105563317338136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470404365078690807826) (lf 828737102455177224) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611119757) (lf 10940022812) (lf 11611119757) (lf 11611119757)) (node (lf 12886327468) (lf 981870488190664732) (lf 12886327468) (lf 12886327468)) (node (lf 68725987057755) (lf 1062972118746890278) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 828755793682972708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 14362001443) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 105564659515436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 1062972122102333528) (lf 15906676933) (lf 15906676933)) (node (lf 3260685) (lf 9002839861568947552294) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875818004) (lf 12885426192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504384708614) (lf 1135012667535917120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 7305793433487435923464) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440961) (lf 7969939296925250109496) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 981868288093667352) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151174) (lf 1004403881369075724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643491687329514818043960) (lf 801722100888141844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1224996691971784712) (lf 13087014952) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 2007219) (lf 1116987273641295912) (lf 2007219) (lf 2007219)) (node (lf 1827031) (lf 1004421476105519154) (lf 1827031) (lf 1827031)) (node (lf 909375) (lf 1062947375842476068) (lf 909375) (lf 909375))) (node (node (lf 48932092846089) (lf 119859854573658) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980123805) (lf 1135001672419639340) (lf 16980123805) (lf 16980123805)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 7748461266753439596586) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 117654187327504) (lf 221207) (lf 221207)) (node (lf 15638143173) (lf 138546787516494) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242088) (lf 6789068428839538032652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 8560262135479863541828) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 774702701744554008) (lf 6509830173) (lf 6509830173)) (node (lf 1941707) (lf 117655261151318) (lf 1941707) (lf 1941707)) (node (lf 16577880243) (lf 6272640659568023879692) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 107213926793251) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 8043555121041219354652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1549304248486510616) (lf 1044957719029415956) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9445854497302006923448) (lf 7969822183543728963604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 639016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 972888576092618788) (lf 8658067521) (lf 8658067521))) (node (node (lf 7969714099905612644488) (lf 981870486713761808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248559289) (lf 1116992771199991862) (lf 17248559289) (lf 17248559289)) (node (lf 7449960523) (lf 1044909887320260616) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 9003056036550084984874) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 9150359763266782461976) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 122609103093823) (lf 15906414733) (lf 15906414733)) (node (lf 1135043461982863588) (lf 8560090967907697573900) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 864780748853870616) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 129757338239012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 765703198936973348) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 105560632983587) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 138546787516456) (lf 12416639129) (lf 12416639129)) (node (lf 7047258181) (lf 1004421477716131914) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 7969759143044550311974) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 94563234840592) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 1116998268757852224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 6789203534629336137736) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 7305793459875714990136) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531652258) (lf 9298023787849274884120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 1004413776705437704) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393833) (lf 8117540246923703418892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1140973575) (lf 1134996726765027356) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 1116978477548830748) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567305453124927516) (lf 1004410480452206634) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719085) (lf 972870983906312228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 14630469667) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 1116987273641574444) (lf 16845856939) (lf 16845856939)) (node (lf 7449944167) (lf 1099000919389798492) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 8560262118987189125158) (lf 3408145) (lf 3408145))) (node (node (lf 10537361557) (lf 1116998268757737488) (lf 10537361557) (lf 10537361557)) (node (lf 1630405) (lf 14630469710) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 8707745983091911983112) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 8707836081472738623544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940896786378424328) (lf 1116976278525444120) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119311441748167) (lf 1004418175020449804) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 972858889278357524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1812111379) (lf 837764099630121004) (lf 1812111379) (lf 1812111379)) (node (lf 16443187349) (lf 864791188308672552) (lf 16443187349) (lf 16443187349)) (node (lf 12986944728738600517664) (lf 1098976173398417458) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 909828284765110308) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107210760) (lf 1135043456478969976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16979959965) (lf 105565330604086) (lf 16979959965) (lf 16979959965)) (node (lf 66527500754985) (lf 6272559592575707807752) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 8707691958588081111082) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 1135026961187029008) (lf 1319067) (lf 1319067)) (node (lf 1777801) (lf 14362214486) (lf 1777801) (lf 1777801)) (node (lf 1657395039200706664) (lf 8117234002149041668108) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 8707908145663846449220) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 10200875032) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 119854284406874) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056519836713138) (lf 7969741114352389636108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 102265520603152) (lf 5033517067) (lf 5033517067)) (node (lf 1417387) (lf 7896026204447548293148) (lf 1417387) (lf 1417387)) (node (lf 136903762043033) (lf 122606686879780) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615707) (lf 7453367392674450538516) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 14630469672) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 1004423676336767044) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 990910671452045348) (lf 8657969249) (lf 8657969249))) (node (node (lf 7969822190145161560200) (lf 1134992876326060048) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1597507) (lf 864793390553235514) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 8707691962986127622194) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 100065759117336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 43435743043599) (lf 127558314950719) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798647) (lf 7748461250260765179916) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652990688889487364) (lf 107212585041944) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745419407) (lf 1116978477548552220) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139035) (lf 1004403883113906214) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084829) (lf 891803990382395428) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838675991) (lf 639011) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 100067101294636) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9002812839971183280166) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1135001672419213328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613957) (lf 12885688384) (lf 1613957) (lf 1613957)) (node (lf 68727060930605) (lf 7305739390291907379208) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 8117450199120411656248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 1044957718224109576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122617) (lf 8560280119092047478796) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5301723143) (lf 94562496643112) (lf 5301723143) (lf 5301723143)) (node (lf 12550856883) (lf 837764092583575592) (lf 12550856883) (lf 12550856883)) (node (lf 16980353181) (lf 1004423674591936554) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 828760191729549348) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759301641) (lf 1335392) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953542813) (lf 11543511084) (lf 12953542813) (lf 12953542813)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 9003056034351061729318) (lf 3522833) (lf 3522833))) (node (node (lf 10805813397) (lf 136347495546896) (lf 10805813397) (lf 10805813397)) (node (lf 1777863) (lf 981902372551442510) (lf 1777863) (lf 1777863)) (node (lf 7449731119) (lf 8560280116893024223240) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 8707908139066776682552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 774704900767809564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571270) (lf 1099000914021089292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1098959680723779604) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422773267) (lf 11544059948) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 1116992771199516712) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 882806686598291512) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1044936275599491108) (lf 2056415) (lf 2056415))) (node (node (lf 119307280507029) (lf 819738698689216528) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 9150449851752004452406) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 8559955857719852957704) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 8560172049193664806954) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 136347495825424) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 14630649946) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 747674506507878412) (lf 7852679251) (lf 7852679251)) (node (lf 3539279) (lf 8707836091368343273546) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 8707854113463434182744) (lf 90117)) (node (lf 1826967) (lf 7084252369413516525592) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 16912449632) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332403) (lf 891789696731217932) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268778631) (lf 3359103) (lf 10268778631) (lf 10268778631)) (node (lf 129204361715851) (lf 10469310492) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777753) (lf 1004403881905946644) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 8560054943508725055508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 107213927219244) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1116994970222805032) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 972878680487878712) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 990899676335603748) (lf 1958079) (lf 1958079))) (node (node (lf 119307817394325) (lf 83569326358544) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564847) (lf 12214599734) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 801715503818375176) (lf 16712016101) (lf 16712016101)) (node (lf 3195173) (lf 8117540263416377835562) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 105563922071704) (lf 6715389545532692463640) (lf 105563922071704) (lf 105563922071704)) (node (lf 1941701) (lf 1135043453861691488) (lf 1941701) (lf 1941701)) (node (lf 1675405039932162148) (lf 7231889365801174908940) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11476787339) (lf 13087014928) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 9150422815860589019164) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398278171) (lf 122608700391460) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 9002902902068126203924) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891927830532) (lf 1135014320964337722) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 35737953443865) (lf 981902372551442472) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990851) (lf 1004418178912763974) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 1062970465587003428) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959644179) (lf 327696) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 136351925076026) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 9002758780282980319240) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 9002920932959310135346) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 7084387477402337886232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033618214931) (lf 1004393985495842824) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 9002839847275296391180) (lf 16712130743) (lf 16712130743))) (node (node (lf 11610988683) (lf 89620667285532) (lf 11610988683) (lf 11610988683)) (node (lf 12886327468) (lf 10469900316) (lf 12886327468) (lf 12886327468)) (node (lf 9224371956933029609626) (lf 1004421475300212774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 1062940778772611108) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893319) (lf 136350381572174) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 102266124582956) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443580645) (lf 1099000918718709842) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 8117396146029278461990) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 1116992771199516688) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630687883271) (lf 9298140903429819285568) (lf 56630687883271) (lf 56630687883271)) (node (lf 16980484325) (lf 8560117987306438590472) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 8117459206319666413624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 138548666662936) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 1004393985764278284) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 9003074034455920082956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143082815497) (lf 1335336) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416606357) (lf 981879282806915112) (lf 12416606357) (lf 12416606357)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 972875381952888868) (lf 1007727) (lf 1007727))) (node (node (lf 48929945329673) (lf 16643981347) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581213) (lf 9150548925446248644652) (lf 1581213) (lf 1581213)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 7231952432688632627242) (lf 3326229) (lf 3326229))) (node (node (lf 8117288054694580748428) (lf 917520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1777861) (lf 7516979278) (lf 1777861) (lf 1777861)) (node (lf 62129856946281) (lf 666609713080860684) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 8560199085085080240196) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 8707908158857985982556) (lf 155659)) (node (lf 2214830105) (lf 702645111196188696) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 981902372954128470) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 990868890009763852) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 8633913990596238000266) (lf 1116978477548240924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526963769369) (lf 1004418175557320724) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360888) (lf 7231952420594004721684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 1116999921515298860) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 105559559241768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 1044957721445335096) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 972886377069330468) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349897) (lf 864776894657298448) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806492703664705568800) (lf 100063075106870) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 945830694041714696) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 8707854088174666743850) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 7895981166252251250712) (lf 417827) (lf 417827)) (node (lf 1941645) (lf 14965792804) (lf 1941645) (lf 1941645)) (node (lf 16980582645) (lf 8560054939110678544396) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 89620398538776) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 864776896805077020) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 122610042732580) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 8707908119275567382548) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 13087801408) (lf 10537345173) (lf 10537345173)) (node (lf 11511308769138242404392) (lf 136347495694376) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876069) (lf 1062972120894373958) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1099008059235991588) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 136347495235600) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 12885540928) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 8117333079141820743688) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 8707908135768241799218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 882786900221427845) (lf 3342701) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 100617059360903) (lf 864774697781821464) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 1004403881100640264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 9002893890470824935436) (lf 16577650871) (lf 16577650871))) (node (node (lf 774704907278172292) (lf 13087506460) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1573038) (lf 85769423945756) (lf 1573038) (lf 1573038)) (node (lf 53332555816989) (lf 1099000915765919782) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 882798990016725028) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642899) (lf 14362632278) (lf 14429642899) (lf 14429642899)) (node (lf 12550824107) (lf 8043645201829859950636) (lf 12550824107) (lf 12550824107)) (node (lf 16443547845) (lf 1099000919121363032) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 7969876236634862157862) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875817996) (lf 963875879145439248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15503909063) (lf 1116998268758130752) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 8117513249515194957880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 981868289167409176) (lf 57728185999369) (lf 57728185999369)) (node (lf 103366625961301253300994070) (lf 1004410478438940684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445145505848) (lf 828743699055018004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971768328) (lf 136350381572136) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16443138197) (lf 1135001672419213352) (lf 16443138197) (lf 16443138197)) (node (lf 70925010313305) (lf 1004423675128807474) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138689183988937637950) (lf 1098976173398310948) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 10939662432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1417373) (lf 9298276000423524368428) (lf 1417373) (lf 1417373)) (node (lf 9076870068535266164902) (lf 8707493781512778776584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 7969822195638356869162) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 1135024762163740688) (lf 221199) (lf 221199)) (node (lf 14564237449) (lf 1135043453861691470) (lf 14564237449) (lf 14564237449)) (node (lf 1657386792662171752) (lf 7231790286609372577804) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260747) (lf 8707836088069808390212) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 819738698689347608) (lf 2214797329) (lf 2214797329)) (node (lf 1663117) (lf 1135024762163822678) (lf 1663117) (lf 1663117)) (node (lf 16846315731) (lf 6567788564747913576460) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033287691) (lf 10939072528) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964965) (lf 9297933718055750565916) (lf 59926403964965) (lf 59926403964965)) (node (lf 1549304248956297240) (lf 1062972117538930708) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 9445854496202495295672) (lf 8560117993903508357140) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220629) (lf 107214061436974) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6443089960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 1098989367538040868) (lf 8658034801) (lf 8658034801))) (node (node (lf 7969822190145161576596) (lf 85768349646864) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581217) (lf 9298276005921082507318) (lf 1581217) (lf 1581217)) (node (lf 7449960491) (lf 1062924286098178056) (lf 7449960491) (lf 7449960491)) (node (lf 3424553) (lf 9003074050948594499626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 9297933715856727310360) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906611341) (lf 122609640030271) (lf 15906611341) (lf 15906611341)) (node (lf 8121147479) (lf 9002812825677532119052) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 89620398850072) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452199) (lf 10469621788) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357895706) (lf 134155384815652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 801731996492808228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 105564055928896) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 1135043453861691432) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 1004423676739420234) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8560054953404329705510) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 11543085072) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 1135012667535769664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 8707664918298619166728) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178809) (lf 7453367412465659838520) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 10201186328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 1004418174752014344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295513) (lf 8560262104693537964044) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 1134992876326748188) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567320846287716380) (lf 1004411579963850794) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050861) (lf 990885382684229668) (lf 17249050861) (lf 17249050861))) (node (node (lf 1253401) (lf 14631067738) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1135001672419491884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 1062977070374420584) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 8707836071577133973542) (lf 3440913) (lf 3440913))) (node (node (lf 10537361549) (lf 1135012667535654928) (lf 10537361549) (lf 10537361549)) (node (lf 14564253893) (lf 786510) (lf 14564253893) (lf 14564253893)) (node (lf 7584210991) (lf 9002893888271801679880) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 9002983986652628320312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3539321) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400875) (lf 1134990677303361560) (lf 1400875) (lf 1400875)) (node (lf 135804250415315) (lf 1004421473555382284) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 990873288056274964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422724115) (lf 878304193461829676) (lf 3422724115) (lf 3422724115)) (node (lf 2007189) (lf 100060793061416) (lf 2007189) (lf 2007189)) (node (lf 106390194929471084095537184) (lf 1098983324385181746) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 945857082320945188) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252200188107194376) (lf 702645106632753168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135012671697289372) (lf 7896071254737473241142) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 62129454227497) (lf 6789068426640514777096) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522845) (lf 9002839863767970807850) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 7516979216) (lf 1319063) (lf 1319063)) (node (lf 1908873) (lf 136353804124246) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 8559955859918876213260) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 9003056050843736145988) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 83569326489624) (lf 6509830161) (lf 6509830161)) (node (lf 15906611403) (lf 1117012562409160794) (lf 15906611403) (lf 15906611403)) (node (lf 2007157) (lf 8560036924712169029644) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 105564055535632) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 9150404801462079504412) (lf 11611234445) (lf 11611234445)) (node (lf 16711884953) (lf 122606955348004) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 7969876226739257507860) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 107214598307894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 786472) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 1044957722250641476) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1044953867785797668) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 94560953106448) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 9150449853951027707962) (lf 565315) (lf 565315)) (node (lf 109412288176133265261412394) (lf 7231871349203642138632) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309867) (lf 9002839868166017318962) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 819738701508034584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339945998) (lf 134155384815679) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 7969822179145682452492) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652997286160605194) (lf 878296495806578716) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16040452263) (lf 1134992876326469660) (lf 16040452263) (lf 16040452263)) (node (lf 138003407855771) (lf 1004410480183771174) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 945847186716147748) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175955) (lf 1597518) (lf 3691175955) (lf 3691175955)) (node (lf 12953526425) (lf 7896026213243641315372) (lf 12953526425) (lf 12953526425)) (node (lf 7852564549) (lf 1004421478253002834) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7231952430489609371686) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 864791188308672528) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 12885819456) (lf 15369543813) (lf 15369543813)) (node (lf 13429788193594314408036) (lf 7453313342881852227592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 8560172056890246201400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 1062972116733624328) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 8707854071681992327180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301985295) (lf 107213926793256) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 864785690750451752) (lf 12282388627) (lf 12282388627)) (node (lf 138553297944732) (lf 1044957720505810986) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980484317) (lf 882803388063301668) (lf 16980484317) (lf 16980484317))) (node (node (lf 48929945346057) (lf 786499) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123835) (lf 11543642156) (lf 16980123835) (lf 16980123835)) (node (lf 16040927463) (lf 630578717038575624) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 9003074048749571244070) (lf 3178773) (lf 3178773))) (node (node (lf 10805813389) (lf 138546787237904) (lf 10805813389) (lf 10805813389)) (node (lf 1908935) (lf 117654187327566) (lf 1908935) (lf 1908935)) (node (lf 110620845065368920025317422) (lf 8707854069482969071624) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293509) (lf 9003056044246666379320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 819740897712603164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191327264458147414166) (lf 122605478903828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 6789149498030877360148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570256915) (lf 11543273516) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 1135007169977434152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 1062950674377408548) (lf 2056383) (lf 2056383))) (node (node (lf 101715094462601) (lf 864774695634010128) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 12214452278) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 8707529810309797806088) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 8707746001783609655338) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 1135043453861691408) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 136354072559706) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 765688905285795852) (lf 7852679219) (lf 7852679219)) (node (lf 3162451) (lf 8707908148962381332554) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 9003002018643323879512) (lf 155653)) (node (lf 1826959) (lf 702645109988229144) (lf 1826959) (lf 1826959)) (node (lf 15772377291) (lf 16643981424) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 909804095509135372) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 6862972516324592599178) (lf 963856087935942684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769431) (lf 1004410478975811604) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 8707628896098669903892) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 107213927350316) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1135009369000722472) (lf 100617327796375) (lf 100617327796375)) (node (lf 876579) (lf 972882535221231672) (lf 876579) (lf 876579)) (node (lf 1827007) (lf 1044942872669356068) (lf 1827007) (lf 1827007))) (node (node (lf 101715094446217) (lf 1116976278524854288) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 136355080093924) (lf 828737101985251336) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227941) (lf 8560262121186212380714) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 7084324427007554584600) (lf 303139) (lf 303139)) (node (lf 1613965) (lf 1135043453861691504) (lf 1613965) (lf 1613965)) (node (lf 1675407238955417700) (lf 7305676342096147333132) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624270987) (lf 10939662352) (lf 13624270987) (lf 13624270987)) (node (lf 1417357) (lf 864776895597117468) (lf 1417357) (lf 1417357)) (node (lf 67626206978123) (lf 122608834625572) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 8117540251321749930004) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 105564055650368) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023593) (lf 117654187327528) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 1004421477447696454) (lf 1990819) (lf 1990819)) (node (lf 141304157634752) (lf 1098999263142838308) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 6107127819) (lf 117653515862032) (lf 6107127819) (lf 6107127819)) (node (lf 1630403) (lf 102262098362426) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 6789167505832317108232) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 8117540267814424346674) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 9150422813661565763608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 63227757748243) (lf 1004396184519131144) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 7969876222341210996748) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 107212853329948) (lf 10537246853) (lf 10537246853)) (node (lf 12886327468) (lf 136349911810076) (lf 12886327468) (lf 12886327468)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553884) (lf 1098969576328445988) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282175639) (lf 138549404860494) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 1004423677678944344) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 8560118003799113007142) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 1135007169977434128) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 105560633245760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 7969903268128231079992) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 963853890657894424) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834326425623) (lf 1004400582834143244) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 747678904554389524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224988445433233416) (lf 1597480) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443187379) (lf 94564442800168) (lf 16443187379) (lf 16443187379)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 1007679) (lf 990889780730806308) (lf 1007679) (lf 1007679))) (node (node (lf 48932092846101) (lf 16644595832) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072769) (lf 9298140892434703007788) (lf 2072769) (lf 2072769)) (node (lf 16577781959) (lf 7969624018563054534664) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 7305739408983605051434) (lf 3375385) (lf 3375385))) (node (node (lf 270363) (lf 16643981328) (lf 270363) (lf 270363)) (node (lf 1908933) (lf 136347495694414) (lf 1908933) (lf 1908933)) (node (lf 70926084186217) (lf 6124985642184786214924) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162443) (lf 8560235113882099269700) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3539287) (lf 9003056064037875679324) (lf 286739)) (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 1663173) (lf 981902374027870294) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 1134992876326158364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956297302) (lf 1004421474092253204) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812229816) (lf 7305739396888977145876) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 1135014320024813612) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1116998268757737512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 1062972119954849848) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1044943972181000228) (lf 8658067569) (lf 8658067569))) (node (node (lf 119309428007049) (lf 85767141687312) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865320480) (lf 1116992771199860790) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742795) (lf 972852292208590856) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 9003001993354556440618) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 774702705234247704) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 122606687084582) (lf 15906611397) (lf 15906611397)) (node (lf 16712114405) (lf 9002776796880513089548) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 878296495538143256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 864776897878818844) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694811) (lf 122610311200804) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 9003056024455457079316) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876933) (lf 963875884313002048) (lf 10268876933) (lf 10268876933)) (node (lf 11511308769138242289688) (lf 138546787385384) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7315726437) (lf 1099000917913403462) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 6789167522324991524902) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 138546786926608) (lf 14698127515) (lf 14698127515)) (node (lf 178127595151426) (lf 963875879145553984) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772246187) (lf 8560054936911655288840) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 9003056040948131495986) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 864774698855563288) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 1004410478170505224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 89620667432988) (lf 1171471) (lf 1171471)) (node (lf 1573036) (lf 1116978477548699676) (lf 1573036) (lf 1573036)) (node (lf 68725718605853) (lf 828755794152849450) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 891806189405683748) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159239) (lf 14362001475) (lf 12282159239) (lf 12282159239)) (node (lf 12550824091) (lf 9150449846254446313516) (lf 12550824091) (lf 12550824091)) (node (lf 1099008067021611204) (lf 1044957723861254236) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326221) (lf 8560172046994641551398) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 981890277923356688) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14430036103) (lf 1135012667536048192) (lf 14430036103) (lf 14430036103)) (node (lf 7584211051) (lf 7969876220142187741192) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 8117540271112959230008) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 9298140881439586730008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 103367511432038939215151126) (lf 1004411577950584844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 882786895388770324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1204243) (lf 138546786926627) (lf 1204243) (lf 1204243)) (node (lf 1515669) (lf 1135002771930857512) (lf 1515669) (lf 1515669)) (node (lf 70925010313249) (lf 1044957721042681906) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105595) (lf 882806686598234148) (lf 2105595) (lf 2105595))) (node (node (lf 84628054144109948558278664) (lf 138549404860512) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 2072749) (lf 11677728814) (lf 2072749) (lf 2072749)) (node (lf 1908841) (lf 9002641686692668473352) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 8117396148228301717546) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 119853210615824) (lf 188431) (lf 188431)) (node (lf 15637979273) (lf 119861129461846) (lf 15637979273) (lf 15637979273)) (node (lf 1657395039200723052) (lf 7453151215494289850380) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 9002983993249698086980) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 864774695634141208) (lf 4362346521) (lf 4362346521)) (node (lf 14832722117) (lf 1117010363386036310) (lf 14832722117) (lf 14832722117)) (node (lf 16846315699) (lf 6789149493632830849036) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 94568939094032) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964941) (lf 7084369465202851627036) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711885015) (lf 1098983322371915796) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 8707691946493453205524) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 837769597188259894) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 138546787237928) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 972892974139195428) (lf 8658034785) (lf 8658034785))) (node (node (lf 7969822186296669536392) (lf 85769423388688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2105537) (lf 864793388271534138) (lf 2105537) (lf 2105537)) (node (lf 8255266891) (lf 1098953083654012936) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 7231952437086679138354) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923201055662114) (lf 7084369463003828371480) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1062970471896088716) (lf 122610042732607) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147447) (lf 7231952416195958210572) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452175) (lf 963856087936253980) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825607806998102042) (lf 1004396186532397094) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 828753594659684388) (lf 2072701) (lf 2072701))) (node (node (lf 1677910023) (lf 105560633008192) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719513) (lf 7084369473998944649260) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852630117) (lf 1044957722653294666) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8707628905994274553894) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 94564442800144) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 117660629778496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 9002812823478508863496) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277113) (lf 7748515317645549535288) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 963853888912998424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 1004421473286946824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295481) (lf 8707836057283482812428) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301739535) (lf 94560953106467) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 9298275991627431346204) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 1004418177033715754) (lf 16980353243) (lf 16980353243)) (node (lf 17249050845) (lf 1044928579017981988) (lf 17249050845) (lf 17249050845))) (node (node (lf 13745439023113) (lf 14631329882) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581243) (lf 117659287601196) (lf 1581243) (lf 1581243)) (node (lf 7047274567) (lf 1099005867393450088) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560280133385698639910) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 117653516173328) (lf 14832345243) (lf 14832345243)) (node (lf 15637995717) (lf 16643981390) (lf 15637995717) (lf 15637995717)) (node (lf 7449960527) (lf 8560262102494514708488) (lf 7449960527) (lf 7449960527)) (node (lf 3195205) (lf 8560280143281303289912) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 32438747504683) (lf 1116976278525575192) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441748119) (lf 1004423672578670604) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 1044916484390027284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 107213927071788) (lf 5570207763) (lf 5570207763)) (node (lf 134152768077972) (lf 12214255656) (lf 134152768077972) (lf 134152768077972)) (node (lf 12987084341976450695200) (lf 1098976173398679602) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 972878680487821348) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 83565568262160) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 864791190456238134) (lf 532543) (lf 532543)) (node (lf 66527500738601) (lf 7231790284410349322248) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359007) (lf 7969876238833885413418) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 136347495694352) (lf 1319055) (lf 1319055)) (node (lf 15638143113) (lf 138552827412566) (lf 15638143113) (lf 15638143113)) (node (lf 7986913395) (lf 8707529812508821061644) (lf 7986913395) (lf 7986913395)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 83570400231448) (lf 6510092321) (lf 6510092321)) (node (lf 14832722061) (lf 1135026961187209306) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867123) (lf 8707610877302113878028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403029131) (lf 1335312) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 9297978754052024352796) (lf 15906218155) (lf 15906218155)) (node (lf 136354006220952) (lf 122607492284452) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255332411) (lf 8560172037099036901396) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243008891927830546) (lf 107214866595898) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 31339772715033) (lf 917544) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 1062968266563715108) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 100059182333968) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 117660227125306) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 7969741112153366380552) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 8707746006181656166450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 819738702581776408) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1004379691844468744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652997285959254020) (lf 819744752848519196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 1004411579695415334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 972868784883023908) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838659603) (lf 10939531342) (lf 5838659603) (lf 5838659603)) (node (lf 16711688377) (lf 819749696624312364) (lf 16711688377) (lf 16711688377)) (node (lf 7852564517) (lf 1004423677276291154) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 7453313359374526644262) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 12214255632) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 7748461248061741924360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 8707746009480191049784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 10201333784) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106587207) (lf 1099000913752653832) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 9003001976861882023948) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 100066497314856) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 94563234840616) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 1062972119015325738) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 891810587452260388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143619751945) (lf 1597536) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532077) (lf 136350985551916) (lf 1532077) (lf 1532077)) (node (lf 16577798375) (lf 6124949611188743929864) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 6789203553321033809962) (lf 3195157) (lf 3195157))) (node (node (lf 14832378013) (lf 14362001424) (lf 14832378013) (lf 14832378013)) (node (lf 1630345) (lf 1117010363385823310) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 8707908112678497615880) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 9003074058645175894072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082665643) (lf 837755296490520604) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061571222) (lf 1004393986301149204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 8560036929110215540756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 13087637548) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 12482723880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 1004411580903374904) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 1098979471933243428) (lf 2023663) (lf 2023663))) (node (node (lf 119307280507017) (lf 10200743952) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581247) (lf 963870381587415094) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 9002677715489687502856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 9002893906963499352106) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 702645107438092312) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 138553095848026) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896979) (lf 801717702841630732) (lf 7986896979) (lf 7986896979)) (node (lf 3195219) (lf 8117540285406610391122) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 8707908156658962727000) (lf 90119)) (node (lf 8191210140627507527822) (lf 85772107743256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 16912449648) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 945832893064970252) (lf 16577896691) (lf 16577896691))) (node (node (lf 83572078723204) (lf 3408255) (lf 83572078723204) (lf 83572078723204)) (node (lf 8633913991695816810658) (lf 85768349745180) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332287348761) (lf 1004411578487455764) (lf 53332287348761) (lf 53332287348761)) (node (lf 136904835801273) (lf 9002776801278559600660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 1116987273641295907) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 105558351282216) (lf 135801968418983) (lf 135801968418983)) (node (lf 942147) (lf 1004421476508172344) (lf 942147) (lf 942147)) (node (lf 9445859000902036996286) (lf 1062957271447273508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119307280490633) (lf 85764591550480) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047669792) (lf 138550679928886) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925227) (lf 882780298319003656) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 8707836073776157229098) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 774702704026288152) (lf 319523) (lf 319523)) (node (lf 1941725) (lf 122604673818632) (lf 1941725) (lf 1941725)) (node (lf 1675407239156768868) (lf 7969759128750899150860) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11476885643) (lf 136350381572112) (lf 11476885643) (lf 11476885643)) (node (lf 1941677) (lf 105563585773596) (lf 1941677) (lf 1941677)) (node (lf 51133398212635) (lf 122609103093796) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 8707836061681529323540) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 12885426211) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 1117010363385823272) (lf 66524816023577) (lf 66524816023577)) (node (lf 1597603) (lf 1004423676470984774) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1062977062656868388) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 6442778640) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1116994970223116346) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 8707836078174203740210) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 864774696573861912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 1004400582565707784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988677) (lf 10469269532) (lf 11610988677) (lf 11610988677)) (node (lf 1425580) (lf 138548935098396) (lf 1425580) (lf 1425580)) (node (lf 1810525) (lf 1044957720237375526) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 801734195516096548) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429659287) (lf 138551552344142) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909018) (lf 864785691690139692) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 1044957723592818776) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 8707691956389057855526) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 12482723856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 1116998268757999680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484269) (lf 9002839845076273135624) (lf 16980484269) (lf 16980484269)) (node (lf 3408193) (lf 8707773031077955321912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 9298122867041077215256) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426780905495) (lf 828739301478432780) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 765693303332306964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971784716) (lf 10939531304) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1466517) (lf 94565516541992) (lf 1466517) (lf 1466517)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1044932977064558628) (lf 974959) (lf 974959))) (node (node (lf 48932092911641) (lf 16913031292) (lf 48932092911641) (lf 48932092911641)) (node (lf 16980123821) (lf 1116987273641721900) (lf 16980123821) (lf 16980123821)) (node (lf 16577781927) (lf 8117197971152999383048) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 7453313361573549899818) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 16912449552) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 138546787385422) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242088) (lf 6272559594774731063308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 8117540277710028996676) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 9003074085033454960744) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 9297861658262689251352) (lf 4362346525) (lf 4362346525)) (node (lf 1810635) (lf 9150566962934502342742) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 1098955282677268492) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 1549291054346977304) (lf 1004423673115541524) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9187586568371679461560) (lf 7453313349478921994260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1135012667535654952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 1099000916973879352) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1062958370958917668) (lf 8658067553) (lf 8658067553))) (node (node (lf 6789122479188201341064) (lf 10469212176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581241) (lf 1135007169977778230) (lf 1581241) (lf 1581241)) (node (lf 7315742763) (lf 990866690986508296) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 8707908131370195288106) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 774702706307989528) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 122608700391487) (lf 14832672909) (lf 14832672909)) (node (lf 16980549861) (lf 6789203536828359393292) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 837759151089598488) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 9150449837458353291292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104575551798932480008470554) (lf 127558314950692) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 9003074038853966594068) (lf 16846250171) (lf 16846250171))) (node (node (lf 702645114753925252) (lf 105564055797824) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526455) (lf 136347495825448) (lf 12953526455) (lf 12953526455)) (node (lf 7852597349) (lf 1004418179181199434) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 7231889380094826070054) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 864785690750451728) (lf 12550627475) (lf 12550627475)) (node (lf 178125514752004) (lf 105559559356480) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224444023324234301610) (lf 8707628889501600137224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 9003074055346641010738) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 819750800901554310) (lf 9150449835259330035736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361377491) (lf 1004411577682149384) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 8707809035685718540300) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 107212853608476) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 1134992876326617116) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 1004403883382341674) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 945849385739436068) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (node (lf 12550758555) (lf 11543363628) (lf 12550758555) (lf 12550758555)) (node (lf 1892455) (lf 1062972122370768988) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 8707745999584586399782) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 105559559241744) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 14362001486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 8560172030501967134728) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 8560262128882793775160) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440740) (lf 83570400690200) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 103367511432038939215052822) (lf 1004413776973873164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 909808493555646484) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1543675923) (lf 138546787147816) (lf 1543675923) (lf 1543675923)) (node (lf 2007225) (lf 837769590141796392) (lf 2007225) (lf 2007225)) (node (lf 12987084341976450695256) (lf 1062972119552196658) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 891813885987192868) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 138551552344160) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2072733) (lf 864791189248278582) (lf 2072733) (lf 2072733)) (node (lf 62129454243881) (lf 666607514057605128) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 8560118005998136262698) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 1117012562409111568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908953) (lf 14362083414) (lf 1908953) (lf 1908953)) (node (lf 1657395039200723048) (lf 7969660049559096819724) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342667) (lf 8707854102468317904964) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 83568118530072) (lf 6509830169) (lf 6509830169)) (node (lf 15906463941) (lf 9298276023513268551766) (lf 15906463941) (lf 15906463941)) (node (lf 16309182643) (lf 7231871351402665394188) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 100066497314832) (lf 5033385995) (lf 5033385995)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564384921) (lf 1099000914557960212) (lf 14564384921) (lf 14564384921)) (node (lf 8389615731) (lf 9002839851673342902292) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496389) (lf 864791194952532022) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558569) (lf 14362001448) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 1004421477313478724) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 1062964968028782628) (lf 8658034753) (lf 8658034753))) (node (node (lf 7969822190145161576584) (lf 1116978477548142608) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526433) (lf 105565599039546) (lf 12953526433) (lf 12953526433)) (node (lf 8255266859) (lf 6272640657369000624136) (lf 8255266859) (lf 8255266859)) (node (lf 3244331) (lf 7969822200036403380274) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 819738700300075032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556295) (lf 122610311200831) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 7453313345080875483148) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887580933094851559428) (lf 13087473688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 85769423798300) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 1004400584578973734) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 882796790993436708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691192343) (lf 1116998271643877440) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 819749695416352812) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693637) (lf 1062972121162809418) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 9002776811174164250662) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 1116987273641295888) (lf 14698373275) (lf 14698373275)) (node (lf 1876165) (lf 119859653066816) (lf 1876165) (lf 1876165)) (node (lf 62129722662957) (lf 7231952413996934955016) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309881) (lf 7969876246530466807864) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1116976278525296664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 1004423672310235144) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 9002983962463372509196) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301723147) (lf 94568939094056) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 819749693805658152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832853149) (lf 1004421475568648234) (lf 14832853149) (lf 14832853149)) (node (lf 16980549869) (lf 1098971775351734308) (lf 16980549869) (lf 16980549869))) (node (node (lf 48929945346069) (lf 786467) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953542829) (lf 119858310889516) (lf 12953542829) (lf 12953542829)) (node (lf 7047274535) (lf 1099008066416705644) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8707908129171172032550) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 6443089936) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277897) (lf 16912449614) (lf 13356277897) (lf 13356277897)) (node (lf 7449927727) (lf 8707836055084459556872) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 9003002001051137835064) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 9298275989428408090648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 135804116164807) (lf 1044957718492545036) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 1062930883167944724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570224147) (lf 11543085091) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 100062001020968) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450662432) (lf 1099000916571226162) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056431) (lf 990893079265738788) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462613) (lf 774702701744422928) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 864791191529979958) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 8117233999950018412552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 8117450191423830261802) (lf 3408159) (lf 3408159))) (node (node (lf 1826977) (lf 138546787385360) (lf 1826977) (lf 1826977)) (node (lf 1044953874094915720) (lf 14630518874) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8255348851) (lf 9002677717688710758412) (lf 8255348851) (lf 8255348851)) (node (lf 3490127) (lf 8117540281008563880010) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 1116976278524985368) (lf 10805813401) (lf 10805813401)) (node (lf 15906463885) (lf 136347495825504) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681444) (lf 9002758782482003574796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 1597456) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 102265050841116) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 101159298072612) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 8707745989688981749780) (lf 8255266907) (lf 8255266907))) (node (node (lf 1243006692703223812) (lf 107214866743354) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136297) (lf 16643981352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925315) (lf 1099000917779185732) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1098997064119549988) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 105557411561488) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 119859250413626) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 9002893911361545863218) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 9150404799263056248856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652997286160605188) (lf 837759151358033948) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 119857237147676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 1004413778718703654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 990883183660941348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 13087014990) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 819749697698054188) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 7748461264554416341030) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 963870381587218448) (lf 51129237069845) (lf 51129237069845)) (node (lf 56630687948871) (lf 138551351017536) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590572) (lf 7969822176946659196936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 9002893914660080746552) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 10201464856) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106587159) (lf 1004384090159480844) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 8707908114877520871436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222791) (lf 105564055535656) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 11543085096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 1099000916034355242) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 909824986230177828) (lf 1056887) (lf 1056887))) (node (node (lf 48930482233365) (lf 1335408) (lf 48930482233365) (lf 48930482233365)) (node (lf 2072763) (lf 138550008840236) (lf 2072763) (lf 2072763)) (node (lf 15638257863) (lf 6272523563778688778248) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 8560090984400371990570) (lf 3277077) (lf 3277077))) (node (node (lf 10537312397) (lf 14630469648) (lf 10537312397) (lf 10537312397)) (node (lf 14564253833) (lf 1135024762163740750) (lf 14564253833) (lf 14564253833)) (node (lf 16040911023) (lf 9003056017858387312648) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 7969885260326791331908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098951421958) (lf 3506557) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129204361732267) (lf 864776894657396764) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061472918) (lf 1004396185324437524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 9002758786880050085908) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 981891932693938220) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 102261024309288) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 1004413779926663224) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 909834881834975268) (lf 2023647) (lf 2023647))) (node (node (lf 88520954912905) (lf 963853888912556048) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 1116992771199713334) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 747672307484622856) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 8707755008982864412714) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 6346382606463792283672) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 917600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896947) (lf 828739301008506892) (lf 7986896947) (lf 7986896947)) (node (lf 3227987) (lf 8707836095766389784658) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p30788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4047b54103820636fc7db87950a0e3f141cf852b20ea040c6df8ef504d208943ca8f978a5608e2403c56d07ed1f96113855704c6014c84382468d2701b41fb468f8d261bbc3474795805e3bd2283c507081a3eda3afc22504711ca642387848a0f40cc1d5856d0822153220cc807110a1d921d6c269202d08de35f85be8207040c1f38fb6820740cc7e984190bf23f24283850302060224011852b0a22143c1d687d30e521f9411b8e3b01421d7c7e2478d8fbe1f4a3afc403093e115a11bc3ab206615b411b854c88331d7c7e885491f6e0e6c77a822502060224011801b0a5614442858d0720c61f4c39487e5106208dc71d80a1013e3f147b585990a12100c2ab849f1e8215547e083cf0a261444287850b04aa115c82c42378a56040c2a48fb720c61f6c39a87891dea089483f801b0f1a3f1484d87db0e6a1e243e987290f2a3bd411285491f6e022400d85130a1608dc148859904ba09e420c8f408f1b08940558f6b052208ea3afc5b1206615b41f3854c8e63211443a883088330aac1294103a0663f4c29585130a22106477a82250ebe3edc2a480431fa200a40818e9100723e5c3c68f410aae41ec3c087870e521cc44188863051a3f34840839f0b1a14223c6d0331fa6106428985111dea1d7c7db804300523e5c0818e91007215247e882250a56142c3c6906b04a63dac155858f052608ec3c087870e521cc43ca886304f20a3404c8fcd210310547e24f978bf217ec7e4810f1f2d1e3677a81031d2200e48198fd3044a14ac11c87870e62218c3af8fb70a923f4414684211f990a3635f862482071064289851120663f4c77a875f1f6e010c01480ed0a923f44112852b0a1a040c7cb85fb210642043c087290f4a0b5c1a2909d1ed60a343c682b31e811e3628690331fa6106477a85130a221d7c7db80430052040c7cb80ed044a17ec29585491fa2420c84087810e521e9416b8345213a3dac14682ab0f1a155c123805d07ae3f0284ecef5044a40cc7e984190a2614443af8fb7008600a40818f970bf603b429585491fa2420c84087810e521e9416a82f7020a3f2441883a10a16163c284855704aa3d02847c5130a1a0a3c149908ea10308948398e3b046a0a3c84050839dea1064289850b1a0a341c12e8f4104a60ae48415073844a00d483950998b1a16f283ed07d1de91d7e77a803d0736089420c90331fa614ac3af803f008238ec748905f0fb61cd43c4905b04720a448358f6a8ebf3bd401e8225083214ac2898511005242543ec87db0e621cd43af87892132426e7b5906b0471426601e9097051e03b41488e3b21023a4406581bb0241425e112823aa12b0e6c1da50938b1e0a542de5091843e064a847c28b1ed542060ef80ca8833106477a80351c760a9420c8ef5006a420471d507f8a923bd401e8fb683af032c0e781d7040d106620c907f1de94236030805f002242141a78206a1170ec42df90898fae211e4348846a10f0aac163508180c2017c0088d051a0e4202842c1db0195420606581db03a6081a83fc0631e82089c2959080a0f7089c29590811de9106677a801d009a01947e0907b1f6e15247e887810e5220c43ca878d00c63d041138555073a40cc7e9852b0a26143c12e824905ee41fc7b5858f052614242fd8f9705be0d1413d808d013238ec20c8fc4a0f71e2439a87db073a41ea83fc50d0a2601947e0855500c63d043c087290f1a0134113825d048e0aac14c8288a06741fc77a854b1f6e00f4112852b206608ea836d06d0f29420e2898511008200a407f817f010d40ce8198ef50a963edc01e82250a8e3f4429585130a1a0a3c1498f6b05120acc7a0908184ba08e2835c5130a16097483550339dea152c7db803d073614ac1d88ef50a8e3f4483480890036152c7db803d044a14ac289850b0fa61f6c39487350f2a1e2480b825d1e82094c15982ab20663daa83fc7890e6a1f6c77a854b1f6e41f601e839b20f714ac1d950798e62218c31250779dea0a5c01a82250a5608ec1cd852b20eb1e2439a87db076941ce14b823aa0e3192c0a8830ea0df1f94836c8750fa541ae7a082b304a541a614982971ed6027c71d5067838a02f2832c7e510ea1e0211bc03704520a4429f8236a0c70e6c1d6506182fe05d4103505f8a7600ec1da505d81ea048282dc53d04754166325815108f9415e36180e910f621f43a850558242414e3c39051909e1d7a3bbc4b303de205c43e8776a09f1f9443a8744a09b19bc33b8706a097071405f50498ed220b44385047813e032a822c6730d021c1a821c58d0b7d410604f810185660a2207fc10101fe081a81fc1450662063a81ec7910fc720843f15029a0521e5281dc6eb0bde220c81cc88510a140de43a87e48fbf1ca43ef503590ea1e52819c58f04f140c60a3820690031cc4400502f8aaa0f1a41ec57f0e571cac41e47a98e621ea23f0c72b0fc140b63f6879aa05716fc3f2902990ea2112813c70d0bdd1e3e43b878e8fdb1cd43f6502590ea1e323d3c7a70f2f21a43cb50238aae15fa810c0eb203f20a43aac8590ea9053e0a5814f005105260a68149005140760a181410051406e0368254871b0dd41c642bd845a0af4142501993ca278424289dca02f089411b43af87360eba80ad013202a00ac0178de2a02b404c6b780351ab1404e01680330072356a808c21d0715) (ReplayFast.packedGroup 6 0x7be41681ee8ee320b43b847f7905a1fda3e1c82d10351d5e41687568ed320b43b4400f8f86003a3c5c7c30f151d363e1874c8e871f0c3a147ad8f861eb2397c8210e5d204e41088128e9720843a548039042200a42bc85910ad1fd642c87f4901321bc404484f90fa21ea40bc87d102d1eee43e87ba906722144194733910a1cca40ac88510291fc644287f08f7322143dc484d909e218a40fc84f103d204642788108f6b213c3da47e990d21fa23a3c8690e8d176e43b85da901f21dc407477f90ea1dfa271c87509c51fee43a87fa8dd7222c3754843911e1baa41cc8870dd520de44686ea906b2224375483391061baa2edc84d0bb5166e421859a8a1320d42844831906614223bfc8310a111df641c85088ef720dc28441ef8efa07ba3bcc77b03dd1dd63bf81ee8e6f1de40f747338eea07ba007c737001d1cbe399800e8e5b1cbc00747278e5a003a271c727001d0d1e1bb834686930ddc1a444b589c212d2258c4e1096111a6271846888db138c236446b89c611aa237c4e308dd10f6272843c87ff0e7c1ff4403873e100a226c3a1089913ce26f84f289df137c27744f189be13c2890c22f2241445e10e9116a1df08b487750f9875243e288dc21b2159446638e9010a1931664864509b8c2e426a82fc39b20bd41ce29c90728f2b0ddc3ca4735873a1cd215fc383057d0a161178284851308bc1444287845e0a1a25ec4e70979102e1d3840a861b0e04186431187020c42189c381062511461d4845086a70dfc1a94255845a0952128c22d04a1095e1168256851708bc14542bd81460af222cc3a908b1114e1d48452849f08b4127448189d2120223fc4e908fd11f6274847c86170e04185430f87020c3a16fc23105bd0f3e1d283ce88af0ea422b447989d211e223dc4e908f5131627384c48983139c26044bf89ce12fa261c4e7098543b61d2911a86730ce488c50df875243b2293c22f21bd00862938020a0b313a482c5071870241c289bc87d10f61b0a89ac8270ecf21bc3b35133a03609542b083f6a26300ec84a512f824244b685d90948ec320843b0811e8f2721bc3c9512b8f62202e416880a8f5f21bc3d751298c46449e84a91258fb62192891c0f30765448615a80a30511447e8608864a23b159c2b0868a8d27018c349511b80da15a41e740df81be037401451198702190c0a2830ea22f137c38e84f288ab0ea422a5115841e444e0cf81c8a223084441781c90ee71f443b95103843a440a27bc4df09ed2bc61c08145061528d6413886d90de21b250aca3515e2285418d8a1295e30c9c1908af0946b0ca418f83251469443e2b08584a21b018c885c041010d44261598286a20f0aec1624af98dde1bd436e43b3873600ec08f90bb0765115630b8454947f2be451f43cb89d2191c1e5847e88ab043c22a5105963e298403b89e4a207137c38e84f31fa60e32880c04521ff0a6c82350fd94e22cac03b89f480431464010825496f307c40fc818e961b163c046850904f220e43cec7c30f392be6586832306322be2586cb0d063a2de287dc1f70406063a51fca3f143e0c5c52750f9820a115a87bd0eb21dd43d6020812f21e7007404350f189d21272877c06304a943b627384e908a143ae2b385630e0d0b5611582d4a1d30ea40828454a1cf0ea422a50e58aaa01542bf807d21c720fc3a0c8210e8140e6116856104a11e7e2f790390f3d438606982b0a1bf16b4055828aa1bb14c42bf45df8bbe177429450db8452023413d50c7852a431a86cc3cf07ed37be6f7816902c637a26f7ce3b02c237ba86bc5310765435681a8744a1a7369474081631ed5434637a86ed0d21433e38686c2a19b00dc1da50cb83e207e40c850c98452026413d43b58a6e0ed2863c5370b1e0e6c114808d006e09ec83683b48fb720843ed50c583e207e40cb50c3a0a6047a860c8210ec142fe1948622a17b0e6c0e2905f0e7642ee3ee87638f861d8a85cc5150a2e1aca85bc50d0a1e1aca80dc569203542d62a085610d4542ce2e9837b01a60aba858c5d30b7217b2857c711071542b626f871909e942ae29c858f045202348398279215340d43c050a78f4a1d6a852c6a30e3e1c1a851c3a509d20f3a341c6750d061c1a850c163023d427e04c82788f4b21d43d2509da13a099412f8eb6a13b3cec12d8eec8333066429e85391fe9066678385351e1106560ca81f30331426e087845885f70de417d508f82061f52808c37520210ec601883b0a11b121c5315083910a1e7a840c8250edb21f43b6507f8442051c0cb507d8e32137c2e8843d0d4b17bc81c87f08d471a943518528a0f716942f04253845a094a80dc22d203541de2a1867d0b0941d60d084b2a0d7174c2f750698ba608fc158503389be087480884f51fa71f34415c82d10553f2602280ff00513e5e0a28221066a065a3cac6a1034e0d1a398c5090e6216fa39dc0f3024108e629982388e6b156402e83c88a57405c283c07b04771e0c081c8770e75040629581031f9e151477a8fb7044a00f439a823b02063f3c77a85411fa215147db87350a0e41dc71d85130a2214346828d07051e0a4c8348101211e3dac7a08289069e096c15a8dbf007e42148468207203a021a39ac7890e6a1f6c0818fcf0a8a41f47db450782063f3c2a28fb71dea00f41128f9682070edc08141018a261434147829320d2)) (q (ReplayFast.packedGroup 6 0x482c27b525b80fa08ec3af525980a600c403e908f075d495e09c8715042e05bc3b3882709ed48163879204a4ab45ac1c55253833e494634d8346a49f1c3c26484f4a3a3086c8e8524d843613da925c63b027e0bf2924c4cf0395491e09c863308d949163c5877ca487133c5904a9d95aa0c7c54e52418a7e425260bc48b090e305a91fc14900520b6c187523d8ba217b27e4c09f045e3f2291dc6350642199291ccdc502c63a5291bc4cd180548d610881a10996458e8b184f2a45b0c849165233864204dc918c63505f92d965b28fd90cbe403a5b2c65b0cc63f72549c48917dd2a465488b6509962a4a548c4c9099e2a428aac57722a948be0a88480a34f085c8d34a0f8992283a333c6330ccd48b609b9228821304340848206a45746440a282e7032548a638a82170916469a913c1ad080a130a912d1250c3d488e1a4921f071948861a4921f8f761f1a8f0d1e1212948762d18288a2d308748b45135906644d290dc0d5041a46de8db9219a03e039a396c71904361cb290bc77901cd485610d84df01d21d3c3aa87331052055c27b5213807e032a8a1d143038d435e26f84870272435c27b521180a60922907c5ab0515483610891b6a3ef1a64362514fa3ee0722446c0d3229e2232905c43b0feb1fd4414520990b617b2903c15108fd48162799139a2721b0a8bec70f22f9480e1d483a7097d480620381b5098547fe386820d0b7247f605a90a08ff31dd43fc51fb80de03a28a6d14d01d147e63b981caa3ef1dc43df51f58f2a47ce3dd87a0a313067c34d9189039547c63b387368dc316e437051ef808a032a8f6c3770f721ccc1a3813123d70b3c18751bf887a10ec2aa91bf080547a605c91e78e9a1f728f2c27b00a6478e397879aa3c315fc8efc72b0fa9477602090b50051476e85a8086a3b344e42794817902e20928ebc21300ee03a28eac38d0396474e3b887cca3a3035407347a9a3464252396c5d101aa42820d5c13502660b543d4872c835306a40d58028a39f182c87451cd840e0c1415f47798eaa1de23f9c8170fe5472e3f8913590a217b20b9c4f7226a05ca8e4c5d301a6208c41490830eaa215c85991c901cd18463088706a3930a542f651c78afe47163958782a3871f348e0c82b09ed46fe3f6877aa37b138c8ddc781212d175e10685d7236d46e637e82bea36f133c38784f4a0d720a442b87551046420c06985d320d6220c13180e8a36b067c34d8348a367168c143503189d240c28d8c711071a1b148d7c84f0f8d04a60948125005146b641a880908dd46ae10e90f6a353455c2f651a789ee44d40b8513b8e3244ec88d518d8e3646328d2c75f23471e2c3ee51a1a03e13da8cfd0830e9d4676100818ea337052418851998eb2039a8cbc4cf22c9465610784cf21ed464e35884c4a2cb084405a911b22ca20a40f5875501cd175e34d819f06ee133c387821109be208c41287b90eda213c1a483470392072c36286c3206602342c785fb01e616f442290350f4a1dfc13c82d50c72175c4195191828a0c3a8b0c5d122c1463e1c6916b01cd46368b9918ba2b217b28c4c6c50ee71dcc4404e279c4e0a5c7c35187839646163b780e6a30707d41008190a30315848bfc06304a545f689d84f4a2f71c441c651798ba210ea259c1a1099a1a64259517781aa174407482690bdd45d629c829720e645be39485bea2cb08448b246e18e1a45bc88d45f1836e1ac426145eb8be21b842f55173841e45c28b7c8251052213c42b916ea2e31c6c1c6516f8d8a1b8c2f6516d81aa0e34074916b8eae1f328b4c71d0719459e05783f90869459688d9163a102072a87bc71d21ed458606a843aa2bf215c2f7515d833e072a8adc6a7098545663e7885ca2af454427b47698ed21f328aac5d10bdd454e27a91519056216a8a7c75901d145363f8874ea297176415851498ac243ba8a3c0e9228b1d642f7514381d61dbe3aa876ea28320043ec513f8402065a89ec4f322771b1489cc84f104944ce88d9109a03e03a287bc38d0f9a20ac27a50e18fb61dea3cec79d0ef9435e3998822a17b01dc05a80eaa16b017c0308206a1631cbc3bd50af8a821612810d021223542ae0f78836a143039c2f687598eb2217284fc03f0196422e00d8086a10b14ec89450758a82443a82dc0d501d1412e38784cf09e541063e0882ea0671b0c29a86c483af01140eb4b0d84522c32817c39b211528fe1169132942b08b487b488f805a4282446c70d2161222e019904a851b14d414642378a6a08da444c3752065221e01890d6910b08b4884488386f6438243eca15147d21ee11690b490ef0dd485743b587360ed243ac29721550ec61cd83b090df00ec85e48698b32427a431c4e120e921661ce902e905b00e482d4239844a08e2410c03f21091cee01d873a903708bc8204233844a08ca157c37b055d09de114827684f708a413d4279845209e227ac4df09e90f161ce83c487930e741e442fd86f20bf2124c227049109161138244848f089c1234243844e090a158c37b056110061cf8400846b089411a42d784560b5a1c5c37507150e261ba8388870f0dd41c347d180760eba225c3a108950f1e1ce83c6888f0e84223444987421122257c4e1095d12ce27084b28877139421d47758fa21dd23e7c7d10f9d1f063e887c08f471f443d1476b8fa21daa3acc7d10eb1) (ReplayFast.packedGroup 6 0x197c5305375929a1bcc37f8d470d124dce530848514b94dc62138a6ca6db13a4273934494b7139c52d4a6d9a9a4db49b74a0994124dc453484cf14d94dc626584cd14e54dbe2738a5b14ba132c503536d9a9a139c1b78a5b14ba1324531536988ba34a2808c3eb1a352f0627381e113ab1b6426d494d93aa080c27481f714b22f044a68d1b07ce0f8c0cb4bc189ce13a45f68bef0df21bcc0fb81ff1a9a4da42659011157a2f0469a84a11a7e437c9a6860b03c610ac36e4bc19a9a13a42738bed17de132c55e93692022104c2088c771aa60dc45e08b54929b25342078d34929b131c27384e917da2fbc5e7894d07fa2fc42e884270852354c63b90cd006e1f743a6936326d71c6405b821126c213d29b4c4e909ce4d0e2648beca02313a45fa4bdf807a32ba5ecd0bb0235203e40787d497830a5c6574bad89d2139c5f649e9a69e34fa39ec7470e7927569ac89d509d22fc24eac31509d20e3c4f4871917822eb410e90110f9a20ac4ea84e709d22f6488d924f09962f7c1b88ab497831c641c783150ba217bc42e87cf268527a61c784e9178213a45ed831513d24d9e38d85d104324d969a0838aa6c71c6488d9361a2a217ba9acc38f05994d4e38d8388a68713a488c8bb4a683457c3e54877843a1c7434c84c910ee46bc361533fa55e0202811cc77268231cc9a993592046198c1788c68a0474d4c9a18c770a62408c41f87db267e42529afd34d18e14d0e63b934318d2318412e826918c630f49aec06326b701040c28086a6b34d4c9a08c7318ee14c463c865b26b24cfc894535989d2139c2f985f918e24d5e0828458a6a74d046398c770a62317c01d90950fb21f54426872b26a631e432d9023268631a495682e118c94d4e63b934126a54d561778690a6a7317c01d8531212a1f54395935520464d0c9a9535598e6198c9a9c2ef18d14d069a08c76a69b13a4273934ca6a303cc1d9815321e14d3e30590dea69b0414229534b8cfe12729a2c3a921354d06298933f26824d0c6348c6104d230f41c7818d26894d2636d934783c2136a9a2c2ed05de0b8462f8c7918ca03cc2fd909522521f4c32787a506860bdc16a534384ce31829a0d33f0a6242543ee878b0ebe3182636cc6d21da318a99fc03d18c1408e29884e924f631b4876902318c51b1e38786c6a67b2b1c99dc4c9157d4ce627c90948b7b14dc2de4a0f8c061a6c16b4a099412283c50550a781e617ec08f90a705ad4cde298866304c215fa99ac52f25214cce1a2828a90074304401811f0912112a998c05d048d4bae04792eaa65f0a5c416532d852236ba995c08f01ea071425081210eb640dc3fd84032653140c22653278696149a992c8030f554c8e225800907914c861a5828aa43b0acc90e531f8cb615e298ec51504a54c6e0a9849ca6330acc1295317811e02e298ac3a101f6022c2715313811e4c3a988c55500aa0f1a987c58d08014c362c7829521b54c2e17f8254a613155c90853078aaa15fa982c763023d430e8619072a45f192c9175303806a00bc6b15141a28242523c7c78f0f054c0629e85fb0ebe0b543d28780a3ab083c8ea52fd81fa4bf297fc53f007a425a94ec53f25394bf6302844ca5f7058c03e52f98f9e21ca97bc2d70f5a1df297ac7170715015e113809100ae003a979c51d0c614a6e94d87aaa113409412345bda12a42242de52f1a12a450422552ef852e405a976c58f046d4bae25084028e531ca42de52e9899a410a973c165023d1e7e04687810f121e1481a874b108e09e405c85bd0b7e174c386879f11054b962aa857ca5c7182c87352a78d7e4a9a970d08f21294b7e0189095211e01ea96ec15307654b6e13580310fba1f543a1872b00fa0c8486e506da0da425296cc321064e2cd212bc28704ae0a1296bc7af0e6d4b5609c8667209205ba969c31717094b462fd884d0c454b2e01e92cb0ebd4b3e02a807ca59b00e40b0826524b54b2e3c1872b24f54b2601e92c78f521d7a962c05502c201f2961c7dd25831e2c83952bf87060df415282c2a57b023405c52bb8f124ae63ed83b0a56f202c41b52b5805e08e2959c58f0efd47062cc84008f6347043d8511f81e64ab488f888ea563122c60552ad8a5e4ab28e3c533238e08e260dc48718354abe11d901692f325e418d897aa50303cc94052ad8bf64a42955c6050efd4aa601c81612501095e28a801b04ad4a9e29c90970e52410a8e9d1d303914a9601e9240a54705a403e52a1811e1e243a580bca53f11745f9529d807a1ea484b529b8fb6425294cc0990b32100a94bc08f01794a560f181c515814a4e1ce85550efd4a4632d8622a51f182c318528d821e185c16f5285a50a02e25bbcbcb06422dda945c37f07064a0a5a6cb4d06322d0285fc5fb01e64a2c16a87ab0f4a430442f90bf023d4a2e18e831f2513047c88f8622a50f023405e52858e8e1e12895d12b24954a0e04f8284a503047c8298238a4ff155402a83c8a4fb047c829875ea4f7155486e447188e243a293cc60501fa112a93bd09724eb188c939c84d0f0d49c62fd8622a4df44ac237526d87060df4165526b8c1643e2934c3810706499e031824ea48f1224923526586ee1a6c41952638e36463e10c918ea4c300f430ad0632346405a308c6150c21497e34d86c4a4bb00e411951fb8ada47ec1fb450990021422905c21b01aa))) (q (q (ReplayFast.packedGroup 6 0x161c2058d349033425409f934f1a7e03642748d4710322fbc22e8d29103a32440b183dd18b1207637f86f3103213a406c8d471526300434882f1027d20666a387d3027e4d3c69f80d918721bcc27484dd0dfe139c243848b179e25245f68bf30d2220645fa84c91a9a069c40e82f11921207610b83a101ea055c06b8775105e493a40cc0d9090e13a42458bf30c5604fa3ffc48b17b91d1e2438c00827f04fc68d83e70e8e34d409f840d1a351d1e62c813f1a361ffc6a683e301b2351c3a38163094227a23ffc13f083b108468d413f97be04fa0d3c4ab034e34d49b9841b083a336c6a990c718ed1f069b98cda8e6f18cc335887110d6202c419843708dd196614a9286827f03640a984e9027e193c8788d4709b3122c549413f9aaa04fc2fc9084827f04fc6aa853b212a1f6442687d30f4a1f7406c8c3909d213742738d3f0752426c676937b00af17ec3b1853b07361cec07986250c46082c0d08a0f05ae0b5426684b1026e206440e87af0f821dd49198057236904fe6aa853b212a1f6442687dd0ec61f4c3d2839b01b230e427484e709b234fc1d4909b19da08ac2fd86591a9a4d34648873b01e6188c10581bf05aa04fc2678624827f13a426e84e718162f8409f924701ae202439b474781b21bcc27486ff09ce351c34487471836303a3a3c4e909ce1ffa32ccd550fb221343ee87630a76196435a87468fff1224958474789d2139c1d4909b19da4d3426d8c9103761cea32ccd5509d2139c1d4909b19da17ec06c81530c3e193c5f6849d202113666aa853b212a1f4c3fd85f9089a03d464880d9088e4bf467681530de61bfc80890f105c61a2a06cd3691a6a1d1c2c680d91a3613646a6894d1a7e12843ff86591aaa17e4226800b000a100c83783b48cb3253469f84d91a9a4da469a84a101b2346c3a387ff25fa33b432c82eb19211ffe2c687ff10021fa43ec840300060ed232cc0d91a36253469f8747007603d432c494d8e8e036468d84e909ce0ea484d8ced269a324401d80f30cb34c141da406580ca428a26cc4e709b2136c0dd80d91a3610a463b80370e8e13a41da87dd0ec607846488a6d023634fc076845289b3036468d842918ee00dc9b48d35011e1d1c29b858d129a30e426e86b50db235541da87d30fb21f5c81b884d108e100c98985bf0b760a3c2e893591a16136469f85f90952187c31986592075136606c8d1b0e8e14dc4a683a909b218924f4d36b1921036621080d91a7e27a46aa87470b624da469a86f90de6139c6a686dd09421d2635f8bfc81b34d3406c820303ee1d224f4c9e926564df61f18d46a68f0994657532b929a42fe22e83d11a51429e83c87d88e8f1d1c63b842b1aa51d1e6a993691a6a1d1c2138d4d0846346c01b934f1a7e12844328c91269e34fc1d787d30ff60bac97e8cec90cb02bc0fb81ff09ce044c0e281e309422afa3a3cd531aaa1d1c6a68865085a346c657853d006a425429e934d1a7e17e427387d9109a4d1c312501189ce2fdc37986ff1a8e1a242428bfa90cb3554648803310ca34fc80890510fb2417c2168d1aa02303d401984e7023606ec36d84da90cb13a4273845301da10b408f8d1b20a21f6482f474987ce0f8c0c84747a6d234d40478d530e8e336c8088865214e32440e280bd0e9241449be50a7a02221949b48d3509ce0a849a68d3f09422d5a808c0370846346a432cd5510ca108c9b58d551a3614ec84a87d30ff640dc9b48d35011e17e425092eb07fe11342ca80fb26d234d4250894d1872139c5fb84dd17f2277c38c821b01aa22d483e4865851e131c05793691a6a13a40fb81ff09ce32440f181c52022346c1d18caf0a7a4cac0918d3f20a2430484d878710ca33b43af85fb214e42fc31283451a161ad49bfc38f06e540460e2886f20be33b43ee936d0ec634fc07a811a8e8f355480893691a6a1d1c01a8cae8e8f1d1c3c28caf0a7a425a9bec033038a048a3a3c599011e1d1c3f492eb1a7e4d34648803320cd4dee9a68c90a5db0a54976536989d2139c9b48d3f26f6102c0118452a60b4c143ee537ba6d234fc28e90dea6d34da42098c76a6f3139c5638bfd0996300a9bac8490fb643329b4d369195d4dce2739371815616b420553698822354c4a693711a360f8c1e893691a8d4dc61d092c3219940461488cae94db00cc07a83a117b2433252dc6b509b522d62328463087210dc85548778036032a06cc8771a8e22d469a80d907b234a245ac40f14d903664a680d91a7e296c68d937518ee29b445a84271aa522d60478037074214dc2c690950fa61f6c81b931308060efc22088b50ef5296e2108a6c81b303649ba8c7681b3139c86f851d09d2114c011840b1a6a0e7c28b801d214634a49a68c910c16355422a8ced045603b453680d90d6a136c0dd88771a8e00cc04781190eb6414427187d900aa417c8088c5890ef036452d93710c36120c37986ff26e61a4418a8a5d10ee0e3c5245375885229b29a3c6b5268d4dc62419374a6d74d3469f44d989d2139c22085fb1a7e426c67640d994da298c26c937919224dc46a984c7081e10a42108d3518ee346c2c68033011e14dc84a8a5d140e294c3ee87d70e9a211c82185bb22ca17449b540d781ae0364271537994c64dcc3159378a6e72534274849d26e6351a9bcc6f309d21bfc6aa82ed1a161a2c24e8d4726ef) (ReplayFast.packedGroup 6 0x140c3be873d0f46003401b80930a62137484a87d30fba1f7c3fd874d034a30c469c87fd18a2003c226800b001203dc07d84430baa166c34f80e125be09a4653469f8ff210ea2cdc0370386038c05b4443a6221faa007cc31006e14c484a87d50e561f4c81287df09fe13a426e869f0946003c9888d2121da32fc02982632612091c92c857f25be15f431a85d3026e195c07080e32155003e34f80370a6242543e987fb0fbe1f74282839b1002110c00780d7011a166a400c7ed0fd70f64690400f89d2110c3f5800f1a42014c8768cbe8b3702bc2cd47fd87e21e8a2cdc5d5086a16c42cd476b8ed6210a3f6c50309fe4c8a3f5c4430dd70f0427141a58efa1cf43d1800d006e024c2989095034a32cc37583f118b91bae3ee878b006e09a411c41a58a061cf43be87a3001a00dc0498531212a1f4c3fd84a1089a03ec223813d001240dc04783ff0fb221340d283f10c4614c484a87dd0f161d0c32e86eb02a60624625826900f91bae32b865d0906139c3758c190aee08e2375c4dd09ce495c4c08a6b01aa086c2bb84f700fa208c61387328d7b035410d8553a34203a20d2c73d0efa1e8c0068503006e024c29890950fa61fec89480930cba0efc64e82e3194100369a684830126344c68f8d150a5e17e42a983f10d7200340d28ca2801b12841cf92eb0fd61fb4400877b001a113235cc4e90aae1554237ccbb21da34420d2c4dd185e164404986510cae165437588570b1a13fc01a85f90a5e313413481a50ffa1cac2f6857c834b164426e8595106e202c41584a1011e139c223844d001204f407d846f034a13dc45a8be0834b070c07181a5016d154e68f934d1a2a17e4049852f185e120c26e8a6d19c6328c112855309fe1664668862310c21cac2bf825d04d2099c65d8c4d19f6018c17f82b3049d154e25085f90a5e0e7c97587eb0fda2134400877b0c3e111c22685510aa6155435c86bd027a46b2536c5f9077e1fec42f86228f471df439e80930de61bfc34487a31a26347c68b865b14d212849a68d1494d3139c5fd4939894e129485547a38dfe1cf437986890efa024c2988037212a1f743c587a31272197432d8d0714d232ac12e823894d313a466190ed152525462748cc321da34923d1c0930f46155c2aa89e88f47024c6a580370a6242543e990371a7225443ea872b0fba1d0c3ef839b0dfe1bcc34484e909ce24e433086530cc6343c53689630a2e1e8c1d4909b077a33dc115877f14d2332c549d35d07ed29a61de84e70e6a2074242848907f629a40c283f68f4730ec812809309ba27a469682270efe16642c8859510861e8c85183dd009a3174131857d00f642cc1234a6d9a9613a42738a0f9a8612845fb848517d927a62748ccb21da34b249cc9391a724d342738d4309422fea4b1c4e909ce4d5a4a8c4e909ce140c2f992eb26ae350a49cc0370a62139c84a87d9109a2fec60084c90c4d1df639e877c9033315c1eb8d268efb1df401b802b1a320f9c62b477d9aa24d3469e85f9012625442978d33011e0e7c05786f309d21bfc2738939086a353c2c683e30d12351432d8bf317f6258c221845d0efa206400749399272108c68c493993d24d3469e85f912a214bc699808f073e42543e987fb0efe24e497e82e719d524e69a68d3d073e13a449c83fb179d27a61128cac92a313a42ab8555129b33148768d2690332064693473d85e61cf24a4c2eb19d524e622184e31032349c22e80551a8a0fc462b481989d243b466283dd00a6315a3f7d0370f831f4c84a4777806e02f43a687dd21291d962d185c88b3710ec3fb859a8e8f12242bf473da69e02bc0fb81ff09ce323c64481e31916128420e8abf1912323c9a78c8b0942139c2ddc0b513bd107625084e716ae0a9c649858d25d61fbc3c5907318f50ff62998035212d0efe25092fc834f4a1c8f383b482db085c0b688b4834b1cf403d4159827e13a43a38bf2827f13a426c40938126346c9be81591a9a04fc0498d1b269e34fc85f813f269e34fc0498d1b09d2139c5f684a1081a34d20acc41d012705645ef809282b314fc65740d996120c6457a4093827e4d3c69f809301ea03f464882eb19d9024e40c90950fa60ff41ec8d29027e13a49a78d3f0742139c0498bd112a22fb406b83c109c6036404a80970f81036627384e917da036410b8c3921ae1c645fc4093903242543e983d91a5204fc9a78d3f0126069406c83fd042e04fc2748153093a19fc6858483269e34fc61c84dd034e128421c84f107e2208c62c81590e65069e06c82170ff61f7c09f934f1a7e0e8461c84dd1a6a4dcc66d822901ae069c225850107920efc300805b0eed0efe09f84e9099218ac5fa41a7874211041df40939032036409f84e902a6127433f8d0b012632440b083f118b105b638c870f0b75024e09f934f1a7e13a45e780d90272206484a87d307fa0f646948217090630e426e81130126016402a816d0eca1ccc0d2c4a3034e3532049c11301b213a45e781391272206484a87d307fa085c09f8153093a19fc241934f1a7e0e8461c84dd09c606944a4816d0eca1ccc04980910f831f0469a49499a164d1c588481d80ba15641e343fd827e13a406c8153093a19fc685934f1a7e0e842738bf717de2f4c4ab844308820efc69490ed07be331c62c825f16350efe27383c1077e138c3bf808907fa)) (q (ReplayFast.packedGroup 6 0x3e42158c9281f3003462f865718f6089439e80f9192e194404987490a660e7c3bd87db0db2321401e90948db300342128c5e81f331ec0068c5f01261b64299803d0f5214cc3af826701f11dae27380a108151cf62c6858f19124dcc63f46d9884a321232bc4131911194627484e70bf217ec2eacc8b268a32022ddc21b204113b6114852d2565091617c8244883b13b456941c3a046108c635413d8c0a4bda006c00d0822070c09e8c7a8387070c09e800d26e6024c64d840f195a10742068ca2883b163c14a808d0a5a0e6c01b841d19664d3465490cd0fa61f743eb87fb0e9a211c17580bd0b7e327426692fc8b37477c86e441d87364dd497641c3996204f60068093027a10746499373038600d4299859b18b60eb43c487db076216ea2cdc53326e6070c01a859b202e1e243ed90950b77103468e459b84ce0974686935d1991107620e800d0126166c2068c848b3700d42998591a586425220ec00d027a10749b981c3006a024c299840f081a164483987890fb6425468c92ed05e6347a2c8c0350a66212442587db0f164bbc1d6826704ba42542ea44ed983a132c6104469899a117e2678bf688870e3c165441d801a4dcc09e8c7f26e6024c2068cdd038600d42998cd10f5200d429992ef04ce333c01a853325de0eb412e8c4526ba32d21ffc063010d070e14b829119b904f6208800d801a04f422183ff083a16ec2c6808f09da024c296859b20e61944006813d08860ffc2dd934d012632a4659846903863104210800d027a110c1ff85bb0b22328a0e1cc2b0de613a426e86ff09ce01bc1f88cab0d12300480c8bf317f62f5410d80d508be12ac0e14651801a2f0409e459b89ce1e243c2874b0b3517566268cfb26ba32ea2ddc4ed083a329c5e0934d1a5e024c29682ed1a7217e40498cff04ce197493a90168b37211c05e85bf0b2b06ec52d459181260ffc006813d088610742c6808f09da14b427383b1205e1f7435a874d017a06ec26d42478aae014c131824689db00d4015803719460f9c620441d883a34da1d6c533075913462999016883b023c1cf934d1a82024c20e82e3196233bc112803507fa03f43c084e3009a13449ad8c5a89a313a402a80531a5643b4664441d85e634349a68d410126355c29785f90cba32c493a83fc87ff110c006813d09da134421080931a3a0ffc6588291212a1f743c582ed083913b60068421027a003404984d10a5a0a5c2764505958a02d44f244eda69a024c2738ca31952078426d86b50db232cc84a84690bf24892268c421006a00dc6514443827a110c00644698c9e196c32e8cab01f63282221c4e72691107610186ff0472099c12e8269199e32e462582e700c60acc187824e87ff14cc2988ca287f7168c14543df8aae15541e3cc9921da32921e0c21d0e3a0e2c7e99116827b003409e8c8883871de4074413d8842321401b80930a6242542138c93011e1f5c42384e7038606ec26d86b5027a410a0e1cc85006e024c29890950fba1d3405e813d851e139c09d82cd06ca136a09dc363059903e61778c82801b02bc04984e903ee07fc26e873d001a323c6448c2903c6325c1cf808f0a5e17546428037212a1f4c3ee87d5204a40dc3a1874d0e56110c2418749078e100c28285910b2a03e464390ed07be31f461f80530b36098c27190dd00fa092409d86510cba195c3b5816e81f3325c6478c850a5e00dc84a87d3206e023c05781f703fe078c24183c7080616542c885050a060ffc3a487df073e10e409e80f9079201541f88c3e81f314bc01b90950fa60f0407c84e2827b323c05781f703fe078c2738abf0b76107207cc13d0a5e00dc84a87d9103e213461484e909ba139c64583a92136320407c81c30c66188a0e1c46d101a20243ba8835038613b426843c78e9214bc01b90950fb221343e987df073e30a427484dd09ce12842528c8b0752426c640822b0bf649c432886570efe16441fd883710161df4234846d00b60f1a3bec4e917b6132c55a474989d2155c2aa8c7d21da321a221cc97191e024c37986ff0885003e0078bfa8bab325c04986f30dfe0f8c221cc8d0d12196c0d2ca69001f30042658ac4801b1cf43be800d001e0f8c37986ff0d121be437984e717f630042648c0908461b72007c77d0e7a0034007934d07c613a427381a5141e352a0d2c0930df21bcc273865b1a76128421186dd0e92352207bc0f70cba196c68340f79a96198c687400f812634e407b800f0cba196c67f8d3101f7062487840f78de61bfc1f18688801f003c1f18d30801f4d3469784e907a24a7c690400d8efa1cf404987a3269a00341cd8531006e003c07b8d2f1a7217e484a87d301f61dfc1128ca681f713a42ab8555197e43b469040f7806e024c298839b269a13a426e808f0baa30cc6a18443110e03ec3e987dd0faa1f7c81290370e861d3439584030802166c25280f7034a348c8768cc10aae014c984824724b215fc2be86350ba604dc32b8938834b155402a8437034a0f222eac0370fde4baa221d34d0ba9003e3be873d0f460034049934d09fe003c6978d430b1a16642c885951a82335422185d587e2314a221c0370a6242543ea872b0fba1d0c3e987df269a30cc26e829d07b2348c02a83c9034a098c16382b3198106962bf807d0ca2195c95b924681f714c402780e125be03de1348ca8801f) (ReplayFast.packedGroup 6 0xf7c654418d9a02063462946578a6213a42b680f9269a195c6548d01007a099c3af92cb2576193c62981870939203601f83fe90031c5491a44ab8ada12ac32b80f90cfe13a498d85310e9303d41d9418d807e06341ff44ab89562004133826b0e912006650826907e2312a255c4ab00411e8e1598284895714c496484ab00621d261f88c40895714c41eb90950fba1f543a1872b0afe193c87883f102a64b3c6204437900210dc661856d0e9203e464c85330cae32e413387a3197612ac96348018ada1d2407c8c990de61bfc66582ed0d1632e4133877d8cba2c7a3a4c7490f4632ec29883b30efa332c01087a3197612ac29890950faa1cac21b8cc302a643c4327867f24f632e41338c988efb1e8c65d84ab0a6242543ec884d0efa33043a48437198617e41d9862302a624e23f7c4a126524baa3d1c43707c6330a3bec43719861df41f18cba8efb13a43a48437198614c4255934f21be332c2f991290766193c98d474989d2139c07a80f319824d1465b44ab807a326221bc77d197614c43a48cbf004213a4273843718c610a466290630fb221342558cc108ba12845f644ab89d2139c25544378efa32ec29880210ada1d2465f8c2d07ae13a426e84e7001a00cc84a87d30fb21f7c3fd884d086e3304255c3a921364d3c65b92ad199510de07a845d17de2fb45e783c9089612ac2548439086e016c2fe89dd17e2086c38c90aa8efb1df42128c628efb120c10181f703fe15b4057800d0226108466281e307ce0714621819102c6281a3a4c40f0e911426284844a8e9315b42098c63001a33149b98cb5081a32ec298803b212a104c3ee8c630e9a0714943829119311ae6112882d215221a2237c02d258911ae37984e90dfe43ec3be43c78846353a010c02100cb13a41e340218ada008407c8065269a2002032c3a1004215b4006873d00ca10942184065804215b4006873d01f201943f5802f09d2221c0e187dd0f160eb423590ed1a560a4c0ef910119a511ae147856d004203e4006873d008a33241498749196910c6274846e80431fbc406895100ca1fac01782690a661d7c3c087870f4a1fec42692a924fa219c3bd815302aa00843d1843110021ae42359301269e27a235cc4e9162d11ae895846a8863181416a844b249618ec937402185fe008435c89e90862188c49cc64f21e11fbe07a80f30fde200430b87a290cf32f403287eb04d200bc299875f0f121f6c84a83d3197520ee134853325520024966480d80ca1fac0b18269022607dc1018483032228620dfc20d038a06fc90b406580ca0f74652880d04ce0bbc3bd480d87ba32941f38a0f1a211fbe27484e701da03d422c88008ae31b5c15385c88547077c8f7406580ca14644f4843107ba0a8a218c4e909ce17e42fd880121361e8a151cca5044a32f44f4852f00ca145c28a83d70ada1fbc218800d01f21cf44b1876b100234841d0877f0b32163466982a31a5510c665289e90a5e00e4218877b0cba099c93a875e886332f403189e9194a1fbc3d28571049e14bc032851507ae0acc669883b1a220fac4a8929110ce1e2c406829105261cf42188d2a907700e4112839b0efe1664690876b0e7a0a4484a91a310591fbe29787d310be1fbc01c929112a20fac84a8d108fdf20ec3c0852f0fde1d7c01e8d110a5e0f5c1f589510cb615fa406c2250a5e20b411a87ef8ada03e465e826726ba1dea032c065194a20343d180650ada1fbc688893905ce03e23f7c80d0f461fbc3bd8267141f14cc9644939901a1e8c9b688010fde1dec01c82670a661d7c3c490c110960fac4a8484b81ea4b9a406c065197a018c10186ff059e2034187825490871e94115877f05ae161c999480d80ca32f4877917f194a203401c8533055632f4421873d0566334c148808d212e1e0481a87a504f2140c2b848438a6603cc65e8063007e0f9c68892dd010d203665e856d26ba03e23f7c06510951e8e274880c8d7313a49a543df84d21d7a1ebc55507be1ae42ab83d707c625421efc7ef0aaa155c1eb89510f4613e427483df13d219fc49c90ed10860b9465b49398fde13e43d185550aae0f5c4a883df13d219fc42182e519c922d600e825490874d444a8457185ee0bfc67280f305a90f7e3f7803b0ae20f7a41ac03b212a1f4c3d280f305aa48cc1d9457189f214042b847ef8aaa155c1eb89510f4613e4280856d01f20f7c32b803d13d215c689490950ae246921ebc5550aae210c4f483d70d7220d41ef43d7916a15542ab884313d2196c24186ff0ada1bcc34487a307ae03e41ef8a61030a2c7c13487ea87af22d42aa8557108627a432d84830dfe15b437986890f46153c0898a61040607dc0c8833107ae1fba45ac6ff090615b437988430d120562425ccbd00c64c2a41ac65b09f2140441a48498072047a421c2ef0f47155c2aa877b0ada0f7c13387a312a2198c37f86f30d222c7a41ac03d2251203667290ed196d20062748cc121da348a3fec2eb01f11fe6133875e8fdf43bc65e47eb89d2313c8768c428f47155c2aa877b07be099c3d1803d005e1ae41e983eb189d1e8e27c875f0f121f6c99c83e30d711df6345849c8ef713a467e90ed19711de613492b48e93077c823473d89d231b236cc25d04d2310a1efc4e907bd0a8e151881a8caf19fc07d41c3801a10ac0e1465180a6496a07cc00d18be)))) (q (q (q (ReplayFast.packedGroup 6 0x55609e805b00b215b40aa8113001a108463a41558ada016407c80f5084215b407c805900b604f463a8cad02aa05941778d0882ab00cc86183c6827b008402d80590ada055422e84c709d207dc0ff818d157a078c089800d027a12842068c6e831b1174274813d09962fba0aac4c700b601649a7809703ee07fc2b68c71001a044c0f183e70226080c0fb819118a6058c9b7413d89d2139c22e8bec80b7109402cc09700420e741eb856d027a14c402c800d01f2070c9a6805b02aa31cc6558d491a7633a4112803d0c0a06343bf87c0831b161c2c6876b1a61055602d856d00b203e49a6800d027a14c4010815518ca31c4630860501fa117401e92f082ab016c2b6805901f24d3404b8021038604f42988437073a0ef41eb83f708260554112803d212a1f4c3ea872b26ba0f7c1338d0119fe3384686858d255505561ce8c9d195232c4653822b08ba181407e858d0a1104fe22e927880b715b43fe805980b204fc09e8531012e016c8918ce880b704fc09e80970a624db43a48d3a80b304fc21b815500c601bc09e8097004214c401d90950fb220443ee87630fa61f7c089805b08ba01642498663031a0b949a7912319cd06fe1529212831b080c0fb81931a02021c00a818c80b304f401d80210a6242543ee8763027e11740918461090a04f404b80210a6200ec84a87d50e560f5c2bc8719027e05543e987df0226139c10881bf03d6016442c843901aa0bf426589de85fb13d417e8823102a12ba0dfc21100de044c26e81bf09ea208c41488150eaa03a417e81a109621b9439942fd840607dc273898113de064c1a08315111227320dfc4cb09ba139c9a789df186606fa02dc11300420f5c27484e707921244247800900b6016433086530cc6046c10882fd09962c8c2bb8c0c85fb080c27481f7111213d441388290f5e1d5417e80e912fe26fc4e58441866a064a1efc3d709d243741e2cb17090a2c6a0c6c4e909ce182c22c413f886e055427484e702a604fc3058459002a0ffa09fc15302aa04f404b80210a6200ec84a87d50e561f4c3fd87df206a10dc1eb813f1a7603d41ef818d078a0f24224844b0fda174400380590c0a32ac674880d18e6219c66b829104f209ec8fa82b087bf0f5c2bc857d06520bbc683418d812e04fc69d80f502a6055409e818d004214c401d90950fa610dc1ce8d4501ea30d40a9806f022607dc0ff84e7101a31cc0f181c5118e2acc55f8ac1131e035c2518719242906360aa813d012e0084298803b212a1f4c81b8437073a20346398cab081e109c1128d311a924c4c04786ea827f054c0aa813d004214c401d90950fba1e2c21b818d027e117469e8ca9101a31c421390731a8104fe0c68155027a0084298803b212a1f54395806f02be1f4c3ef83d70792016429883d709d204fc5f785790e3213d4414875501d227720c6c153086e0554031813d0a6200ec84a87d91022044c27481f703fe139c263813f031a12345f684cb157a078c0628086831b131c0a98113086e00840fb81ff090e1174406929518e1055604b8021077a201a09ec13d269e345209ec13d012e345c651815502ca0f7a0aac53301ea00e493e826707bd04f604b8d17004215b400680f918d6328c9a68d1508ba008421b83bd0ada0fdc4068d170de613a437f856d030a1a4467d866304ce2c9a04bc56d02aa0f8c04b8d1d03860f8c0aa80971a3a328c299934f1a2a063407a813d18d61b5c2208445807241543af444189ce06ec0e284db1a3104f60aa83e3012e10ac68e409782aa0f8c6518533044a4d3c68a818d086e00841ce83d7012e03d401c813d202e1e042208cd10c0231ac2098d1301321112300c15507c60f5c010839d086e06346518533012e11046688039269e345409e90170f0203d4112808d088b138c02a83f11899110601c934f1a2a04f480b8781044a4dcc689858d0efe18141748ce2827b03d4112828f052e0a4c6358cd1013e0acc40d82850b0e0d141a5813d19c5025e2998225269e3454617856d001a03e4635841307e2344c626802f012e0eb41498cd102db077c880409780aa16341ce83d709ba139c3c087890f0a1f7c3bf8741108e4c441e48601088a1104967872f17ee025c0b6486ba67a2b020c6c15507c606341efc2ef19f50636133826b19460fac620415582aa06341ef888707e221aa443c5310ada00c4443800d18c24aec3af48878062008429892e1258921ae298856d187a31040068033258d0f7e0aa826707be0634298856d18c2003401980f5212a1f743b1812109ce06ec4ea865682ab0bbc0aa465798c207146564155994215b40c68c69001a00cc29890950fba1e2c3e9903502aa10dc1348c4b00c6195c8398d0c90cf0a64159834b22fe145414346578a8e0a9c36b85c9044a14542d085a304a633fc66782ab052221a2256c5470957168c2b84155941e0634630802107ae14c42b6800d006642543ea872b0afe15f438987dd0e861f4c3fd87df07be03d4241861b09ba30ac1f88c4100aa4c4496783c925be17440aa815d08c6199c06a886b10e61dd441984ad0c0211321efc18d269e31c41ef82ef1a010f7e2b6800d006614c484a87dd0f160f7c1338ca887bf00cc3af8ca8831b0084298934f0956195c01d90950fba1e2c0c687f91951063601084ab0cae00ec29890950fba1e2c21b934f031a) (ReplayFast.packedGroup 6 0x14fc7f845638ac6094a91bc5630576094a91ac25d1b3148ce2ab922b84ba471a913c031210948967a382931e59481e2fd8624a3f31f4c81b8402a3ef36b412e8d96a3eb17e431251f185e206428f3cdbf1dea096c7a051df9e823f3c1318dbe889318ac22451d986ca0b128ead1d504c609a475851d59daa096c7994d5f9abe0a4c6ad4a37863628da7c7c2911f1d470e6b5932d1b25389e1498e26a35b1bc437e90d6a35339c40b08ef4a34b40740cb51a3807642128d0c61708ad45be14b916ea0d3185c8344d75807235d28c2c5390ebd45ee29b8198a2a336941498d84a17b3d8c1498eec8c5f18bc2a65021a17a40825a6cb4d144942a638c9360a0471c6c9a091729867067c8ea4b6f86422dba54dcb4d186628c2500ca0115354086810902288a704242294a01864e28020aac15521520c9c51d41c38342132c0e1512b8a7e4982894c71b0bd913be27791510bd5445e38c91a89a872ef46a18a48a223087438e84f71fa645a22f4c71b0bd143de315868aa1bb2fcc2438a60a1af18ac3464d4d8e3617a48ac917089b313646a68a5ca19b34fc80050c385223c6285fc3a507460fda85ed021042a083c50550ab8d36067c36247738d32068426684b08d8b1dcc3624a9b95360c645065041a41a41048da50a982aa2e32851c1f9040202b480e509b80ba0922847c3cb0a5141be3b18840955313245545069821e115a832c11305e925e68328979064e0c844dd506593a2261418c89c2a0ab4abc03e47318b1a1cc2824d1c504692806501831b140134362678d0ca0771c6c1c54c15807a00e474d4c11820a04ba532cc15182229945374c11891612246084a65890a2992817c7150e2e2f12295c02f0a55335e51e831b14992dde66b8b76a0430874108821714052f0e285902095632ac42658bc2a047292c1058aaaa04314342f05011813a026c1035009808e032a6aac5a70511354e05382069a6f407469b8028839b08440e64d4d890a29626a3c023025d350e2458bb89a7f19748024d398b4e0a1a69bc127031d19b6198866c883310649234d35861e0c340a682529207240c5ac4d318b3a172251ac22d04620c32334ca350cd134be2ad85849a5b1f343b891148a0f00bc28383ac9a53136c21a4d2587520e9423c4b4da5b22d32660c2310752185c2944903998228a236fc901120614a216ec2dd061d19b616e91908cd319b436f86689a470d5456c4d21835a078a4c5c2111315346e26a84c299ab11fc66a8478890307e424047738ee60722686d1d924bd30ae1938c2a9a1706b426b84c299ff1c5427b431382a20c4a363d1d90d8d33f688884f499ef0cdc3454ced842e084c4d34ce58e2a2cba66ec35519b70b7c17a47e38fc6324266bc32706322e4265ec4cf0781179e10b85e6817704dc1908cbd017533560a5845699a704dc8d342fb826e0bea667c4c3097a06c487347b18e2a085c3d84cc98e3213da277c71909dd1ec6919848b0f61331e2aa91c697e3121c5f84cc38c6a0c8433545e78e32179c27b4cc189162d7265fc02f267d05be8f8816e997b41240b84cbb8d6e20ca2fbc5f70efd32d601783ad00aa141a658c78f0ebd32be0a88310994f00f43af4c9ba1121e023a3c7470e6932462ac933096c32d845b14c8b881a10842614c89834247e48fb4c87a0ca100a640c34b05e90736267920d2102073263fd0dd23be418a63ec4c509b5305660f8a75090e305263bc06b04a930ee04e8c3a98df135436e4c5998b230121a9c1b706a531b61db854c98c701b41294c3980d630e262fcbbb18522ffa62cca5f09162ffa400c48b1001314631a81372155313e38a8217091613da43bc01110ed28ae516848514552d86245848916c12d8e5188b67090e2d8a61dc1d301951f8e3c887e30e6930e61808254985308746144c338636288a617c02d1b0d30b61a7828a985708542458c298e3a470c88c4c278cba402205fc023019502ee31a866a800702fc00180ba983b423c1d8485590da21522f3c82910ae179a60dc7db100d303e2aa8b0c981b17ec8424bfb8bf603cc16b4be18242002c05e4bdf81e6016a5eec01b05112f6e00e82de979f14c48f04b2789124b520b9c21702e52c8e10690bc961b0a545864ad38a6e40ba55ac039250129b629892ca94d708449244a69866248aa50ad26914290636265818c941f00d497749ef80721d7a2b8c5470ae127a62989130939b089499749cb8aae4cda4c0c037212925fe29b904292c7132c91b4951843643da49cc37b20d1231e14a87fc875b00bc1d6488984c64c22443c03d260521a626b922690cf083c8bd48658736433242cc22910d120b6112882c90370a6c40d48078a620ec23fec08d0ff3163c13c47f58a7642523f6c531007a1fe23cfc64b240d1dae2ad855d0e0d1bae2b0931885f718d417d443d89ea1fd421e444f8d52113a0f9c1f903e6078a227c1ad089e135c26046e58b1e1e7a330c20f043208544b946538e3a2222300c5b90e1a17b2284c0d50ba210f2257c60d0c61128e04f828a891f1bc437b86dc88931c7c34443df95be01dc4d942fd8ba24d8a172c33f032506360d0818c838708440e4418d8422072a0aac31b063229c209ec0b5012f03548c2915c80b717ec16a4059812e01649a7805b027a31cc69d84210ada00346a28865081a34c209ec059269e04f40aa84211a79)) (q (ReplayFast.packedGroup 6 0x16c66c829305224e2a02dcd51266614f414793731a664494983803900b631d414b808f1a9e168c1f58d1913021f4c3ee87d90f4a1e2c42682d70ebe189444286b5198a4e2412e809287d7168c01c930726e634cc1cf93330a7a089427484a90f02217c3af87a3198a43b4442921d1a4e0b5c00d87ab0dd61cbc0498055266a315c1f58d448f47097439bc3e5012512a69b98d33073e1e9427182d7110a331402e805310310b5e1a2834b05ae33aa02dcd51224a4c1c9b98d33073e4ccc29e828f013e016c39b8ceb10021e9442182d709520d143d18cc4900300e429e87810ebe30dc400881b198930de29e80390f021d7c3ad93070a2a200466282b322fe315c44782691a8a0fa4049480184ba096c04983ed18ad1cde04f803926e634cc1cf93330a7a0a3c112936d069634f414582850b0e0acc66284a90efe1d6c3c0905d0ebe06ec12d938c89530f5c2ac809307aa349a02dc09f015e35448928039260e4dcc699839f266614f41478225186e137468c805b19d64db41a58d3d07f60a2c1428d4f0b0e0ed415987d30fba1f6466287fb0efe1d8c3c5884d0aae112c226905d10921d7c312862302721224254880104b21c2c39b8bd280b744946a88039260e4ccc29e828f0df21bcc94d8d4f0dba0ed43e987dd0f4a1d8c3c5805b05ae1cec424875f063a0d140dd937f1a114a6e01c853d07f60d1494d82d6a24b35449c780932722168c647853d051e4e2435a842b18ea108c68c9125269a34f2892c981224a47d29c8cc8f1a9e0a5c0b68c74a71f323c147856d001a31d404f82a2a71b06fc62b538b98ea10ac6a753898a821722983c0f501e64c1a9c3c09304d2097462b81231aa24ccc8fe865b253a35141f58d18a66717ec2fc930799d64db469e411d8e2216e4999811c8d8f1c3c36351c58a6609a41d691c5260d326e64d9016a40b133c10892049fa749347e9903aa70b190423c5383871e3bd29c0c2f305de064a8b1c21122c522061749070836306d40d846c18d8222043e7838ca6fb150c31841b1836200a29bdc33f03294dd638f833f0d194dae0208c10a32706dc8c953698d521ab4294535b8c9e42ba6a3c0131a8d4d4627284df17a54d2e1598c62a693167c2d084bca68f00740975341a12a203c246533f84ce27ba847c3a3076e423a99ec7df24fd068e81a809504f6068c27153258b1a100a96dc02b00f548462ab80530fa64b6c81292108f3b08a43ce52778702190c38346478c8e11fa907c351241d47f629e9276a29f067c8a791b48c27184c30787068c13158412a46078c12181c38341cb841a02d40e5514b8bf603f402d93250895341e10691fc81b7036c8a54d059a0e3414103533983921db43e38386a66f18fc31e8528a6671b8c360525584324952998c21901aa1c6c2e89146a65f18cc244866aa65b086403b9255a4aa03a2995c5812655493638c924ca657160c35153298e3e1b7298cc6e70bdd0206320847e80ff0204000807ea617432c0f15309845a0afa981c21907194c0692a80e6a0a7414c08c52fd8fb64a92979c54725e6172297bc60b08a14bc62e892a8a447142c28a85c89913083405a8c88a317167c2e441e584ea1c6c2e981e5055e079c0f5922283cb1e8484187bb0f8a0d240f2917082470164049411d8e36462c1c440058246001408e52ef8a8214542cf86830b094bb61529358a5cf1c643878bcca5c3306461084cd15954b760169094a49314fc924517b8b6245ea817c713205d0b7632282dc85f70c8417d51cd80621fd2507c539141d19b6322866c995f192c6574c638ad2318a434c6ad10d11b9614a86e48d3f139434f480381ea200a86cc383239906ae09b81aaa17f42fc86c50a9a15233225b1cfcf1dea09747a04b6196c2099c1308ebc96c33c6c12c8f5094c30c8c1928a6094572d8c5b08a2aa5b30a5c7644ebf84c2099c75f4f499e92097477e52d59e863f5412e8ef6a1bb136486e8c00a59728a45ac848716a9388e7118297052a3b2a711ce23052638027c7cf271f1e397a964c55b0bc14b1e10a85e897e32fc45ff52c597722a9c2658bb6a57715dc600476982e21da41c3456380c6158a95bc53f2591449e29d9062816f0714090800b016d387e70f8e0f04ba398272ac53b0076449c31346b985221ae2713ce271ca93e1e7c38e40a56b0c945384af586362bd2959c713164d17a62f4903a97e32fc452f479d8b321e7442c51538e32454c2f652b194322c7c2458b1aa55f16342c78f669f0f3b2414a8dfe9b43368477d8f871b2536869578f8704b23682957cdc504b63d1a7c3c26504be3b0a720cefb1c820a447b84d5f9f0e357a92dc8751b51389e7138ed1052a38227c3c295052e360272acf871caa0a4478e5159a2b23d5c793825b1bb945668ac8d9304ba36828acc26924b517a68ac85e8a5534aa48b852ab870e4aa68ac9128a38302648e0529f9c1a096c70d529584ca096c7a4529184be3b12940c05d216149f66ae825d1ad149e670682631bf149d611d8232a4df092c1a152698a763ca292dcec304c63c9a75cc05300aa3ae292bc03118191e66426879880f300bc03c823b212d492e299900ea46b3b046cf8d911afe09846c24d9fa46a099c12c8d9ea46b48d46e14ec1a49609ac12f82651d81492e7a28eb504c63be27a2c26904b63d12924c5370a623c9a923c5330a72) (ReplayFast.packedGroup 6 0x480c0f881f9270106b61b7851912ba06b44aa896709921a644b083a32276227a1d1c3a3074e16c42dc8435019223f242ec90d129d203e0fc81928f9f203c1d7451992c214644ae84c709060e8c1d283f700de227c10d911b10521d5491b80e88a3315b446d891310ba1f3c28c871b2606228a28cc8db090624ac48e88a307e61462489c913123624ac2f7891d8e1a0d944b7491b8e3617ba489c5d1127d236e2b684c7113e0bf449d48b791b622dc692895c921b257424388b6921706849314905a3a64c0a47fcefd1ee60a4472148f58d321c44361427b811e0a442cc827a91e714fc4c048e9854e4e2246dc3a507524a6a469d21f24a5233e0ff8706877f00f429f83be918b0a5c71d43bfa2820efa460c53f194d22ee321830c91734a2492648ad844a00d404791bc9123089429c858d248a425a431c1611d35214e2ac8c9a8fe741b4463478d8a6e0ec23b7c53f202d1cc63c690948dbf307403e45fd8dea1bb434645238e3e435a28fc38f23cd14661d283a307ee15b400c892b1226174c06988e90bde216c42887572106475c49c88b91f2e246a288c719249a17449b044d589424a62258c559213504f61c282cc81cf086c07340978436486427a40278e2603542e88577228d006649583651256025c00c84c7027a231446988cf0ba2009c16088ba804f1c343008853109e0d5401388c0827b0d8c49540979256006409e82c1113e025c48684c70a46144428f85190dbe236c47a80d5041a0e8c1d2920d10521d540748077115a241417e857723f6126c4854097913e02d410684c7074e0ea404b894101aa039c3a8876d039645740d08921232625a204bc89f016a083426383550962251c04b8922896302d4106870d0b724624431891c827b24ac00c92a302790e6693c8269253d04f644f86b5098e0d6c09e84d5073224144b48941016a47443b7818c8733137c10683990e32459488d889111ea23fc47988db104603542e882fd03421a841bb883322a615cc2b787f3096217f4398413d841a148c288851f0a321b7c49f813d123d4a8e160892a804f16e492f401992560d8c495802700324a8c16080caa60f02d490d52a386ca4a8c288851f0582172296bc5d1222d4a8e1d183a70869218e06a85d123fd1fce8bc87f310c54a6e0a3847aa51320a43aa91d0835b06b4901523781aa24ea692c48b090e34944b28641129d349624184871a4a253a0a6c3370c860e04187830d0406053491b87069a43087c69052818cf21c92172c14709320b92934c62d0d1d499619a8af0a4c708442658cfca2fb133c108917c8b3f16742cf8706a49318b42a6414b82964982305c60b08ad491e37e86f10d213c1e92392491e0e14b47824f379e36197478f4c27984e401a647c723191d3cc679b865b1e614986320847ca4433be432d8efc933b267c18d899c94933424524415782ae03bc42444fb806e023405c87450e9a40d43ee827909f64252897c03b225d487610884cb09e947a608085851f9d33fe10d8cfea393051463b512da25a0012189c64b0625166e2cd8806a29b12dc834512582d24b3a83bc05320ed438e81a878120e541de12f92a2a067438c2bf4f7b81da116c22c4e498c26115a711c60b102f12dc22b42fb826e4b5c17d44b18422132c8568817096132d61348cb49aa70a4494e4b0d81da115a535c0370a6e164231cc61105bd18de3dc84cf0d36067c8da926524be40cc53586370c722c326a8c5f901ea4a226a7c2b904a50d361a682de83cf2ddc53a40eb85664c7440d40e581ca079c0754d458e261f243e5886d10ae4c643354d3d86f204dc3ba4d3381aa498a693c0d5229a142268cd173033e4882684ca5f1a120d845144d0992fa0d8c503836514c6465c52e4ceb84be098c3354bdda44642ba128c251049e14545ee4cd9850a028c6a94cc5a33e03a2197c32f195d32b6315868e991f0cdc321869098eb174c62bc71926c2493261bc719239249325a6d069245d08d629982348dcb1b945a64a9b8a7e14cc7dd494d8a6249a2286c5150a1a16124a4c51b0a26161240cc22f261120067118f7b1e0e0a4472447ab87060df416147a38a721ca450746e5870a2a6a30ac2150432260a254c62b26e90fae2c785be878f08a404684e285af089c940405b995a016c68c842505ad016e1e38c570a7e016c1f543c78a7e00f402d83f3270e185216bc05b18ea00d416b8c57078e0fcc9c343c785ae315c1e383e71a310f1e63a803500b614fc30a42d798ea00d402d82d71aa214f41e38d330952405c3c487db081a425468c44a9806a016c9c384a907ca3462312d1e9076112a612d8269006a016c9b98cd90a7a10446a786e525fd0f1e16b8d510a7a31d401a805b078e4e1c1f28d1907d70ec43ee878b25fd0f1e047839f07d600d402d8225202e12a43c08d1909c64c1c1e342d787d60b5a254c05b22550fae274805300aa253216bcc7507d634cc9b98cd9011a0b5c68c934f1a7a0e84254930701fa252464743eb98ea0e7c04782d71a3212a498383ea895300d402d82250e5e1e241d6873687d731d41e3c3e500190b5e01a805b0a7e49849c3825b04ca0faa02dc2d71a324adc1e38c5700b6096c132812307d73314684856120ed0f1e1e383dd1a4d0f1e02d83f30246024c12e82d71a320a3c95287d3204a421c64842d7884a31d414b83c680b7))) (q (q (ReplayFast.packedGroup 6 0x39aa00bc01f051e03341558025045e005c1618355071e0d8c28d80cb058a08fc44b8915117a09d405a8dfb04b23882162c28f004a005c06682ab05860d8c065838f06aa08b411782c50a42230c7588df904ea1442162c22d045e0b14116822f10fe0a4c14b8e10858b37e41628ec289cb37e4162c2951d61007e14780cd05560b1400f8017010e0d8c1c7835511be0a3c46d8521051e0334012822d045e005c06584e512ba233c13a825f1d61237e14788db0a420334155801f002e0b0c043838f045a08bc6d0829311be096c132922491bf08b41178da504b2365a290c0cd055614848ec88e890ff08bc43f822d045e3cd41488e1c91bb47548fb8d8091b70a3c06682ab11b60e3c1614769842a1da246dc22d003e005c043923491a3098476a48cf845e3e1a466c037075d230e116822f1186099c12c8e1b05223cca461c22d045e22cc14888bf9e5a09747b748b39c2a097471f48b183fa233a44dc21111350536391814c915f097c90848ab843a3f4a44ac8951b3d1dbe01e876e869b042c1a648a98d4e346a453c53b1301229629f894c8e3b14cc99f4615843a1852270c71d25cd0a7e04f829e81bf006415580cd01bd015e270805691430de462840b7806602da44ec21119f9226e3878d0c835708ac0d54899870a2802283c2690a0d179e2e885e6912b09947a24893852636a23a9c2ab059515be10890ac8aa716cc3bf451f806e4a1a28dc231045a4992288c8bf016a2262272c89911e222bc03b895c827b421c066c0cd027a24bc1b280cd027a24bc487893d11420354160890112d617444b691ff06c6233209ec4e5051e04f2272c375019a24f427288a101aa08644b5871b22e21f343e287cb0eae1fdc42b856f11cd0336471851b019a08c400f822d002e147c2a980870a2248d418a8c2911362494458821b00ee416c3a9876702e204dc09c8917062624b2288c0cd0a36147c2884553819a146c28f85530a2315b488880cd1136249428889328aa7146c24d80cd0a36147c1168893246a0c54614889b043624944998719249a17442a98829123a457a449c0cd0a36147c116806f07e22d84614889b124a086c2a987191265147e00f822d002e147c04383f107e60d043cecb6116c5147e116879d07de147c6ce8d8d071e09648f3451f845a147c9c1881984be3af228fc22d04ca147a28dc9490a360334118822d1032237c4758c2918560c5418d88ab15e2237240cc51b019a08b440c9235062a30a444d8925126e1c5467f882910ae455449948798aee17ba40cc51b019a08b403783f116c230a444d8925126e086c81785528a370334116851b1292238c3ce83f116c24e0c1c78f4104ba47a23cec22d11b508de189849c819b0334494823712bd180e1b285c8846f08dc48782c111f108de47182370906144c290822d045e0a3c1b285c9071e180c05780b5103216e43ce481986c62342301c28f103225148e887551052446c26386029033465c2dc872d06c6230a301c5130a42243c2e4801f004a08b41178017128a03548e885cd0e9e15b42bb87f1246a25c48bc8393010e0f9c92383f9057e10d410080cb03be064a2e6c7190ba245148e84237819a226c4528237112a224c2898521045a08bc2e68603115217242dc838f0f3b368472083f31f1e09841338ec28c0703341b2889a8b9b033444d8237004a005c1b180ca846f0b0448740cd92be243c8b487cb10ae1c742418237019a206437e85cb0de217bc2b685cd01aa23842bb8955128517362b686f10dfa120c449857712aa229a11bc95f070a0b3444e828f22d21f2c42b87cd0fee1d5c3e4886d0f8a46ac38e821d06ea137c289822d0a3608bc8c780e911c621e42b788b30c0616144a191d5064a15dc0d685eb0dce17344638665206a211411b460380de45a43e588570e3a120c487822d045e180c2e582bf03ea080419f81968c0717bc116856d067e3b022b7c0e9046208b411785d10a1248f48bc91770bde0e742b6852d0ade098c8ea8eb30f3a17fc301883292cb1c44981496181aa49524accf471fb2097477d49539e8209747e748c992b22324265895292bb08bc42e4955a6aa1a224a7c7131a0d0e661cc927d1ab5251e70a8dff04b635824a0c21925e121fe12c8e4090f30c8c9964467833e0ddc10684e50d361c3492f887f10f21fdc0f7883308ce142249fc5d1225124ee10e92a891eb133447a4939842601dc0b5492b8bba0afa491c9ab134a12144d34921843a247e2e881ac923b098c1348ebc8cf30acc16246718ce219e4383491b8aae14cc12e857e922300ec488491984ba2ad2489c03b01ea24465ec909485af156416b490d8422083c10689ce91fb19841c341ad8e364d9200cc95d003206b2472cef51fa20a4c7b548db871e48d20d6c1ad12550a7e14f920e919745446e241ad835a444245bc28f058d228e38f90f680330e1400c889f86c20b1a2a9c0d50aa521766af91c28dbf1c8c164451980621b7a1d4c53113d2155487043a7843630da1d2c2911c750e8e10d91088393067c08981c8835b120c45b895d129e12144b281ad11960e8c26583a50422259c38788e512c246ac90e889f003241ac48843a5929e217428c8483074a0ea4472833f0a460d94321892b12320c5c7e5845d1f850e8e1d1885d0a32120c1d383a912aa12f419f85fc8747217428c848312aa) (ReplayFast.packedGroup 6 0x81601791c683ff07dc1018c510226063c6258ca1040a13a40ff84e70e6e214468283e319f611ac1fa8d0f21e2193c4e5446b8226024c4a6846a8e6f00bc102820303ee07fc6348cfb0e6e1cfc08190510f061de404983e91a0a1dec68080f5023d1dee37984e90dfe4d3c4b44737805e2ad43bd92cf04d21cda634c53f0e9234049a7936d1a1e30dc6704c519942312c102820303ee07fc6418c511a0a31a46378cfa8ca300bc12d86508477024c091823b0ef131a60ac805b07d210bc0068c6898df4adc1348b6c98a3056402d82030de613a40fb86ff0906065c86e8bc10d1930de29d912296af0fbc34649cba34617cc2fc84511a0125360fb8203031e01641eb934f09d200ec298894d1896272c1308b570939253629881f70406063c1eb856d09d2098c4a68c37093a193c2cd4c37840a080c0fb81ff08c634124e5c03b1896314c62a89cb20de212a618c5f909d930760ac842700b52fb6626908518b92f6627484e7188e4d146294b9f87c6328a5b6c3ef01252d8e14b912a847708ec55a4b578c9e478255fc1590842016a4a6c093090625341eb820309d207dc07c819111d613648194ab5805e014c12d807c80cb32a422e8064834f0a540d3499182b2016c14982911aae10cc63c495582b22f0402d49138d2609523f7d0370ff61fba480c321063e4b3a464c29307d51f460b2803b260a1f421b4c37106d20b32457c3d7263d1f0e0e2912e8e0b0acc14d82c68e0314548bf46f9807644b22bac03b024242ec1d744dd88ba1cd225ac53d240d0c462fc85fb062232a221cc4e909ce33bc9a28d4086234db464e41e5933226442648992834b417c01d930482b305640f283f106221be20acc1e50622048c0498701034a056421c8663096a0974650443983ca0c440ac81230406024c10281f703fe341413084b482b31c1438081a503ca0c44091809309ba4d3c26384e9096a09742ba8cab194632a486e8159030a03e448992ed08711c060f283110de61bfc3488123047a1c04102838f0f2b0b341658299057d1c1618881e50df3048c04985ed09690c4618884b4834b1e540d24337864a4b4a188c3f30df208f40f2833704061bfc45783110c560bcc1b287c321f621f462546f987e61be462181e50a86443c0f2862b066d1be60f283370c5622bc0f284e70f2a232438286f904061bcc0fb86ff0f860bac187895512020954008801b003a0fbc46d812e92ab32e41328c988f870794102820309d207dc0ff90fb07ea1f0c86e8c8d02c23412457c2ef03c913760f28205040607dc0ff83e309ba0f9c0c887c3096a24ec4578c55191a05841778d049277024c2f68122915f13a486e867d10a2320c0b48c3e90a3058c0b28c4a8f871e549b744b58f2a139c25a46a189d20f161e28b1e8caf2b0455e8485158917b611e86d904c6310226ec2f303c912d65418b1b09962c62252c2f3190911a6049812308c722bc40341e58de61be426383370dba10440f244398cae31ea19bc79508d24de20f2c5b10f2a139c234937903ca10e45608ab3157e2b0c25284a70ba224ec962835b153e0ddc55985d115821c642748abd0406137437f85ed226a2144319863b0f722b1454b8347066e47aa21cc79508d24de42d884e909ba139c23184cb04222fb45e88bf90e32174495492c506b62e7c1bb819f096a10e4904882b03de118427b44b589ce2f4425a885b0fee14244ef44b589ce2f442e887190bd9118e2d8879508d24de45ff8bd30ba20d948c68bb883cb1e5423493790b8e16c4380820509d213742738c31156a2d641b2835f15822f4c5fb8bef17fe2ee45d081a10ba245cc107871b0d4234646a687cd0f8a079413987c310662db425a846312a911a63ca84e708d24cec560446989ce11a255ac5b109ce2ad42658bd117f229544ef4ab58b621e545618ab3131e29562e8871923964582500c0d50ba216e485049a5807248aa1fac20303ee19ec87883f5031d1e561b1879512e30a3c166496f810600a24b6c5f30bf217ec86f8ce692d700f484249698d1a43723cac4e70f2a0dac5ab47958f2a0dbc1b58b5e92cf1214604479589920dac5ac40db8f2a47cc06d495f840607dc33d867d03252576089800c92ab0afc11e8020929b014c02a8020928b17e42fd8d1526da338a440c2ef1101250e73182911f25170e2e085c311c124f61b58928926f00fc8ed49338c5a18a428d47ff8ffe295c2428a548fff121c3ff492f81ea112a496c0b5236d24a61b182c2924b1a9c63747458e8a4a1a48ecec7052a3ba248bc2951e55245638c85ee85cb034c47c413d85ca04f20e5c76d0395235e00b88d6921f160c2c0851a8b5b133464442898352078a055c0ab0b5a0a22480c23d21d6158409148f9843644ca000c0010012047a226c0f5089923c637e86f10d1523ae01692fa91cf40f4648401980324da20d8c019036106a600c81a891c7006499548e180324cda46fc0192335236e00c91a4919f006485148c3803234da45ec019247d04a600c8128912f00647e445df8032177a43fc01923b921ee00c887a8d470064852452980321a8a0a4c0190291148600c901c829f00640a74029803200a228dc0190a511446696838889331d2c3c49072802f005c172c0cd04eb0aac13a42c58c820b9424c82f30d19005e00b88f884eb0d84165423f8aee351200fce9304ba)) (q (ReplayFast.packedGroup 6 0x10a463940f981f614c44f487dd0fb21d8c42680f880b3000c010806507e6024c61a80fb00de13a4273843f269e4d349b68d4b191a33a401d89e900b217ec3e987dd0fb2468c3d28763109a197402b8bdf0e7648b409b820b181610640b840f981f600ec0ac805b09ce41742ca91f480b303ec9a7936d1a9630dc674402182062104010805908ba062407c800d26bd062607d802100b21174101809313d21f6442681ff062232cc32d8188862303ec4f487dd0f164a743f6907303ee0a3c1488437062211ac687431181f600844f487d9109a016422e815900b64ab421384388407024c9a7812303ee32a20ffcc71269e4db463c92ad18c90086081800307ba024c0108ca503ef03ec07bc25d256d016627481f721ba054c07d83bd09060eac00183f301260f5c29890630fa61f743ec87df0ec6204439a83c90922016421b800101ee196c5498c9683ef120c5d681f70906000c37984e90dfe29645f7821703fe0fcc34441ff89d22fbc0ac861b0c562fd4927870f0d3244e20fbc15900b6080c0fb86ff09ce12a419f84db0256064a07dcabf01f607fa171d073006a4a1207dc0fb0906347c4a2800300de056437984e90dfe040c04986890a5e196c3118c0117aa21843959019115e08ee06a88f883ff019468b40fb957e03ec252410387e6000a07dcabf00ca345c9a78d15000613a408980fb07c2344422e81030cfa257c67d816514b1040e55f80651a2e13a410181f72702437207dcabf1a2e024c09180fb0d42097465140fb957e024c1eb81230c9e2694651406587e2000e07d8003157e3132001c0fb020631540018315040607dc0cb86f309d21bfc4b48065007a03ec00181ff04b21fac0818c55269e314c92087d30fba1fec3b1813f1096311c1758c3e83ff03ec0328abf256e3132081c0fb02060f5404980fb0622313411d806503fe317429e82e300060fd412c8c430ac242bc2c88c5a87eb03ec1888c4d256e01921eac23b01f607fc62e806500060f5c32e8267238d0c4617180fb00060c540ac805b085e43c461e83e912ba43ea11dc0fb00ca056402d803d006a31342178c3c83ff03ec0ff811307de08ea171c15900b60b8c5e081fe85c7193c07d8003062a1bcc37f8c5d0d160fa462682e3269a4db461f896d23450b8e07d8c5d18a617e42ea423b801a040e4208c3c81f7000c0328265256e03ec017815900b6139c55f8d1f0a7a1d7c3c4874b0852109c2078c6b1a3a344c14b86db011e165405e40fb8006019413280fb157e040c95b8d168207056402d84290006040c55f811307de11a40068c6a8207056402d8421020507fe0fb820300060c540c7806507ea43c4049812301f2193c1eb89a48207000c0328265256e03ec0328003062a345c64283f502c208ea07dc95509060194001816904760c5410181f7032e056402d934f04ca00bc27486ff09ce437429184db256e03ec21783d5085a0dac965810320ee449439e82971a55040e001806504ca00bc39f810320a21e0c8c28c931096350207dcd1501f6321439f9051109503ee83b9125086101960ac805b00ca31ec5e080fb1956000c18a820303ee065c37984e90dfe25a2032cc41005a03ec655800302d20c5410181f7032e13a43bd8ca910961d74081907700ca296207dcc41000607fc07d816107c6193c65185ed012619ec65981898622468a07dc1ff0c9e310463d80fb012619ec1f48cb30312328a0ffcb6d00060c5410184e903ee03ec0c7849c81f73104001826b07ae15b40ac805b02260034630842f1946166c234865d1965000e1718003173e000c62082e303fe03ec327867f19660626188922681f7000c17181ff16da03ec63d83ab09d24c6c2f6400385c61b6463786d9005e0b8c0ff800310a2024c07c83d704d2062439b90f090a31a1c1f480fb1909000e42082e303fe1b6460e815900b6000c2108c6a8007056402d800308423472001c02f09d241cc14b878921821d2c42881bb000602f4005811902a601dc24e864f0d0e024c1eb91c690a3056402d842102b2016c2738a5b0db741cc3c288470a7223248ba8cd10b1a4dcc68946d985c61b641f18c4c8db3210461e81ff02b2016c47987dd0f1641cc46092ff18b60a3c1488c450b460e3c36d88e9012619e436c484182b210a402d47378c9e471a2f6cca30a621d24654934f26da32cc61b8c9c85c70b8c62a8cab005e056402d85ed0a7e10a4213909518e64b0c6a4465184d24ada2f6c15900b6108468b44d98f061cac97242e383fe0b8c26c8c5d0ca23104327867d0126048c49d83d71236471c420803d0f1617b46264651840613a40fb91f121b9136610186f309d207dc37f861b05da064486e84d90d1219442fd85f917b1194630d83e50ba917b6620815900b610bc2168c3d20e6316a2eacc41189a00f45f642e383fe0b8c10184e903ee4374176819085e3143c2c242e38de61bfc19982f10c36214434484fd0be60c442fd85f90b020b8c2ea81630ca217b41708ce68bdb13a4273936d08b222d465b45d589d2139c2ea42e3a69a0b8c67342f18de61bfc2f6894d05e21cdc34445ed867e058c2f6867d0e6f32cc1f287368bdb1bcc37f80930d1201642f68a18929b03e433e8c9690a30cf432786f30dfe186c34483e5244e328c017897123f91cde68f92b7253a096c1478ccb132211ae1c7867919bd) (ReplayFast.packedGroup 6 0x1eb6108904a80af1eb402b446781aa119a686c3232671241610689048c4b00c431248ad873e22b217dc37905f5068e11481a29a0f1c4c8aa47a3852e1e8a682c21f261510662ce8418917b28d445e4cfb8652274243fc013211504a609e809f208e04a443f4337866e2dc418f8bbc869b0d3417a4c7198e233ea616cc2d045a0c2a3e0c4e30f8134061938a7e99fb145400d825298e331c41918329178d33ee5858b2b064e286a46fca3511bd24de77a912b1f6d05560aa893699ef0c645c14af5963e2bd4584410b821603e206cc0d9143133be1918317147121460938192886310c442844a582121292674c4cf16d5288e191831714452d565ae8b5516b1339e09681270051338e84e8db699c33bd47e782691b7d2b6e56d8a1106322b5a66fc26504b236720c4d26d03112d562428b5491230e7c4484cd9836212fa37dc1fd0df5335e9218a82829307e4056814899a306d40d986b2999737047ea82691ded32f6387913c8ed304dc3b44cb994362c2c18c8af681ff03fc0974cb7885e18c2659ce2f05223d72655cf6f1c7e0a4477c4ca98076378a1d2cf6b074a3bd2653cf8321863942652cf3b1dda09747dd4ca384c2099c75b4ca184b23d62459c8b31bfd32767b18e3505223bb264cc1390ed1325e797825d1ef1324e579831b160d32361e28e26896309742584c8985260a5c7154c878a16145c3184c47988e236a642c32906462aba641c6cb0c6131ee290802901fe064a272cc5510ba099412f84e51b4131e63cf90dc85af0e7416b4c739bae099478e4c5d92d2317445a4c71a56a292a637cd611b0a0a5c6e24c6b852e3ef2634c2971e35319613582651f1e318670682951da9317614b859098b73c6c1358d8c98ab390462a829525b131566ff82931c4123167e888c51de9314e109899298a3082c8554c4d9a8e0a8a616c645061d272e322919092d3272c4b440a7814e30b243fc87f007e0652430c52709891abe4308bdc8d571abc355890e9897150461a486190c242ba623c04503293116389866a98871c543858c20988314ec29f917b1e552b2609688c28957168c3b284ab11c21b4c34642d985b20dca20ec41d099e13245644c278dfa1bc434649458dea309a234c94508d130fe32e8f789553133c5544c3d8dae151c61ac4a90b910d462d58350984f16bc32243538d620d4a1acc09f06b20a1260ec03f187613a22b5c56b0a350d461a88286981710c48734bed9ca6197472b4be18e460fd2309c7230c251b56391911c8d9f1b3c36a48a38c860ccc4514bd98e3e0fd25e0c18904a92eb6108820d134d2e7e18180fa8603088c1a1830101f12dfe80d888121d92dde02a855521612db638585ac962f29245da848717712afe4c789c913c232f44f3493796ea24dc5e34a9393be13244f34a69842e25ea52cce510cc6396245ac8b51af605946eb4a1596ca309a4e5cdef1ab205946b249a59c9619747234991886225b608490e68dab1b5407d49699bde35824afce3b0cb638fa4aecc011812133c56246458c92191428d434f855603341c18281069e148407c44c38362130a2d4c5a901f5255649982f4929b168c28d4945869e03e249dc6cd0da603ea49bc321149524be0fa82010db6063a479c2f9229523ae0bc818301f123a604e80ca9193048c2e448b582d2058475348b1a4da0c4418384a90a351a2e37a86ed0d15193624d864c89f300c402984f88e73058c96e89110fba00243a188ea89f301ec96f873909f24222091c8e1024522be0c5817b086d225e0c5817b01f11b76706865d1c1d102620480ac8a531c7c29486dc88170064205487f827a032c43dc52121210dfe1bf835f06a21c941ea48618d9a0f52428c0190979210601990c10e962f820f3cb7719ae079a3f7cbb106322dfa37dc6fb09851fb62438cbc8fd7023c833477b8a7a27ba3b5c5390a7a3aba3aec811091902a62c68c86814b02a405283d68e0f1c1c3ae8e4d05223dfa3aec293052e3892205c5a908151cfe25d88b08e7b03d40e280330fde1d6c09042e3811e0b8a203c1b1080e02b239dc7230d191cde6ff8ef7038a39aa383ce031e1e0a5476646ff9da6382c14a8f22835f06cc0d780288de707d48ce43818702051407c46db824e04b406f46d981be0afa351c2b301551a86035806701f11a0e2fc892e8cff01541358161005a01f233ec06100be075a33dc53f224519c639d90bb0fe918e605380f88c27190c67b46118d364812303c2210c86126c53445ed8a8221ec8c545d58c821254348459f87ba0fc423f45918b22166e2cd816902c639aa2cdcd8502ca35ba2c8d1a91b19000e00191da89d3000c49b44e7800619c2254c0030b3d12960018e4888d7000c822446980063362229c0030c7110e60018452886f000c80844318006184a217c0030c0d106600192ee87eb000c93b43d7800641821eac0030ed50c460018610840f000c44b410980060422101c00310fd07fe00190d883ef000c85a41d78006075a0c4c00321d505c60018a1482b3000c341412380061a8a081c003209903fe00180fe81f7000c38340f98006081a078c21f03e6064a049ca191636121c58b406591c21a3202dc03f010d016677182f91d79008601a80331cd5003607881bd0241000e010800300ca0fcc04980591a76003402d812303ee32aa02dc0f91a9500360ac805b001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206465588ff08b61f6432d875c8093012486e8abf06de3042310ca6f0b7229ca1e5ca5d0796047404988a918b2300c2dc862106523002310c6211b8922f621985910abe0a4c64090d2916b308c2448c1291530d94166455f8866164414b829312d2128c86943cb823a0bc45ee90af0aba157c20890dd079633540fc88a88c4f1eac69d411d823a2972288cfd91b8a09a477d411d823a1a3c31586270a22190434486908c4f047434780930c4e0bcc21946278d1e0bcc2c886270b221a3c31592690d8b1d948698291085625a2313c16902ca17a61338d78886722d491c421585e61a3a0b3cd47025e007445e8254823b297421980930f56160c2c0816706460c742f48215023a189c45a8881171e16e45c5462785d641c462f8b8f18ee2e2a08ec6410bfa309c346811d0e462f145ba85b920e20b9c45a4215863a0c8c28888b505e617f461382148bd3462c6988103042a190434687231771085658b872307ea2e0a0b3c433042a059c91c85ad980616e45ff416785e608542198167247216b4288cbf1091b16e46014167842a10cc1f2851108b62ffc3278c03091a16e440887d902cd14463278bf116e216e46e28fdd1f7a0b9c91385fb1f3108562c184330f56462c6988103042910ce2888a5c842b14449c485a10b06085421985ad17e110ce21985ad8c821a2434644339a32462c166836316e2346c4f080b50b5a25a45fb8433199d08562888bff271234642d8856d042a1904346872317a62ee42e892c6842b044c2d085b121d228e45b8821510d24d248c98d1b098e31445d0421596e228e45fb8699042a0d8c68d820b12c606843624215962e08542f445118126148c3218511063a2e0a288c5230c822fc437a862b0ada024c3139329098e0dbc1af836520422c5c38d903b0f921e4c288811302c648e413882971a3630cc5d045119a3614445d046278a4618f404980170b82243a310c07713c117a62f485d117a513f631384fd0c41206664e912711fd059e6e28fdd239a3ef208ecbc917c22e3a049d2b1023a059c34780930c821a44391888101b1059e58e81671272148a0b3c56d02ce04741ed89a3143205a4049879f1642086c8cb881910b61d5c82d8a8106c62bca0b3c11d02ce1a3c04986410d221c8c4408cb882cf15b408e8a1b02d2059c5948b1313464cc44b08e25161525865948b1320b61d6440c45ad8b721c342d6411d9c561a3c30d862b01262c7432086910e46047459089611611047658e8a1b165a2c2c10a811d207538ae2b689a31c562c744d180930c82148c5888b2126ce465c5848363150538ae2b68b291626174406a936716160d8c54391ff1c4b0d945964e118eca02b2701ca2d00ee26d24afc95f1c8537be1328dd49bd719747f446af86fa1aba034c0691b530afc1634d55813e337e15b8d5491270994449444999be11226cfc68d1a9b19049654c99a52a3bf2632cc6510b931de2dc8da08d571aac0814c5fa03631dc0404befa2321f2c42b881893db13344f64b818e6a3ad255fd059203611e423d856718ed23f677a88fd1fa1258688c811da35e047249cc641012523f614b82931c760a7c7b548198b7217aa3f6c5d3222d1a2639182cc8b53370435f8dc4889320646c6438b843a17446a64389a0760e2c8178c1e84770b3411d83f107ba0d0c3cf90dd062a01bc1b685a884770fc41c4864107ba11fc098831505de0fc41f9844900de1a24384836b0fda08ec55f88fd177e133c55348fd80de23f43e487cd0ece1d5c4b080e51622294c55981c512712afe4f384cf131d08ee32989c9177608ec5d547ed97a627844b08bb887130db41c445a98b52317c38687ed17de29723f6cc290fda2ed409c8a488fdb469c4bd86bd148d1da63ab905a8b53298c5df8c9917e90e26199831500de0dac3f68bf1162e1c6c1c487cd10561da42d48b81241a25844f347ed80de1da462f8abf0fda28e46cf8bb919a629225c0c5a91702346a6cfc8ab12c22f4a634ce5318d2401a6afce471e0a0a5c7f84d198a3a3462420cfe9253a3c6a2b5c1c5108109fe2ef82bf04fe19142b54d59854e0b326abc4950f3d352e24a80809a931454877892a9a8b15042c088c8970348345eb45e997e217a458b4799a55a1e644634b71980642345fa4a398e321c3460147ed970228e45c38b710fda2e0a3b4ca971a362a9c3b48a069a83349484b4bef97de32645dc41dda6862fd20eac1dd03aa03e269dc50d0a821abc36985c8928b076c0e980f882171bf44a24107820e042a5c9c31d17251cfe2a384a90d921722252c73f094916a65f889e117a61c6c4b045a58b4a16a2365c6cb1a3d34de1fa8bc09a4b00f46924d2d86be1c9256dc329063a2e1245ec6431179288e5118ada8c9319248bf4d2ba0e245349174b3585e24df2511ca23166a0c7451242d985b20bd2654c0371951349601a80391bd5347e37a86ed0d110b5e2c782d685e3145c1784af3942e2bcc18c8b069a3b2c246148b1a81b303646778b71063a292268dcac1157a121c5034d198a1e172268bcfe7253a3c62598ca7915ca2bac44d8ad896032a245988b2911362c02581ca8b16562ccc8208b029a2b062428d4d13802a43ca551c5771545344642c902d2531343e1b083428cfb006c33e420584d20812162c33f058919c601d8670801b00cc00641a7806e069a621c7131885) (ReplayFast.packedGroup 6 0x36347808f1d073600c429b85df1da208a41d887d3206e0f6c21484131e163c64788805509aa026494c8f1509c6127c58645df9e0214dc6c682c705561c142248ebd07b63c2c64892b90f211616286856d24da23f447291e909460f541aa8d2c84bf098412f8dd48abb09ac12f8f508a23338462d82671bdd12ae95b8feb05263dd2246c97513560c9c4cf42878b224adc4318dcc850b0acc1618355050e33f4142438b98ca3152145c28b10f9077650d897513fa28849838a16823b0acc37582c300361232049cda105ce024c12f82650bbe197c7624093812635fc6ca8d8b11e6360a049c2590526365a024c38b21ba0774024811d012648d455f888110fa406c1fb854b06ca4a3a1c5c0490716323c166438b8126012408e838b0bd2342406c438b85e60772128c2b304a10776049804903ba48d2145cadb1a11095e1ca83930516006c0dc86a083bb0124347811d01260b340ee85e91a11077604987ab023a0124173875d06c60d9412b81dd189a3192145c25521722f020eed22304aa040e00893468093047402481030a8616142ae910f05e20ba4186851110f9040e081828b00920bc4255835506c60e2c0ee80bf85ea0b7c00ac015017d0e2e14584ab06c63132145c09307160124286810309560d541b1828b07260bc43d584e505ea448408381dd05bd0a2e14584e48c8b245c32f92911b2912ae0818049023a077443e42d98c8a0c320eeccaf21b9040e049811d0716012408183cb0a1a206c36282f503ba0d8c0ed81d3127a21f415c81fe83bb443c36282f50a1a206c3d581dd06ca0d541ca8393110a0b1c18382b903fe03ec86e90b709762afa0eeca611a85040e3d5825710ba05a413293771031012616c811d0092024c3e7854305e619bc3158629059a0d8c08180170b02006426d83db19aa077468441038f56005c31485430956040a0eec48702d205940ee8d76910b21dc30446aba20e1aac1b947cf8f5617f461386c505ea0b34391836306aa0fd42198453013600540654621984e17f4454813b10ee0dfa219c8850e460c421a8c7cf09210b6616c822f0f560d44049811d05b20e2c1f2864f122e0b9c166838b0e460d94346864117e234245b885b908650b661f2838b023a024c3d584e5002e158416c82e90cde19dc3158933123a03ec2d2813b0d5a34a216cc80110ba09940b4864f103247343ec8621109a0b9c27e86b51492342409d82d919dd24762ad86fd09ca0aec69a9038922f1eac12b8da1117a245c6ad8d871b2a360c01b8c0c922f097c84e8eb324ae3b1245ec25904ca0a5c6ae46219032200491385fb123a188240cce0f122e3b5a1c5c42b023a01241c580928bbf097c84e8ebb1d8a17e4913438b8bbe16c42b6838a8c43383c70092571bf9177e3d58d3b0a820bac0b481650bbe25a46b882910b21177e3d58d3b0b3617f4613848706460c742ef821705ce04ec2fe82cd025e1c8c3468641171226fc54c8b7d01aa24b22efc36512762f643208b728717292452f838b14a516ae29885371fb1166e2a1866f0cee18ac61a455f96fe0fda288c36526f90f2e15d82c6823b04741e544ab8bbe0b1a1e5cd0905990dfe69b83cb0c110d46314890f0613169c2d5810285d708bc25542bd9aae317a0b3c01102cd04be0a682cc823b024c3d5811d246a0af42cd812f0a220a4c12b90d2825f0af42cd8093023a48d42158969052204bc86942bd8126047417592350f56206412bc67905660d541ca839306a2095c69c82bd01f60c2423442eb85e610ac0498049023a48d424582e7025e108c175412f8b46188208ec11d025e166c219829321a628e428688bd0abe150c1aa837f0b0928e6097811d0866166c14990d3052e25a404f8cdf053e1eac081811d025e10cc2cd829712d20a4c869829f0f56309c45e82f51902147494182b5059a2216391839307ea189e08382de825f0474024848b012604bc2868c59110a189c60448858ada122c5f785b9177a36841aa88851031189e1b7835f10320a2e6a3828a825f0bcc097414b98aa052c310c67906aa2212097c093023a18842c0862703be0114097462781260474024862107ca20641738581091604ec09780110dd636840a5cce3128e45ec313412f982204bc0b3814b1b42252e5b885b917e1206662a86c583be3132313d063052e1f6477e92d11db11886089811d0092121c10b80930a4618ac3208af9098e07841b2835f1a362ed45ce819f1a1904762a08627023a166c45486c487971c8c16c411d8a8201243d5811d23161d94698810307ca0b9c245842b05d723fc40c8c9d0a761f64426927119663b6208ec5410a4618fc32091ad0092121c3d5894b0b82048a024c093023a0f2c02482eb18e228e45378a710aee0d943108ddd04ca3c9a51cc32902d2307c1b28c230b7237741338d9292c3027c33c82b3091b0d5414242eb9152024c1e580490a2204742468c5880930f2c08e809305d6012249cd223217d0bae17585e914de29c432f8577127228e22f4c16902ca17a42c842eb92c229bc538831f0cbe15dc51d8a3905d61d7251ccf2904ca377a4b0c329063a2e34173875c92731b5c9794049809229723aed07121b901263ae85470092164436b86c480931d741e58093023a4bcc1759235009243741fb907120351d761e58093246a22a4211922307ee1a4c9a5842b217e)) (q (ReplayFast.packedGroup 6 0x7740ca858305e604a20ebc22f008a027c945852103ad081e16682430092172c10387ab1a7641fc2b6801704a20f147138ae515d2266c5738cff0e264d82128c2431a5e1514024907f0442065c0a185430ab61bdc7cb86090f5634ec4a481950ada005c0ef8c470852123c90083c523d201645728a911a2d090e10380491f2e08840cb81430c1207746d4420787ca012411087ab032a065c0a181dd040e3e5c304907f1a76005c1e284f915bd07760fa913e839b26744d54093812635820a5cecf1c0e0a5478b40bf8052102428d406985e6065200bc2cd009208847cb81970286005c2888609017d005e0248221032e050c3d580690e46005c92390d11a6e48d2094c68d11c20474564401780d20124110819702863e5c30481950b06005c391820115920bcc613868d11c20b1c08ec283057d01a6024907f00d22d52049ce3f04d237fa034c069009208847cb8197028648d41288a3f084610941c5406987ca01a43d58049044206540cb81431f2e182469d82c705e215b4100907f02560d949be90e90126368427288bd05ce1912049cda1015e081c15f85cb0b5a044c80c8093023a12144ae936280d301243d582f10a1a41fc1b28d3b26fa406402483650442065c0a18f970c1236842d681950442065c0a18f970c1236841b2812b0ada044c03484e5015e04742dc85cd17ad047660381cd158501a60ca907f0442065c0a18f970c12368400b8ac9025604b4163814102520a044a382df029602d42428abc809301a40248ade80d301a428882cd00d2012408e87231a9a1a42034c2eb050e49b4034859b184e17f4166872307ea0d8c02488d71a8a16c42b682570b820af40ee8243063a2cfc59e85e7166d095e175926d00d2166c613804911ae35142e080690092235c143926d05d6166c2fe8c270e4603ec32083f506c635142d0851d0b6210b46678355166202fc304801d04ad0bae9368d3b00d10a1e03480490f560b34143859b0e46367a0eeca2d146627fc26781dc850f2f7439086ae8487090c572406980d215b402482eb050d0be61b28aea85d70f9402480690ada28a45ad82eb1c06363494e8dcc85d7085c664882910ae24542e88b4e857b3bd494e8fb6850f2b945088243842e2b9c664882910ae24542e88adc82cf129407c406987ca01a2097c7ab058e0b3439d8933061224aa034c11d0092160403483db025e0f6c2c0804911ae1eac965808102ce0804499830912560b1a0eeca2d145e289c17e897682cf1904657868d0e46288a034c11d00920f6c0b3806915bd059e1ed8581009204be15e92ca80d301246d08ce30a6e01a44a38037253a42546c28eb51dde1f4c75c85590fbe0f2422d92ca80d3338c6d082cd06c610a4209929d1de2361477b858d0062380c5698069099e121c4ff411d8092240a034cda119c64a7429b8d851d6a3bbc01887310e6901260348423023a0124097868f0a2218ac0b388c51c4e0a1417482f3117631745098a1d144216e47a982f91f4d059e143812f87ca01a205fc44923cd01a60ee80bf023a1a3c2af92690d1e18ac3b29223248e0b3439186910c820fdc03490be817f077405f811d045a04ec936859b184e35142b085fd0b82090c173812f02ce28fa121cc270bfa0bd41bf8067059a0d5421940bf809204740ee80bf0a8216c4175813b059a0d941aa83a508922a0c58d8b2111362bf205fd26d0b36309c2fe813b059a1c8c1b2835507ea346462680be83bb012412182851c4e0a1c12182850092389c0248243050a23942b0822d023a49b4251862b0c5219bc33b893305d2169409d83cb0b5e2214356907109b611440ee8ff920063ffc7f58f1d077e3e9a0eec04924da0474315822d05e604ec355888505ee0e14327846306562c740ee87b50b6e16442f4878713dd118e14280491126118a251c6c50c41118e0248d8d0ac208b408e926d0c5619bc33b893305e60f2c07d813b23521ab450484db1e31090e02484ab0b0a01242558059889201646c692b71b99016602c8f011fd63d2c29c829300a63dd4966809f05463a6a02cc449256e3c7475e80530a6e00c422483b10fa61f748128743058e01f4155859104860b9c02c425fa56e3bd208ec11d0846128a08ec25f058e0aec15c82cd050a128c08e926d06ca0e4c1ca83550d2628fc49c8abf0c9641c407d8c3503fe12ec85b425f8092047425185df0f1e097c2d882cd06ca0d8c1aa8b0108c61f3c2ae80b519da2a1c96b8a8088c735947298e4508c638623e7c9a912ea269c4d08ced25ad1e3e6df8fcf1e823edc375d087048e306c3c845df8856128a2aeca1f143625d44fe8a1719fe02d4944425fa3be097c2ae8d9c894701242518e27050a09cc462811d0a2249b416382cd05560adc1ca836306ca0d542ef86eb16061de42a58cb68ef33cdc14b8bec8dd7389c14284f889470474143c04909461094166836506c6012428881dd189a0a1a2f4c591256e3a6a2efd0071bae3d4c78e87790f1e091a251cdbf1dea3f3c472877912c21e047a090250fc904761f2926d1a7601242518e27023a12ac2c2c44909f3389c16382cd05560d8c1b283550a4e13e495b8feb052e391227ccd8d1e02382475e84f9086a02d42638a89150e1b8454644ab9dea3edc8f392b6894701242c285df094612ac4498c7289470b3428683550945177e024858505e2) (ReplayFast.packedGroup 6 0x20c042859f25361bd426182cd044243e40c9410182021044213813b0856151c2a085130a1e005c1ee8083010a0764874846308a1076600b806f1886336434781d9169e26cc5ac8b550d79076634781d90df629648669019016a195a080c411084e151c2a0868f027615242d886a702020fd239dc2911edd040634781010e750fd61b985f107e9040686e810106523422353c68f1456040479b86a704ce2102353cf370d4e44ac6f549bfa442198c32f8f2888c7104421385470a2606c444c84c305ea118c3cf845493770e8461849a98e32455c68349a193421c6467249a196521c4c595499d883223224c5ceed18d638d2306ca35061a183428d423b871e08ea2e1c6ef0b8524ae256892b0ae111e655f91b908f1170e2e185b6930b379c6fa82931bc5260e6928ca891a72cb457f8a8710cf234c43342a185421d924b6c2bd11e70a3c00b4851871e3a5a325d01f01c916b601a90168abf00bc82a43f58c96157c2d688f3099a1a641fa447588ea25b2324c14110a10c2e1858649232125de29c916f141d25d613382651b9d25ce047932492df115417a49698bd20bd24b3cb4d20e10666620819892c335ec1348e768bc30d6c8d944a9a4da12a42f044ab8956332a2f0c6d30d9a24ec15d85e0929f2d648888b48929b0aec5cf493d84b23d3239fc53b214d1bb637a86ed0e7d1c0657887011859247648e92d49273198c69f461f8a5e187a499c9331e4e14d479449338a6614bc2968f2a925b3e3c6308c891f1d187e32d861e923b3c8412c8f548c2b178c65d42818c2a0a02481c6151206084c4e746398c7227d2139c20b04e5245e1498e2c92170ad41a749038c2a0a0452548fd95522ac2479cbbd177e27245db8b6d154d0a0610d8a68822304f40148111019506ce0d9828101591eae3d58c34918b23144d148e7939230a44f048d79cb2359c1348e0a918b2a0c58f8b2116da2c6245ec2a726b122ee51b8a46916343140ee80ac85bb080416e414f829e0202452c1f504021b6c0c94899884e104425f44ab895637641338d8e8fdf0fcc0ca457f81ea11120d4c533209215fa088c1a902210c9e19387ee91271c3450042e3852e0b8a08ec0dd023908be117894c8c6f1c3c31b40578076015a442c20d230d119e2e8846690c708c445843a9873a0ea2430c315142907660ec886b12c602d45e88bfd24362fda40dc84d09f920265298bd318562f52193c32716dd1f962678b5885d70bac4fe414f83f208040a747cf811a4a1c86a82788f1f41c424e40c7818e012a0a4c149061d1de65958af70642286a39dcb111506268c58e8b1f01aa17444a74731977a30a46004257842e095a394c08512dd1c8610d898a85f7034c17d46fb9fae3f3432d8fd48d8b0c9418f89ba8863145c37d84308d832a1c545848515091ae68028f191ca23a947c186b91fed1ac61e883e30f3d076654989e083a307640e881f68b0b16144528f090a5e3c120b3c47508e6059a086c10d00511abe7ef8c911e951aae2988c7e891f06c4247439187221c92353cf1f22563fb2346c5d113ad1986018803b1add192e5e889df176e25045fc464796422c6c5849195150509ee3c0903504f5191653b84cf141918e626789fa8c53310c3878719184917862f080fa8c43086c96b45eb910e14f484b9273096917a608384528bcf084c95945e1831217820a7c0ad029d177e12d8da68b83155c64d45b787aa42ba2d6cac3154e263c4a08ab28b0b229429e85331fe5157e5df8c0717ae25044f34481890212fa2aeccd71635156e1a1905921b915662bb85ea846f08dc1a145459c0a4a646fd4521867a0cfc11d44f997ea259c60144e59ab609ac70644c5864a283225dc1510c96059c91744ab84ca09ac79044a3958202d44f0448f80321312246c49b03290cde19b8af4890f086c496431b97722e0c18d8c0088c74a34358906888930dcc17383528147028c31c4433925e0afa216c0c5018214820bcc179081310dc8f743f58cc246c2094c12909190f2e8149092874b1c4436041438b1e050a1bfc8e710390c2605a8899152a280c1908aae85f3163c2de414984020522175ca8b064229ea143c0770e2a1af2139c20d1305095e10d821112e5094685e8fbc84873ee495b8ef683af299c539848514ed065e7dd8db704d23bb20a1c5390e52425a094c129064633ea094c97b064a2612034cec91e5a096c6d2404985162b7a00bc2cd027a01241108197028641fc00b812903ba06548628365159201a449c8549082e3842034c42b002f012400b80598256065200bc049025201a4166801700920654089907f00b22b945748ae714f22b844cd8485249a20943b682f90422133c8898d2280b3075c024907f002e32340eb8049002e3e5c83f8221032e050c1e288e5084a28fc02c41d7809208840cb813120fe3e5c00b8195218a075c5728ae915ae2b8424286350e2a29e4089899b19fe242c4138ae3101211b421f824306b61a9c430424394f20844139811315d6133c8a78d2283af01240eb907f0252005c0ca836505e60f141218b2b15162cbc4d591971665090e46287791429075e0ee81d7032901a6034868e840f152c947412f828e1e7c3238254825304a4103804903ba04f416682c704423e5c0cb81430c120afc37e855b025d04a602482cd0442065c0a18207058e0adc1598723045e))) (q (q (ReplayFast.packedGroup 6 0x165e2cb8a2115f60c8459945978b2e2e4c53b459786520c7c52045958e061bc437e8c4a8b2735f40928ea28afb0a6416642898a5a43920bdc21f027a0214041817b03aa0a222bdc36b0275080e09e820311b5145634086731895144e6518ca48a0f0adc96444ff8bbe3cba234c03505224af220fc5fb0cb625aa20cc6051de50fb612e8f2c86fb116c22a433584aa145c31342a98e460df4478861312d108be117832306522e6a117ca45064a290a0d4c5f90c4503ae86892471a6d01ae15980eb0586019c035839308d105e60bc8c4c830741cc3c4874b0f0240dc01a858d011e100c8ba80bd093e16520a6c1f50402064a088c81b0fb1032e07987d0800f001c79c8eeb0196096c12e81111b69032e77581831f3e00f40a68faf0a721ea4065418383060f447d04183800e3ce41f28fad0aae3bac0a68faf0a72032c3c1872b0f121d043c087df07c63ea41f38db50e8e2ad20a6c4231f3e032c3c487db254a3baa065c0cb1f5a3bac0a6876f0cf1053609e80cb1f5a3bac0a68e33141e3ebc2a08cf305223d8415086d30d9a0f5411788bd05e2170c5ab414d81963eb477583e51f3e14fc3b7828f08563ebc1498f61013e0a8c4f78e8881973bac065814d11823e7a0a6ceeb084a38cc14b84231f5d032e775876f075a3e7c1f38db4808b015496d40078196001c6da8045115d001e003811187e63eb2065c0071f5a032c1f98db48197032c02292ed1c6504362a0899d215d032e0038fad0ac2032c1598f6105760aac679810d1c6604446da8017029a3ebc85785ed08d505367758f9b04ca00bc29c8293202e1e0481a885908263e8a088c0071f5a032c1598f611dd604447d7829307da4a747cf410d800e3eb406582b31ec20aac775810d1b6a0fb47cf81111f5e231c97e879a8223001c7d691490ac242bc16685ed029904360038fad012b01bc3534045800e10647d64007822202547cd8eeb021a36d429980cb05663d84155823d03060a4c2c783ad0f0240d433482791c66001c02292cd1d11060e06582b31ec23bac7d781a9052210ac7194179830605e20d4cfaf01960acc7b08eeb021a36d4134809502223e6c29982ab19ea33c41d687810f0640d439588591f46107c71985e1035104462bd810d1b6a032c1478eeb075a1e0481a8669115d0256775810d1b6a09a429980cb05663d841558cf519e24d6414783ad054e1e047d790350fbe163c3348279000e0254048855f0a0e084c90b815b02723ea493f83d91f41043606582b31ec20ae41558cf30a2a13fc19a810d055238ca086c063045a00fc406935d02f6062c2898111021a03e219ac4ff0a2a032c1598f6105720aac6798335055238cc34b82f489ff032c1598f610a2a3ebc45e8eeb1f36099c304853305720aac6798cf519e20bd434b8e330bc20a442d687810f0640d439581a984f213fc2cb85930afa06a4389865522691a5e4068c3b07ad182602082f48a2b14542bdc2a71f5d145606582b31ec20aac45782a99dd600d415443359dd600fc43a8e3285533bac29988c70f361f6c84a870081973bac35c8fad058e0cd40658db5101a38cc1538faf07ce0b2c7cf8b6304ce0e3c7cd40cb8a2a0b1c14786b91f5a3bac67a8cf10552032c1d687810fbe09a40178533044a0e742aa8055196a4714092931124fe038c07087130ba218cc244813908da216c41b923d0b161dfc34b897688db202c0f7931508d90aa677586b91f5a0b1c14783ad0f021f7c0178cf519e238cc154829b1f5e3d842c78c631f420e7402a8cb5024a4c4493f81a30426035409c92168a2b0b1c14786b91f5a3bac28a8db509b2032a28ac6b91f5a3bac28a8f9b04ce0cd4163828f0a6645fc406854f1c6616b43c1872b0af6198c3044515866a0b1c14786b91f5a3bac6318fa109b236d445e8faf101a38cc14c851489b314cc13484d9075914567758f610b1e08ec3d182691b690cd6163828f1dd61ae47d6822d02a6318c7d081251b6a45fc933850b0a2a272c19a82ca8e030f9c7cf41258a6609a402a855e81b7049400a40cb98c63e82050c1450e01011602281df1dd60eb43c09035206e032c88080a11ec23e8c94c91c110b2036c86448af854a38ca35cc6b91c66210615282c68d7346046da84199dd600bc20c8faf0d72318c2218fa11f36099450787890e8244941f78fa88d733bac20c8faf0cd21e6c3ed92a50cf119a615582b30cd11786047808d1f461a8c7b044198ac23bac67990af0a82178435c82651f36106411682a7058e0aec46446b99dd644ac33cc3e51f3d1786775828f05223d84150867905661782353c3ef002d19a64638f608c130fc47d44513915e21fa261c6a10c1111e6627848b0cd111d638b866488cf014c12d855e88c7260c84a43f588ea03e216fc035254216b20d9c8c515bd040645e88a9058e04ec21584270822040400b83dd0b62151c2a485410d1e0b3400b82ab0a26143c28581b310fe0d541fd82de8707083405a914285bf344c87a895d05ea1ae463c82de83670e0c3478083010a08844528c7b12ba06cc34783f50f3e2e8c5ea8c0513ca2b14604846717e50fd63478913163e076696a8ebf1239040600b810107ba151c287851302760b1c213841103b2344c43f82cd21ea0fd20dcc35503710fd63cf83f50be2336a1fac45708f6080423c835507f507660a3801707ba) (ReplayFast.packedGroup 6 0x139c97947d1a09e4a5a3e0c2990509187e35a861e8f7f14ec3fa90850faa140441e47bd873a303a3ddc6bf09691ea61f381948edf00e482990968ed70864980475986d60b323a3c89f059506860d0888486332ce418c8a288e7f33dc52e473d8ce619e2372c5b922a50c26372830912f11cee4c28295052e399a390cef11de6128477b470b85222162289cf3f1c2a39ec79e873d1e8505766bd815d1ad507e60fc88b2821b3294289810c8e071c0c12c82671ead07e60fc825904ce386a381cf2704c23b0a0fcce0d04c237e20bec1f902fa000a380cde51bc609746f944bb897612720f7d26d03dd1bc693688968c4f49b43134335a4da0cd207fd26d01fd080e9368202879349b41e4417ba4da05ea28ad26d0a29029693680a483a349b40e84179a4da05e2051d26d014503ae93680ea898749b426146eda4da25320b3d26d02cd16de93685b6897749b425d45e9a4da17a22cdd26d0b351bae9368c0a820f49b408341d5a4da0752367d26d0dd91aee93689448b4b49b42d246b9a4da34da35bd26d18791aae936893a8d4349b463d4697a4da1b3a180d26d06011a069368c1c8cfb49b44754679a4da2f02091d26d024519ce93686a0800749b400144e9a4da13a2273d26d09cd11ae936846a88a749b42294439a4da10e221bd26d086d10be936842e8ce349b481843d7a4da0f5a1ead26d07a90c469368310821349b408441f7a4da07da0acd26d02b103ee93680fa81f349b407c45638576158a334d26d13210fd693683f48ca30f9c303c3e3002d117e435896308be2ff22edcfef256e3c8a2e0c4cf04224834840915c8b27181c1664589a4da164a2a8c5330b8114d693680a318f5002e0e2800a869314dc8368858864f01bc00b42fb838a1d8c3a6878b016e001403b877a855b26fc79b8ef484c719740354247864e22ec52b422b851e44aa105c49f21f107be1ea8690803f007c73d415d838a376a048c39b00aa1f02016c39b0bf600b4079822b0ce230dc82f91a30ca205740b187d30e161e940488bdf17f6067c334407b8a6a17ec016865120be468c35d86b70fa61f743ea87630ce230dc10587a517f6067c5ef85fb01e608ac01d839b111e01ec1a4858f0efe0244334855111410246027809109c501ee31a8379026e03cc115803b07361ef43df87bb0f5e21b40f78839106a330c06b85510bc6162415685da80a7201c3ee87430fa640942ab826300a6091c44486ab24b20bec03d46699a7a21cc6614655a6e210d227ac62909e9194639f87f48c4b29f45518aa08c23313c413886d09161c543d8863519d648b22decaeb15b22b943088a8e8563174c15845a78e2621e21e3c5170cda09520dec08d0a6e0e6c2c781c1037a00ac56985bd0762189438687d301c240d446385d30bde216c0f780ef00a20f1a203c535080e2732252c28f0d4624b2203c787109a1e2401c85f9100606a20fec1fd094900960128406815314e405445078b4e141a31bd2bf0cf9019e0338d4e8bbb0eac4c142818502240a139c21104e5046e2d1811a823b177408e421d843a1c8226fc4df0c6d0e2688c838884ff04f413f4149946a0522252c1f10949101e00d840688134afc20445ed9682121459d45e78e763be20dcc3630371134654787e516bd08b60748759122905a619e82ca82370a74890410d927a3c12005c033212a1f743b187770016046a035c22d1d5e05a47508e7900d637dc5b184d11d5a0fcc0868d7c89a308b47578e7902d23a840358df716c6099c12e8e971cfe110c0b48ea10bda08b4757853700d637dc84a87d3206a1342035ce790bce05a4750806b07e635f4086912b051e4bb400b406b9d5a179c75492ed1d2e198c73c826702d23a842f6822d1d5e2f3c895855700d639fa2f6c1691d4200f473c410d84b6099473f810d1d2d179e73c83f11afa05a475083ef0ca23ab22b0d03709b6127c992451591520f2628a8bdc84930a9c00b422d8bda08b46be831504923ab415386a6849339e40b486511d4108b615383c882d30f940b485e68153023c50780a90b1a0a5c16f84cd12ed05a60b484231d5d05a67568169045a3a5a0b4cead084a37dc296802b07a23a8c32a826b0cc605a4872422d9cf208b42968248845b0f44751410d88860c5442882cd192a0aec1598e87021a3abc15583f31afa0a9473c8df70ed6231c3cd83e50fb60ec4750410d8ac208b4153810c8c1340d48dd45e787ce35f2035c28f00d5092618a82490a560a3c14b806b1bed14ae1348055005e157c80b852b238a136410987810e262c9c99e406b992a0a4c0358e868b2711ac0ac80168793179c1f88e7907924bf441f43c99cf20fcc75683c91d5e22f474b82671d52198c93d859287930eac3048e79052e37dc1498e87192a01ac1f88e7f25da0f22304ce7907e63ab4304826726b23a5a304d12b1cf1179e1f38ea08b270f7475144d185660aac4638e8687933a847548e971cf209641f983dd1d5a3a8c3318a6c849339fc304824907920f4475043c984c644aa124c2630aae014c01784d10f02409412487890e821f7c0378ea30b26471426c83c9196a24042f3465587c63aa2304ce7f051e18246fb82971d5e108c3758ea08c1339fc1318425256e3a822f6c8bd1d2d178634c84c91979107620e92e08bbf133c4f6430da1da0c3216cd10f0a1a0b622e1cd011515)) (q (ReplayFast.packedGroup 6 0x3bdc39b8eb51de244bc05b8005238203bc10980d500a61ccc3a7905a80d3035c02b8c9d003e055c47f905f0fba1e2c3e990370a76057c3bd829107e601a20afc2f5003e3b2477b87371de2135489792991de603b424f91a082af31540af8156835f0a441f6823882bf0a3c36b85710b3a1b3c97984e70c82005c35b86df057e08042cf4157851e315406b82e90ae214742c386d70d9e015c64e839b0042007c9798ccf0c9e166c97b85e70a2614c44f482270aae48cc3e9877f08323b6206bc42718a9015e62a842718aa38842118e3501ae390c29d822902ae104471b859900ae057c3e987d9109a0b9c71a8e430a760e6c71785fb0efe153c71a8e430a7649c432790af12bd057e8318e3480af166404c8e3d1c8638d4633801f20be1f4c3ee87d9206e213420184d5093e38e48348e2f01e6015c0d2415798aa388421180d7051e104471e8e431c6a388471b8157003e37fc2cc8099254a1f4c3ec9037109a100c26a849f1c72041483484571c5e346435a84b482af0fc471a8e4320be1f743c58dff0ef6024c15e894681af37fc1478547082238dc2cc8099084e108c71e86cf1c6a08a4633853f007a1b5c69881af024a42543e990370806100426a849f094e38e4935801f01ae0ba471740d7807a14fc84a87dd0ec61f4c1cd80f3023e44bc0ab80d702be20d40f641af89ce12bc9478e2f077e38e20c5c2ff0315042e08581488317020c0c5824f05721bc40d783348793197466343ad8cba1efa1a4cc3f1ef90c9e2c4850c857b41d4327929d1caa0a3c35a83c9002d06be0418085035d097e10e890d155504960928dbf07ce0c9c7e88fb7057a097c77a803d058e0aac1598f6b11ca0eb420983491f890eb619382bd04be0b1c1598f6b05563f447db8ef50a7e00f43f98e3a864f097c7db82bd1dea14fc01e8411050a10ac1638fc51ed638ec155906d0e15097e77a81251b7e0fcc4a983e704be3eda15ec28f024a36fc1f382bc824b04947e783e500de25b2092cd030c063f44193828f09b217942f1862907a23f043258e3b1dea00ac2aa8055073a14b411283ad196a4714092878101c2038c3ef927f0c6604e423688711036199c2c585f68c9718a41e88fc100aa0e743018327051e3f4468180af05363bd47b5802f075a32d4092858f0f02084c3ef81a3262249fc06a8139106918a62b68327051e01bc31444d98ada0c9c147806f09b218a6288893689b30c9c14783d11f82136477a460380de09222d1c68b0d5a1aa4487456592fa297c524936714a514ae1f980168a2f10341fb44ad807a1982220c03b007230ba1fdc0f50ec10fd638b871118490f3e39d89851cee0a4474242d78bf603cc16b43c78d0a0e421c1cd6d04d239820a1c29302850c2e31484f685bf035441a41e1854e0f9c00b41cd839a1b140f042d5802a411c36c42a98cf601aa14ec9cf12f6122c4e8422d843608b20f0c9ab13a20c5c4e140958a720a5c16f401f83c23a5415381e11d2a007c6b98e6b012a37a400b83ef07c602847498e8b1d0209a416a41e1803e35cc73580951bd20a5c29c829d07ca0f441f18e931d1a3a440f0852a853b39ac6f48e8b16c609a414e8e92803f02546f48e6b003e0f9c74a8a6b1d1507c684388c6812b1094745842b1d2a0a94735803d012a0fcc15484131d1e0b1c38282ab1d020a4c1a44095884a3a2c7358d73012a3a4c13481f0812b02546b94307854a005a00fc38307e6007c1f3830b1d15062636986cd0cf2062418382bb0d550e0e15382851d020e0c2158de8870739ac1f38d531d150c3624b864c861739ac050842b1d0237a416ac29122550aa61f38e8b1cf63a4c07b8e6a853b3a2c04ac095051e4a720f8ce6b256e3a2a0f0c65b238906ce33785a51005061e01b8031007a356a0bed071079e15941864171a33e416a0a0c71701aa1daa08dc1f1101d03fe7a48fda81bb098476240a795122a044c38621150d028614e82cd06aa0a742d182cd01420d949c48d19014e046c1c980f9095a0b1c15985b107f6004c0be923507ea22641b180dd055206ca06ec67d01fd028614e82cd0b460404301406780ce018c11081450326452487781410a2e0d9466e8c870e4603aa033c063014207840338440814304ac0c2817500c60b9c050830b049d02860318041030e0614110813d01420ae435040a18082008c1108175030e061417382c12702018c1e3813d01ba0f5c0d88457157e0d9422f819b086e028c05282ab022601bc15d839501421bd40b886b905ee0b541c18b548bbf3e3472e82911e490e0e80c83830cad0b568028ffd1f4a3fdc7c18ca70bf203f416a87a710b1028606e919101f63524668406780c6061403382b90a16093c17380a08883010409e83d706ca06c426d41458442051422045678c9633fa281c7870a0641e2129c02f1ae907960f281ed8bbe27c426589f683d3027c909417384361c5403b848b065242a491481730dd207b40f4921483130624129401d860e159c12a801d08a51b2680f924c8b6f1b2436885b6805b4d440164053a6a2014a03dd35100f506f69a881bc88db4d442364615a6a2185241cd351226905be9a8816e906f4d4469e4835a6a2485a419d35123d91cce9a887328eeb4d443ba481ba6a220da405d351106519ce3398254900f1bb41a146dd934a4adc36e48038a8610bc28d47e59a62) (ReplayFast.packedGroup 6 0x12bc391836306f21d1c16084c507be1c6492688290eaa1af407280b5156513160378495002d0f7e38c83df098a190424185230d2213442b682fd169d0fb63a38379095e1c6416282c107da4b2c1ef84c58d7a2d3a1f6c379095e1c641c282c514920d8c1f68a831a3601dc35e8ab287db0de4257916506f20d8c1c282c5149212bc1b291970aba2dc43648b2286f30de41b089b286f30d8c4c789e106ca279c0af84ae85a7028400242c58af612bc169836104421c8c4c7836515821c642c98a9706f22a3c56385b90dc2131c22f83ed153e0b1434d8abd0c7620e425ac5d115650fb62f883f914aa2aca169c36106ca0b4c5af89e7016a2c841a0849b002e019c1f683f303f10b4e1b08593095e0b1c15584b5098a1a6c0cf920d02be45f42e090411046209447b88fb167216cc2da88c70f721db442784df0f2e49442e782d3106112d61b084af096a13164f08b59041a02d425ec89317a512d61b084af02be0d545a144af88da301c25a83610af62b0c2368c0717fe133c25744b58af62b0c5ad89e302de2ffa257d1ab177512a610c869b12ca20cc3e2443b93922eec2b68bb907ca2eac2e880d505fa173448a84c7015e216c3fb843b07f2356421a43df87be28a2253c2911e410e5e1cb82228943446c41487550436416c13582fc890f09cc12b8c5288e3126c19f836d002d097615c83810ce507ee391825c83eb280c26289fc800707ec0fa814d000508b606a85d1045905be267816e88db0d940f1446598020c9458d446393ca272419289a2888f18f430c40118022006c12588de8863440c4694235846a4bfc92e8e9c883f43d400b4419a5c625ba1fac3f5093614aa1fac49b002e164c344808307ea491c45282be87eb452407543ed87e60d041638723027a00fc00683f101d6491c0fe82d487ab0aac0668535057d0efe40c8297122d062e795818b07e6403a154c267163d062e0c58fdd0ada099c1df418b87e6403c0c58f5b1e560f9c07b8ff4831704f4795935d07ce3fd411d815303160aa400343bf87e20b643478b1e871314e492543359dca071473442af89ca099c1328d6884bb238434841e386da0b320c0c88323ca0aba0bbc18102ee10220bdce131c6209746fe40f18256087c0f18d0501e207ec0bd430f98aa1f040f042ff8dea12f206bc6ff01ae0a4c14b8e2885f72ffc5e9936717710b665b28861024907f60ed80c10d02005a0b9c57702e50076377801c83df18fc0f741cf8a4a073a012c1fb03f9004e009802481b7004c06d40218bba0082129c71b07e900f601e8252857b120c2ad4261854e1452118c94905b1080e1d5846283ef179430a41ed870a0e220f0c70312b1074612e855082cf059c33441cf8a1e10c20c3c1d1020503fe22f81d881bb03fc0c3826701b9072e00f81cb04ce098473241cb9cea096473e41af8c8a29c20c4c38f18a9061e6508f2882df121c90681eb039620920afc211099e16e437286e322f9055e30d82f4820b058c00f40ef90ba31540b083ce81b7008c04f86d881830324060887b043e073c06d820281c70e348b883f481af396c1488f8a8117022c34f40b7833e2412052c6f505ce0c3a034cecb1a223bfa02bc187110e361c0158e0080a7029467340458bba00841f390148043349470080331cd9003600d8011104230ec0fb4005800a003417988fe801b3154002800d193a015c06b802105223db429f8037051e229c3e987d90fbe40dc42680530bce01142c3851d0b423d9c04792eb08063da424f80ef26ae049422d865b016d011645387d50e561f644268291051e01140928101083e196c03485c91eba246c36686d3046234547964045914e1f6442687dd0e861f4c3ef8291051e04140718d190d6a12d47ae86170089038e3ef829101de01167b4804507b23d92022c4830ff61f7c1488ccd044a00dc0898555264611940ab931507e23694134804501c24b3c071816e82af01541f88da4820b17cc2fc8f6901df43a4238845b1eca0fc493f8da480a70fbc2088f67114e1f6442687d30ff604940298f69094217e4223845d07b63d92029c0ef0b0e014c2fd82e71eb903be2a093890d6a1b3436984b507aa33047ae40538a7e08941cd877f0a9e4d6c4b5402198aa00140068c9d0736035c02b8ec91dee1044778859900a63bcc17988ff0a76229c3e987d9109a00840778ec904520b9c76c85fb0efe153c857864f24e103be0928ef11d92229c3e990372532127c3ec884d0a7600dc14785e7055a01a49ab845b016f4d0426484fc80d317cc30f8d188043015c764808d18aa1044778859901ae3bdc002800d193a014c77982f311fe229c3e9853b04520e6c14780210be6346430786d30efe12a41f78eb50aae179a029c4d5206e1f4c4664021820a0bcc47f8457114e127c8fc400d87c60782002c00508463152002c01f18aa035c02b828f193a0014006853f05223db44c087dd004223fc43782fb1eba36942b18063058e0fc41668189057204041ca92230b92218c6a44021803e0a447b681c505d200847ae400d81ae00341748737193a007c76c802181e615d2006cc9d00ae035c77b8ec90042007c62a88ff0fea21bc3e98ed9206e10447789299093e41a4390400598aa104406b8057193a007c0ab88ff20be1f743c5874d0ec61f4c81b853b00420bd400682cf00d2179c0d78c9f1d92)))) (q (q (q (ReplayFast.packedGroup 6 0x1e940798bdf0bf6090442142c986b20b220fbc1f7104615ba127cbdb049d0efe40c83bf128511d66f88e3d02c2359a230d12b1df106f60468537037a1dda220c0410c6e021c095817502fe10221f6c5ab22610f7e7738e31052e3eaa1edcdf3052e3aaa1eacf4f1fe23e7448c8e9e82ef077c0bb8c4c87970f2c46343b1933e46ac4d341f583ea32142e143a580822c7c04392470d1203ac0bf817507ea0ad41ea43898a12408c05985b521c90de60958d2086cf45ac82d435f9fc6372c41d8e98864f3b4c95b8f76841735846d282911b0904460888ee704160fcc6c1420b82223b9c1538541041617248c5859500de0c9a105c5c702223b9c45e814882230d9c21588bd04161ad476c8dfd0dae001c32e8111114d082e15383791a320d7c003852f0846109c208842b01423b6c7728edf1bfa3b1c4c085990fa640dc975929904163b821bcc35f117a0bd21b3c4231db5028645e80a086bf151c45e8ed90846109c208842b1db63b9476f8dfd0a6200dc1538d19212a1d943e987dd0fb23b1c81b874310224a6426a849f1dc249ac73481c506be3b7433f8d8307e23b8c331816509223dec488435f8a620f741ec8d831dc609ac39c4215867e126c3d483e50936085209ac53d071104ce09981350e5d060e14b818283ab1a5c0ea84da86a709646d14313995e0b84189433d854e346216dc86507623582168c5c50c5d0abe37385a685472b942dc8b2c853b2584755427da23e3caa0ebc1d7182e22d2124c8bd0491091607982048463155c1224205811a478c46340bf849a0b6c05f41e78d9e151c3f241c78a660814280862281270abc04941b385ea0d54946410584fa0d4a06dc03d212d03369488c98802306cc2a18011221e0d7c17783ef0ada03341f28231195e036c0e3812481b70bbc2a18011221e08c465783e5019a06cc1af861b0ada0a040e380db020a2f145c58379183d0416140810503ce1a340d641e7820a06b49b386e7067a2f92082cbaf14962f1c5ba902f02ae215491d40db8ada0d7c00881b3019a0f941778543221e08c465781c70c36036c8d5829d05a20bf40f340db86be004462c856d06be00440d980cd07ca0bbc2a1910f046232bc0e382810c36036c14e8921035a1b9c19e89d881b70bbc1af83f30ada00440d980cd07ca150c8878231195e071c00582810c360d9c05782a50b9a0b0c0f381ad0dce172c19e80db14ae0a8c082436789d6131c177835f0ada00440d980cd07ca150c8878231195e071c30d843507f2084c40481e7948e11e45d841c782aa079c4bc8719048e0bf406a85cd098e459c0e342d1949a079c5e58479178908c60d982d105d208c2168c1b300220d7c17783ef0c3615b40928d4314ca1c6c9a987c90f9621b442b85ef0dce174433282d0836706cc0088367166908c6008835f05de150c118887c819b0a9c06641b385de05261f7852a819b004485785b72445004600882c706c20b2c008c3a50b0203341f782ef0cde00440d983f3002e0a641f282e902920bcc02541b386be0bbc1f7805b060d033615580cd0cde19dc17785430366169415d860c874b0fcc1f782ef002e0b041af82f301b20e921dacd8d1bae496c6b243a585de0fbc2b6801f024a002c0b18564805f00bc93a8ab486bf0bcc1af43798c6a0cf21afc2ef07de1fba19ec47525f24bd2168c7ff17c9083e10c820f1329055e2e88156842703540e3c5d10d4a45e20b5c4411cd9055e38985ee81174a746c2400b8d4e0a3c1f28db702ae358401b800b084e103c6e28dbb0a6e023c2c688650eee2b4c3e981bb0d6a1582005c6a700160a9c6e2400b87de04941f28db71b82055c6b080370d4e0a3c62485430b6214dc1da84350fa61f741fc90350fbe1d341ed8db9027a05ac8878d9909ba207439a8dbd08b611848e7801f032a0714445800b14ca1ddc06a82130ba2022a0b5c6a7051e160433b81b30a0e41ec6d282ab0ff9055e15286a6826f0b143ac8ac1067a2e841628bb9095e27848b987c50f720d7c6019253059e1f343b8869b0f8e213c10c8137098e444c86783790226055a09bc2c51772278419e8ba1158212bc8b987c50f720d7c60191b50f9a1dc4929869b0f8e213c3fb8219038e04dc1ef816b0c3623d41d285b50b6612bc38d837513c2255c4ad82d087bf04f408982f32226168c22f4137826e12bc4f082c517720cf45d0835f038e2b048b987c50f72300c8da92530f9a1a6c3e3884f0fee1c6c10c837512ae256c0b5861b11ea0e942da85b305a32f4c2e88d3301aa408c405808d0bfe46fa0e3cac122e608641bc416ba2e61f143dc9253059e0bd209bc2c51772278419e8ba1158212bc8b9835f18061f343b882190226444c22f84cd158227841628bb9095e0cf45d091730f9a1dc40cf82190226071c05987c50f720d7c60191b5011a0de49009253059e1fdc3e4876712ae256c09e813714ba0ce46738b83009a0b4439387e9253245845e9413782262b040cf81370c8612a406a8bd2826f054c10c837517061cfc09b873301c205aa1bcc7cd0eae0cfc58d8a5d00ee416c5e9435f86da0b14166433d858a0cf41af8c02867b27845dc84af06ba2d642dc894117a50b1619e874705822d641b1833d09460de41c282c51492121c2578365097a300a19ec33d0e460fb4320874705820f7c241852b0d210f7e162833d07da) (ReplayFast.packedGroup 6 0x22c0c08d61035614dc2d88d8518de04cc08085a9114e17ac3eb8db1108e410c1a582990a4e36ea045c08b03be0a940bc8016835710a46b088650fba1e2c8398d84820335846c280cd16c5022e1d585b10116232c3e085b1011631bc4658d85053e040404f88f3051e007c6db8537073636640d5800b08d6371c82f92b70fa6090428693211b6106ae6db8d85246a08ac91a80af002e0b3424182c513462c7c2b38b1a83471a6c82b419d918e1e6c3ed82da830335846d282950117022c6db41339ac204cc11e8db7006e14dc84a87d30fba40d43a68181052e231c234851f01a60ac41068cc4826735846db8d85026606063e08da4826700dc0a14075855e19aa038c5d301a60dec10d8cc907460e9c3f68c7501ce208c417807100ea420c85988830b1e023409981a303021d12099c8370e66222409987908303034c0cf819d0301064e0249329098a1b2a0c8c12b043e10b40c8418b899e446c412884f0eda208c3dc882f0e1e0ddc92f9253033e457434d904101621b0c2fd81ab088a1ccc068820482c3444409b40d982c20d9424d836f09060fbc45180d91a3a239c14084af026e33248888829154e29243aa8b2282c30db41b28483129d03161ee8eee81830314060400b85de002a00ec6fd003904460888ee882ab062c6f0410185363552048c153090d00c60188090814f099c1e440a58a7241cc28191748093097421588bd032602840028427051e04040528495092e0fc405382e720e20554255804882ab029445e810103260a3c28981e7092a029c1739071092e10ac050800508460c2422f895d0892342414583210dba2a5c05a89bc814f04040c9828f0a2602940f383d9117a10442138309014e117c2f88373072a0e4c0aa847302c21eac65781b302ce0aec5e141b385721d1a0aac2ff0901029e257810107e2109c2418309117a16c40aa84ab014d058645e81b282ab04040c9828f014a125424b842b117a0284002830904e605840aa8101051e144c052849507e2125c21588bd014200142138483061216c468484750946141496b84ef0cba091a0b0c10103260a3c28980a503ce12541f883d9092e10ac45e80a1000a108c208842706120bdc1668967070a127c02b85850956177c684832702c211d414883ad1e41064e08084830b620a9c1dc8b5a82a3084410689b480930c2428982eb163a1de42cb815f0091040628982a7014a064c0a88201117a040415085c90a36005a080c2a70201064e1248193054e0c2412f85230811097e28980a506560f34124825f0326137c45e841107ba22c212fc2a702020a82124c2a7061222f420f80a50656144c1538d19061222f419e905924c211f497986f504920f841a6841b0982097a19ec2a7117a005c052832b08ee167a195c513054e34640528309117a352c23d879f25e60924195936b0a290cae1538193024e04b4166813d044243e420482c701be028c0094309854e04ea123c5b104ae1b1c5a98abb13b645945f440e78d92039a052c513067a356412380a5035f0b1424e40a58a2602946ac82a7048e079c24d836308be136c1aa83f1090622f4211842b01420fbc25581ae84c304b40254247848e097628982a71ab2488c16290ae848f091c45e82a71ab2144c0528427095e0d8c12e425f895e0976347845f0a0e2b1460489e516ba465c60042478a2635642a38243858a18c20aac5b112f20554184872d048d0876486821c814b0a9c1668365084e0a9c12180a50201090e68c918b04be1722052c0a1117a0a9c0f38d19084e104466784e7093a1bdc215826107e2120c20b82c7059a0d8c1aa8393244616c4219825d23922de405281af0956024c257895d09a2128c2ac852910b60c7c4158b870f5a2a5a0d7c8bd0b622cc42ae8243163d058645e81610ebe1e043c390370f6a0d7c1959299069105867828d871e123c0c7368eed0cba05840d744179a32105c2a4918b199d097e2d08cce843b0874256825e894f0b145a44243894e090a294c8bd05a511862308fba894f177c19386dd0cba129a292d0ef218a19ca0c9c2a7117a064c291c2210599147612682ca8a373524163451583660b3220dc41b18f90e8e1d1924c8a270d946ac45078df624e4806865f20010ee64d98b590c422d3a063c3b9018d13f658e838d0f9a1f2c3ab87f710ae2c444d191ab0ba247448b0893f00562c8404784c90c021f449924367963a0d9c4c38a87150229fc270916c86cf13f458789ad162a0d9c8b944fd89fa267c5838b0b01aa133c47c44fda2e646543e68b130ed2269a131c263003d11161bd80d30ee908c645f8ec882430484222875b1d6e3bb47828edb204a08c2275c2951bf912b610c899282d71bb433c403d895a00f40b5413d827a1ca205fc13d017d07ee09e81fa83fb04f40fe410b827a042a060c13d0181014e09e805280cb04f403244e7827a168a272c13d12a9137e09e8ce6829f04f40a744dd827a14a2247c13d091d10b609e842c881704f420544d9827a1a82091c13d0245135609e890e899b04f48474019827a00620d8c13d0361131609e88e2897b04f446744a9827a230a014c13d005111e609e851a81af117c26d80d68863058c6ad440399d22d9a1a9c55d0861033691a8011019a371c1a98d94819b4a540664359811e4a5c0dd858d0fa61f5c81b8847080625fc24f8a5a8483)) (q (ReplayFast.packedGroup 6 0x21e0208187010d028e03780350092020c0ba817f03a2028c77d41d185e601bc01a853720c61f6442681d11dfa0fc409283f3137e49c41738ed883a301240378035010605d40bf80a2837f01bc00740a389be4a7421b80a318a906f6389822d0cc61af20d9cb91063a29d20d5cc0103272794562816f06ca30220c1ceb111a208c20c0c2a5059905b62578bd7180622e44f3416b89a6127c32a4143a4a6444c16790648283279c2578bbf26ce2f5a059c06f0092007c01a83b307e616aa02ccb1d0af602cc0a0814300b232b4263856d0762254417e8b06828715ec2ae80b3161e15ec8d58141963a2c2c5438b2d195a15b481185d1162502ce2bd8b1d0e1a1ad4059812194fe2a1c10e84fd06cd02ce2bd821d163a193c0a98121232a267c583920d1052215c3aa84cf0e1a174406a921b05fa10f482d923d01660a22090c57b043a1ad43278b1d02a6269c585917302421f342e88d3312821fdc1c4836682432a048ca8b1281ff4aec25740d381aa475a068c2950379033e06980cf0ff1030e290868e817b0a6473340ab89b603fa054cccf08bd028605080a91626050458540a98e2a194c04b80d5160d02864cf8653134d026606880e8812b05ac15f408f8d760a9443b40598c56064a011c21d00b20a02007c00b007e003c43f83f1054a07f40df400f8016003c1f880c0801f10a4209800b07ba023c1f8800f037e002a007c125009200d400580890046030c04f809d01360f5c00f83ed0fa640dc04a80991ee23f1c8e0800f2531026601a800b07ae007c02483ed0fa640d495780991ece0b1c14980a0813300d4024800b07ae007c1f687d3206e04949928401001f127c16382cd07ea088433884af078a4064033865703b20834013800e812b3bec77c8eef1de23b24957932504520b341d4849f0e4208842f9867108b1023e1f9800a806b002c1f9808b0016050c01a8fb3011e38d40548eed15363eec22083dd003e3ec401c80951e76017484381d0812b110440687c107e23d8c04a82c3028a499a04ac01f00720aac3048858811f050c04580491f7a3bb404787c102e23d8a047c0350016022c0248fbd1f6616340a180a91dda2a6c79d810d0b5a02544cd87a30f0208348129037058e4c4c1558c911a4d00d60a1808b006a02647b1403582864c9c0a1808b001601247de8eed006a104c71a90730f02409404780999dda104c71a80491f7a41cc3c09035082638d402481f11f79023e7b186a301563cec08682ab1922060a01ac08b0286002c0548eed15363ecc01a8e35011e3d8c04c90970072048204cc099011638d40a1800b00923ef40548eed15361e043c29037017a211c2148a8f1f724ba499241218882007a05ec08b0016050c054903510b20aac494408f9f2a3bb454d816d03d2007c0dd82c9007203cc15582b3021a048201ac08b001601247de8fb30b1a0e7c7ca80a91dda2a6c7dd822519f200d404781811ec606ac3c087890f0a40dc3a58847262625cc05e9317213216fc06a8699041a03a42f285e31a4e1d3c40585550bfe1dfa0d5ceed141e1f04086418181163bb40a180491f7a05c68398781206a07c20a1c08b001601247de80a91dda2a6c7dd822502860a9471a80350302007c0e281c105323d8c046858f0356438c46382ab03663e5407990730f021e243c290370e96211c0ed8fb3262e4c4c84c8171115a017469341db9f6a3ee41ee84b71f620e742aa872f0efe01742fd8f3b1f7e499c69592f68367022c0a182a51c6a060400f81c503563ed47dc914d01163bb40058a9b015201247de8143054a38d40d58fb50302007c14c8f630b1e438c86d834520e61e1442387890e961e0481b9025251a0bdc0e080351f763ecc98b9313213205c42588d268357022c0058181035505c604687810f1240d481b874b118e4c4c05c85d902e2220a0d5c01f1dda01247de82a51c6a0fc409283dd080e3ec47df92c1100a04fc1748f9483070f747d841818116002c0248fbd0302103c7d98eed054a060c71a418180823bb40248fbd054a38d47dc843505323d8c0c0810d00c6014c1ff41818b1e25dc35f82f31f7d050e0458143054a38d20a1c08b00160a64776803500923ef40548f6309324a1a084c06300a64432054c0a908560b4a054c28f1dda2a6c4c58251007e05b404f81e9003e06ec0ed800d0f820b24014810d056a04242bf8fb481430aac13c408b87ce002e0458db70016108c6e2400b9b0a02a40c0800b026606cc6b08da501420aac43a40a19b4a0604050808b1b6e050c2068dba828706040058dc30b6206ac054861b019a318c6dc8555047a06cc6b083fd04f6163c01a83fd10ea0b8c448917502861e24069869d0bca1d2c1588101226e1e820c0c1b31ac216c40d580a9011636dc6e381df003e20b43c090350302370c44a81e71b4a21d498682ab068a318c6dc839d0aaa26ec2768dbd0be617ec6d8824f0d6211520f3c0a9030204ca0efc08b1b6e371c0d98d610b6206ac0548539044a0f946e1889507fa1e0417381331b6236942fd858f10ea0aac63192931b7106ce0458db707c60c1a0d5c08b1b6e109463740a9811636dc05484251ac1060604583e51b6d02a60458db7084210346e080a91b7504ce3e0889482030714019865881430bcc00f408b8142022c2158dc48143022c6e280a11b0a082c94e408b8756) (ReplayFast.packedGroup 6 0x24b41f9885c8053011c04e8049015e0f3c0808971071e03d401487dd0ec6047c42580ef07e2389a014c28f058e0aec023809d009202bc1e7897106aa0e4c1ca838f022e092c126804305ea0efc083801d03fe417c01480fb037220041dd80188087011c04e8049015e0f3c4b8838f00420044174892d071627a4400854b0086042a08bc28f058e0aec023809d009202bc1e7897106aa0e4c1ca838f0bd20bd4008892d071627a41f38800821f011c04e8049015e0f3c0808971070a043c078832d0f6e1ed43c383fb022b052c8c28f810522393a078c047013a012405783cf020225c41c780ef02ca03c4713810307de0032087c0af008e0112081c049013a011c008892d05d202bc1e7897106c6008421a880113d24adc3e980d702961fec302844d093e2752078c971071e02bc04e8049008e0f9c07740d79d8e13ac08840af851e0b3417382f305da02740248047051e0d941b180af058e0ae408a824b01ae41c400984df093a0fbc30940af86c60d941c98395008e027402482f3077e040417382ed00420a3c16382bb0572040c08a816707e2136c05786a90a1e111c07840af86c60d941478021008e0bb4081804905e60b1c08a84db07e20aec1c9809d015e1b5433984b9084216240874115802e018c033910a820701243288434815f011c04e804905e60efc08082ed07e202bc078d10f07161df449640af86c60d9426d828f058e0aec1c983950a160954339810309720c3407d409d851e0a12023c28f058e25c404e839506ca0aec2178243051e25c41b18877071e011c04e850b0c5a02bc12a88810939011e14782cd008e02740088693051e03741ca8393071e0b1c00b80eb057600fc406842f18760514292873d0a16320a023c28f26b20f8c4b88393051e011c61d801700ce03c2087c5af0a9a11e204ec28f059a0b1c38280dd06aa0aec15c92ed072a0e4c17a801d01f6041c229830503fe074c126809d086e005c80481b900320fbc215854c813b0a3c909880d013a0e02084ca0b06522b32010c4110826042414786a302020f3c18a802110ba40542068801002e0f6438383af0fba1d0c33f83ef094900861f8828f0d46040408483cf07e624b42068f071002080c3ee878b0e3a008416382b9059a0e541c985631c4e198c0b2835108b643b4383845d0cd2052a084c411051e1a8c209810f125a040418a840d05e60efc32e8109125a20041c580570f7d043e14786a30822104c0808315029104061478189059902be11080dd07e240fc43b82550de60b1c49583ef06ca0fc443b8255246a2c741f18483015e157421485db15be16e40b640f785720b1a078c4e9002d03760bb836302f2110400b40cf96b62dac575817316d102c605881151139031606483788167434400885fc8163446c412876d0436062c08b9112806716cc2da911b104a213c3b68823102a1fc40e1818d0d321dcc2598033022a02c486781a90bf2217c81b87fb0efe138c987844b0786142204cc0730131028e31a831f0aee311204fc0d91959023e0c880f0811300140054061851e22a201dd06920e210e416e8450801b0fc400682ad0d1e003e4f2806f17aa300406a821b01d21d543e59169177a0d841b181ab16b9003600283f10092003416c83e7001e197c3318ff3253a4adc14980dd0f823e42007c00f04ce197495b8fec801f003c7f4400d800a0fc43478049001a0f9c1548fe9200e003e94e92b705262d843e08f84801b0f9c006800507e21a3c02482a91d3a3aac94e92b70526072c3e08e82801b00141f8804907ce059434782f5026a003c01d82a9001900ee1478165254a1be43ec81bb059a20440c98492801b0a3c01c81351abe3fcc7f8803f001a35441498fe51ef2043c04f8028801f059401c868f026a425c94e87892182204c4258849092203b422d82a908323f92002c1bf000a00ec02483f300de00d494e830f256d001600281bf00de00d401d92a50fba1e2c1f990731c7d001601d806f006a003c0308297000a03da030c03b00de4a7401a400580de1f0400780048077028c00f806f006a00ec1f880491df614dc84a87dd0e9a01840078dff07e63be41ee8eef0166186c0a68083010a1f4c81a87d70736023c76482990f820b341638eb5044205141ca82b7044e017426c834f085e022431384e301e63b62059cefd00c2054c03780350146007c01d83f100923bec29b90950faa1cac3ec8811109a327c09286f901663be44df93351caa124c28085f50d7e07dc2bc40b38146007c037803500c2054c77e8c371db20fc40248efb0a6e1d247798617016603b4041803b212a1f4c3ef83e11dde439c22d812f170101860378061001e37fa047c8470a6e00ec2c790c7212604040d38295257a16fc2f281c1019e068a030c3f1009201bc01a83ab015e028c00f803b1df614dc84a87d9103e1f743a6808f1dfa018477b873702021afc0b58ec880c301bc01a8d13024a007c29b803b212a1f4c3fd87d9109a3bf40628ef3206e04fc030418783e209d44634061902e018422b413f9de6185c17a40c58e9206a42448682811f0fc4024806f006a344c051801f00763bec29b90950fa61fec81b8125011e061c77982e91db204fc06241879c460184305408f803e3bec29b8ef70f8603cc1748ed880c3127c4b98ef080bf017c030808e81ef03dc70a40a38146))) (q (q (ReplayFast.packedGroup 6 0x1d5403a8aa704362eac06a850905fa416c8eb83bd0ada01bc5248055011d01d606989c900ea00ac0f18033095e086c5df924f104620543f884830ee610fc0628bb5270a0ef404040c581a6272401581e3006612bc10d8bbf249e208c40a87730fe21174040c509175500ce25789c90056120c03a897101ae129c5db80c9018a135c4348b170066113c3a78bab09aa1fc48b0850907f20ef468580811a3e0bcc0f940d783c62efc06989c903c613840158b0912e2035c414875510461fc410d906b09062a9c2678bb704362eac82d91610a120bf403783f91a220ef42b6904100aa17c45cb40d7a41a2a9a019c9c916122eac06a91d7149100ae015897101ae00ac03a8369043a034c58489710066036455384cb09e220a43aa80e900de01dc0708471144903861b6802a81b300ac4b880d506da2d1a019c075005601244b8862b0e3e24941b68b4a80572efc0158bb70af62a9c2bd821d01a6138401588fd09e6272403a803309b620a43aa80d9093610ec078900081b3416c5d5403381a613842bd821d005623f42798823102a12cc1cf89c900ea193c2578a49124e00cc2f040c589ae031204bc4cf1136444c8209253048a1702015c9c901a6025c015857b155a039c06a8aa4812f00ac0698097179a274c07380d51765025e069802b1392133c270809703d6458a015c2cb01a613842bd80d9139200ac24f897101c22ab40778aa481c3034c4e4897101c224c449a8b5b179a175c1ae8b9881c315ec07089c9043a127c06984e1161225c407a8bb30ba2482c96b8c570b1a25cc2b9902a81eb034c270821d09ee20943b680d9139201d424d806f12e2133c07882fd168e0d749bd81c9172903c603a849b161209ac19f812481c315ec10e82ab01b2127c06984e1161225c427b88230fe2272403b80e1140629445268a25148e45e426792d70a120fe4688897305fa41043f38a430fc204148c9837d24fd03be10d85d124164b5c3e8897281b3272406984e10d7a2eaa069c13700eb2ee42578b090e32034c0a982171a863324413882910da215c5de8577065201d2069cbbd01a6272206bc36d135d034e2578b090aee29244b880d3154e03645df84cf01ad036610d84af161215dc38c804901b2120c2428bb5028e2eac01380d505fa084c037907d098e4b141fc83bd22b611fc86582f315f1036610d89a91755034e2bb8b4901920dc45df80d301af0bf45d540d3898e13241bc8bb681770fcc00640b185960acc155809d90ea3de2048c2d108f2093413f407b833e1c3426780b080ab10841fb4047a32a2aca022c2ef05da0b847948e7500f63b9a010c28f059a0d541b284af0042011424d804700aa279c24180b502d901561b1848313322b5410d8a8d13522aea023c363090612bc2dc8047131e086c96b8ab2808f16e48cb889b138d011602281ae8043015401082c5183d0086023805501760fc40488021013902ee1068273093627d204ec055013a0d9405640af893625f2056ca730936308a04ec055008e01140568355013902b64fa80d913ed027605a836518262ea45f381390139024602a8047008a2c7c4d38b25175a024424d80b5165a286c09c835b15fe2c4c04ec377033e0b7a02ac04700aa027458e8bad0121027602a83f1095e00862dc802080ab01541b28c2080ab38942bb804706ca27dc05a820d17ce01540ab8be68123269c05a88931625011e1b18ac0808b0d8c2418495092e011c04e809113262a1c0848077008902462418363092a011c24b809d012222dc0568b1d15a22adc1438994815b02b45408ab902e62632056ccc910461fc4155845b001202b458f89870a121f8c3d8832f14f502b666488290eaa26a40698996813b12bc5058a0d04ae27f44d48a04808f125c0238d0880ab03548cc4047892e12542418047013a0154257815f015a0d9459040ad895e05cc30889bc80ab0154257409d80120cba02acb1f0e322e148828adb19a5011e24b8495090609cc00484af180227843898b1b00ee15dc05d832f170501161c7808880870dfc726403b93ee16e44f94021809200241c78da08013027402480470202002401083f11c4e198c32f8044804300ec1f7803b07c6011c04e804902020024496865d077e25c41c7838b00760084081403b92e200a61c788f280430024327809d0092011c080897106ca008410383bf07d219744964021813a25c41c78049015e011c077885d10020f6438383ef00aa0e2c7838518801325c41c98395071e0a3c01482c705760ae40048167002d00261478009058e0ae415d802912e20e4c1ca809d0092011c0b38e2707ce010c023809d009202bc1e7810112e20e3c40080cb07e6035c174800c801325c41ca838f0012018c2b18b1f0d720fc405940098052011c04e8049015e0f3c080897107260e3c1c2802110ba03bc80a832d0f661edc3da903721821d043c3846f00fa01fc3838009009a15a408c8255016a00ec24f85450ef608e4022c3bf002224b2014c28f01ee011c04e8049015e0f3c0808971071e0e140108029015a041c078832d0f6e1ed4860878701ea011480940f5823e03d408a4107808e027402480af079e25c41c7828f0086052c07a8045002e0e2c00883e901de0efc0d28800808b21fc1f8811a8053011c04e8049015e043c021814b008a00a2021c09d0092011c080826704ca) (ReplayFast.packedGroup 6 0x213c074409d9cbe402c3f58ffa811f000400181551bba36cc9568dd68117000c80a806b1be24a9c6f6403d9ad605749438dae800300f400182e10002181a03ec00304ce09946d688751bb9000601e842307ca0b84152829906c20b2c155808f01160254030815305ce007c14782e9026a000c80a90970f121d04860800100f90256001809304d23f6443a8f6e811f00f41b0802b06d60db41ae82e905ce0b841f282cf0006023c347819500c20246191832501ad023e1f1803c810f000c26d80c7076e10542474085800601c4134808680eb12bc10e81ed047e1cc2021cb1d09060c544d188ab163501061a9802a807b0b9c174803d25da010401e8003060d010601e92ed0082008494e4041808200f4152802115bd00f6170803d0006010c94e403d800600f4029825d0332010400b828f1a82016e3c0903500b101061f78052807b0124001805b07de000c01e80750332008480b87830e561e1c4268781044a0f640208fbd1f7e38d47d88461014a071c1ce92e50aaa18742a940418f0e21343c4874100823a742378fe080eb000c0058dd31b9e029c1ec8dc880e3358c6e888c71b4d016e0ca806080b30164132909d1c6a3ef43e081871ec50166001800b1ac6374412c81871b361f046d34053800601d2020c83b00d6098c0e3403986c20162001c3e70072016c0ba817f0256000c204804101060b1c166804900a61b6c1b283d7036234a2001c3610072016c001812b00de018a01cc03900b60cec16680030072016c19d806f06d6018e10e836d06cd00e61f38063059a016c0318003058e0aac1f8814d0236020c042813b256e0fcc0248f0700de0224110867109b20f740478067163e01c449186c10cc600547f08e9d1e9a017401c8852811f01241fa9249050607ea038cc1519621aba031c3e70006016c1f8836100b22c7c3a3806f01121d6458e828f07e608d43c28847256e01241ee8063039a0c6c0de8c9280c70534783828f0cda1e7c03186b501220f142c385bf1fd5018e10e836680b7000c0304035867e0192001c035059a0b2c02d897107ce000c0378089054e099c1f9929d0556023c086405b80b600d416582cd06620cfc038836d06ba02742b190ef05721bc40318085036242e41c88094813b00d44b8805b067e06141f382cd117a000c03882ef253a00ac1b6825305c20b2c155815307e606641ea805f192d01c62be8035806a01c404dc009253900d61b082c7055601c43e0805b067601241f3800300de00d413383f3010d023e15980879fe20274723407180b60cec024800300e20fcc0f08a6b03f101c61f383f30219017e01589710b1e21d43808e1f02f620b407985fb0f021e1c3b79035109a09dc1468c3280b70f9c04383f10092000c037823b0112016c05d826700220ba494e8c6907b6032c1ef405b80de08ec04482670092000c05d8011021a3fc472387c101623de41b08170800701bc00192ed011100fe1c39353041d000e001805f00b5000e0c08841007e0c541f880c121fe088403883f304b2099c160844111d2000c33883f10092019c0f08f5101b20a4c5aa4071862a00fc2bd90ff054a0fd4420406180e22a0c1b1806080e311b40dd855d08da026c59689ad163a446c41780b3160a067c00a88ed11de28646768061011e01c4222815b05c902ce236809b135a0054575835700c1026e030809b06c2269c58e815f1335026e0308a19163a005404d8ae511aa236403d8d2281371d1c160806188da1d64323402985821d1a00ac971002a00a2021c02111e500564b8806f016a0024024820d0166026c1ee83f3002a22342dc889301ee010c70e4015802a018459680b501360fcc4b8800901ed026e059801512e201bc03080b5051e08340dd8355007e484c474809b01be2ea45f38377033e035441a813101f2088484f40df816a03943ab885b00120a3c0dd86010e8e172c16a40b380de02d407287510eda00544b8806100120a3c10681bb17c6035407880b306aa00fc9098ba522ba1d1c26382d50dee4802059c3f301ee2c7200ac97100de018405a820d01ca05bc3aa882901660c2c27a8021037615741ee801503ae1e7c2cb838f0009005614782c70376021411080e7002a23a406f867109f1039e00483f301ed02ce4b88021016a002414781bb0c9e1c8c0738c8f01ea22dc041808504420d041fa80b3248e07bc82382b5121607e426c85e9074a047427240f592e2039c03780b500c2002414781bb213e03d407bc38f03f103d658e855d0b7500a6010802881e302d40dd841d03423062077c9eb090a27ea074c69b0286186c86740e7871e019206cc2310306099c12c8f328193086c10b897c80cb01941b5813b00cb0fbc1f280490b0600441f9801701660a64162802300560a94613858101ce0194384838d0f96215c0648435098e0362064c011184e048c015856d07f204dc06484af232a12d481340e7809216bc202840f09ba04dc22f91aa81c304dc5319195140d03668d5813681af293c5068a7710ce2912069cb1d03660ca418f8a3c819f2d6c5168a311352289a05bc0b715fd00de3ee874d006e0d62064c4af177e279c5eb871b0425031618c84a6811f2bac1608aec810327e44cb89f50c7242b203ac975032d00ce51980cf137100ae58480d30056120c0f189c9043600cc2578bbf0992493c41188290fe2)) (q (ReplayFast.packedGroup 6 0xdac1ae8003125e010408982e7025a049c33e80450062092c0d8845f09b612ac0174031892e1c9424182cd05320a941f18030808b48d4017403180020b2c01582bb20361bac888831b001637fc7648ed91dde3bcc7768229011a03f4018404180060b2c497872509060b3417a8b79059e010491a82bb018e0c44022824b18da02fa022c48300560cdc03a400780020b3414c82a506d60d741658003055a2c7c28892350126001c02282e70eba011e0008933055621f480d8ef91df63b2477e8ed91dde17ec3de40458002164417a82cf01ad001e58f9235032a0b9c003901b00da05f2003cb1f12ba01542554003800e0fc41c78002801f0cfc0304003801e000c003400f800e003c00dc02b0033120c0b0400f859a0db400383c7001e4bb41b582ed05c2120c11b800106860c54015803f0f921e4c165823d0572006c18088070a3a09b4137803d036200641dd804a807b00f403b81e5078243f42bb89f2807b28241e08a6f0aee29c2007c33f000e0b341b58483062a01d40154007800e003c19d8060801f003c166402580020092007c36b001d00962188de2801f001c1b68646800f4d64000802500de0c5417082ed05de0dac1b0823b126600ac0a9803f0f921e4c13883e7000e00040a982ed05c2003c7808e71186e3b8a003c001000e01ac8918f08801f148432d800e804b000414782e105da0bbc3a3836125da0a6449982ab00564054023803d004a01140278051011a0f2c2c788c70f9e15dc3cd90350e961f6c4098845017221941f58077232a124c78040478002356c6ca83b51b2636446c187991b01009618a836b06c200ac01f87c90f261d1c155829925da0db417782ed05c20a3c0239015007a009402780510b1e1f3c210840d009901460008ed11dae399c88f8ec6809b014c026896300a1014e000833480a300040268051038a3444733402587a20092022c0011e4e0114782404787a2011a028c0011cde3c4488f8f12809f000478e811104fa39da026c0011e323c9488f8e72804b00044998f271daa02340124047800240546ad826d1b26360c6b78d811b12089c02e804381e60e74102403d8002378c7078dfd1c1a447c7044025800209bc7948ee71cea3b5416b8f0c80030124000401ba4de0b2a001c0610676010a000c01b000600941668001007a011c06e82f50c36004402680cd0136014a026c001059a037417a861b06aa0e4c0018017090601840c7842d06ca00842de4047807a006c0018025002e0b1c1558887008e008402680110332425c3c09035253a0162026c003026601f2023c2cd0006005c24182c705560d8c1aa836500422bac5478ad916622b942e08875208100f600d8651004b4d6400dc2a500360a3c012803d00ca00e494e80528073018424d8038807b000c012888700360a3c01e929d00a600440cc805b212d00f60018025110e0a641478061163a44ac58f81530e261d1c15582c1005608cc1b5836d0f021e2481a874100e24b3c03f93030f9a1fdc284855d23562c4a012c29900360f940128215007a0182012c3e50532006c012803d86c21d4c03e4025963a2c7c389874705820dac1ae836d004900be015855d02420ec48d580b6804b00ac58e821d0aba04841c691ab0f9a1f143e38b2d014a2bfa00dc02502d20aac19f806106660a3c94e800305320bb4177802f0332036c3c0903500e2021412d86870cea160c2c0803d147e30e415c82bb00360564205801903aa10d2017c02502d20ccc19f806105560a641f2828f00060bb480a82ef026a425c3c09035005e406c3c3884d0f121d2c063836d07c6347c28b8055029e011c14e8095011d011e1478003202a0f9409a90970f0e21343c090350f120dac14c808b0006235c05485f3051a0e0a017c00300bd0096147929d00060a6417682ef06d60d741b68443202a031c15580250332425c3c0903500e200bc0308d0f010a096c01e824b05e2143415c838f07220c0440381b10d6500be0018025051e4a7414c844305560bb480a82ef0332425c3c0903500e20e3c015831506d600fc3e487af0f8a0db41ae81530662119c017808504d20fbc865803d147e130c026820900f212bc0a082fb123e011a01ec00309fe3d3c4638e16805f119c1ba8b1f0abe32fc0278051043248c43998aef033e29ea012c00305da031c221836d06d600bc15c82bb007a343c12580631a1e0c0c1c7851d00c20f94015831507220c0401281b1057a021c22f83c101fe4002031c3d3078e0e5c25d403d805e0a3c00182ed202a0bbc1f28135212e1e243a5838f06d60a641b683312036191c1f1851700aa018c14e803d012b09a404e406386da0f9401783312036000c147829908860e3c17682ef06d6031c32383e300aa0e4428b84bd2196054c15d9015026a425c3c3884d0f1243043c0903500c6022e0c3808b04d236ac2b58d7081170f940008f5f1f221eec7c4406387ca000c46b808b08be322c0e786ad097e133437580ed1091010e021802a805f0a3c00182ed202a0bbc1f28135212e1e0481a829908860aac1c78315005e018402fc8dd22b2231c1cc402f80060f9409a82ab00560db4129800102a600bc46e805f22b100be0a982ab00560db41b5828f00062c7458f83e323060afc2e5821d0aba018c0d692ab014200bc43a8f3080fb000c049807d012a002a052c7710f72) (ReplayFast.packedGroup 6 0x1341c780010042005c00183f3009a002411080210c92005c09e805106ca0014037804900e6001c008879d03c2046c0a283630ce2002c00685b9095d003607780151539002e01d801500e1001e0248b1d163e001c331804700ca16e44d6822d1629001e4d08b1d0042012400580650b7226b435e8b1480070004010801707e601340308021002e001400480490f3a0784001800d0b720d94003400d94ca32bc0694007809a165c19781d68007013404f87230baa252a000c00100060fcc00b400387de00060268365009a000400b800d00060884324805100e6001c09e80050022046c0a286710026003c018401380c615dc18f805d008100460268051002e04ac1eb8067036a02aa007c04d002e0014007806300d212840154007802e01bc0318045163e00140de80288007005c030800300660044018897d0916001a008c0c900c201bc03180110072009c01f4011809a018c1aa806102e600b4017803500f6003e1b1804e8007013400b8005191e000a006c04d0002005c00e800d00e6006402a8005063e006c1798144801b013400e80170022001418e83290036323c00c4001809a0d94000400780c600c406489a900490006021804d001a007c1f8804b0906018c000821b249a209c4118825105221b43dc876d0eaa00dc110805b001e48d404c87c100be15ec02984ab085200f426d8261002626a405184a9000e008a01ec04d007a00bc0168221009e136c214840f00ae098425e809701f206dc01a403780da018200fc04b015e0fc4025800d0906000403a92350f82126c026806306c6013c0358719003e133c255805f09b610a4207803f093e024c2e8920b0d7a4b5c02c80370f1901d624d806080970034031815300c201cc03a80310aee0ca4025407582a601840318719090601dc0b986bd005501ce162804c80e301245658acf159a16e4331804680030004843406d8002033a019c001006501ae000815080d30004201406580020a8a031c00116b5017e000865080bb00042f6405380021342027c001151d005e0008016809b000416640458002266a021c001136500fe0008a26807b00045b54039800228c201ac001168900c600089b6805f0004484402d8002241a015c00116a100a60008adc804b00044d8402380022cda00fc001146500760008ae48037000459e401980022d9a008c0011459003e0008ade801b00045ac4003818a00061b0800307e6000c00882a50532000c1f282a703320034089800100ca0dac1ae836d001e4084015875301c61f343b8801900620134022819d005d0066030802b03ea08bc1928323222a1914638400f80060fbc00081dd001a0b9c1b6836b00060f941528057053201942b682a7051e00ac0078af10f2a172c19b8031009a011401782f92046069a007c02b00ca15b411e802301c61f243c98647003a0c944ae846312a21192006c003002200ac1ba836d06ba0dac001800100ca0f942b682a705ea0b3c006806101220a9414c8089003e00c4026802f01a20112006c00300020fbc0ca4001871e000c1f982ed06d600ac014800305de0f94343800f006a0c542b682e1007e1f240298299054a1e4c021800d0aca01dc000400d807a00e4006801b005a0062000c00307ca0a3c0128163009e13ec000402980060fbc00180290686018401583150ada0db401f82530f921e4c436801d008608f41898565220a01dc99789dc8053460c001802b062a15b41b6803f0f921f2c3c98857005208f400e8646805312bc3ca81410b96409a001c029054e000a02dc92f0e8d000600080bc80b30004034405580020ab2029c2ab02d101464528746809f0004736404d80023bb2025c0011df1011e0008f26808b00046ff4043800209c2020c0011e3500f60008e7080730004780403180023bea017c0011d910076000826e80370004771401980023b42006c0011e3d002e0008f1c800f092c3a34003859a002c003836b06da000c002800d0056018419180e0801b001c001800b06d60db4002806f204200ac030812901c60c8c19287cd0eae416c52b400b800e0fc4001800d05e6030c005400d8006001c1f882cb114a00ac041836b06da0014037800d05d2002c923803906721e5418b80eb0e1208741c687cd0eae006482d8b7a803327144e091951311002e002836d00de00ac1b5821d0c8e038c3e6875710560c94040905b15722f948ca8bea800f0b341b6800300560b34003800b00320004179848d06d61644070400b80361a3a003c2cd05320a941b582cb0006001c17982e9202a0074940802f00c2088c91a809305760ae40b3878f0002018491a887d2036002c77c8efb1d923b6400f8ef31dde14b4114858f011a03cc1d0860516ed00be0158253059a0dac10e838d0f8e213c3e287b90f9a1dc4241835d02a6191c8888075064a25740568acd183e03a45d3401d8002405416580030b2206544be80610a22024c3ae800100c248d4155887d2036002c77d8ec91db2007c77780730452010a003c02b04a60b3414c82a506d60d741658003000e120c10e838d0f8a1ee40178061246a024c15d82b9003a0b9c3c78046803b0004030923504461c9401582f5059e17a400e81ff01f6066c34a8347045e002c77c803d0c4a12e439b402f80020b2c00382cd126600ac1298299054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30788 : (runProg 6 (evenMask 217) (s30788,get4 s30788 0) p30788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,Z7843,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4908,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5848 u42 42) u106 106) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6907 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3879,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1063,(R (R Z5065 u84 84) u103 103),Z1063,Z1063⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,⟨Z3114,Z7070,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z437 65),(R Z4298 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R Z5255 u84 84) u120 120),Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z7252 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z603,(R Z4746 u72 72),Z603,Z603⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5632 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),(R Z6749 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,Z7477,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),(R Z4936 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6934,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4034 u72 72) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1111 94),(R Z5135 u120 120),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2300,(R Z6188 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z7136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4504 u120 120),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1404,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2536 113),Z6572,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z7287 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4776 u72 72) u84 84) u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5689 u42 42) u106 106) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6777,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,Z7604,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z4990,Z926,Z926⟩,⟨Z2095,(R Z5964 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z6980,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4144,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1210 88),(R (R (R Z5174 u42 42) u106 106) u112 112),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨(R Z3199 u30 30),(R Z7185 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4640 u103 103) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1439,Z5350,Z1439,Z1439⟩,⟨(R u113 Z2568 113),Z6668,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,Z7338,Z3357,Z3357⟩⟩,⟨⟨Z682,(R (R Z4834 u72 72) u112 112),Z682,Z682⟩,⟨Z1783,(R Z5739 u112 112),Z1783,Z1783⟩,⟨(R u102 Z2787 102),Z6825,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,Z7655,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5040 u42 42) u106 106),Z979,Z979⟩,⟨Z2198,(R Z6036 u82 82),Z2198,Z2198⟩,⟨Z3088,Z7035,Z3088,Z3088⟩⟩,⟨⟨Z354,(R (R Z4222 u84 84) u103 103),Z354,Z354⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5202 u84 84),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6404,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7221 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,(R (R (R Z4664 u42 42) u106 106) u120 120),Z579,Z579⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5404 u112 112),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2624 113),Z6719,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7422,Z3418,Z3418⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1854 100),(R (R Z5828 u103 103) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6883,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3644,Z7738,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7848,(R u1 Z9 1)⟩,⟨Z758,Z4916,Z758,Z758⟩,⟨(R u102 Z1907 102),(R (R Z5852 u42 42) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),(R Z6912 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1072,(R (R Z5070 u84 84) u120 120),Z1072,Z1072⟩,⟨Z2252,Z6140,Z2252,Z2252⟩,⟨Z3118,Z7106,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z447 65),Z4307,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7256 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z607,(R Z4755 u72 72),Z607,Z607⟩,⟨(R (R Z1628 u24 24) u30 30),Z5642,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2701 49),(R Z6755 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,Z7483,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4945 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5882,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z2995 90),Z6942,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4046 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1118 88),Z5143,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2312,(R Z6212 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3162 127),Z7166,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R (R Z4526 u42 42) u106 106),Z496,Z496⟩,⟨Z1414,(R (R (R Z5307 u84 84) u112 112) u120 120),Z1414,Z1414⟩,⟨(R u113 Z2540 113),Z6592,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z7291 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4781 u72 72) u84 84) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6788,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,Z7626,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R (R Z5005 u42 42) u106 106),Z941,Z941⟩,⟨(R Z2105 u42 42),Z5981,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4162 u42 42) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R Z5184 u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨Z2351,Z6288,Z2351,Z2351⟩,⟨Z3208,(R Z7190 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4649 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1471 u30 30),(R (R Z5366 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),Z6684,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4852 u42 42) u72 72) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1789 u36 36),(R Z5749 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u120 120),Z6839,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3616,Z7673,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R Z5047 u112 112),Z986,Z986⟩,⟨Z2210,Z6056,Z2210,Z2210⟩,⟨Z3095,(R Z7040 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4240 u84 84) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5206 u84 84),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6432,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3245 63),(R Z7225 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z585,(R Z4700 u120 120),Z585,Z585⟩,⟨(R u94 Z1542 94),(R Z5414 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,Z7428,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4890 u72 72) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1858 100),(R (R Z5836 u103 103) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2881 u24 24),Z6889,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,Z7760,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4921 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5857 u112 112) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2953 113),Z6917,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3910,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,Z5083,Z1082,Z1082⟩,⟨(R (R Z2266 u36 36) u42 42),Z6160,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3122,Z7113,Z3122,Z3122⟩⟩,⟨⟨Z455,(R (R Z4344 u42 42) u106 106),Z455,Z455⟩,⟨Z1392,(R (R (R (R Z5285 u42 42) u84 84) u103 103) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z7267 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z613,(R Z4763 u72 72),Z613,Z613⟩,⟨(R u94 Z1645 94),(R Z5650 u120 120),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2712 49),(R Z6761 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3505,Z7487,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4950,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),Z5922,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3012 u106 106),Z6968,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,Z4078,Z249,Z249⟩,⟨(R Z1154 u24 24),Z5147,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R Z6228 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7173 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4541 u120 120),Z512,Z512⟩,⟨(R u90 Z1423 90),(R (R Z5311 u84 84) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2544 49),Z6612,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7302,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4791 u72 72) u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5730 u103 103),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,Z6806,Z2753,Z2753⟩,⟨Z3578,Z7643,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z965 u84 84),Z5011,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),Z6000,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3073,Z7027,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z305 15),Z4186,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,(R Z5190 u120 120),Z1247,Z1247⟩,⟨(R (R Z2370 u38 38) u42 42),Z6312,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3214,(R Z7197 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4653 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),(R Z5395 u103 103),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2595 49),Z6700,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,Z7389,Z3393,Z3393⟩⟩,⟨⟨(R u94 Z703 94),(R Z4857 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2814 63),Z6846,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,Z7680,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,⟨(R Z996 u24 24),(R Z5052 u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3100,(R Z7048 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),Z4266,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1330 90),(R Z5236 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2476 u40 40),Z6445,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),(R Z7230 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z590,Z4730,Z590,Z590⟩,⟨(R u94 Z1546 94),(R (R Z5601 u42 42) u106 106),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2656,Z6733,Z2656,Z2656⟩,⟨Z3456,Z7432,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4897 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6897,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,Z7766,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4930 u42 42) u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),(R (R Z5863 u112 112) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2961,Z6927,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R Z4002 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u88 Z1104 88) 94),Z5121,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2278,(R Z6172 u82 82),Z2278,Z2278⟩,⟨(R u63 Z3127 63),Z7129,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4444 u42 42) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2532 113),Z6556,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z7283 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z617,(R Z4767 u72 72),Z617,Z617⟩,⟨Z1659,(R Z5660 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6767,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,Z7576,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),(R (R Z4984 u42 42) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1990,Z5942,Z1990,Z1990⟩,⟨(R u63 Z3036 63),Z6976,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4108 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1161 88),(R Z5170 u103 103),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2331,Z6248,Z2331,Z2331⟩,⟨Z3183,(R Z7179 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4621 u42 42) u103 103) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,(R (R Z5345 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z7331,Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4798 u72 72),Z669,Z669⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5734 u42 42) u106 106) u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2768,Z6820,Z2768,Z2768⟩,⟨Z3589,Z7648,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,(R (R Z5036 u42 42) u106 106),Z972,Z972⟩,⟨Z2135,Z6020,Z2135,Z2135⟩,⟨Z3084,Z7031,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z318 15),(R Z4191 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),(R Z5196 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2394 102),Z6336,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3222 94),(R Z7215 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z573,(R (R (R Z4658 u42 42) u106 106) u112 112),Z573,Z573⟩,⟨(R u94 Z1529 94),(R (R (R Z5399 u42 42) u106 106) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7396,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4881 u72 72) u103 103),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5823 u103 103),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2826 63),Z6878,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,Z7685,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3873,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1046,(R Z5057 u84 84),Z1046,Z1046⟩,⟨Z2236,Z6100,Z2236,Z2236⟩,⟨Z3109,(R Z7052 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4286 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R Z5245 u84 84),Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6453,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7235 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z595,(R Z4738 u72 72),Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5606,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),Z6745,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,Z7450,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4901 u72 72) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6901 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3688,Z7810,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,Z7844,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4910,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5849 u42 42) u106 106) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6908 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3880,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1065,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1065,Z1065⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R Z4300 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5256 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2518 49),Z6473,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z7253 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z604,(R (R Z4747 u72 72) u112 112),Z604,Z604⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5634 u42 42) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2687 100),(R Z6751 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3489,Z7479,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z810 u72 72) u112 112),Z4939,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5871 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6936,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4036 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,Z5136,Z1112,Z1112⟩,⟨Z2302,(R Z6196 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z7144,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4512,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1411,(R Z5298 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2537 113),Z6580,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R Z7288 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5691 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6778,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,Z7611,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,Z4991,Z938,Z938⟩,⟨Z2096,Z5968,Z2096,Z2096⟩,⟨(R u127 Z3051 127),Z6981,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4158 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2345,Z6276,Z2345,Z2345⟩,⟨(R Z3200 u30 30),(R Z7186 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4642 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1445 u84 84),(R (R Z5356 u42 42) u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2569 113),Z6672,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7339,Z3359,Z3359⟩⟩,⟨⟨Z686,(R Z4836 u72 72),Z686,Z686⟩,⟨Z1785,Z5746,Z1785,Z1785⟩,⟨(R u102 Z2796 102),Z6826,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z7656,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5041 u42 42) u106 106),Z980,Z980⟩,⟨Z2203,Z6040,Z2203,Z2203⟩,⟨Z3091,Z7036,Z3091,Z3091⟩⟩,⟨⟨Z364,(R (R (R Z4226 u42 42) u84 84) u106 106),Z364,Z364⟩,⟨(R u90 Z1317 90),(R Z5203 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7222 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z580,(R (R Z4665 u42 42) u106 106),Z580,Z580⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5406,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2633 113),Z6721,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7424,Z3420,Z3420⟩⟩,⟨⟨Z719,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z719,Z719⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2860,(R Z6884 u82 82),Z2860,Z2860⟩,⟨Z3649,Z7745,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7849,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4917 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1923 u103 103),(R Z5853 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2946 113),(R Z6913 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3884,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1074,(R Z5071 u84 84),Z1074,Z1074⟩,⟨Z2261,Z6148,Z2261,Z2261⟩,⟨Z3119,Z7108,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),Z4308,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5264 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z6484,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7260 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z608,(R Z4757 u72 72),Z608,Z608⟩,⟨(R Z1629 u30 30),(R (R Z5647 u112 112) u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2705 49),(R Z6758 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,Z7484,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4946,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5886 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u90 Z3004 90),Z6943,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4054 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5144 u112 112),Z1129,Z1129⟩,⟨Z2313,(R Z6216 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3163 127),Z7170,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4528 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1416 u26 26),(R (R Z5308 u84 84) u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2541,Z6596,Z2541,Z2541⟩,⟨Z3320,(R Z7292 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4782 u72 72) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R (R Z5725 u42 42) u103 103) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6789,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,Z7630,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3817,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z960,(R Z5008 u112 112),Z960,Z960⟩,⟨(R Z2107 u42 42),Z5984,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),Z7000,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4164 u42 42) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R Z5187 u112 112) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2352,Z6292,Z2352,Z2352⟩,⟨(R u94 Z3210 94),(R Z7192 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4650 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1478 94),Z5368,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2575 113),Z6688,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z7357,Z3378,Z3378⟩⟩,⟨⟨(R Z695 u30 30),(R Z4853 u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1799 100),(R Z5750 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6840,Z2806,Z2806⟩,⟨Z3617,Z7674,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z5048 u120 120),Z990,Z990⟩,⟨Z2211,Z6064,Z2211,Z2211⟩,⟨Z3096,(R Z7041 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4246 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),(R Z5207 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2466,Z6436,Z2466,Z2466⟩,⟨(R u63 Z3247 63),(R Z7226 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R (R Z4710 u112 112) u120 120),Z586,Z586⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5417,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2645,Z6729,Z2645,Z2645⟩,⟨Z3439,Z7429,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),(R Z4893 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1859 100),(R Z5837 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6891,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3666,Z7761,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4924 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5859 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2955 113),Z6919,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3982 u72 72) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1083,Z5087,Z1083,Z1083⟩,⟨(R (R Z2268 u36 36) u42 42),Z6164,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3123,Z7115,Z3123,Z3123⟩⟩,⟨⟨Z459,(R Z4356 u112 112),Z459,Z459⟩,⟨Z1393,(R (R (R Z5288 u84 84) u103 103) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7271 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z614,(R (R Z4764 u72 72) u112 112),Z614,Z614⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5652,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2713 49),(R Z6762 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3510,Z7488,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u26 26),Z4951,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1970 102),Z5930,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3024 63),Z6970,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,(R Z4090 u103 103),Z258,Z258⟩,⟨(R u88 Z1156 88),(R (R (R Z5165 u42 42) u103 103) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2319,(R Z6232 u82 82),Z2319,Z2319⟩,⟨Z3175,(R Z7175 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),(R Z4542 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1424 90),(R Z5312 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2545 49),Z6616,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z7304,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5731 u103 103),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2755,Z6816,Z2755,Z2755⟩,⟨Z3581,Z7644,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5029 u42 42) u103 103) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),Z6008,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3079,Z7028,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,(R Z5191 u120 120),Z1248,Z1248⟩,⟨(R (R Z2373 u38 38) u42 42),Z6316,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3218 94),(R Z7198 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z565,(R (R Z4654 u42 42) u106 106),Z565,Z565⟩,⟨Z1499,(R Z5396 u103 103),Z1499,Z1499⟩,⟨(R u49 Z2596 49),Z6704,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,Z7390,Z3394,Z3394⟩⟩,⟨⟨(R u94 Z705 94),(R Z4858 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1846 100),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2815 63),Z6847,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,Z7681,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3864,Z147,Z147⟩,⟨Z1023,(R Z5053 u112 112),Z1023,Z1023⟩,⟨Z2218,Z6084,Z2218,Z2218⟩,⟨Z3105,(R Z7049 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),Z4268,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5239 u84 84) u103 103),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2477,Z6446,Z2477,Z2477⟩,⟨(R u127 Z3251 127),(R Z7232 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z591,(R Z4733 u72 72),Z591,Z591⟩,⟨(R u94 Z1550 94),Z5602,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2660,Z6736,Z2660,Z2660⟩,⟨Z3458,Z7433,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5841 u42 42) u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2912,Z6898,Z2912,Z2912⟩,⟨Z3682,Z7767,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R Z4933 u84 84) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1958 102),(R Z5864 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2965,Z6929,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1105 88),Z5125,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u100 Z2288 100),(R Z6176 u82 82),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3128 63),Z7132,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4456 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1401,(R (R (R (R Z5294 u42 42) u84 84) u106 106) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2533 113),Z6560,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7284 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R (R Z4768 u72 72) u84 84),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2724,Z6769,Z2724,Z2724⟩,⟨Z3524,Z7577,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u26 26),(R Z4987 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2001 u40 40),Z5950,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),Z6977,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z271 u38 38),Z4128,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1162 88),(R Z5171 u103 103),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2340,Z6256,Z2340,Z2340⟩,⟨Z3188,(R Z7182 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1432 90),Z5346,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2549 49),Z6656,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7333,Z3352,Z3352⟩⟩,⟨⟨Z671,(R Z4827 u72 72),Z671,Z671⟩,⟨(R u100 Z1754 100),(R (R (R Z5735 u42 42) u106 106) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2774 u38 38),Z6821,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,Z7649,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z973,(R (R Z5037 u42 42) u106 106),Z973,Z973⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z3085,Z7032,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z320 15),(R Z4192 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R Z5197 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6340,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),(R Z7217 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z574,(R (R (R Z4659 u42 42) u106 106) u112 112),Z574,Z574⟩,⟨(R u94 Z1530 94),(R (R (R Z5400 u42 42) u106 106) u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2621 113),(R Z6714 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7397,Z3412,Z3412⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4882 u72 72) u103 103),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5824 u103 103) u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2829,Z6879,Z2829,Z2829⟩,⟨Z3639,Z7686,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1048,(R Z5060 u84 84),Z1048,Z1048⟩,⟨Z2237,(R Z6104 u82 82),Z2237,Z2237⟩,⟨Z3111,Z7056,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4287 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,(R Z5246 u84 84),Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z7236 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z599,(R Z4740 u72 72),Z599,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5625 u42 42) u103 103) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,Z6746,Z2669,Z2669⟩,⟨Z3464,Z7451,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),(R Z4903 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R (R Z5845 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R Z6902 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3697,Z7815,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,Z7845,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4913 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),(R Z6909 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3881,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1070,(R Z5067 u84 84),Z1070,Z1070⟩,⟨Z2248,Z6132,Z2248,Z2248⟩,⟨Z3116,Z7080,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R Z4304 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5257 u84 84),Z1381,Z1381⟩,⟨(R u49 Z2520 49),Z6474,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3262 127),(R Z7254 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z605,(R Z4749 u72 72),Z605,Z605⟩,⟨Z1606,(R (R Z5636 u42 42) u106 106),Z1606,Z1606⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6752 u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3491,Z7480,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4941,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5872 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6937,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4038 u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u88 Z1116 88) 94),(R Z5140 u103 103),(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2303,(R Z6200 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z7163,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R Z4522 u103 103),Z486,Z486⟩,⟨Z1412,(R (R Z5299 u84 84) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2538 113),Z6584,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7289 u82 82),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4778 u72 72) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5702 u112 112) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6781,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,Z7623,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z939,Z5000,Z939,Z939⟩,⟨Z2099,Z5972,Z2099,Z2099⟩,⟨(R u127 Z3057 127),Z6996,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4160 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5176 u42 42) u106 106),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R Z3201 u30 30),(R Z7187 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4646 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,Z5361,Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z6676,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,Z7340,Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4837 u72 72),Z689,Z689⟩,⟨(R Z1786 u36 36),(R (R Z5747 u112 112) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2797,Z6827,Z2797,Z2797⟩,⟨Z3614,Z7662,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,(R Z5044 u120 120),Z984,Z984⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z3093,(R Z7037 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4228 u42 42) u84 84) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1318 90),(R (R Z5204 u84 84) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3240 63),(R Z7223 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z581,(R (R Z4668 u42 42) u106 106),Z581,Z581⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5411,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2634 113),Z6726,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7425,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5833 u103 103) u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2870,Z6885,Z2870,Z2870⟩,⟨Z3661,Z7756,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,Z7850,(R u1 Z15 1)⟩,⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5854 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R Z5072 u84 84),Z1075,Z1075⟩,⟨(R (R Z2263 u36 36) u42 42),Z6152,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3120,Z7109,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4312,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5266 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z6488,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7262 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z611,(R (R Z4760 u72 72) u103 103),Z611,Z611⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5648 u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R Z6759 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7485,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4948 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),Z5890,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z3006 90),Z6945,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z244,Z4060,Z244,Z244⟩,⟨Z1148,(R Z5145 u120 120),Z1148,Z1148⟩,⟨Z2314,(R Z6220 u82 82),Z2314,Z2314⟩,⟨(R u127 Z3164 127),Z7171,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4530,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1420 u26 26),(R (R Z5309 u84 84) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2542 49),Z6600,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4783 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5726 u103 103),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6790,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,Z7631,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z961,(R Z5009 u120 120),Z961,Z961⟩,⟨(R Z2108 u42 42),Z5992,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,Z7007,Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4174 u112 112),Z300,Z300⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z5188 u112 112),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2358,Z6301,Z2358,Z2358⟩,⟨(R u94 Z3212 94),(R Z7193 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4651 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1479 94),Z5371,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2593 u82 82),Z6692,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩,⟨⟨(R Z697 u30 30),(R Z4854 u72 72),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1800 100),(R Z5751 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2808 63),Z6843,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,Z7678,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),Z5050,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨Z3097,(R Z7043 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z406,(R Z4249 u84 84),Z406,Z406⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5221 u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2470,Z6440,Z2470,Z2470⟩,⟨(R u127 Z3248 127),(R Z7228 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z587,(R Z4718 u112 112),Z587,Z587⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R (R Z5490 u42 42) u106 106) u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2647,Z6730,Z2647,Z2647⟩,⟨Z3452,Z7430,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4894 u72 72) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1860 100),(R (R Z5838 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6893,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3668,Z7762,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4926 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1955 102),(R Z5860 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2956 113),Z6920,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3986 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1086,Z5116,Z1086,Z1086⟩,⟨(R u100 Z2276 100),Z6166,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3124,Z7116,Z3124,Z3124⟩⟩,⟨⟨Z460,Z4422,Z460,Z460⟩,⟨Z1394,(R (R Z5291 u84 84) u103 103),Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7278 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z615,(R (R Z4765 u72 72) u120 120),Z615,Z615⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5655 u103 103),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2717 49),(R Z6763 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,Z7568,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z886 u26 26),Z4980,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1975 102),Z5934,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3025 63),Z6972,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z261,(R (R Z4093 u42 42) u106 106),Z261,Z261⟩,⟨(R u88 Z1158 88),(R Z5166 u103 103),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨Z3177,(R Z7176 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z517 15),(R Z4543 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1426,Z5341,Z1426,Z1426⟩,⟨(R u49 Z2546 49),Z6620,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4795 u72 72) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5732 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2764,Z6817,Z2764,Z2764⟩,⟨Z3585,Z7646,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z5030 u103 103),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),Z6012,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3080,Z7029,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z309 15),(R Z4189 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z5192,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2382 102),Z6328,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3219 94),(R Z7199 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z567,(R (R Z4656 u42 42) u106 106),Z567,Z567⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5397 u42 42) u106 106),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2597 49),Z6708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7392,Z3395,Z3395⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4877 u72 72) u103 103),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1847 100),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2820 63),Z6875,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3633,Z7682,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z1025,(R Z5054 u120 120),Z1025,Z1025⟩,⟨Z2219,Z6088,Z2219,Z2219⟩,⟨Z3106,(R Z7050 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z415 1),(R Z4284 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2478 u40 40),Z6447,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7233 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z593,(R (R Z4734 u72 72) u84 84),Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2662,Z6738,Z2662,Z2662⟩,⟨Z3460,Z7448,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4899 u72 72) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1864 100),(R (R Z5842 u42 42) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2914 49),Z6899,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3684,Z7768,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R Z4934 u84 84) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),(R Z5867 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2966,Z6930,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1106 88),Z5126,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6184 u82 82),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3137 63),Z7134,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4484 u103 103),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1402,(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),Z1402,Z1402⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z7285 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4771 u72 72) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5687 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6774,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7595,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z4988 u120 120),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5956,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4138,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,(R (R Z5172 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨Z3189,(R Z7183 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4634 u103 103) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1433 90),(R Z5348 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2550 49),Z6660,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z7335,Z3353,Z3353⟩⟩,⟨⟨Z676,(R (R (R Z4831 u42 42) u72 72) u106 106),Z676,Z676⟩,⟨Z1765,(R (R Z5736 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6823,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,Z7650,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z974,(R (R (R Z5038 u42 42) u106 106) u112 112),Z974,Z974⟩,⟨Z2191,Z6028,Z2191,Z2191⟩,⟨Z3086,Z7033,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),(R Z4202 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z5200 u84 84) u103 103),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨Z3224,(R Z7218 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z576,(R (R (R Z4660 u42 42) u106 106) u112 112),Z576,Z576⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R Z5401 u42 42) u106 106),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2622 113),Z6715,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,Z7411,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5826 u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2847 127),Z6881,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,Z7687,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3875,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1051,(R Z5061 u84 84),Z1051,Z1051⟩,⟨Z2238,Z6108,Z2238,Z2238⟩,⟨Z3112,Z7065,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4288 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2511 49),Z6460,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7237 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z600,(R (R (R Z4744 u42 42) u72 72) u106 106),Z600,Z600⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5626 u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),Z6747,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,Z7452,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z4904 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R (R Z5846 u42 42) u106 106),Z1886,Z1886⟩,⟨(R u49 Z2926 49),(R Z6904 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3699,Z7833,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7846,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z4914 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R Z6911 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3882,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1071,(R (R Z5069 u84 84) u112 112),Z1071,Z1071⟩,⟨Z2249,Z6136,Z2249,Z2249⟩,⟨Z3117,Z7081,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z446 65),Z4305,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5260 u84 84) u103 103),Z1382,Z1382⟩,⟨(R u49 Z2521 49),Z6476,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3263 127),(R Z7255 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z606,(R (R Z4751 u72 72) u84 84),Z606,Z606⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5637 u42 42) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2700,(R Z6754 u82 82),Z2700,Z2700⟩,⟨Z3493,Z7481,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4944 u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5874,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6941,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4042 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u88 Z1117 88) 94),(R (R Z5141 u42 42) u106 106),(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2304,(R Z6204 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3153 127),Z7165,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4525 u42 42) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,(R Z5301 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2539 113),Z6588,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7290 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5703 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,Z7625,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R Z5004 u103 103),Z940,Z940⟩,⟨(R Z2104 u42 42),Z5980,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4161 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R Z5177 u42 42) u106 106),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R Z7189 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4648 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1470 u30 30),(R Z5365 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),Z6680,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7341,Z3375,Z3375⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4842 u42 42) u72 72) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1788 u36 36),(R Z5748 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2799 102),Z6828,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3615,Z7665,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,Z5046,Z985,Z985⟩,⟨Z2209,Z6053,Z2209,Z2209⟩,⟨Z3094,(R Z7038 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4238 u84 84) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5205 u84 84) u120 120),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7224 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z584,(R (R Z4672 u42 42) u106 106),Z584,Z584⟩,⟨(R u94 Z1541 94),(R Z5413 u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2635 113),Z6727,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z7426,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5834 u103 103) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2880 u40 40),Z6886,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3663,Z7759,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7852,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4920,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5855,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6916 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1076,(R (R Z5081 u42 42) u106 106),Z1076,Z1076⟩,⟨(R (R Z2264 u36 36) u42 42),Z6156,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3121,Z7110,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4342 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5267 u84 84),Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z6492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z7263 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z612,(R (R (R Z4761 u42 42) u72 72) u106 106),Z612,Z612⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5649 u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2707 49),(R Z6760 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z7486,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4949 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),Z5914,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u90 Z3009 90),Z6959,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,⟨(R Z1153 u24 24),Z5146,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2317,(R Z6224 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z7172,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4538 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1421 90),(R (R Z5310 u84 84) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2543 49),Z6608,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,Z7297,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),(R Z4788 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5728 u103 103) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2750,Z6791,Z2750,Z2750⟩,⟨Z3575,Z7632,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z964 u84 84),Z5010,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2121,Z5996,Z2121,Z2121⟩,⟨Z3071,Z7025,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),(R Z4180 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,(R Z5189 u112 112),Z1235,Z1235⟩,⟨Z2364,Z6304,Z2364,Z2364⟩,⟨(R u94 Z3213 94),(R Z7196 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4652 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z5390 u42 42) u103 103) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3392,Z7360,Z3392,Z3392⟩⟩,⟨⟨Z702,(R (R Z4855 u72 72) u112 112),Z702,Z702⟩,⟨(R Z1817 u103 103),(R (R (R Z5817 u42 42) u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2811 63),Z6845,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,Z7679,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z992 u24 24),(R (R Z5051 u112 112) u120 120),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2214,Z6072,Z2214,Z2214⟩,⟨Z3099,(R Z7045 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z408 1),(R Z4251 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5235 u84 84),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2475 u40 40),Z6444,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7229 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,(R Z4720 u112 112),Z588,Z588⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5600 u103 103),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2654,(R Z6731 u82 82),Z2654,Z2654⟩,⟨Z3455,Z7431,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),(R Z4896 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R (R Z5839 u42 42) u106 106) u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6896,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3670,Z7764,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z4929 u84 84) u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1956 102),Z5862,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2958 113),Z6922,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3998 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1095,(R (R Z5120 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u100 Z2277 100),Z6168,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3125 63),Z7117,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z470,Z4426,Z470,Z470⟩,⟨Z1399,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1399,Z1399⟩,⟨(R u113 Z2531 113),Z6552,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z7281 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z616,(R Z4766 u72 72),Z616,Z616⟩,⟨(R u88 Z1649 88),(R (R Z5656 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2718 49),Z6764,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3521,Z7573,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,(R Z4983 u103 103),Z887,Z887⟩,⟨Z1989,Z5938,Z1989,Z1989⟩,⟨(R u63 Z3031 63),Z6974,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4096 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z5169 u103 103) u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2326,Z6244,Z2326,Z2326⟩,⟨Z3182,(R Z7178 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z518 15),Z4546,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R Z5344 u103 103),Z1427,Z1427⟩,⟨(R u49 Z2547 49),Z6624,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7306,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),(R Z4797 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5733 u42 42) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2766,Z6819,Z2766,Z2766⟩,⟨Z3586,Z7647,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z969,(R Z5034 u103 103),Z969,Z969⟩,⟨(R Z2134 u106 106),Z6016,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,Z7030,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z315 15),(R Z4190 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R Z5195 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2383 102),Z6332,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3221 94),(R Z7201 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z569,(R (R (R Z4657 u42 42) u106 106) u112 112),Z569,Z569⟩,⟨(R u94 Z1528 94),(R (R Z5398 u42 42) u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2598 49),Z6712,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7395,Z3397,Z3397⟩⟩,⟨⟨Z708,(R (R (R Z4879 u72 72) u103 103) u112 112),Z708,Z708⟩,⟨(R u100 Z1848 100),(R (R (R Z5822 u42 42) u103 103) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2824 63),Z6876,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,Z7684,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨Z1045,Z5056,Z1045,Z1045⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨Z3108,(R Z7051 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4285 u42 42) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R (R Z5243 u84 84) u112 112),Z1341,Z1341⟩,⟨(R Z2479 u40 40),Z6448,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3254 127),(R Z7234 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z594,(R Z4735 u72 72),Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5605 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3462,Z7449,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4900 u72 72) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1868 100),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2917 49),Z6900,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3686,Z7808,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R Z4935 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1960 102),(R (R Z5869 u112 112) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2986 u42 42),Z6931,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1110 94),(R (R Z5131 u42 42) u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2295,(R Z6185 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z7135,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4500 u112 112),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1403,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2535 113),Z6568,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7286 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4773 u72 72) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5688 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6776,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z7596,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4989,Z922,Z922⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z6979,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4142,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1181,(R (R Z5173 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2343,Z6264,Z2343,Z2343⟩,⟨Z3194,(R Z7184 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4636 u103 103) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1436 90),(R Z5349 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨Z678,(R Z4832 u72 72),Z678,Z678⟩,⟨Z1782,(R (R Z5737 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2778 u38 38),Z6824,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,Z7651,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R (R (R Z5039 u42 42) u106 106) u120 120),Z978,Z978⟩,⟨Z2193,Z6032,Z2193,Z2193⟩,⟨Z3087,Z7034,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z343 79),(R Z4210 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6348,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7219 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z578,(R (R (R Z4662 u42 42) u106 106) u120 120),Z578,Z578⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5402 u42 42) u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2623 113),Z6716,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7420,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1853 100),(R Z5827 u103 103),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2850 127),Z6882,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7736,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3878,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1053,(R Z5062 u84 84),Z1053,Z1053⟩,⟨Z2240,Z6112,Z2240,Z2240⟩,⟨Z3113,Z7067,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5254 u84 84) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z6464,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R Z7249 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z602,(R Z4745 u72 72),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5630 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6748 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,Z7459,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),Z4905,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6905 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3701,Z7835,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30788 ok30788)
