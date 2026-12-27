import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s32875 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 846764701413228684) (lf 1966192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545760) (lf 1098983324787834936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 127554355527716) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3359055) (lf 9731907717) (lf 9731907717)) (node (lf 12282290311) (lf 123159530176596) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 1062964973599031378) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 7674755362948341383224) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 12550824083) (lf 860277698176778252) (lf 12550824083) (lf 12550824083)) (node (lf 16443416725) (lf 8560199052099731406856) (lf 16443416725) (lf 16443416725)) (node (lf 66528306077753) (lf 9003056054142271029322) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 1277980) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 1062939679261450276) (lf 136901614297241) (lf 136901614297241)) (node (lf 876645) (lf 6567806583544469602324) (lf 876645) (lf 876645)) (lf 2105583))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 1468220762757849094) (lf 909834883244310596) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9224444023324234301610) (lf 8707773021182350671910) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 127555698213028) (lf 8043744299713359953998) (lf 127555698213028) (lf 127555698213028)) (node (lf 7584096337) (lf 1099008064269221996) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 7674728343549600366652) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1179664) (lf 10134659219) (lf 10134659219)) (node (lf 16443138197) (lf 14966423564) (lf 16443138197) (lf 16443138197)) (node (lf 16711950551) (lf 7231862344203410636812) (lf 16711950551) (lf 16711950551)) (lf 16712114361)) (node (node (lf 88520954912905) (lf 123155772080156) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 860288695306485802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181)) (lf 8658067521))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 6509830169) (lf 138550143057966) (lf 6509830169) (lf 6509830169)) (node (lf 5302214667) (lf 945864786217418822) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 8707755008982864412714) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771370446980) (lf 3309929) (lf 85771370446980) (lf 85771370446980)) (node (lf 128654538793098) (lf 630578720997998600) (lf 128654538793098) (lf 128654538793098)) (node (lf 50033618231379) (lf 7453151213295266594824) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 8707755023276515573828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046451145187332) (lf 131951059927056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1098981675520786580) (lf 882810540257738772) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 67626072629275) (lf 103363488743436) (lf 67626072629275) (lf 67626072629275)) (lf 16846250171)) (node (node (lf 6107389979) (lf 105565330604086) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 1062942977796333610) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 97867541135396) (lf 16443547813) (lf 16443547813)) (lf 17248821441))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 19596091396) (lf 117660629778496) (lf 19596091396) (lf 19596091396)) (node (lf 7315480589) (lf 1062960575552520266) (lf 7315480589) (lf 7315480589)) (node (lf 62129856946281) (lf 127555295051826) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 909832137216704520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954121427) (lf 7674674271766769500168) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147447) (lf 8560199086184591867974) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 138548666662936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 860285396368900132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 114358605185036) (lf 778327) (lf 778327)) (lf 141304224653501)) (node (node (lf 33537319477269) (lf 136351925076026) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091037) (lf 1098983324385181746) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 9002857874867945439268) (lf 15503777959) (lf 15503777959)) (lf 3457297)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 221207) (lf 117661569302606) (lf 221207) (lf 221207)) (node (lf 1459221260487139332) (lf 945860937725395004) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 8255266891) (lf 9003056033251550101540) (lf 8255266891) (lf 8255266891))) (node (node (lf 1138699) (lf 3539279) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 123159664394326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297862) (lf 15570821224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011597586640) (lf 7748569360841078079544) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 860288693293219852) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 8707800026287440527368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 134154378182736) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 119857237147676) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 1004410480183771174) (lf 1515673) (lf 1515673)) (node (lf 942187) (lf 7748434233061047418900) (lf 942187) (lf 942187)) (lf 2056431))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 1564823) (lf 131956025983066) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 13154902084) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 129753513033766) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127555698196616) (lf 9298140915524447191126) (lf 127555698196616) (lf 127555698196616)) (node (lf 12396716473473078771728) (lf 6272523563778688778248) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 7674737350748855124028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 119856431841296) (lf 12013723795) (lf 12013723795)) (node (lf 12416491669) (lf 1062926485121916940) (lf 12416491669) (lf 12416491669)) (node (lf 15101239449) (lf 8707601870102859120652) (lf 15101239449) (lf 15101239449)) (lf 9445854497302812360888)) (node (node (lf 12416393365) (lf 100067235512366) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 891817740988891178) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 114359142055956) (lf 7315693605) (lf 7315693605)) (lf 8657969249))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 10805813401) (lf 119858981978166) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 14966898758) (lf 120410416439435) (lf 120410416439435)) (node (lf 110620845065368920025317422) (lf 8707800044979138199594) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3154255887) (lf 3260781) (lf 3154255887) (lf 3154255887)) (node (lf 3154468903) (lf 860277697908342792) (lf 3154468903) (lf 3154468903)) (node (lf 12470404365078758055954) (lf 90169080578056) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 139104933028053) (lf 8707773037675025088580) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312403) (lf 95667712540696) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 909808494965243924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 7453367388276404027404) (lf 138003407855819) (lf 138003407855819)) (lf 68727732084845)) (node (node (lf 12550643867) (lf 117659958689846) (lf 12550643867) (lf 12550643867)) (node (lf 1423172670715281436) (lf 891817741525762098) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449944167) (lf 7453313358275015016484) (lf 7449944167) (lf 7449944167)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 160535408844804) (lf 136352327729216) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315431437) (lf 945870277333106768) (lf 7315431437) (lf 7315431437)) (node (lf 7584194641) (lf 7305757431078695960632) (lf 7584194641) (lf 7584194641))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 1004418174752014344) (lf 7583834129) (lf 7583834129)) (node (lf 1089990970954113170) (lf 7674692286165279014920) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130791) (lf 8560226107782356140102) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 8043645190834743672856) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 891817740586237988) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 127552744914956) (lf 1827031) (lf 1827031)) (lf 1153060609606975676)) (node (node (lf 10478020867438799962124) (lf 116561118134336) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516155) (lf 909832140437930040) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 8707745998485074772004) (lf 66528037642341) (lf 66528037642341)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 778263) (lf 136353267253326) (lf 778263) (lf 778263)) (node (lf 15302434948) (lf 1044940129527726140) (lf 15302434948) (lf 15302434948)) (node (lf 16846266603) (lf 7231970444888118886438) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3277139) (lf 2885902347) (lf 2885902347)) (node (lf 12416508041) (lf 123159932829786) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092016033906830) (lf 15838576735) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 9002947957855609290808) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155217544) (lf 8264825971336519286800) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416606373) (lf 891789698409218060) (lf 12416606373) (lf 12416606373)) (node (lf 14430134423) (lf 8707908112678497615880) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 129756465823826) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428900450345598996) (lf 138548935098396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711688377) (lf 1004418176765280294) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885)) (lf 2023647))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 138553498501216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126458200178887) (lf 1044942872669577284) (lf 126458200178887) (lf 126458200178887)) (node (lf 1135039063399416036) (lf 8560118005998136262698) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946296333) (lf 3514795) (lf 1946296333) (lf 1946296333)) (node (lf 1342130966160039946) (lf 105015306608690) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 132506252353681) (lf 76974940848136) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867093) (lf 8707800054874742849596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 138548129792016) (lf 14161436819) (lf 14161436819)) (node (lf 16443220133) (lf 747678908379611156) (lf 16443220133) (lf 16443220133)) (node (lf 123159665344664) (lf 97865930522636) (lf 123159665344664) (lf 123159665344664)) (lf 8255135803)) (node (node (lf 12416393353) (lf 113261375242286) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109979) (lf 936853737262678058) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 17249050865))) (node (node (node (lf 2617434119) (lf 3178813) (lf 2617434119) (lf 2617434119)) (node (lf 10805780625) (lf 8043744286519220420662) (lf 10805780625) (lf 10805780625)) (node (lf 128656686538890) (lf 1062958370959122502) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194287) (lf 103366038880306) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3441009) (lf 5301723143) (lf 5301723143)) (node (lf 61026049777679) (lf 765686709819359240) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 7453250292487068925960) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 8707800059272789360708) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537345173) (lf 1245208) (lf 10537345173) (lf 10537345173)) (node (lf 101717107859607) (lf 12819005460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868874) (lf 8707745985290935238668) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 70926889558077)) (node (node (lf 12550627467) (lf 136351656640566) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 945860937054306354) (lf 12953559227) (lf 12953559227)) (node (lf 16040927463) (lf 8707691955289546227748) (lf 16040927463) (lf 16040927463)) (lf 3293443))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 9298239982621621616704) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 1044949469739343952) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184976) (lf 8560136028093227171896) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 167133284139024) (lf 14966390792) (lf 167133284139024) (lf 167133284139024)) (node (lf 64327135158293) (lf 7305793433487435923464) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 9003074066341757288518) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 119856968712216) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 945860936114782244) (lf 1515703) (lf 1515703)) (node (lf 1585320401457250336) (lf 9003074034455920082956) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 1056887)) (node (node (lf 103914386186381) (lf 131954281152576) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 1004418177973239864) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 8560199067492894195748) (lf 136905372803303) (lf 136905372803303)) (lf 3424537)))) (node (node (node (node (lf 80273610948740) (lf 3227943) (lf 80273610948740) (lf 80273610948740)) (node (lf 1319055) (lf 131955623329876) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 891820491177246788) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3408215) (lf 10403029131) (lf 10403029131)) (node (lf 15637880997) (lf 131956428636256) (lf 15637880997) (lf 15637880997)) (node (lf 5436465169) (lf 16376389748) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 129754720993336) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 95667175669776) (lf 5570207763) (lf 5570207763)) (node (lf 12685041813) (lf 945832893937762316) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 81373255860236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 9003074085033454960744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893333) (lf 113260167282716) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 1044926379995160614) (lf 33539064487979) (lf 33539064487979)) (node (lf 133056612319460) (lf 8560136008302017871892) (lf 133056612319460) (lf 133056612319460)) (lf 9445859000902036996286))) (node (node (node (lf 10000375941) (lf 3309875) (lf 10000375941) (lf 10000375941)) (node (lf 4362346525) (lf 7084369475098456277038) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442438) (lf 1098986074036666436) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554371817700) (lf 107763548586026) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204361715851) (lf 115461539487826) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069898670224) (lf 6272559592575707807752) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250566740) (lf 8707908141265799938108) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 116557896908816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675520901284) (lf 801722103908155412) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136354475966616) (lf 101164465455116) (lf 136354475966616) (lf 136354475966616)) (lf 16980598971)) (node (node (lf 1946378251) (lf 131953073193006) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 14966669354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 9003074038853966594068) (lf 16443613413) (lf 16443613413)) (lf 17249018081))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 15100813457) (lf 138550948364346) (lf 15100813457) (lf 15100813457)) (node (lf 7315529803) (lf 13557555274) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 111062620389426) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3178869) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 882810539452432392) (lf 131403384971407) (lf 131403384971407)) (node (lf 133604958691475) (lf 6936777487219280986120) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618513108) (lf 134153572876356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312389) (lf 119856968712216) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 1044916484390510612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 111060070252556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020102025498824900668)) (node (node (lf 1286173) (lf 113262180548666) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 1044940128856637490) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 7674692301558441803812) (lf 16040911047) (lf 16040911047)) (lf 3260681))) (node (node (node (lf 84122371432583) (lf 3162443) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324114369164140550) (lf 123159127523406) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 131405666967755) (lf 14093639762) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347177) (lf 107764488110136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378164162030886930) (lf 1062924286098661384) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14295916693) (lf 108860778528776) (lf 14295916693) (lf 14295916693)) (node (lf 9150697582724241866934) (lf 115462277578826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 95667980976156) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 14966620196) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821457) (lf 8707601874500905631764) (lf 17248821457) (lf 17248821457)) (lf 974943)) (node (node (lf 103914386137229) (lf 1736788) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575929) (lf 1044940129259290680) (lf 4362575929) (lf 4362575929)) (node (lf 16175145189) (lf 8560226089090658467876) (lf 16175145189) (lf 16175145189)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 846763051944411276) (lf 2031736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151776) (lf 882810542942093372) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 3408207) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 131955623329876) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 1062964968028889170) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587536) (lf 111063023042616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817677) (lf 3441023) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308986035) (lf 738667311078342668) (lf 16308986035) (lf 16308986035)) (node (lf 134704470204565) (lf 8707773004689676255240) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515496) (lf 9003074068540780544074) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 113260167282716) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 1062972118612672548) (lf 1581241) (lf 1581241)) (node (lf 942181) (lf 6936741465019331723284) (lf 942181) (lf 942181)) (lf 2105567))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 1564827) (lf 136353804124246) (lf 1564827) (lf 1564827)) (node (lf 1468229558850871302) (lf 936856481008582724) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1941613) (lf 114360350015526) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 127554490237064) (lf 8265105228598277226574) (lf 127554490237064) (lf 127554490237064)) (node (lf 6510223377) (lf 1099008066416705644) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 107764756545596) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 113259361976336) (lf 10403094675) (lf 10403094675)) (node (lf 12685090981) (lf 1044940126306500620) (lf 12685090981) (lf 12685090981)) (node (lf 15101255833) (lf 7453223273088327909388) (lf 15101255833) (lf 15101255833)) (lf 17249018089)) (node (node (lf 10805780629) (lf 131951865233436) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 860290894329774122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 8707754996888236507156) (lf 7047258149) (lf 7047258149)) (lf 8658034801))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 4362346513) (lf 105565330604086) (lf 4362346513) (lf 4362346513)) (node (lf 58829174300683) (lf 945864779774967878) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584210991) (lf 8560199070791429079082) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798148) (lf 3342697) (lf 85771571798148) (lf 85771571798148)) (node (lf 128655344099466) (lf 666607515869544456) (lf 128655344099466) (lf 128655344099466)) (node (lf 63227757764691) (lf 81372987424776) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 9002902928456405270596) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 882786897200971796) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 8560136003903971360780) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16846119099)) (node (node (lf 85232590957988797898440714) (lf 1490998) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 1098983323848310826) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845)) (lf 9482761497348356702400))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 19596607525) (lf 119859653066816) (lf 19596607525) (lf 19596607525)) (node (lf 7315529797) (lf 1062960569982378058) (lf 7315529797) (lf 7315529797)) (node (lf 62129722695761) (lf 129754318340146) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3375481) (lf 13892706439) (lf 13892706439)) (node (lf 4362461201) (lf 909801897895477256) (lf 4362461201) (lf 4362461201)) (node (lf 981902380739747986) (lf 8707691939896383438856) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986798679) (lf 8707773038774536716358) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 6715398552731947221016) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 882810541331480612) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 8560226075896518934540) (lf 778319) (lf 778319)) (lf 139104664527037)) (node (node (lf 33537050976269) (lf 138550948364346) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 860290895269298232) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9076870068535266164902) (lf 7453367401470543560740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)))) (node (node (node (node (lf 1161938600137375748) (lf 3195173) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 125908377182341) (lf 12819333180) (lf 125908377182341) (lf 125908377182341)) (node (lf 8255266859) (lf 9003074047650059616292) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885787659) (lf 3244369) (lf 2885787659) (lf 2885787659)) (node (lf 12416508069) (lf 131955757547606) (lf 12416508069) (lf 12416508069)) (node (lf 8191291231262545068174) (lf 15570108511) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 114361557975096) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 83572547584016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133603213598867) (lf 860290892316508172) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 115457848393736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 8707908152260916215888) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (node (lf 2039993) (lf 891803992060379174) (lf 2039993) (lf 2039993)) (node (lf 1594336947366314084) (lf 97866467393556) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2056415))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 1826967) (lf 136354072559706) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 13154115652) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 9003074048749571244070) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9150593986731289870426) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 6789032397843495747592) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 8707755018878469062716) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (node (lf 16443187365) (lf 1098983321835044876) (lf 16443187365) (lf 16443187365)) (node (lf 16711852185) (lf 9002749775282748817420) (lf 16711852185) (lf 16711852185)) (lf 8389615723)) (node (node (lf 101715631349897) (lf 102266258800686) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393259) (lf 891806191083634730) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 8560226080294565445652) (lf 7852564549) (lf 7852564549)) (lf 8657969217))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 10805813393) (lf 123157516910646) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 1044943978019749958) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 129753781469226) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3309933) (lf 5301739535) (lf 5301739535)) (node (lf 3154468879) (lf 738665112055087112) (lf 3154468879) (lf 3154468879)) (node (lf 12470512451469814947858) (lf 8707601867903835865096) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16980582645) (lf 9002920942854914785348) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525670547) (lf 100065759117336) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 936853735786283028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 7674728317161321299980) (lf 120410684874907) (lf 120410684874907)) (lf 68727732084797)) (node (node (lf 14698127515) (lf 119858981978166) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465914) (lf 909832140035276850) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047274567) (lf 7674674287159932289060) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351813) (lf 138551351017536) (lf 1351813) (lf 1351813)) (node (lf 1495254455284170764) (lf 13960208464) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 8657969257) (lf 7453331383668640809016) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140973577) (lf 3539321) (lf 1140973577) (lf 1140973577)) (node (lf 167130062766096) (lf 9127321608) (lf 167130062766096) (lf 167130062766096)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8707800060372300988486) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 8265006119719660945432) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 909832139095752740) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 129751768203276) (lf 1827023) (lf 1827023)) (lf 1153060609606910140)) (node (node (lf 10478020867438799912972) (lf 117660629778496) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516151) (lf 909828286174543928) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 9002893903664964468772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 138552290541646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259588) (lf 1062954528037240892) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726091) (lf 7674692302657953431590) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033385995) (lf 3293523) (lf 5033385995) (lf 5033385995)) (node (lf 15637880999) (lf 131956025983066) (lf 15637880999) (lf 15637880999)) (node (lf 1712209) (lf 15839518828) (lf 1712209) (lf 1712209)) (node (lf 8255332403) (lf 115461069619256) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 12416606357) (lf 909832137485139980) (lf 12416606357) (lf 12416606357)) (node (lf 16577650887) (lf 6051198665889813790732) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 134154512400466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598984) (lf 102265050841116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136902151184537) (lf 12819152934) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351)) (lf 2023615))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (node (lf 117661570228358) (lf 1062957277017636932) (lf 117661570228358) (lf 117661570228358)) (node (lf 1135039063399416036) (lf 8707691958588081111082) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342130966965346314) (lf 105015709261880) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131956429430990) (lf 8559919828922833928200) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681428) (lf 115461338054716) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220117) (lf 860280997248581652) (lf 16443220117) (lf 16443220117)) (node (lf 1117015867253227672) (lf 7231952416195958210572) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599027)) (node (node (lf 6789122479188201341064) (lf 116559910174766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 936842187357421610) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645)) (lf 17249050849))) (node (node (node (lf 4764917767) (lf 3277117) (lf 4764917767) (lf 4764917767)) (node (lf 12953329817) (lf 105565599039546) (lf 12953329817) (lf 12953329817)) (node (lf 128657491845258) (lf 1062972120894373958) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943823) (lf 7748515314347014651954) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3457393) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 860285394489851912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 93467615510536) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 115461874925636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268876933) (lf 113259898847256) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 9932890132) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 9002893890470824935436) (lf 999919527894007962) (lf 999919527894007962)) (lf 68727329366077)) (node (node (lf 14698111115) (lf 138550679928886) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 12819251250) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375)) (lf 3457287))) (node (node (node (lf 1188959098322862084) (lf 3260743) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628003266567) (lf 116562057658446) (lf 56628003266567) (lf 56628003266567)) (node (lf 100949364644900102929465358) (lf 1062963868517261392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 9002857885863061717048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1044940126038065160) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 7674728314962298044424) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 114362765934666) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 1004418176631062564) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 6125057704176870785044) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1056863)) (node (node (lf 88521223348365) (lf 136352327729216) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 12819300408) (lf 1564855) (lf 1564855)) (node (lf 16175145191) (lf 8707773020082839044132) (lf 16175145191) (lf 16175145191)) (lf 3490073)))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 1564833) (lf 136353669906516) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 891820484734795844) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 8707745999584586399782) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 15637717129) (lf 136354475212896) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192783) (lf 1062977068226936936) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 134152767569976) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 100065222246416) (lf 3422740499) (lf 3422740499)) (node (lf 16443220147) (lf 9395757068) (lf 16443220147) (lf 16443220147)) (node (lf 15101255893) (lf 8707529812508821061644) (lf 15101255893) (lf 15101255893)) (lf 17249018101)) (node (node (lf 101715094462601) (lf 116558702215196) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232307) (lf 1062940778773078054) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 7453367392674450538516) (lf 1876069) (lf 1876069)) (lf 2105473))) (node (node (node (lf 11074117765) (lf 3326259) (lf 11074117765) (lf 11074117765)) (node (lf 6509830173) (lf 9150404811357684154414) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 909835989198389318) (lf 1663051) (lf 1663051)) (node (lf 138554573168868) (lf 8707746001783609655338) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3342691) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129205167022219) (lf 1826879) (lf 129205167022219) (lf 129205167022219)) (node (lf 1080987069898670224) (lf 6567707497755597504520) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028083) (lf 9003056046445689634876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046451145187346) (lf 117657408552976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1098981675520901268) (lf 860288693830090772) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1794139) (lf 8560117989505461846028) (lf 1794139) (lf 1794139)) (lf 16846315739)) (node (node (lf 3959660571) (lf 136351119769646) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 1044940128319766570) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 91270471270436) (lf 15906676933) (lf 15906676933)) (lf 17249018049))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 15101075617) (lf 8265069188806141919290) (lf 15101075617) (lf 15101075617)) (node (lf 5436432397) (lf 13556768842) (lf 5436432397) (lf 5436432397)) (node (lf 16040714415) (lf 114361155321906) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3277173) (lf 13892722831) (lf 13892722831)) (node (lf 855780147877691534) (lf 882780300131205128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 97865662087176) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 8707908145663846449220) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 123155503644696) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1062954525352886292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 8560199054298754662412) (lf 1826911) (lf 1826911)) (lf 139105067245805)) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1062954527366152242) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 103365099356196) (lf 16040911015) (lf 16040911015)) (lf 3293449))) (node (node (node (lf 9731907719) (lf 3195211) (lf 9731907719) (lf 9731907719)) (node (lf 12282355879) (lf 131955220676686) (lf 12282355879) (lf 12282355879)) (node (lf 114912858300559) (lf 14966997074) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 8707746009480191049784) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550856883) (lf 1098983321566609416) (lf 12550856883) (lf 12550856883)) (node (lf 134704470319253) (lf 8707754990291166740488) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 127556905664586) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1044940127917113380) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101206689) (lf 9002749779680795328532) (lf 15101206689) (lf 15101206689)) (lf 115457138689183988937637950)) (node (node (lf 6936696433977169445004) (lf 1753174) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 1044936275599810616) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016101) (lf 8707800041680603316260) (lf 16712016101) (lf 16712016101)) (lf 3490077))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 846764701413179532) (lf 2064508) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1153027620231119008) (lf 891817742196850748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742795) (lf 134151425392676) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268844169) (lf 3457359) (lf 10268844169) (lf 10268844169)) (node (lf 15503515783) (lf 136353669906516) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717199) (lf 1062972121699680338) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837136) (lf 8560199078488010473528) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817673) (lf 3473791) (lf 114909770817673) (lf 114909770817673)) (node (lf 16308920467) (lf 860280996711710732) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 114358336749576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950943288) (lf 115462680232016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026202252887867526) (lf 116558702215196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 1098983323445657636) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 93468420816916) (lf 876647) (lf 876647)) (lf 2105535))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 1826971) (lf 138552827412566) (lf 1826971) (lf 1826971)) (node (lf 1468229559387742214) (lf 945863686705791044) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7584194667) (lf 8560226090190170095654) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279761125512) (lf 8265123247394833252438) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7583965201) (lf 5460866824533992112136) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 8560172059089269456956) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 116557896908816) (lf 12013707411) (lf 12013707411)) (node (lf 12685090965) (lf 1044912086343999500) (lf 12685090965) (lf 12685090965)) (node (lf 16711868569) (lf 90169349013516) (lf 16711868569) (lf 16711868569)) (lf 17249018041)) (node (node (lf 101715094446217) (lf 138548935098396) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648939) (lf 882810541734133802) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 111060607123476) (lf 7852630117) (lf 7852630117)) (lf 8658034785))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 8043645207327418089526) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694858) (lf 13289119814) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927727) (lf 114360618450986) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 1053944579064422538) (lf 860268901815189512) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618214931) (lf 8559955857719852957704) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662549) (lf 7674755369545411149892) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876947) (lf 7084252369413516525592) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 891817739512496148) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 9002857861673805905932) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9298289549712696230074)) (node (node (lf 10537361555) (lf 113261912113206) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 860288695843356722) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041038983332) (lf 6936804524210208047140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 160535408844804) (lf 123158187999296) (lf 160535408844804) (lf 160535408844804)) (node (lf 5436383245) (lf 1098989372571549770) (lf 5436383245) (lf 5436383245)) (node (lf 7584194665) (lf 134152364916786) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892968591) (lf 3424633) (lf 13892968591) (lf 13892968591)) (node (lf 7583834159) (lf 936823495659749384) (lf 7583834159) (lf 7583834159)) (node (lf 1089988771796639890) (lf 7231970428395444469768) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986667575) (lf 9002920943954426413126) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 7084333434206809341976) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 882795693293994020) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 8707800028486463782924) (lf 1843423) (lf 1843423)) (lf 1153060609606975724)) (node (node (lf 10477894764999764770828) (lf 1572928) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 882810542673657912) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 778267) (lf 123159127523406) (lf 778267) (lf 778267)) (node (lf 15302557893) (lf 12617244732) (lf 15302557893) (lf 15302557893)) (node (lf 7181262891) (lf 8707628905994274553894) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3162451) (lf 5033271307) (lf 5033271307)) (node (lf 11208532105) (lf 136353804124246) (lf 11208532105) (lf 11208532105)) (node (lf 8781650092566125297806) (lf 15571083368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 8560226100085774745656) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155233932) (lf 7084234350616960499728) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376620322962) (lf 882810539720867852) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14430134471) (lf 129751499767816) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 9003056057440805912656) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759285257) (lf 131951865233436) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 909818390569893926) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 8560090972305744085012) (lf 1892581) (lf 1892581)) (lf 2056383))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 1564815) (lf 131956428636256) (lf 1564815) (lf 1564815)) (node (lf 127007486173319) (lf 14966882372) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091627) (lf 97867943788586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3473761) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342104577880973322) (lf 9298276037806919712880) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085573265) (lf 6936606350433440595976) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306159701) (lf 111063291478076) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013756563) (lf 131951059927056) (lf 12013756563) (lf 12013756563)) (node (lf 16443187349) (lf 860277698713649172) (lf 16443187349) (lf 16443187349)) (node (lf 16711950489) (lf 7231871351402665394188) (lf 16711950489) (lf 16711950489)) (lf 8389615707)) (node (node (lf 10805780617) (lf 105564793733166) (lf 10805780617) (lf 10805780617)) (node (lf 102816351084699) (lf 909832139498405930) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 8707800032884510294036) (lf 7852564517) (lf 7852564517)) (lf 8657838145))) (node (node (node (lf 4764803079) (lf 3506491) (lf 4764803079) (lf 4764803079)) (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (node (lf 128657491869899) (lf 1044943972181205062) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194343) (lf 134151828045866) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3211631) (lf 5301723147) (lf 5301723147)) (node (lf 7449468971) (lf 747672311309844488) (lf 7449468971) (lf 7449468971)) (node (lf 12470512453668838203410) (lf 7231871349203642138632) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 136905641205973) (lf 114362363281476) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 102264782405656) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 936830092729516052) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 107761535320076) (lf 138003407855771) (lf 138003407855771)) (lf 68727732019261)) (node (node (lf 12550627475) (lf 123157516910646) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114716) (lf 909824987639660594) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274535) (lf 101166076067876) (lf 7047274535) (lf 7047274535)) (lf 3260675))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 1876133) (lf 8043744292016778559552) (lf 1876133) (lf 1876133)) (node (lf 1695823) (lf 13959422032) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 7748479288848530505784) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 167133284139054) (lf 12818907144) (lf 167133284139054) (lf 167133284139054)) (node (lf 64327135158341) (lf 8707709954294892953608) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 129755660517446) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 113259898847256) (lf 5838659603) (lf 5838659603)) (node (lf 1405158271937331224) (lf 909817291058266148) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843297) (lf 134149814779916) (lf 1843297) (lf 1843297)) (lf 1139548161054703804)) (node (node (lf 86322065875085) (lf 119859653066816) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 936853738202202168) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 108862657576996) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 1319067) (lf 119860995244116) (lf 1319067) (lf 1319067)) (node (lf 125358554259588) (lf 1062952873400983612) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726059) (lf 9002857875967457067046) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3342675) (lf 5033517067) (lf 5033517067)) (node (lf 15637733513) (lf 136354072559706) (lf 15637733513) (lf 15637733513)) (node (lf 6510223439) (lf 16376127604) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 8707809059874974351416) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 7084252365015470014480) (lf 1543675923) (lf 1543675923)) (node (lf 16443187379) (lf 936825694683004940) (lf 16443187379) (lf 16443187379)) (node (lf 14430036119) (lf 7231790286609372577804) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 134155988795496) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345582600) (lf 105563585773596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622809) (lf 11140849702) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 7231970434992514236436) (lf 1990887) (lf 1990887)) (lf 1958111))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (node (lf 2214830105) (lf 138554572243056) (lf 2214830105) (lf 2214830105)) (node (lf 126457663250566) (lf 1062957271447494724) (lf 126457663250566) (lf 126457663250566)) (node (lf 131957302051044) (lf 7231970447087142141994) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3162467) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816082649227) (lf 107764958093380) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159329751184) (lf 8707493781512778776584) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 129754989428796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1220629) (lf 1220629)) (node (lf 16443023509) (lf 765693306889125908) (lf 16443023509) (lf 16443023509)) (node (lf 136353804877976) (lf 7453313345080875483148) (lf 136353804877976) (lf 136353804877976)) (lf 16980599019)) (node (node (lf 1269787) (lf 117659421818926) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 945860936517435434) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477)) (lf 17249050817))) (node (node (node (lf 4765048839) (lf 3326269) (lf 4765048839) (lf 4765048839)) (node (lf 15100813465) (lf 117660227125306) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212746) (lf 1098987173548294214) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943791) (lf 107764085456946) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 860288693024784392) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 8560054936911655288840) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 127556503011396) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 14966489108) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 8560181039900245147660) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14020102025499227619388)) (node (node (lf 14698373275) (lf 105565599039546) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 11946156082) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 7231970443788607258660) (lf 15638257863) (lf 15638257863)) (lf 3178761))) (node (node (node (lf 1188963496369373188) (lf 3293511) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1324087980348203014) (lf 117661569302606) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 100949364644900102929432590) (lf 1098992671106433104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107217) (lf 7453367412465659838520) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (node (lf 1378164162030911539) (lf 1044909887320743944) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 8560226109981379395658) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 12819136548) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 6567779561946705330196) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1007735)) (node (node (lf 103914654638229) (lf 138551351017536) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 12348809272) (lf 1564847) (lf 1564847)) (node (lf 16712016103) (lf 9002920925262728740900) (lf 16712016103) (lf 16712016103)) (lf 3195163)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 1826977) (lf 138552693194836) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 1004411581708681284) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 7674737338654227218470) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3473751) (lf 13624254603) (lf 13624254603)) (node (lf 15637880969) (lf 138553498501216) (lf 15637880969) (lf 15637880969)) (node (lf 53331750412305) (lf 1062977062656868447) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 8707908139066776682552) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 102264245534736) (lf 5570256915) (lf 5570256915)) (node (lf 12013838485) (lf 12818939916) (lf 12013838485) (lf 12013838485)) (node (lf 16711868629) (lf 6789140486433576091660) (lf 16711868629) (lf 16711868629)) (lf 141303956283577)) (node (node (lf 10268893321) (lf 117658213859356) (lf 10268893321) (lf 10268893321)) (node (lf 67624059232299) (lf 1062972118746890278) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 8658067577))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 2214797329) (lf 9150449847353957941294) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 909835982755938374) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 9002893906963499352106) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3178857) (lf 79174300680324) (lf 79174300680324)) (node (lf 102266259726474) (lf 1564767) (lf 102266259726474) (lf 102266259726474)) (node (lf 131956429430928) (lf 6936642379230459625480) (lf 131956429430928) (lf 131956429430928)) (node (lf 136905641320661) (lf 9003074060844199149628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981044251920580612) (lf 119856431841296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098979476094877844) (lf 828743701672427540) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 67626072694859) (lf 8707691942095406694412) (lf 67626072694859) (lf 67626072694859)) (lf 16846315707)) (node (node (lf 6107144219) (lf 138550143057966) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1044928579018416170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 8707610890496253411364) (lf 15906676901) (lf 15906676901)) (lf 17248952545))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671490523280) (lf 8043744288718243676218) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315480645) (lf 14966931530) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 8560226096787239862322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3309941) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 891817738707189768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 7231952413996934955016) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 9003056050843736145988) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 131951596797976) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 1062930883168428052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 8707773006888699510796) (lf 794719) (lf 794719)) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 123157785346106) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980123837) (lf 1062947375842844722) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 8560136017098110894116) (lf 16577781959) (lf 16577781959)) (lf 3326217))) (node (node (node (lf 10268778631) (lf 3342667) (lf 10268778631) (lf 10268778631)) (node (lf 11745419399) (lf 117661971955796) (lf 11745419399) (lf 11745419399)) (node (lf 131405666967751) (lf 1044950575089516626) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 7674737348549831868472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 860268902083624972) (lf 12282388627) (lf 12282388627)) (node (lf 16443416773) (lf 7674755336560062316552) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393833) (lf 129755928952906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 1044925280483532836) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564843680) (lf 6567788569145960087572) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 2105595)) (node (node (lf 720662262378037388) (lf 1785946) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194305118368) (lf 1062954527768805432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712081641) (lf 9002947946860493013028) (lf 16712081641) (lf 16712081641)) (lf 3522845))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 778273) (lf 116562057658446) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 909830485197799484) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 8707908128071660404772) (lf 7315742763) (lf 7315742763))) (node (node (lf 684626317392527492) (lf 3490127) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059360903) (lf 119861129461846) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 1098993770618060882) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 8707773031077955321912) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 720655664502898824) (lf 3506559) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 860285394758287372) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 129756331606096) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1099000915631702052) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 7231925398996240449556) (lf 942183) (lf 942183)) (lf 2056439))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 1237135) (lf 123159932829786) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511622) (lf 1004418178778546244) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8389501035) (lf 8707800042780114944038) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 127555698213000) (lf 9150566962934502342742) (lf 127555698213000) (lf 127555698213000)) (node (lf 62128917192721) (lf 6051162634893771505672) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 8707746011679214305340) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (node (lf 16443220153) (lf 1062954524816015372) (lf 16443220153) (lf 16443220153)) (node (lf 16711950549) (lf 8560027917512914272268) (lf 16711950549) (lf 16711950549)) (lf 16712016057)) (node (node (lf 10268876937) (lf 8043744272225569259548) (lf 10268876937) (lf 10268876937)) (node (lf 103916399648923) (lf 882798991828877354) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 8707773011286746021908) (lf 7315693637) (lf 7315693637)) (lf 8658034753))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 6510092321) (lf 116560447045686) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 13288333382) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 8560226092389193351210) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3244397) (lf 1140973579) (lf 1140973579)) (node (lf 1433647) (lf 666607518017028104) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972429395) (lf 8707529810309797806088) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028069) (lf 111063828348996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108257235091) (lf 8264843990133075312664) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 909832138022010900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 7305793435686459179020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072701)) (node (node (lf 10537361547) (lf 116560447045686) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 882810542271004722) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 7231952429390097743908) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 160535408844804) (lf 131954281152576) (lf 160535408844804) (lf 160535408844804)) (node (lf 7315529741) (lf 945870283775557712) (lf 7315529741) (lf 7315529741)) (node (lf 8657969261) (lf 7231970454783723536440) (lf 8657969261) (lf 8657969261))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 945830694914506760) (lf 7583686673) (lf 7583686673)) (node (lf 1089990970819895442) (lf 7453331357280361742344) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130803) (lf 114362497499206) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 8043600154838469885976) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023607) (lf 1004410480049553444) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 115458116829196) (lf 1827035) (lf 1827035)) (lf 9445872513900345131196)) (node (node (lf 10478020867438799962132) (lf 113262583201856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 532543) (lf 891817741928415288) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 8560172045895129923620) (lf 66528037642343) (lf 66528037642343)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 188431) (lf 131955220676686) (lf 188431) (lf 188431)) (node (lf 14228693124) (lf 14966816828) (lf 14228693124) (lf 14228693124)) (node (lf 16040960235) (lf 7674674288259443916838) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3195219) (lf 2885804043) (lf 2885804043)) (node (lf 15637733541) (lf 138552827412566) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092566125265038) (lf 15839256684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 8707800052675719594040) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233928) (lf 83572547584016) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685090995) (lf 891817738975625228) (lf 12685090995) (lf 12685090995)) (node (lf 16577650899) (lf 134149546344456) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554793) (lf 9003074071839315427408) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330320810210796666888) (lf 136349911810076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526425) (lf 936839988334166054) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 7674674278363839266836) (lf 1925349) (lf 1925349)) (lf 2023663))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 1826959) (lf 136354475212896) (lf 1826959) (lf 1826959)) (node (lf 127008023044231) (lf 1044942878508122180) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 7674674290458467172394) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946263563) (lf 3490145) (lf 1946263563) (lf 1946263563)) (node (lf 1342130966965370923) (lf 105013293342740) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 132505178595473) (lf 7231754255613330292744) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 8560226102284798001212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 136349106503696) (lf 14161240211) (lf 14161240211)) (node (lf 12684927125) (lf 738671709124853780) (lf 12684927125) (lf 12684927125)) (node (lf 136354475983060) (lf 8560036924712169029644) (lf 136354475983060) (lf 136354475983060)) (lf 8389615675)) (node (node (lf 12416458905) (lf 1425454) (lf 12416458905) (lf 12416458905)) (node (lf 138001260109995) (lf 909820589593149482) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 115458653700116) (lf 6778560549) (lf 6778560549)) (lf 17249050873))) (node (node (node (lf 4764852231) (lf 3522875) (lf 4764852231) (lf 4764852231)) (node (lf 15100813469) (lf 8855364996966898057270) (lf 15100813469) (lf 15100813469)) (node (lf 119860593516682) (lf 1062958376529264710) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194319) (lf 9003074050948594499626) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3285391) (lf 3154239495) (lf 3154239495)) (node (lf 3154436111) (lf 860280996443275272) (lf 3154436111) (lf 3154436111)) (node (lf 12470512453668972421138) (lf 8707610875103090622472) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712114405) (lf 8560226106682844512324) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 105563317338136) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 945860935041040404) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 8560172032700990390284) (lf 138003407790235) (lf 138003407790235)) (lf 70926889558125)) (node (node (lf 14698111123) (lf 131953610063926) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465884) (lf 936853737799548978) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 8855446067257749012544) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 14966980688) (lf 44535523139655) (lf 44535523139655)) (node (lf 8657969233) (lf 103366441533496) (lf 8657969233) (lf 8657969233))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 167133283991568) (lf 9127583752) (lf 167133283991568) (lf 167133283991568)) (node (lf 46734814781461) (lf 9002857859474782650376) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 117657945423896) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 936838888822538276) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088922192) (lf 8707908114877520871436) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 1153060609204256956)) (node (node (lf 103914386186389) (lf 123158187999296) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 945860937456959544) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 111061680865316) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 1319063) (lf 123159530176596) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1098983325056270396) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7453367402570055188518) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 12416491657) (lf 138553095848026) (lf 12416491657) (lf 12416491657)) (node (lf 7583965263) (lf 16375513183) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 127555697705016) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 85771570872336) (lf 3422724115) (lf 3422724115)) (node (lf 12685041829) (lf 945860934504169484) (lf 12685041829) (lf 12685041829)) (node (lf 16577650839) (lf 7453151215494289850380) (lf 16577650839) (lf 16577650839)) (node (lf 16712130745) (lf 134156257230956) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 8265006121918684200988) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 14966636582) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 103364025614356) (lf 1990891) (lf 1990891)) (lf 1958079))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 2214830097) (lf 138555109113976) (lf 2214830097) (lf 2214830097)) (node (lf 126458200121478) (lf 1062972120760156228) (lf 126458200121478) (lf 126458200121478)) (node (lf 138554573168874) (lf 9002857878166480322602) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167055019) (lf 108864469721158) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 6051198663690790535176) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 134153036005436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 113259361976336) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777896962130068) (lf 860285395295158292) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136354475983000) (lf 7674674273965792755724) (lf 136354475983000) (lf 136354475983000)) (lf 16980599003)) (node (node (lf 1946378259) (lf 123156980039726) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 12819185706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241445) (lf 8707908119275567382548) (lf 15638241445) (lf 15638241445)) (lf 17249018097))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12953329809) (lf 119859250413626) (lf 12953329809) (lf 12953329809)) (node (lf 5436432453) (lf 936859779543466058) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 108863597101106) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3539313) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 860290892048072712) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 8707628889501600137224) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 129755526299716) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295441557) (lf 117657945423896) (lf 14295441557) (lf 14295441557)) (node (lf 135801968418983) (lf 1044940126843371540) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331803290) (lf 7674755338759085572108) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14020102025499227553852)) (node (node (lf 8043618171440365453450) (lf 1523770) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 14966734898) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 7453331372673524531236) (lf 15638257831) (lf 15638257831)) (lf 3211529))) (node (node (node (lf 1188963496839159812) (lf 3342663) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1324114368627269638) (lf 119860592590926) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912858300615) (lf 14094426194) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 7674728341350577111096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907356971112272592904) (lf 3441021) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1378164161762451474) (lf 1062954524547579912) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16443416787) (lf 8560172030501967134728) (lf 16443416787) (lf 16443416787)) (node (lf 16577650871) (lf 8707800062571324244042) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 8043744270026546003992) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 11006631972) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450596896) (lf 90169885884436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1007711)) (node (node (lf 103914654638221) (lf 1687630) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 14966784056) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 114360215797796) (lf 136905372803301) (lf 136905372803301)) (lf 3375389)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 1269911) (lf 123159664394326) (lf 1269911) (lf 1269911)) (node (lf 1468229559387799623) (lf 909834889686761540) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15772246187) (lf 8560199068592405823526) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 101166211170440) (lf 138554572243056) (lf 101166211170440) (lf 101166211170440)) (node (lf 62127843434513) (lf 1099005865245966440) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 9003074058645175894072) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 105562780467216) (lf 5570453523) (lf 5570453523)) (node (lf 16443138213) (lf 9396019212) (lf 16443138213) (lf 16443138213)) (node (lf 14430150809) (lf 6936714439023520940044) (lf 14430150809) (lf 14430150809)) (lf 16712114409)) (node (node (lf 12416393367) (lf 119857237147676) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949019) (lf 1099000915765919782) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852597349) (lf 8707745989688981749780) (lf 7852597349) (lf 7852597349)) (lf 8658067553))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 4362346521) (lf 116559910174766) (lf 4362346521) (lf 4362346521)) (node (lf 7181295691) (lf 936857580520210502) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 8560181056392919564330) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771571798154) (lf 3211625) (lf 85771571798154) (lf 85771571798154)) (node (lf 128655344124075) (lf 860264503768612872) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 108864805060676) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046450943836164) (lf 123154966773776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675118133396) (lf 860290892853379092) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 50033349713947) (lf 7231970430594467725324) (lf 50033349713947) (lf 50033349713947)) (lf 16846250203)) (node (node (lf 3959644179) (lf 102266795671606) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 1062954526829281322) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845)) (lf 17248952513))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 1044946171204460618) (lf 5033730061) (lf 5033730061)) (node (lf 1974385) (lf 115460666966066) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3342709) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260750) (lf 891787499385962504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 7453313342881852227592) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 9003074065242245660740) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 136349643374616) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 1062972117538930708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 9002920912068589207564) (lf 778331) (lf 778331)) (lf 141304224719085)) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 1062972119552196658) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 8707709969688055742500) (lf 16577781927) (lf 16577781927)) (lf 3293453))) (node (node (node (lf 84122371432581) (lf 3490125) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503581351) (lf 119860995244116) (lf 15503581351) (lf 15503581351)) (node (lf 114912858267791) (lf 1044950569250971730) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 108863999754296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308953267) (lf 666609717040283660) (lf 16308953267) (lf 16308953267)) (node (lf 14295802005) (lf 111059801817096) (lf 14295802005) (lf 14295802005)) (node (lf 70926621122665) (lf 134153975529546) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 105563585773596) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 1062954526426628132) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 6936723450620822208532) (lf 843877) (lf 843877)) (lf 2105591)) (node (node (lf 846764701413228692) (lf 1835104) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151800) (lf 1062950674377728056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117024664621465828) (lf 115459727441956) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p32875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc41da45198ad214621acc3f306b10d761f9835c87ff0fbc1ff440187de10021fec3ef07f915662b385588aab159c2aa45538ace154a2abc5670aad15f62b2857c9fd709347f54f8387e63e0a844c03d1e8d140e0208502a10f194434350858322420e45587f191ce1fc2400c801042542060168408a087410c09f489f9162227a41fc8e7107d41fe0308230a0fb1944340507b84a2043a83cc6b5081241de43588dca0eb045c8225073849a100a838c7eb11b941be2ef85d70e5110562dd8414a0db18b43178598a0d7074c7af443980d2178421c50698e721ccc186506781c2037400c50658aba1eb42b950638f5a04dc8248fcb20b9418639b8768a0bf0fd406c8f62a0bb08e41e081bb03cd416e2788ed2a0b3074c06a82308ffb218c3fe454383821cc42608542a0af09440d950558e720eda2bbc55d0aed414e01b8412a0a315a42b2852ea09f19343258598a09b0fcc0bb8358a09722ac472c8e711c941262ae823b0ae533ae6758cc303c632c26afc45d08d2357a823cdb51db213bc7895045805a04f4821cffd081140fe353903ea08340ec4c7503f8262139281ec61f0b3140ee4f983c113c10ee61f883b8a073085410f81b28457087411581b2a06f40ac124821f03fd40d609384e6a06715a42b28532a0630c3400c82b503a20eea817c5670ad21382816c5df0bb61e62815c249036540a609384e4a04f1ce41dc4faf8f623eba812c7b50801408e2e5804d0bde01d446087db914a1f6a810c5d508690eee1f883baa03f0fc439c83baa03b0724100501b8c3e029c16142e187ea0b8280cc3ef049a0ff280bc5a10bdd405616e90138cb219542cc501181160aca202c7c10809403e6ac8d4d08ba35aa806c5a10811402e145835d05114026232845b1d8d401e07880f51955401622f8ed6a0070254159486b914a21aa800c119005613c47bc8fff9ee204f23f5c8a50fd53ff643687ed90ae1fb27fdcd0b1a1e13b467a4ff99a1613c46874ff78b2616543a24ff58b1e16443a24ff38b62175c7e44ff187de1f0412d84009fdf1f0412d84029fdb03640864feb87be3fa63da84029fcf1e841fd45758aba1ea425385749fcb169401082689fc716a4303808b1f120ac440f88089fc304443f24fdf9f921ebc3cc4fdd8ad615a421c4ef784b23bda418c0950561044647688308217044410c810a9fb73f6c2d685a91dbd3f6e6f485a51bd53f662cc86bb0c613f5e09884e886930fac1a44fd58fae219a7e9c09d089d3f462b4817d00320714118482991fe20a27e7c21b045a04227e6c55d0aea07947e5c8a90ff323d43fc4fc98e6a3f1e39985989def036408740c38c2e197205fc0bf001e030a762c09d08a1355e1f787bb06f610126a5cd571da2352c7624d579aae117c22e8d649aaf3bdc2348d5699fb186c226873b0b3133ce6798d0908ba33f27e2c3ef08093f0e39b876a9a97118422e8d4a891b15ac072848c9f8302742294fbf8e76135c2aa4fbd9ac23c1c2348ecc9f7716c47dcc6130c693ede42f88af916222ba7dac039024200627d9c73103820e827d8c3f10e823ebe32587989f5b159c1f887430f313eae02084109f53096c202420581b2095c0834203840608541024fa789e6045c09f4fa58b46099a7d1c5cf00aa10927d0c1cd00313e7e1328f9d80e63e6e40587d791de1f5a7ccc6510d093e5e026818700e93e5640482669f271ce43cc4f918f621d927c7c89711fe1fba7c6c7c710c93e2e2c684349f13009c13448c791c2231a7c3c1f701fe02e27c2c7530d6d1f3e3e788db0d6d3e0e37b818306b93e0632f84b68343003c20841978342065c1184f7f8b2210527bec6790ce61e627bdc4f1023204fa7bcc5ad04d13dde11d82130ae61ffc47f88a69eeb1a3c08c84cc9ee704fc7b8c80f0fd3233c3f44f6f8e1e1c643cc4f6d83261c2c7b5c7f3116223a27b4c64f0d093d9e10c821705c21e3c1af4f658c2a16627b1c65105c13d861f581690dc20d2c385883d11fe238a7afc7370aa93d762ff86898e2a1c8c3cc46838d061e043444f5b8c3e029c2284f518e820eda090c123024208c240acf511029123632d848c85bf0fd416f4f5992a625243b7c56b0cb612423b6c76d0efa1dba7abc69105ed3d560bb8373036521e62b5848c90eb229443a486f91da21e23e3c7c710dd3d360018f4c9ea721bc7a8c8ed1179207e476881e90f721c443d4f4f82f208c2448c7cf112122fe2e584228f971f2c45f4f4d87321a4417c48378f9e20da438c7cb10e13d2e27f840e9067170c2084817902e23bc4194f4991de205a281c5bf0a053d1e2da84108a07140c20942db87ea0b6a7a2c81711de20827a1c7a30e0d3d0627f8412906b23b440a4823906a238441147e1915a18ee46a87e082fb05f40c080188c6f18ec2c786369e7f05fc0bd80189e7b05d40b9801888070fbc2014f3b8e6e072c2aa4f398d0a16c434348f1908e23fc4784f3780f6020400c4f358cda19a474e4f33842e087c1004f319cf2117c7414f2f838e072c2294f2d9e5a3a1c2348e749e5b118422f8e7a9e57086411082009e533ad42348d409e4f1e143be81c907713c96334866d1d713c8e78f8f219532128c4a04f1f8942125c53c4f1d80c201941184ca7807a1052652cca7194a00740108d12994b329c65b80271949329e00f80250056329a78dc24707f5) (ReplayFast.packedGroup 6 0x403c1b489c2a317406c2ac80a32313073c00c518793fa26044eb872d037a0e8a8c2c1830a31460e1208192a3031b7c383517f82d205ac4e4500f940625444e18efd82d245b2477d00f11de3b1c2348efca2fb04bc0958230a2f7134429b51798a2214128bbc491096545be31b896122de25728bac15d03f545ce100901d038e0b0a8b8ca2d22df403c31488ef1df945b63d290d9848243628b5c2df0f020e0c7e24fe987ba3fa28b4c00d002603028b3c0e9017d45960e483d503f5458e1f881c9046145860e483baa22b0b043299114a2bf196c072848ea27705c489d515d8136456e30a82c0a1ff0f6487f4155892a128c49b4147828e055400c5159806202e289fc65b227d455e30e82c2a2ab1cb43ab515383261fcc420515182f60d628a7c473229b2214456514b838a052c0fe514984821d568498fe70ea9451e42188baa28b13a4282514384620614009827d21a9450683382e0a27f0394170513d839207fa89dc6e5069144e6246901b20b122263fa8888a26f1f042be51358efa1e042ab9133844221e2898c3771f8a1dfc3c091288ffb1ff40f448fb83761cbc47d81e88fff012c2e687fea25f1ff43aa512d87d2211c3e883a102c60bcc1ae512b8442155a2c5c7cb0b15449e13d82dd05b61e3c893512984f60b84893c22706bd41660729058a24b01b413791238bca0a9a890c78d0ed5439e12790e6a23f029c16050f787e243da88ec0331f52006288dcfe721254466110810ea22f00dc20751158c3e21e2889c1cb040144463fd885ea1a7434c204510f8f6642ca886c897114e15da183c287060e0062885c1c5038e3cda884c0b5220f02dc7e850e9837643a2882c06d0325440e0e281c70031440613782a6a1d30f148744fe984ae3fa2441c8a1110543fe0e4901e832b15dc8418194a1fb1dfc3c3876aa1f71bbc3cc50f9887a191e3238472a1ef1cf41dc86a18d421e6287ac24d0f7e100a879c7cb101543c63a083baa1df08dc87683c5218d43b63cf8576a1d706ec874c72f0745439e3de857ca1cb185415f50dd8ca2036434390dd021d438e12387ad0aed3d3e2b48f4ea1c31efc343485b919e216a86fc14f0286006286ec2951ec5436e3e090caa1b315dc8418192a00b1ea48028574a1af00f420750d585b60b8432a82c2a1a7204c43650d1810a094486290cf844e06ca866c731087a151284ac3fb212a064a865c253071e3f12864c1370321431e0dd823b11521fe405881e8a18b02141288106a18705dc1ae50c1807202ea185c73d061542fe06b810e8617073418583bca17b11446a550bb81a61f4247dc7570ffb1ff447d50b984b2036c08750b782ee0d7a85ac5bb081942ce127857ca163072c2ab50af8bc210da084c221021142b63968544a157215c47c50a983aa1d0c2ab50a7826e079a852c0d905bd428e7e581e8a143036483c509f9f6e15da84ec03121370274060509983d23f2c2bb50978e6e155a46bc86111ad42563f9885ea0f3194416f50598cb60b7a80ac5b5081940364488868a00b1d5c7f3c8cf11513f661f784049f9b201c4534faf849a3f127d4c05900b608c23ffc00b0ffd3e9e1298fc49f0f084c45b4f798c9e123a7bbc5ab20f13d9e3cf90929ec3194416e4f1b8746213e42788b2921316ac7ca49078b723f62482c55d1eed240e1fa9014920308ec7e648ff80423e7a2b9c7a50ae523f62d68f8491eb0da47b048f38ace41622a1c55f0a8523be230900491db008c80648e78e6a3eba470c3e71fcd20c6306883091b7086c7b348d58f7a3ea2458c02b1ef122960188f86914700b47d3434b87d60d2a1a3c3eb068d0b4e1f682d290c70f9c78d43fb87ce0fea2a2c55f0a8911ce2b184728feb218c3fa486190c62182427c863109d210e4318842842722c410947fb91621fea43fc8b110fd221e458888690af22c445147e391621f8a3f9c8b10fe5215642b88549027215c40947dd90ae1f7241dc8571075002e452800a8fbf22943ef4893914a224a02bc8d500ad234e46a88d2910b2354442489b91ce226a467c8f511e5228647a88a0909323d4424480791fe201a3e8c8ff0fa1225e47f8896910323fc440484791fe211a41ec8ff1079233646788da90a7233c4294845919e2112445c8e1111520be470882e8c9323bc324482d91de20b2402c8ed10091f1647687c4911b23b4446477b920a1dea45dc9090ef522e6480877a916f241c3bd48b592061dea403c8fd0ef5192646686488b1722dc2c54805916a162a401c8bb0b151ffe45c858a8427201410947f5900e084a3e9c80304251f463ff821283871fd40e140578fa6015a005c7d100151f363e6800a8f931f2400547c58f8a002a1d0c3e907410e8e1f483a28a8f157c2a345098ac21422285c5610a1511c62b1847088eb158c23a50938aba15ca2b7c55d0add15c62ae8570a0d7159c8355065848e419282ac3f120a93d7e2b38f5ea04b0fbc812440584b61012813c3f1204d15d61228574a0071834801509184ae3fb27ebc6a71fad423e2d48f88a11b017c7c54fb387d23eca7bfc03d1efd3efe2b38fbe9ec70fd47b1508b807a10427a0c5b51e813d461f88f509e9701047a542dd87ea0b72248c56b092115462b38550891715ac24544898ad61222247c56b091d0d6e1f9835a86bf0fcc1af436187e60d821dec3f107790ede1f883b6876b)) (q (ReplayFast.packedGroup 6 0x2bec5c28ca1004648725b8cb6107e60fd414485c716e22d8c61991ef04c52dfe026818d00e92dc61f883f307ea0a242ca830d024a47b49078b7f16e22da46208bdb16892dfe5bf8c8116b62f6e0178fa509de434a5b8c3f107e60fd41448595061a04942e391ed24522dc459684ef005a1024851886696c3483c5e38bc916c22f6c914c02f243931f66178b7b193e2f6401791ed064231f45ab84ef23f92c4e5898c88a44f026c162521f801a02f2589c3f307ea487c5ba9225244e30e456c8c33052201745f282890cca16342c9859504c62024406880b0222231c3e585eb0df648a427584f70a0230945a08695023e00ac589836905ed48a661986d90e8e48a431586071749489e9138c8ea4530fc41fa82bea44f00bc90b9225a41e0fcc1fa85c70b960a2402e8adca43f487c911d20f1889487e90f8b74a443204c132521f8042323c90ecfa50b9647ba90dc3f107ea486630f80a70589485e13291ef9016428e3e58c878cca17b2630c8131f492f862728c8697a3224c2654abf80423e9245fcb93241e2afc2cd85c30b6a16fc2dd83f507e61634144805d07e2163c00982c50b2200541869217008e00342078bd1117e31125e8cb7b193e2f6427a84ff18fa47bc5ab48bf87e20fd41628bb716ea172c01088bf17c2328427a8607190e099434a90a2917f172c5e88fa510121f1c40288bf0c1a181c236845118c12f46348868f09ea2f4290bcafb15ee2b745798ac9159e2b4c30385cb0d222014908c80904c5471687985ec9f9f181c4024f818022104a5b5c59308a12afe5c98fcf081a2afc2084b4b82321a3c2654b238ac6034c1094b13822e471255fd20f07e20fcc1fa800d001e004400d8041006e010c01e82890b2616542e385d7061a2afc6228b1316ae2d2c5628b2d0b46013413288091022202c3e387db0f96108c03985ed08da03a47c04b1395da0fc41f9830d07ea0b149088453162602345ba804d07e20fcc1868b6b0f8e1f142128119022e141c2748bd0960f202440887c50fd602bc09f4abf87e20fd41628b23161e2afc5808b07009a11447d2846d10121f1c45f4bcb899a224e449881096d720248cf4b13968e30ec5d68ae116d62f2c045804d022e48548cf4b0796462bf45878b0716262afc5808b05022e013404a8fa5242b002c4084fcf892608b43cb920f091e1e1410d8411006e00f47e7857d2427055453c8499127d48463c6822309ea1552907c3f307ea48362f080690511482e2c9920980260a22903c6131f8148160439203802602ea900c1510a7147fe23b8f5aa3fb434c134441f8b96107a8fdc50d23f3017c21b51f78b7e10328fac76307c547ce1e289d4947321043f9819092cb0fcc1fa83ef14720da44b251f18d361b628f7c691005609a44048111022e0bdc40788cd09e2400435b86b50f3a23d28f6c3f107e647ae09886a7061947a63098630a3cf16d48d74ca78b6a329a7a0c0411e814796463862aa3c712bc08751e1873227528efc36512be26ec04282e3125d47761f7894ea3b706344a751d987e20fd48e351d78086170c20951d587e20fbc82091d302a2257a8e9c3f307de47464f9836513a1473e1f883f521c947363a98a34a3970d9c1b2813d20e21ad28e4c3990c0e40428e3c09b0579471609e8f711f49470e2e5804d0849414e2df9052a38300ac09e91bf9ee2099a8dec5cb202d46ee2869028a373175421b51b78d2a047c26551b58b7e13f482951b384d21ad48d8c8cd101d46be01b8410a35b16d482950358d3640d27bcc4af1ef146ae1f4872f100d46a641e8858a34f1efc86551a58f6e17f434046a18d4a1a828d1c72f0ead468618281330d360cf28cfc02b04c146762df908aa3371ef412c84b10af9466636086d32025465e30a86308c8f034c32351958efe1e3c34051938dbe05ac285514f848a032c8a78576a323094c1fe518f804216b403a8f9b9f36099a8c5c1d50e8615523aac79f0ea9461e06a80d7003145c60dd872f074144de12d9136a2df1b940b8834aa2d7095c8075143878a277a102c25701b208148b550eb82d61b7c28450a39026200a848c2f30d560cfa807c3870f763f1247dc3c511f53f362bb918d1167210c4594fb59e7e006417e835c9eb30f4486a4f1b81363ed2202c09b0181081612b83831f8a0ff41f782050f7e0f6c06c878105c209fc1e884050f061df404d82c30b1e030401d8f5d05511016102809b04ae0e0c1fe83d101b23f143c082e104fa0f6c1df87830efa1e6c1f78405055602ac7f480311e6e45f48c589ff130208ec78d8a972126229c42391869e3708ec0de90a3212508167f480d904ae0fbc848820522d60e0c8988fc5080a0ff43cd87810f061eec3df83bf07b60f4478d4efd86d23bf278dc0d9218a0aac2498f59145e257c51b89e1131e0904876872f03763c6a7acc0d9218a0aac03684931eb2185416180a30462058c7e689fe9eb3036480d90c5055601b424982c7201e0b0c00b80a322863d641184fcda1d625344a18961037608ec876872f1e353d660b1851513fe15748758f59129a250c4a5895d12c219041f4823b0dc243b43978fcca1d7090486c857706d2229c4df897b13a6211c875500f81b20b841468081218a01b424982b91e6e048429b853902fa08c4096833d09fa403c8b88a30a01f403c8b7518d86d205a4370834aa01f) (ReplayFast.packedGroup 6 0x10fc1f983f50bae0a240098047001a0a4c14a828f241e1bfc44e85ab0d5a2da45648b2d004606342798b711faa1022356c5ab0d5600bc133881110d622ec356818d081213b45a791ed067922ee2d5802f04ce20443ed80750d5b2b1427986ac913b2d8c56c8b410b5a00840c6826710221f6c03880e901da02f458646ff8dfe30a2442c08b011a2e9490d8c1e8dff1aac1f983f50bae0a2400a8013008e00341498295051e16ac37f84eb09da2dd45768c77005e47b4133918f1022061c3ed816100e60ce407681f916391bfe2d586ad00461024261886d01d2204c05e826701da2c02356c5ab245a2b2231fc5b10cf618d2312c18700e1130e01184091faa01ca21fc29317e5109633d85fe823722fc5c98425023502be05787c4884b322431f828d241e1bf4145842518322b6421f88bd118204443ed8ba517ca1ab400f8b41066a30e418e832f178e3d34601443fa41e30642e5828b17ca18fc2f787010c49109614586fd241e0fc41f983f5084a130c011826b087e2f9c5d086ff0b96013403980e9017a02fc0448013002e02741448be90b1a164c2ca860d061a2f1422e8bfd0c7218d41f0865f17c617b41cc88bd103e0aca21fd20f051a109414584c304d6008c37e83f107e60fd43568ba9110a01d403b804701d203b41448b0f0b2a171c05e843f002e027462a830d18761c045e4860d202e1a442c548858f0a1e4c0c68b45066a1ca462a870123a51ab61f887850f260fbc5b8818d110a1ca418f8335166e2ccc19886ad167d22161f983ef2146474a421cafd16fe2c3a37fcbe71612013458944c38dfa0a3456783f107de2b54261831f15a60cc456b86ad87f24782261c28d15aa1e143c9872915f62d84261828d244a405c460886b081213cc562832f23aa2b5a261c6fd051a2b3c912802d158a405c45e8111063a0cbc5698f4d15ad10963ee88c3051a1094011802d244a2b14194833516c2405a212c6fd051a483c136828b084a2fcc14587dd11860a34114821b098646f419883350366302c1f983ef07f227041b491dc89870a2c146920f087f2b74114821b07de0cc419a8c05087e2d12212cc450fba21b420486ad09d6230c3ea87c70b9646f42f6870116c2197c5e1804d0cca10944218507110a18d430680950b2e20143e284c302262f82356c8c318022f9c37f85cb237a17b4356865f1006180431a48858b9646f42f687010cbe3ee46324843994241d462746ff97fa2f9c2e58c868dfb0fc41f983f5057e482c15e463f8c7e30bc2d585a7193e326c19586fd239e2eea37ec63f185e16ac64f920f18960a3457980230b062fe4579831f06620cd45ec8c1116ae0e640c6811705f220e43ed8b708c7f16842cf8625851a2b6461c822904360fbc1458be506620cd46018b41087f06cc1fc91da823722fc08d843f0b4616845b1443f985e16bc5bd411b823632221f2c3f913c9046e5c988bf16ea18943c2879302361bec1c587290b721b2c612802f04ce242440587cb07ca01b415443e5a41e0fcc1fa922515ba17ac02e865f05120bd62c9863082db0e2c394411b972622fc5ba862502da48bc01782671012204440587c702221f6c43587cb18fa23b427984ed246248cc80b85ed0dfa1bfc35688050c7e046c0268b71084610940398497087e032c8758473110a227208dc3631726483c1f28ab7239e2d145d48313064a182c5e48c0511760e6442182f905ea046c1a55233a41e48ca918d20f246248ce2e58c44a463405c3808bf298fb18945ba802f04ce202c3e583f307ea4894576805d051216342c98c7d0bd948be1318b93241e22fc60c85cb10161f2c2f6880b0f962e4c90788bf1832172c2f788110fb62e4c9078c1907ea0fbc3808be505222b64010804d00e60b9c17489ac98fb197c31a416d972622fc5ba862502da13ac63e922d805e47f263ec8bf187216e436b8c259726483c45f8c190b96309440587cb0bda197c31b4c2587e60fd4133802118fa2b620b6cb7502da259646184419026098a0b6cb93117e483c0b68c190b9617b45c988bf16ea189461c85b90cbe083c36186350f1a0fc411183f307ea164c30986150512307c2ab8ba5008e005402e809509ce0c3456c8263184a2f1c0108809023e1f12107c5b90db2165c318416d9726483c6228b9316ea00bc133881110d6102440487c70b9624242f6896509de48b41b1829102da0134576416d8f46108c2128641092e1b7c8c088e9113e221c284820f02da11cc220800aa45b197c5c988bf245a18924b2cb93117e18945ba89090b9600bc13388110fb620243e3896516a248bc148832d15f548be32f922d87e60fd4154805d051248ae2c692298b2618d2911c3f107e64876092830ca42f04048f7c033034e021a4b2c7a3009a2dc40398425030e08f417391ef06d625928f7c16b2302434e7b58190a1470da41b58a42a0eb1c048de4c818c263b1263ec05d051231062c9863897b713cc83a4909805e24241334b71809a01d25b0cafb0e022b52589c0ed00e51896589920f0c4a30646178b631866172c5b08ad90042485a5b0d20f1832172c1488be50cca1c0413190f30bd5189658992230c4a323a484c80b0f9646f2312cc8916ea00bc2e5826712122044405886b0f9610248de85ed0d5a18944024b13a41e0fc41f98b1318fa2d845b8801500ba0c3434e8c3918aa))) (q (q (ReplayFast.packedGroup 6 0x11425f3c61f08a52f868798264881700f401b80430082006c007800d097e16fc2dd840b0b6a27e45f08ff912830034007801b17c225042788d6c97c70e2c29c4941801a003c00d8be109e23814006800f00362f842788f150b1e166c4a08be71e0611442368265101220443e387db0fbe108c77884771e1e03bc03b8073000a2f8a5f3c08d0232006c132880910221f143ed87df17c603b403b4be3826e01bc0594941801a003c00d8be109e23c542cd826510121f1c278858f17c61144236842301da2f9c085868312812f9e5d68eee97c7118477f49418cca25025f0cdb117c2330a0d7c1af033e08c25f0c58f0b1a34645f08be30b1e166c6bb8be71b492fbe0e5855897cf114413288090f8e11b42118be71b412fa629c86eb0a612f9e23384771b512f8e6dc8d791b4e1a3c55f845308a22024408853b08da1f1c44687db0846368c21b84770a0e36b426780ef000e01ca5f0c4611b652f662e6804b04ed108e2e5804d08452f262e585ee970b2e1413247c99e921f225e2c895177f204c4584bbb827a1ad4265818717751fb644a87ed02792eee28386fb0a692ede36a8766976b029405383ba97631bdc8c24bad8b1e163423b84351753004c2284ba3804e00846574ba184ee0bbc5c9c82f10312e167a4880a96f70be445183c50d6d2da61fd8b050e0d2d462758b60855b0ab46144b278b5a1a4413382f702222022584cb2717490ab61568b7511ba2c745e98b611612046c1f983f516a213cc64a832717e60d1416489a896c316bc9164b5ba37e04fa59fc5af167700bc13442ad855a302a585c2c9106129a659188b6855b2c745ba88dd18522f4c01785af04ce2024088881f161629a41cc8b27055e0ab42c4800980120be2593c2c902352c4e3098638961700bc2d782671012044440f811b022e2c241cc82f90b120b241574b09a3b22eda582c86111d5232646688c896030be441d880290a304444284add8b1e165c36c48dd95ba23745ba4afd83b20302570c7c50fc9237646e831d160247b408d831706222b8457e8be516762fbc5848be309e61a3c08c91d916262e8446c8607111a201426585c70b9e141c5f3846308ba10c45f6847717d12bf6570831711ba0c7c18e8b0123da2bf45868c0323b22c3c5d24afd960a2bf459f91d9161e2cca582c7850c461e343b38b05163a0fbc8ec8b0b17461d4c1fc89f49617046434784f3005a046c1fa83ef05922c2c8e589ac96170fcc1fa89a8960b2c5c60491d9161e2ed2570c311062e0c7c5958c17180247645878bc292c7063482248dd863e2b745b48b5b11ba2c9c1888bfd062e304c8ec8b0f177d237658088dd12c60c445844a3d906a09da4b1c3171616473c5878b0491bb473c35591ed07e21e143c983ef063a0c5c188896316662ed45d08ba3005a13cc08c88dd1ef604f40c68acf05361ca45dd87012075237608c868f09e61f943f5888d11ba133435a86b70a761c043a39207177618dc5d6867b08ae2ec24b1c6ab02360fd44b18b3b09e62b824b1cb0f167e302401684f30d1e046459f811b0452086c1f983f5059228f40d98ad7031a47748e58962947b1aac3c283f30f260fd41f7829b0e5230443808a3d23be28ea5adcc33239e2e9418b831118062c3c5f24b0195ba046c1fa83ef16b616ac2d28b6318660c5c18891cf18062f945808ba496b72b745ad85a716c22da608d83f507de2e1465083170622473c60b8c0116022f0a5b0c31f16e92d6e5b1831f18712b7656e85af18512d3e00b801101792d1e00980bc968b00c49024b418022005c05d4ae1859214144d94add95ba2b845a84a699666486c5348b4708ba2d6a570cae123da48b42778c76966f005c0604b2d8096130a212c5b108492b865708b0c962713c43478f8495c3046c1fa91d9174a0b244d74adda446165c189831915ba2c345f28ae1174a300c587c11b07ea0fbc580c2c907f226b257bd22111bd2bb616482ec95c30fc41fa922695bb0c848f6922d192a13b463b490980e6242413b4ad589da1ad2564c05f242d2ade38086b494d30fc41fa8615244d242617385ec917f005c18646ff8cda17b2356c5cb0bd910fe02e91ee879f1a6c27243c986ca246a08dcb93117e046c1478295087e1ab442183cf079200bc0118ac887931bfc2d783c904cd230e0fc80c08793203c429881110d61f6c1f983f50bae0a2402383c900ea0fcc1fa85d70512004c14a8afb06422b4c1998ad707f22b5c1f883ef1186478456748c387e20fd490d82c515c2185422e8af687930a540c388c315f60ccc1f983f5052a0c8456985d7051200540068ad707f22b5c20484eb02c207641e483990dfa2b3a461cc9507e60fd42eb8289008e01cc46183f307ea0d94171836b0e3e28ea461c3f307de1c7c521836914d10f3e42186ad087e0fcc1fa85d705120054009800d052a0a3c90783f118322d8c56c8c39004216cc1908bc704c2204440787db10a62dc40c385010e3e05840ec833318060fe41e483cf07321d1c5d286d90b2e0b12421c43f07e60fd42eb8289008e0a54147884316c62b645a08021031a01d445dc7d71016098244ec71f0bfd210e1f983f5052a175c1448013008e003490786ff0b5e00bc44e8ac504ce20443ed807301d203b405e8842913b22740c68aec913b00bc2d7826710221f6c6228b7115d91bfe1478b748d5b) (ReplayFast.packedGroup 6 0x3f860e585549fbb1e3c3c486a9209d3f5603384329f9f087c10b81fc9f73183c2d885989f37176421a4f9380c608c27c2c28106bd3e0612580d704613dce17489e49b6313cc6d84f4d8b9a09da7a4c313061e07fa756cf9b00e133fe2b580db046132de11f8190990b17847e44c5589ee4612629cea308ba3ab2613c6530b312fc62be82150432155c3c48878973f032c24f864108e92e4634e86d89713026c1614b878f021e243b243938f760e4a5b9c259096204325b3c24d08012d6e12490d1010a02dc05a8f3d03652ba63d29180955b1e94120910d21d51bfe0158b5a8a07140c61684fd0dfe04d465b4791912e238a281caad0b42140c115802d081221b440987908a0717942814aad98aa2e5c2f284c5005a1684115840910da1f74195828d19091e461338b78845713ac115802b0b4615942b4826718a6202c3e585a3155908ae67f85e504561e445b384f3170d1e463c88ae909e60a2c5cf4ae985162e223c8c4eb026a2ba43c88b8895d313ac09a84f3173e1e46146879084573d3467f84eb18aa200c6138b7317221684016832b051a2fc409a8ae904563d227a6ccff09de30b27a4d033031a1bec8114cff99fe13ac2c8902f0b7e3d2267fccff09d604d465b8f49993213c463d4cff89d615a42b38f8109c532165fb8af116ff007c5bf47918f0615942b4879104561ca42994c558ad615a46d14c538df614ba5f0c02b04cd17ae2d18be10bd5312e016840910ca044408b82f7231a411261bc57f23f930763eb87e697bf00ac09e4b838b86422a5afc2e122b9283e41a87d492cb165c2c886388a0713142818b788bdf026c160450396aa32345078b5f0df6168c2818c1d12ca17ba5afca0f0df6323401785a304ce202c3e58aad9b7217ba507cb550aca15a4280852e8dff140c5aa45eb8b461bfa2c5c59d1f9d13163c58783098a2d546258b55098a162c19a8c9919261d4c1978c0e8b172d5426287950f061a046468791066a0ca43948c9319322fdc3328701155913165aa832f0b7a32343c587831b720cd418e83290ed232645eb8bf70c6e18e42cf86910e02197c300858b0bd510e60ae80be81a333fc3ab8b55087233fc0688a0e887333fc6468b5f087216840688c368873323467f8b5f098a2e0c62a8c850872159c2b5844d0c02034461b802917be219420484ed18a5034627f80d099470b245d044398ad215ac2e685cb08712f7e40286950d1e2f7c1908ca29453012c47f44c599fe1d5c67f87950f061a042628c8c941f11a461644c599f6202401385690ace15ac62a844f089a022400985931fba324c3328a211452283c63d84c518913c3e1e282f898a70cd46514b9d8d2a0d1417b443998a610e45ce4ef18c2a0b0a67fccff16a922264448472898b131420d87c4983b15a42b585cd0b962e2421c8c1c8ef71dec63d4cff98ba3bc427f8cfe9de331747788cff082b010420a4ef188c2324a6dcc5690ad617342e58da3972e10e46244cff88be30b2660c0470ad215ac2194cb7a0a632dc6604cfb8b463e2267cc5670ad63f4a669c1010969331e226858f235d33062b285690a6132fe12087a5212632e6825870a8ef713e43bd4cb784561c848284c9b8ad215ac36e4c898d0e18c263ec7cf10d131062c68c4098cb16ec8454c558ad2159c2b5844f089a005c627c59709d1312e197876a988b159c2b580a70c3e115261dc4fd01a130a6021883281a3159c2b5844f089a003c2c78412819b033406887c4984b23943854c198ad2159c7eb4c11a0e21ada5dfc35d06be0bfc583c2830b312bae1f0876895873f5c28248fd803a03b47cd807691f310cc218800d0b1a104247bc2c904ed1dee2b485670ef5200e34d902e8ef7049c27147578ace15ac371c61308991b7602f84328d271d0c0ea83ba8c8b1a4c39782f88a8b1c1c82590928727094c1c98fc4883b01a485743a18aba1ac42b9904b0e0d09ce1eb902683bf1ec47c9411d86fa0d7a084cfe105f1033e10a810880af309402b8c190816033c08e868f09d600dc007908f10122234266853b08a6118467f411d8036033c60c85ad081613ac08e8bfd0d1e00dc458900110122044407888d0fd6233426684cb1ef61adc35a855f02d6077c0ed879d0e5a1b7c3ab88f711f2226c42b850b0a8a0234005804f15d6084a0b7c05504ed047601b80411985033e0208037019d015e01b804100ae033e08c8cc280af102c60c80570d1e13ac01b80430082006c00680cf196e33042d6808d1f2a164c300888d100a1f142658507083a3042067cc190816033c61285ad0c021a3c275801b112a200c265811d083a2c1c458411d801a164c2838437006e33e2067cbbf1849015e61280cf05e6006c020803709d6187c30986010d1e16b402b826902320474404880f158e2b0c6638cb9103e201446688fd1fc6404435b86b50c8a1cbc3ce86dd117221241d040cf806e01046128057023e046465d405789d616b4006801b006e1a3c309861f04d2203c46686b50d6e1e743008809100a22342c984cd0996157c283872d086e30a466986e301163f8c3e283ed0c8a05bc0678273083a015c3bd4c2999ae33ec045841d0f89309602180371991306601b8d0e982f3dcc8474c13911a1f92608c437197d102e205840c98171cdc2a84c098c2a18e2602c6150c693006379859897fb078c5ad4bf98c26)) (q (ReplayFast.packedGroup 6 0x5960b28a00a477125491a522383e202e28d4c16921b1450e485892b048247b27a2cf4504ed381e13b8b9397260baa0b3c16712a137ee6e7865b096d0f966fd866907c937ee703866d1bf537e623e8069086935ee04c81f1018135e67b9892087cb19946fc416584da0f941df878102ca35e41e883dd1fb237846bd500593520b9c48d4fa3801e488a6bdcd7b0cd212f46fb4e018cb6373e6e789209af7281449089d71af627fa6e1c90b129a25844ad8d7b8e5e40126bcc16504da35e44688d7a9b7b349c042894f05ca25226bdc26d02ca062c6e6829f1997280c4f282e506ce332c4d74d799b9a062c6baca0306d627926b9d18d23520fea665c27b138523467b98951010a248240bc9f305ca0d944dd827b13a11c161b3894a89873774042895e84eb0b944dd418b8f021e3c36785fb0e5105961c1816482cf280c47a89c282cb0f941878325064e0d8c13683bf0b1e166c31e923b1c0216d4393829d05260dc41c484c30cd2199c0b2895f244a253c4a583e705ca1b844a4865b1baa254c2b1816707f647b442e885912b6239440382590e0a47f43a48b8907ae25820b3c58f046608e48fe894307aa2e220b2c63d0b360efc1b18327064a0c3c91d8e010b6a1c9c2618667031635ec6ba8d730d222794172823f07f621743f88cb702ca059a0c5c63d0b360efc1b18327064a0c3c91d8e010b6a1c9c261818b1991059e0b4816705ee205c13a418b8cce19a41df83271c021c9c91d83630b1e062c4f282e505d20fec84f885d11ca490438586e11352246c4e68dd504b247f45c4862907ae274a338c2590b1e163477b9142898737a47058d791b86332c6de802d09e6045c02584c30ce2489409e80e90fce1f5c0384671831619c2261c0f5098519c646887ab0ce123464f988d11381380691d8e0090eb207443a8fa2a48318a45c38a36a47f0ea405190d4a47b0ea4161523b8cca380a91cc7a523d948de8639092984b0fec612885ca46b08fc84f5233848e47b2918c09b05b548be1258259131548b68428576a44b253c174890a91af091c84f46718ce2235c1fd51fda45a47361138106a287043c06d865c9f6f41947db8862a13f1eb484f88629bfb279417289ae9bc3095c7e24ddd93e6374e174892e9b9f0b9c4d74dc9925e0b9c4dd4dc79aca03b46844d279a4e0b9c172891e9a4f26b417489189a3b45f427443e58f020f949128d2707fe1e241368d1d13e2371c1fc8dcf0b661d9c8e68dd29b8f1e041ff89f10f1237746e285b30ece378451a85fb14660dac358895d1432055c1a04d1d8f02349c1ff858f0f1237f48a185b30b6a1d9c31489f505ca0fe44de8dc70cb611a422e8d1d1d8a37228f6ccb90aed45260c1827b06bd450e6fe87811a4e0ffc3c48dcf07f218a45db89f49bfb1e0469383ff0f121e3c6ee8dc50b661d9c31489f50bf60b9451b89bd06ce0dac4e989611be309ec08e4d278f121e046fe85b30b8237746938df113e2100c8398215131a45248f691429be317042d98ddd1be2452636a8a349be31e243c08747078e45248fe898c9a4f37f46f885bf0b8216cc6f384691a4d37c66fe85b30b8219a46fc85bf1bce163c8ed845d1be148b62c7858d0f2e483c0838cff01b219728efc6e10e1546f66f2845d1bdd453e1e089e2a22b0c4c0fd4dfd8f121e043b38de29beb017c8104de3940218a45024ddba09615da6ebc1c9077123463d186e10ce21c2c47288d09bab036416d4bb592620f0c48e48d3915a234c33843e5976a0f926e8c92d1a570b8c4dc4bb58cca28021f2c781176a0ffc1368ddf07ca37425dacbb52449348e06c8d1f8496043a5dac6650b1e09b45da85bf1a3e1b548de4d219a46378c2308d209a4711a422e8d22976b37542f2858f0f121e043b385c5146a376c3a98bb523be37d42308d2b007a48148a7809b23c20a8a5dac7891bfa11642338df51a562ed401e8ec5222a48126eac58f0f0248b42df8d1f0daa452268fcdd508d211742318d1f1bae476c6ec522d8f121e043b391491bb5445632d84852229489e04d80bca44b09b47014ae195c204fa911c013010d453e3c4803d229e481290dc66d1401483e10a8221020d482e76f8f0308be35c2902c3bb22c207440604a0f8046012c5ec8a0f00e547f60e491ed862a0ee28f0c101006202f28efc78908f22ed422851dd849607ea8edc4791d89475602f8434a3a7044417c51478e5e451a8e5c691022e0be28dfc83517b146f63c48781229228d41c1831513e20ee41e381c9131946ee23e908ca31f0c441dc518581b245c612581069eaf045c7ab514f85ae17ba8a4ca3513be45241e1907313e12426025886510da219c41a87dd0f9624228a4c98d228628d260bc027182d06561208194956f167c55b4c37805e30da5fec02717f90e863ce83a0990f16746435113893a453a886c79f22913ee62e88fb8a1f3168484041df87e2077a591c3ed164543ce06990f8a19b070486645738aba15ca7c2c7a511e905fe0bf8f8498ab1bdc62a411d82ee04725d1c02f174543461e29170a15f13e48dd5075849e444a81ac23b21d923561f788d490c71eb443144fb89f640d27bcc0db1ef13cee2b38f3aa0e30e0c1f15053842a08840865051807a426a81dc08b0c0e0ac2819d0d505792cee2d08b3aa05f17442e9879886931b841a450238136025c16f4ff989a2) (q (ReplayFast.packedGroup 6 0x97e040825f24d2196c4fb8563010a25441b1806d14060dc44e186e102d208fc1f3863d212a064c1df87ef0fe62edc40388e9140a1d2c3834cdd810a25441b1806d19ba280c1bf91a913853376042895100da3bf41b889c2970b333c1ce460b8dc205a47b6439d83161e040b38de100ee02140b2825f0c7a2e14150826f199625444f28a031d1a08fc1f382e50f5604044d78cdd05ae09ec33289c324e22ffc69e8e330dc220f441f8cfb10b222d440483fb0c160e7440f901099bb163c2cd8e9d1a763e24404881f207611847188e8505ae447a40bc099013a33fc928848a8987205c6de84c304f61c125c2c78102ce378403b808502ca166c2c685b5052a25444f28d7505ca26bc32d8dd523aa27dc66e8497170933760808f5b0ce120c624d8efc8ce33cb469e8d3308ba34d203bca0102ce19c42498077106247f410c825713ca0b9468189ae995745ec29c407782ce03a40b2825f0b1e166c3c08de105520a7c2f285b50bf609bc4f28ccb14060b943d589af0cb609ec4e1807719ba338c234845d19563b1466f40778042099440887db11ea01da681c65b22a9340617d835c998b0b944db467182ce059412f8781021619c46628d011bc20aa414f85b50bf6340a40bc36b102d340e2c789e519960b947478e77135e196c22e8ec51d0133164ff849b13ee196c06d89af021e0b946624cd58b9e109a514c1d5039a139a418c16502ce20c414985b3145233544d74a298b1e059c07481650b361e243c08dd5171228a43148a0507ae1d9a514cd0d145238a2680c8310b6619c41b187890f0227fc66782e5135e0364927907b1302254491a83bf078e33de3b38a0490630d8c4188cd585ca333e1c189e4998b095c4f2483184be0a8c0748d07135e163c8ed858d1bf209bc2cd82d7199e19946818cd51a0220c440f880904ca00bc0158cf71e963312681c02104ca2024408881f0fb601cc0268e3f10623b82667c58f23b6166c6848ccf1a0620c440f92109a13008413288091022207c3ed8073009a39044188ee29a0f03a42c7858d0f1219c4683865d0bde26dc06d810f042a092c4bc8d0904ae26b2684c247213e0efc1e083bb1355341e12f82a30b1e166c32d827d05ae3e6c6838f0b1a123bac66bc021157e01347ce4cb583263dac383466f8592389a333c18306bd059e0b28cd702ce280224fd18d1389059e3c08d7921961e3c24f85e50bf619bc334866702ce01b414e82951fb23f1410b835f196a196c6e490050dc249cc173890b06d2450a65ac7811f8a08641ff8fa31969059e24f866f1af2097c70086670b1e163432e85fb0bca1e048658383053e09bc13d81668cdf127c3c08d79219619bc14e82951f4638043c08fc504320ffc65ac58f0b1a3d6432e466f9af219bc1c18d548cdf19bc6e380f1124119be65a927901ea248224fc7811af2432c2c7859b093e3e8c33786651a223e24404881f106a34bc25b865b08f211841608e4320760b2470f82911aab3f6425e4d2f8cca19a47d1858f1a5e196c1608e4720760b24712846900ba37cc7674d2f8b1e163432e91d5058e3ba481d8e4705ae05bc7124d118cca19a43c090cb04be358c69784791ab6344422e8d4e9a5f46ec6aa87812196163c2cd858d0f2e1e5432e84bb058e3fbc7ec825b052234bc91f80550b9e3ea413b8087106a006c7ca466f9af219bc6b789211b9e03c432d8f0b097637ee1c18fd88cdf19bc67d8809106a19b43c08d792196127c7d189211b9e0b9c32d8dfb006e021c023805d1e9a49da6fdc66d096e163c85e4d11806e021c02e8cb387060a82337c66d24f1127e6bc83f704be166c151849f0cd219946598809101a207c417866f1b9e0b1c16b82eb207603b466a466f9bf6358a24fc25f054609bc6bc82a907220ddc3c090cb24f619b4337849f1a2235bc32d80ed24dd49ee6fd8dc79b8e248293ccdfb1ac949de25b8e26947b28f44045275802a021a659c2651f120084659526d93ce0ba44914cd7a4da49aa667ccd705ae333a939c9491dfa26da938c951231a270a937d0051b9223d4485526d8f0247967e580be893f27dc24f89209deb47944064d078cca341c723802104ca202440f88311d8a3bd25c2ce7724da00bc5c247e18fc203da936ce0f1cfa05be2e7816ea4d735e4500524993820ba448d5155820e492408547fd837a1ff48aa472d8e5a22d2143c7970f2a3cfc8b1823121aa07141438018a4d31b3c2938727081e17125dbc7890f022eda839c20903cd3f2e1ed907283d740d47e581eaa4cf10d407082da90eb173c02a887504ed49962838536a4c7073479b5261874a0cf292fc8351e9949763d390949e6b09b41544e8d9e6a3a3c3328e8ca4970944925525b87aa030284ac23f2129496602a8f4ca44702649115257813a02f26f9c037010d37a66f48d2908be37ca92ac05b0a3148c60ea83bca37b46f4701481581ba48c22f6c5cd17b220542f64d738f4e08fc6b95253847e309291fc221247e0b6a928c0670a2a10da6d6c6651da136ae6d68daa9b6f196c2594dad8cda19a46db4dab9b5a19946d5524f81b2196c926c24b249712cc087524984b212ca923c4e70a3148de1e8923713bd3e1e37081691f0d49163d29243848215da901c00d240549061b1838b06e20e2451989cf12ba1e9c370823f07f6217441f88e5231a09bc15185e50e15) (ReplayFast.packedGroup 6 0x236c3c090cb0a7a15743c4863d12a6252c485895707d605c43708245019615dc88988ab114e10ec44d88070fa214242a081b5097e15644ac453d8f5206f432d8dc711b61e041208577115623941c183ff1f8a085493982410aee22bc2ae87890c7a27144e4891b155a1b7c88984bf087615644e5853d116e0fa41e889be91b70ddc898827b11b506f632d8dc70f02432c32a865900ee1e3c8a48ccf22d6403c1c88233042e086412683ff1eb227fc3d481bc9eb310d4009827d1eb106f62ae85190aee27dc4a889c312422604453859907d605a406584db0fa206f44fe4ccf9406371c4ff92690f1e45243c090cb07ee196c4a88ccf0f4609042bb88ab114e23944409271070649ce1b491259aaa3bf489291dea4e3246c5cf89c4a4d349a44ff526f87060f741ff52698a0e0b1c43a87a30f1e45243c090cb12a235544e14ccf999e37828a4c3772291493e17f835c8fb31afc394470d8dca05c43c4878f113620fc38647cf85fe430a3b8cf2d11562394453855d0dbe1dc48c0870b100e1f642cf874b0f9d42161208137210a41228b6c16b155a4604278922c8ee3090479688ab11361fc436f816b0a1645b40c8841b003e01ca386c509227612fc17986a88e131c343b88708a4831b7c385523fa1ea279291ac92f05c626ea24cc499125543d691a89ae9c671e7c2b740c9839607f203bc0c900ee38cc2fc80851e6b0e2479a4e33a1ea01dc4f28e33246b0b8c490522f81ce08c287ac0c903171e0486540c980ee032487a862f0bf21a0c25887890f02062c36987648317062c29c5211813e0b028a6d14d21e5220e866888321e543d687a8a0492db12544b6511ba236468a8fec36b246942f629b90bd0a7143d60c590f5140546ee0c18288a2f717bc160809f020d44363cf90d8a1eb032403b919b21ea01dc064864f0ca2163c3c490d32219450e27a8518a23f0f1c4c5510d8df627944a889ff1aea48d41df83c3078e275c4c081c9049645841dc85ef0582027c17d8107138601b477e50f59c3e0322869c9ff092a27da85ec4d11761427e416880a8193248403b80c905c638ca802c7f1077e21741fd40c9819227927e6c05d010d1dd612083a10d621dd48864f95935a0dac91a83bf07860f1c4d5897903920ee417982fb1b7a26a20c5c38b031526c64f382e313613a764de82e313e9233e4a482e3129d12664f782e3136d032603b80c90932233c3278e319246125449548cf870623523f1d0d30e0d17de1d282be893301dc24c85f7019217e432786510b1a1e043c7890b1246158c069892f04da05b41c182a10552244c1ff8fd900ba08d41df83d107ba24ac1448f2d123a24c445381bb0e5e44b224cc5f90c9e12622fbc0c900ee194448c44999c620e442dc8fd9096a1a0a064c0770bf2193c328858d0f021e3c74e826d02da17dc1c183ff1fb23f1415482a1077e0f441ee8233042e0174144835d05e6032425184991419032603680c90fc63e2403680c90c9e22a445688cf0c7603dc25a86830c4602c44c8897d23461e744c74f899e5a28dc81a898e8fc7262c51889dd0162434407b87e310993cb63d285769dd302c44c04ee3802e00540734ee1a10a15c274ec0771c6719444d74dc385f63e0a2fbc5f70d9e38c20b6c3db21e901de3c0816d219601dc719895c80ef05b43c090cb1c6605b403b86230f022edc1c183ff1fb20efc1e883dd1b853a160b885089c87205486a4e41945e0da44e64e3f80da0a8a719ce33030e05b403b85bd0b6216e42c887811c7e39041ff82a905420174043801100660f44186833c9c830e0c0b64e3f80ee05b43c0837707fe0f7431b4e3380ee05b47f486369c631e043c783910e51387e3c08bb69c0305a43d18efd230619b43f988e923bd37e67f586369be715f410a855482db05b45004d2b946a2634688c3c71f6d130e1b88340893f090424f428786ce477a0b6cd79050e34ac03b85b10b72163c2c687810f1e02046fc865d0c6e05b44f280850b7a16c426188d10f02280c03685b90f1237cc4e181691a2249726fcc2590f2e036c256810d02ca030488786369be716f42d88db784f60dc415042879af2371c1438db71bf9371e25089fe850f01dc2dc85b10f021e3c0b682871405130e1b184c305410a1e695807713ca0a1c6e38636850f02146fe80d900f61e5c143922f131604348848536850f0364040806d11a2260477e824b1386043413d8815050d371e6fe865b13ee27fc036878f11a235d491d8efd0782270c4eb827b1b8d372617d8272841308244804dc785f609cc10f83609b7b05a41a44d6f85e60d220e7c5570aa2073c2724d5b8f4a35561208fcc9a771ea42bb4d2f82d20642695c0770b7a16c415485b91a5627c431b87890f0234449204d2b99be01dc2de85b1054609ec13782a913ca18dc3d58d2b0716280a695c3630b720e243c4878112a249c411f883d10b20fec688c3bf0ed1341e4f7894f0482341a684c3c713a5341e4a789ef1382279c4f987a909363f32681cd27125a338e69589f099bf37f45004cdd929e2524172895c976f0e0c6f04b8582520cf2469c1210309205e37083690e15127e3d488d30aed0e762bb88ab114e20fc4408475093e284212fc7ad21b101de03b8a0082cf04b4118416581b6205a03bc07702ce05941ce8b8505ca1eac4d7865b13ee097c4ff849b19b9))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc1718978880718a403b8781120a28cc4978a2f0c9e0914508849d07063f141ff824d077e263c20183dd13c2431c7c449058c5205ac03b87810c7a1e3c4828a2d125626dc4ad864f047a0fb48278a0d0ac60e0c7e283ff042e09344c5840307ba277451881bb0f3a1cbc92789cd02d21b8453449058c5201dc3c087a507063f141ff8233049a0efc482895d1216250c327840312a6253424e90c70aed24161c1878107fe0efc7e2824d04661e942ae862902d601dc3c78959125a2464489864f07da100c1ee8923123a24c406981bb0e5e424c48288a702d244b448d495987061e041ff83bf1f8a093410b82330f4a18a403b89590c9e272c1b489c912f62714201849d144626fa4e4c7a513922562511d0c71e59272e31487a50f020ffc7e28233049a2564327821700ee1e3c4e58983209e127479688ab11ca2744927897a939718a43d2878107fe3f14119824d12b20efc10b8077212622ac3f888e51392100c4e5816913a203d48c149d18f4a44924e5d0c7137d27263c7924f209d25661df92371319100e3c083d112ae085420149578f120ee4181904e91a328644e788b582d2421244fc1790a5d21fe3ac82a683cb09443cb87890f2a1e04816828900c205d48628231036602ac0da813503c9216e36f91aa8fab17fc154474d8f120f548b087d503f518a6314874c906326a417289c08c531e045db86289037183c31947d983920f5417d83b88fab18642f7470b8f121e043854771a0e606423acc5d10bfd1d360b58dfc8e970b944bc470b8ece191630786348c5305ac6e745e78cae309a29ec2470f5a0d9c2bb84d31155142618183b888d726341e38a3486c31e74358870682d705ac3288a0082e3420c0c7416b82e205ac1b0852d12a10d860b5817100ee14841b086510caa27944fd87ab202611ac32d89f70ac608fc1f386510caa18f43c78633140a0e2c35f839d13860d94372870d10ba22d41fd874d0e963a7a235c6bb0c6a2e1a1b0c25b201d05c6385807702d605c450183610a5225421b0c7a30ca2195431a865b0c7a1e3c4f28d7513ee0f9c11f90130c8a158c50286290a3627ec36f839d1386134c42e88b507f61d2c3628f1682e3280c03b816b0bce0d843d1870b0ca219642ff80d90cb61e3c4a888d113ca27dc4fc90c51be2148c24b80ab0a7a270c4fd826f19961b840b8834b108220f444f887f11c61424143870709da199423543618e1601dc1b086510caa18d43c487811aea27e48098759140a0f843b547598cb627dc2b187a30f1218f43c786b1073a270c37081690e0e238c41e91ab0692275c17981c907aa0ee21b0c0770ca2195431a81870e1619642ff865b0f1e27946ba90130eb20d8429a475993f2260411f8759140a04dc3d187890f02270c0b486c3196e40143b347598f461ac431483c70eb2216c1fd470b840a179a322d199170d18260e482728bcf05ac6fd8d78873b0dc41ce44d391ca1c343559180873b09ec1ce449f8f121e3c26986c50d510d8613d849f030647541b081bd176105ae0b589fe8a7b0e24153450b8646463a24fc27b06e20a9a24dc03902c111c635586a8873b0bfc1ad437f8ab227b20b5c16b06fe35e406c86510cb62544468924a87231e043c7838b0fb10dfe0b5839106fe106403b84a1073910664f2836513850e7612087a90caa19643c487810c7a1e3c4e18169245a04d44f288d70b320efc1c586bf06761ca418185e513ae127c1e1862319ed0dfe03b878f04f60dfc29e835a87231ea40b5865b07221a341ce866d0936279c50889c523be23a44579064873b18241c8917f02d61a3412087a90aba195432c865b00ee18f469d922d1156229c41f841913e6288c4e8859907ce0ba446b86e522761a2c1ce8807022e0e6c8e987d4883318241208d3b115623941c8917f0f5205ac34690d90caa196432d82c700ee18f423880e9073a179c3ea83e711ae20d420c8d5517b2477a20cc241138a272420c859888e3090469d88ab11ca20fc44d88a70f521a34916855d249211c41f58d550dc2477c1a48aad230245b428588070bd2496408b868f1036233441b86450d6d18261c886090f52194432c8077138612842ff8a031aaa3bf4137806d054d1a3685191d088e33774924836908e11826283839104821ea40b5865b058e18f41b1847101d2270c2508a0302d2355477e86e11e5a48b402588ab003e2394039870b24be1f522f3c1870f520bac4e08d07105638048df91de88e309043d4855d1bba49b492486e11062126c1f581691a76355491688ab114e21d4025801f11ca22044038b9f08e201cc8ef87070d1a18243ea85e90bce20121c8c2410f5205ac32a86590cb601dc31e878f04f627944fb8d7509423dcc50183e723fa1664796868b115623943b8839113f51dc61b886668a7b0bfc80944198d160e468b68770837b1a9c2cc416b9b8e06f40b589ff0f52236c2ae900f046615dc45389c30f020e441ff863d07ba0f444fd8a0513ae1b948d5416b93fe06f432d8dc711b61e0486583f7058e18f42ae87a90a7a288c4af8a1113a205ac12083eb0dca15dc45588a7113620fc40385090a1612fc20d841912ae24bc7038de106c645ba4abc55d0f1218f406591130fa210ec2a081b50ab228aa29ec2050a790e76120917f21b248b400f807300920134025839c8a7b1ea40de865b1b8e) (ReplayFast.packedGroup 6 0x1e543c0878f20923edc45483bf0ff21d9c0f28f7d054d11c641482e308e21fec48e482992f226ac3fdc3c11f6d0b3e326864b0b3226447db83bf07820b3c4f147d980ee1e3c82787cf86e61f3a3b8c4db0d511d3612387a50c9e05ac39686e10e0e23a445781550aed1cb64d482e3123518a687989ec8317062c0494361812618a40b58781146628b48658ce3125a0d844c6870d87121c2e0a88b5a86c302141288781219627c412387a50f1e412445588a911ca1fe41c48361139e0794891828686c305dc86181b305f604d482e89de81a708e41e388e1160a0d82049c09301a614fc8cd854793ca05ac87a453f8c52280224fc3d7059d11c648289128807193432580770b310e7e503843d14290dfe10b857c869327a44d982e312490b4e74e8930859f192c3c483030a7d077609b823f078e238442e885f0fe21fec3b841c182d21b843f140d39bf6024e4a88a03080618a40b580770f121e0404981dd145a27bc4db864f0f4e0dac11f904f141a034c4c585390d821da41df83d907f6277442f885910ae211c0e08a2709ae3cea0e0c43d03821cc47d983490a8d034e3278a0d01a6413c11f836b0f4e0f9c3c487810d860b3c16989cd02d21da41df83d707f6277442f81bb16450d2625f82f31fb90b4e82786c30c9e28343c7837105fe493c24f8fdd043e287c25f84d704e643ac51389dd1132228486642cfa09e1b0c3278a0d0ac6285c09b82cf139a05a40c887ef107a1f441a481b503760bcc13989dc859f413c3c7837105fe493c7ee8f8302c612fc50f81911f1e43aa0eec0930f121e040ee83e10a721b5c3b4427190a20f320eec093080618a403b81dd0d1a0b4c13883e70f4a09042ae862902d601dc4dc898d139e23440b486d70e160efc1eb88631ae6277c42c82cf03761f42169c7a5048227c44bf837f1169077603b89e503ba09c63c4878104e20efc238904e84e30dac7db41dd86d61e3c3d2862900ee26341b881dd14321b5c38583bf1f6d0776831908513be058c6804093880618a40b580770c7a1e3c0498a2d13de28c432787a706d608fc8278a0d0ac6077446789dd07860fec42c91ab0dc21b7c4e68a1f06e2060c92741dd8ac61a2c4f7823f06d61e9c1f38a31136e18f44c583c707f6217442f8859107e239441481dd139a05a43708d7306922c8c8d5880704e206dc3958b010d5e1c1a0eec0d30f1218f43c7837105fe493c1ad8163043e09bc59182d303760aac1de89dc8127100c31480770a72024c1b590a3113627c2049c5390806024c3ec81dd140a18a40b5824b02ba1cb44d8864f00ee1c348278fb7078626fc8698169048214f479689db073e22aa396c1c90e991c363d2824106fe27c20eec7d90a72100c314816b00ee24a4327870d13a627d44c889bd14260fac0b480d303b91c363d2855d0c7a216c1f38d1112f605a4370904f0e1a0bcc1818349228e25f2386d04f0d8a18f424f8fdd130e135c386872d1311216e3d2824106ff254c1bf47d98a72100c31480770f12255c0ae87d91362192c327864d10b627d42cc892306e20bfc36283bf0675216e3c487d9048201dc42d815d00ee413c17f86c51f6e0efc1b8833a90b71e942ae863d13aa413c84982ff114e127c42d49b193e228d44ef895987863eda4abc539080618a40b580770f1e24a4325864f0c9a255c4fa8991137a284c2cc837107ce034c927816303bb434c0ee495780ee226c688898091371e9412087890f1e413c17f86c52126127c35488ab13d612fc44d90ea925334ac4f84923a1a647f248cc3c3137d233e0e483d512ad15062a083a10dc2270443acd1112f5216e42d89ea8a8327a468889848a7f255c1db849d83a20b0223ac227021d100e70f809286ff22ac8494309844e0432049c62902d601dc201849903861504049837f125a247c327836b0612246c718843b84823cb482589d08613193c0aa89190c9e248c069836b209e0fb43c487810f1e235c1df843b12260c245da84718d861da221dc36b03ba058c927437f82d6100c0e1854101261264120862900ee18f4671864f1362032c24e8f2d1156229c472888108ea0dfc346887513a20b8c4e0437f82d6150424c82410c52338c32789b1093a3cb445387a50c7a444c21d80cb0aba01dc3c4878f08e20dac4d683ed209e493c0b1821f03061f444f58aad097e14fc1bf44718f1e05ac2a08499048218a4671864f1362127479688ab107e1e9403b878908e20b8c46b8f95137a0efc827924f05fe1b0c0b1833b026a48b2238c78f04823cb445588e50f12413c92782ff030627ac5568ae9097e11c22a0c8cf1215070e91a89f281270d8c0b58403093218a403b8093125a246448f864f209e0dc448d81690dc2070c4928e3102d20904796853d1156249c1cfc83f1ade127a0eec7a50482157479688d7245a229c0ee87d08387193c49187a504821e0484283a1122624c41f086c320c224a40aa914d20c9024e0b5840309321e9412083630aba18a403b863d19c6193c4d880cb093a444c79688ab114e1fc441f88e5110211d41b8887507da0b8c4e08953209e05a43708efd09a60d248ef88b503221f4440391c3022e024c1cf854110e2070a43ac2411e5a22ac3d289a9209e3554269887492a720fc4e0904f02d2134c1a489eb05e6127a45ac9e9116a2702184c78903920ee4184904e920b)) (q (ReplayFast.packedGroup 6 0x16bc27788bb823247020a0c0ed117601c209dc141000604ea729d21504c111ce1058472913b046408b8e528ba3174444e4a718f521e7c53850c989e62d82863ca9d223e29927c4c6751f1142ae3d9857c9c0f188c7034d9f8e72367a48ac23d122925163d1894483cb1cf40f250a38f6a49ba1cec6f1073936f61b48dbc8f9f1bc43e743618e7a0d8284cc7372161199e37b8666a127185c8ed48898ac622222a2c79d0a89421602f92549a9700c40808d4aa0ff11f47cd4d5d866e1d8c19e4d4ba21e03026a4cd4b1aba118c23384591a9134f669e907f08c6119c699507f9a6e11a473b4d3d9d1e39ec2328d3ca0e7116473a506b84b215f20b8c24102e1418e08086829abb357422d84651d9135766a884571ab9412e02f8f9aa08b16ec8d75035814a152c0eb5005839e2fe400b84e520d526664cc849713453ece06c81069b8f371c5004f9d84a2041c06c917a9dc308ec09b8ee099ab33544f7485b90b619124efc9df13e13e568358bf89f1f095c1ee90249f1316ec3224a0f8592283a7c2cf3d20ad38262d58e089eef0464277904499ef0d0467b83389c43115c7104f7389f2264a59bc011166d3d6634786b69e5b1b5c74f4f1f86e605dc82b4eb1976214da74fc6cb0a713a7623a863d021e33fc4144e898a7214bc0bc85189c631b54361904e94f7125453d4e1f85ae1fea70ec02d09e63dda5cfc3150ecd1a9e3538b9e84cf16a41334e078b4e3f6a6fec04d00963872527c495149d251e6e789e49137251c44d4ddda2d2483a6ebc68d129d373e4c083c113ad36be11c892c92bf09ac00c489f913e06ca382c68d0e0a257a6cfc3d7077523c629c91430a6d070609b823506d2070244dc8f11135277e4ef898c9b1f3c7c54c4d799aea25426b7cdaf09da36726aac323054d34ae13686349a0f146429b43478dc20d1a680c5b10c6933de092816099ab33544c54ce38d961ca24efc3c113bd33561e089dc977f0dc45df4b0786e2060c333924f160d127682a849d204d251e478823f0472251a26ac53909aa14da427d035109e43a24edc5cf13b5333e22f8e809973091465c4ccb8f420f0c86690ab234532e60589098996f14440c24c279a6e03b4670427980aa09e2612c0f522a52f660ae820288e311c48744ae99c8a0b2471148e982d223d48ef826f11d22ba41514915847e08d448a4bb586d648ea0b3c16700312e863cb8795120a41fc14447e18fc215da0b5c7a502d52e7e09884e694d31b845344b5b90521462591c17712092c160a8902a8a8f0bec2a383b8925b1b841b3892c95d31fcc8824aad80aa3352537c031010d29a63d39232945708542be4a23885601aa50ac66d1f09276e02a8ba093a3072488a83b8939716e431841678f2e1e5409481669393074493149c584b2036c256810c936304b479b49978f4e0fea4c9c12702c1261e1e1899292af3ac43328eae92a7117c6cf49458f4a1e9c537492d8f4e3092494c0d700d5248e3d39252922700847ce8260920b01943b848f1848e08ec120894491c305fc7da47598b661d62468c5d90861233e10b91cc90b7163442d48b5a0160a9a23ac21708e9226e4b58235132d218e53384a114c907ae11d81ea90b7163c32e44d98f121e3c35484d900311dc63cb87890f2a1e043b848598c2e1142428c0db0965211e3cb8795107b026404b82309053018c21a47fb8c320b023ecc0a304611dc68168288859f3cf416780188e9b09240a88389206e07fc041807d22051cc60ab852e8dbf07b4060463d842a44622a3c21f06b9150632586388a7f00e4060853d802e0582269c24b20a607f224fc79d21250c2610b830883bb0dac0ee447191e2468a21dc38307fd100e00980e121a90e86328864487371ac40e04391846a43221b0c3d503c90b4e1878317055107961818dd683170da421d416b9e5a1b7c65c409380ee024c29f85fd0c9a192c1c8859882ab420c2b8409394060554049852900ee024c0aa853f0a3e062c0f2808502d6179433b907b044e27fc128851f0c9e1e944f2824713f61b7c16990d323d90b4e1b18157036505ae04282510f1e05ac4ff89fb13ca193c4e1904f21a614f20f2c18b0a8d05ae0bb837d218606cc18e82a882ab14fc0aa919b0a8e024c86d815586c2062c0aa8a2f02d6070c03b864b0c9a166404981e50e1a263a0f2c9f30f5a091c04282510f1e412445487f90f9e0e240f2415581260d840c589f902d601dc0aa849913de0944042838905a61c2c4c542d38f1e192c32685990f9e27341b386e107121e9c3278a0d0ac626dc1f687890c7a08e40698a310d86127c4ee83c103760fec42e885f10b223942698b23100e0a1c50f81630e6217940d98a2705520c743b8415581260d840c5816b13ca05541b1836705a605443ec8b5b0e590b4e12387a502d61e3c20187cf12f61cb48248251010a22a43fc81e583ca0a9c14f867704d641ec1139187059f05140d9415580ee05ac0498361031627e44f282470c9a193c32587890f020b3c0a887d907360e245ad872d0dc20e8416983e10d861d343b3833b0cea06f40aa8d8f09e23a221cdc40306c10b3e03b816b13ca091c1f387a50aba1e5c3c487950f0218f43c787d90a820b3c20186c3093e0e2423880850ff625ec4be86e120ca3edc45588a7077e20fc403876707363df488083468ff7021412387970f12) (q (ReplayFast.packedGroup 6 0x29242dc86d90d32474c224c2230aa911064cf84eb0036156c24990b30a4614848fb8ab11116245c220848f0a1a2abc5244441889213ac00d91f70c9e12043ac820f0cc61b642cd85c11922118c60d8c3116ca107c22088768cc71204327801b0d561de410382110ee61a6c5d8928d02fa24cc33189a312ea293409b83690fc524ce6418c3509de11945ae80391651245e249887922224a5c327881b2529243e89790a691172ac400d899f0a46124c85986ab0ef2081c1088773226e15f483582151ebe1434925890f094a268c4ba888b14cd243e48b890f1266222e09b888a956314845014aaf8b721b648e98ab9156a13bc5574a49a15e30aa4cfc01b0abe2ac49438523152a25c412d899e880316cc36c425b86c629241b58a6304b60c6c200499f8abe2a5400d86ab0ef2081c108877309261f8c09b90b3133d2ace32b8429091d2ac62af855d25212abe34d869d0d16157c2b0811b15722ac4557811f099e0cb444a8ab310762e72524c36306d23e0c52452a18b221032806c5b920194a7e648866388c6198c6185297803616e42df9111252b318c22b8c348ddf33ec3cc88790dde111c2cc511188b2118c6104bf18442120c2ac4a89a2220fea0dfd1af0215006e5f8855f0aba2a4494b801b17e24a7c54481bf252a49fa544c5610aba124c244850d15114a7e94b801b092644ca94ec5e7091144ae244848b0f1244aa899c5510aa61e24899529b8baa146294bcbf114f1302e2688c0aa52b136c2f35097892628ac84b50b98ac22672515c7b31455425e2b08a8e97e3425c2af8561150e006c24990b9226a2fc285ccc37212f146c0df840d217128ae5159096a173006c615845718b53db6377906c99f71cec39f8598957b193c43c401b8036322c7b681bf0ab62af485c908908222c7c00784671922184c5fc8cfb08a542e67b681bf1856118c2328c91163e184c9038ec5157a156c67d4f6d8aba15845448c37003615842499137252a29f453085270a522a344b7836b1eda01b407a90b912754a5661b81bf192e1584275840d252a4a5c94cc4eb0abe158424992990a6a1ee42be906b049e2a1c49d899d089202c458f90c116a54a662968a8ca52f13ac24986fb0d6214d412a857d0f662a3a94ac4f318552c1e37b8b06a527036c24752918a422a42947c0a508a53db63bc820704221dcc7b6528d8f1e120428c453d801e14f2944c5d325114a2e2ae8a80a5131bbc2cc4a798ac6157453c52878abe157451352858a362a4200dc01b08c64a1c615441388ce4a142095287803606fc2338411250b00f458f52838abe15845434c61807602e200dc01b18c23242940c6110c2615428a6cabf16ed4036309859898c3318427590b498c306fc64b8411006e010c85a84f515de2ddc63c8abf11263dea00dcc2b1922325c0df846508ae2c7c62d859f0ab6184c76286350c72193c3d89281003600ec01c900d055a453463c869f16ee16642ee8c60a503426c04e8ec51a3e02f2306c5630abe02543068444a4ff15842ae8a1ea4fb024c3434cfb8c6a18e432787b10e6e1e64545c6ef180117ae27a8ae689ff13fc5a941bf8bd633ec0df85bb0b6a124c341866d0ac215745458a990a36435a93cc01502c106fe2dd85c3037e2e042338b02837f06fc58f4cfb8bd616d464541bf8ac615743368cfb01e206fa2f5cc2b192e49e42f590af88c632422f5c5910b3616f45bb802f201a31e463090af0bd62d4a630c02f188e107c6308876986f158c2b08a748bd713cc61b85eaa4f7157c53f500d89da403293cc46324f14036204900d1ef549e664885b119153dee2af85610d1e131a609cc131ef549de05a824b220d49ce07f8cfea4e3027400c526f813220f40cb80ff14dd49b604b809d10f1107e2b18561083d49a680692638abe158408c84c8a4bf049c00c488b86d61f8a210c04d084112a627f8414837f12a4445880c8123207c04882b3037e1f1217bc69505ed496643b8813157d49563a985a50c553e661f986ed0f313ce632890ea96e71ef485084b116e63e6479c8ef72046352c6044be7814e2f9a924c0692491494e1f0876ca49f1bac394524b8f7a193c2be8219091d01de03b8f389e3b3c7414452498bc210d28f2c6511ec6479416e523b8b221be28d9c5ad23651a7e351869f0f3148de37787990d461462919c4ed1bfd48b61d59156a42b16ec20851ed97f23d6c06e82dea3cb03741614829a042175441480691ec5476e3df91e4a3a71a6434b8798a3a305240ac9066a39b16c42ff51a18dd21b9c2cc43878f760e1c7d751998f6e41b437386bb0e510e061c090b69be31bb46f8518f8956193c8c0c7bd0d0d45ee3dd8de0a2db11242485153815607ea68fc24b095e036c0868d1f095e036c7bc864f10f21ec43428687240e17548fd8f3a9a3f12bc06d8d1ea29b1ec447387990e6e3f028a4c1fd01560ab28a3c5ab11461a44608514387aa45825b9c0d916e5234621888d1227717743cc5131a05e17fa0a7c41d05c2196c4684143829e050c1fa90670462071c86f51258032419c02e82e09ee305dc0d941399ee204e2891d1a1003144662ca85fea22b165441442f58b1a0bd2889c43700c621e2882c041081d2d9e3088632870b0f6c1c28b66a2031e243be8680a1eb1e243be868121e717cc2fc8fc88a07140c64650eb8bfa43a63db8686a19b) (ReplayFast.packedGroup 6 0x117464940538342197c0298af10b5e32346dc91c5157d06860298af10ef216bc017804f0aca15ac0688c6f097203a47cf40d18ace15ac22b80d080a7013c2b2856b19a615ac027856700a603467e98c5c80a7115c637404f83422bc42b3856b0ee630b40278cc718b9013e0d08af10ee630b402785ad236a3262027cb21011a06845788773185a326c624802704ca204402986bd0016015406891b5009e3262068c4eb045646b46464053a3ce0342027c6cd004e099440788cd10221fac404888d103e023455d85650ab615ac35e800b17fa470409f86b723660154029804f181e08d40ed87d11002084c45388491082127c8c68b2717ae434460c900318f62ee426583a50836296a3b9cb2108be113462e44e389e613b43bd8b54889b11a43f141a19642009c2b485670ef21dcc64c85ad0f9e31746228bb901160994404881110d6068461684090f8a13ac276811309c631ea0d0c5670ad61134227858f03411f8e3ab8c928f9f1dcc64c85ad164202343bc802704ca117c4048c2d0f8a1af45aa8f4101a11dce0368b21045e159410e856b020e1dcc62e845b096a31ba3bcc5690ad6012c0268da28ee71d5c6498469187630b23b1c5ad15ee3d623aac03911851af608c81170d791b36348868f0d7b2f5c60c8c7a8d3b1e543c192150d01133608c84f10d1e13322c2c5bb23d11606045857f8b0a16042bf8f450561161613284871012161440f82b0890f28f413244858f7e1a02224c23b0ea9104e0e5824f03fd0ff6450889884b71b3435e859881a7413c343401b8ac6006c069855f14ed07962ea84308037079400d851b07f9006e12d81e501a6006c2498413049e443c85981cb0fc61df42ab86d90b1e3b1483a833303f9104e24981e501a6006c2ad84130f661cdc515857d042a09542aa869b090a47dc52485b90ec640145fc86130a1e02742cc8449181a19344cc8b5303c62c7a242c53d06662fe43b5441384b6124c0f2801b23ee29242dc820f0db21ef434c869b1be50ff60698c3684b707940698521186d08460e99188841b00c493841e594f2034e00d820d03ca034c3c0877d09260ff427e84f704b615545248447044216e41088ab30b310846108927e87fb006c106871b01a6124c1fe87b10db216e42d9868287fb006c106871b03ca083400d8493226a0ff452485b90ebe47a21fec20d01a6006c2df84130db21d7c648421183ca034c106801b09261ee43de87b3226a111c4e58a4909fa16fc36c420784ae0ff20f2c55f0aba2a442af8561150e08343de855f152608343d981e50df6034c00d851b0db216e42d98669120d07960f2820d0036157c2ae871b1555079610687b90abe2a52069c20d0abe121c24287b9152a121400d86ab041a1a7424387b90f661f0410885230abe034c1b18f8303ca0dac1b3896683cb25a41b48a4481a7083424287b30f72006c355869d090e1f04108851b24f6157c531855f152e1de43b986ab0e0e23ac4308207132e0efc2af80d307861f3c0f289888f9f157c52b42118efe1de42af82070ee615845548a6d154e1f3c5b485610abe29b41b1821106ce430c52847cf8abe15841df83c70786269c7938a5c890b15742428487911608343be801b0d363f8424385970e3647dc524875f13961efc3bc855d0a721f3c54089a1153a292c54d890f14c9222e10684930efa1e0400d869b04b6121c2c887bd0f6647a48fb8a48890f1b1400d425b89122fc443c420d8aba096c10684858abe2a4212dc25b09261214899850d2255121612d888b0442121424387870a1e1552445c44704b6006c2498ab312661a6400d8599201a222a499c55b0036096c49984931566111c49c888b0b3124e62ad801b04b624cc2498ab3201924ce34d8555043e088c94691d2922f33ec2cc84470aad1bbe8cf802b022e3ffa12dd27f041b0834249906b04b6146c49c84930afa086412d8ab30a36086c106801b0abe156c53f91f7094a292454185b90c9e1bba12dd283092641ac12d85611275096e249857d042a083412790b90ac229f4058801b040e1dcc2b084fd09ee29247af918b0c462a3c47d8a548423157c2b08a6d06d625da106c20d0926084412d86fb09d615f412a8534921f0d9c06949078cda3272445c5bf14911f8e34c869b1fc11dde2dc86388cc707543a183b8841b083412dc21124fd0836108849304b642cc10644498e6e1e6410d857c841b006c3558777041a081c3b98561151a2674296872112de04dc2249299212d112648783bf078e3fc453044418baa47e212dd2830423157c2248211250e148454a42118aba157c2248a910882148c22480db00361aac3bc855f040e08443b98971127a096c07a8cb48893110422484870a1e112422084870f0e08842aa4487845a089c2ad84930f32121c2148483252e33ea243c5190a921222224c78f0882089c243851900361a6c24292970bcd1106220899f09262acc00d86630e3e112424587e3091d198e2208493156613ac00d91f70a7205e4224848b091e4a3434d900d149111264cf8663092614342898449090244ca224c7370ab611243cc46638882267c2498ab309d6006c8fb8917088e198c38f87e3149216e464447e3888e006c27591f70aba193c48387e28cc7006c27591f708821574331864f0eb2083c3f1d29f1531198e4cf84eb0036156c249848f0a1a)))) (q (q (ReplayFast.packedGroup 6 0x31024e5c4b1230126ee1e191a29373036c257810c8757177437591f8858b18741d582c4934f117c62c49a38c9e412a307c60f0c221e624d0c16906d2460a4cfc83d245d267604988be926719444994999a026166430a82de932f440c1258231021a02d479f49898c1e185485244718f3e11c24bad13f10b225d24bbc45d1d0125d67ad82dc92e3027c05086208897037c22546c78d761b1c2cc466d92e219b46d649719d9e19a476d496f84b204324b4c9f31ba628ca4b3d13f1eb5258e1fa80dd014a08c24abcf2512ad001616486071e9a001415849498cca389a4a0c7b701a5230e30a88c2927b2e4419b493b87b6406249cc0db01aa114249bc683012618e4499c7b10d0d244681180c0920f1dfc3c7868680130e6400482b291873bc415f809f05c1112e2258878917f036417048a1810e00d4150440b8816103a44cc0db0c9e12bc43c488b8c2a2e22442c0930d0120b677489209043208441682ee904f11dc924400b8016209c40145c3814211ec227458b8b2a16442ff40af88d239540578f4b1b1514ee5d68477082200340078b6b08690876164821c815f1184233853b001e02bc208888b1cb502be44280af09fa3992057c53b08c239640538e2d110a02bc45085c30b6a370473088b10b9620242c5868f113102be44284eb009a30a46e080af113114ee44284f51186397c45f853b009a30a444284eb09fa39940578dc08a77395c29d858f082200342308593086a11dc72c48d388ee10d2461c4671cb522fe29d858f114346bc66d453b8a76221444cc4f51cbd14ee44284eb097e046427e8c290a75222e72c8bad1cad02be08c80251162305c05788088a77118472c8dc11cca397c229868f116214ec5e54885910a0044207488593f24a84442806d23ae04d431180ab1116397c44c85e5081a47dc4a0840e9117475c272850d1116226680a8e60911713942838dc11cae49648e14885a22e336a434c27b05c10e06376838090c30e3c8c84803859240ea2b4c56921f520061e8843a8feb1a8418647e38b2218c23ecc5b90c691f3e2de82a8874f0e9c18647c987c21e5612581fe8f1700cc92f478387d605a43fa477b8f7e0ffa284c73d0a111de62518cb88ee71efc6f047578eba43d2396c2bd013e1f621b7c36f0ccd1c166c984ef1cf51b363538bb085ef047c17b46bd8c26114a34ec5fd0d0515fe2fa85fb0b3115ae46982308acf1e1c28c445b88b634cc69b84571a69116e2b38e7708b639d22b3c465199d034623180d08ab71a9c27d8338834306846eb45038b4e16842d58f1889c7168470444c58b26163c2ff44b98dda0d72237c2fd06b111363c483b884ef440c0fd422fa09e1a02115c4ab21cd08763e4827680a30144619822b16120872115c3f104550876028821d17ca1134117811b045a0fcc1fa89a9068a0d945e3894911ba02ac862445986ca2572117c79707ea0fbc693822f234a3742226c11b07e20fcc1fa83ef135a27045848345057e0af45e38597117d08be1f983f5246a0d9c396421d87e20144619821d0457406c8ec8b0d08c2307a10ec051174a2c2410e8c03064a08746018c3306462d8c7f182ac843b0fd41f889ab07de26b43c68785077e0f0c1cc89bd173e2f1a028c3f10436088c1fa83ef00a20efc8e78ba516122c3c4d689ab17ca0e641e08bc712f20c4c8a988dc80a3046c0288ad90096300c8e78b09174a08741918b6300420c942c082ac843b0fcc1fa8c03239e2c244d483ef135a046c028826f0452086c5f2829f06ca0cbc0d9894880a3473c58483f307ea0fbc02889ad13520a745f2836706ca26ec4a485fd010a349c4dc405180da300c8e78b0902360fcc1fa822f135201441918be5062e0872028d1cf16120fd41f789ad110a046c1378b630542009c1b1822b00a20e241c5894924ba26ea117c11b04de08bc1568325054108be46e8bc7185e046c3c283f30f260fd4191833117ca1ca461c83450e0228ea115cba502362c242bf421d868a2f1a0d0c3f70e0903462038fbd08ca35aa029c23f04862442027c053191a013c24987950f061a1c90d405380a630b4027846501a22c82029c04f00a633e43ab8b2108ce324a029cc5d00a6324c22c804e80a731941158c49009e11bc10e822f009e124c0868b210ad603c449b404f98de12e40298c2d009e2de40d084c5005a32342d0840910ca21a4466844d172e140c64c86cd156e0a2c5fb444d80a630b43ca822f0ace15ac137844d0112113c62e845f08ba02545908c9316be2ee225cc04f16f206842628053185a13ac27184ef0ab63262226c053185a013c5bc81a1098a00b435e87c51982015462441db81161f120d0c053185a068462e8cf9089a2c820d0c053185a12e45aa81db034213ac277855b900631ea0d0c04f16f2076c1958bf709722d5435e81a10ab62bc43bc818d027a307403a455b809e0a6c5bc41db89722d5435e8053185a013c5bc8c990b56138c0ed832305362fdc4b18af083b7014c616878b0f06076a25cc04f16f2014c616878b0f060cd419781db8ed2076c20dc67b0c6d06860278b7900a630b4011829b15e1014e0278c2916f1013e0d0804f00a630b467c8c5d0aca15ac6328c9308b212cc637422b8ad215ac0f241a1809e014c616803d0d3a014c6169089009d014e02781a100a6159c2b580d11fa631bc62e867b03b7) (ReplayFast.packedGroup 6 0x61273ac78d0aad395e04982e11cae340a72fc51d0a321dfc3c3878f0f261a146994e5986ce292a72bc7bd0d0926c64d88f37025208c271fc61b08a915362a682249c5b0ecc1614e1799f6155a704c1d11f4138067f48d9f128d37ce67c91689bd309b431c41bf837e1a0c84491e7021506fe63285bb037d378610c90ce9baf0fcc0bb82309ba71edc2fe907c82870fd40bc824902863d3c0d98083220537460a2815320cd37061b98b049b7316ec4cc4db780ca01841184dad875a08c26d1c5ab2101364e27988a31ffa2c226b9c1ed046135be6b78db493431e9440b8f6b134135ae051823088931cbc1e2844891c30dc44704d5f88a2113c30d85549aaf040c6674b678b623fcc5b346998db2317434b86990cee19fc3cc4c5da2321b62027c04f18b9019e02780668bb3013c2ec44c1809e130261dc04f1875307e0278c1e8903013c2404b21809e2c8238dc04f0e35258e0278962933f013c4cf460f809e183a528c04f14a129260278a4894b7013c52d4997809e265a2b5c04f0ad51a260278688835f013c0d7472d809e1cb23fac04f0fe9354e027926e9a6b013c91b4d33809e44c20a1c04f028520f6027883c8d3f013c34f4d27809e474a468c04f11a134860278f1c9a3b013c7cc4197809e065a67cc04f1f01338e027902e83bf013c0ef46a1809e1a82669c04f22c5333e0278f1a998f013c8be4cc1809e447265cc04f21ed32d60278fa891cf013c4734c9d809e40b264dc04f1fbd32660278f6e9927013c7be4c8d809e3ec2644c04f1eb9048602781208f33013c3cc4231809e08c2544c23907822a2482e4c83809e1a7c68e4c7b809e019c21a4c738b9e20125edc80b0f961ab2284c5090b31087604a821c921316ac5ed408b921223b2005c08b0096002a627c0170585269662784548dcb1b944d24c718b2e164431a4c6f8b7618d2636c3e103fd2d1e0068b4698d3139c34d87330ed115961f885650f661ce42604995881e10340068f8a930f08fc5d2892d02d209bc2f28e3f17411b964c38994873b36dc13d839d04d609b40bd901322811b3e3728e848d7f1b3c35f85988c1708fc3d3860a98bb0fbc3df869e80131a442d287530c0e1adc46c881f022200220a3c0df01c6051a554caa92385315e27a901498930c341878692988b0e240434c3f8446086c8a4406780ce3e4a61dd11d03f930e688181fc986f029c30f82c0986b07241ec87949867481c229861b0ed530be07180188b0b092410f81fb016a02dc79e44818c2616ec2ea8411001a003c21a843708a612049448cfb1efa1e642ff87af0b092086410903a985b00e436fc0990dbd10f6320843c98471e3c3c08728983f166447385fe8bb3175c2d987191ede474c30e85988983176489d43fd87fa130260ec6912365306623084691c2d2c0608b86911601305e3c48686844b088c11249bb8f4226ea5dcc23b1771303e1b48e0081a3124c0684c038e6e1d922e8c5b30ba10dee3dd837a90d3194443443a7825a0e9a271c5af09c52d362d18be088df13f48fb4053848e014a0bdc17b08dd29c63d68a708ca7026c916444b8ca6112a00dc01b16992ff600d8c2295cb006c5724bf7803631c25f8c01b18d92e3e00d8b8e9767006c5d94b6f80362dba58ac01b16292f9600d8c7297af006c62b4bcb803631a25e4c01b187d23a61b488e8978f0fac7c347e1848a1f825dcc79f22351516120854493a30f544e8492386d6248a5d0c36b24b9176e2ed8ba0974b0d946b942878f4e0a1a5cfc0db10f12e76255910e972f49141b4870711552de612a857c8a871ecc7e143fd87fa150a5b9c513086d2da64b38dd4819f033c5b1c0b722052d7e0428f848e0f1b840b487f1107e23940c88dbd0e0e04d48484b5d8a1a10725aac3b9076a2ca630e85ee964f036c8f14791a4821e448c9471b8e221c6c3cc4b218cea19f48e94139916200ac09c4b0f8476128c05887e0961b16c43184b098b561022459c8b322dd130637284c095ef1edc2fe872895e31ebc6714ad98f121da256ac6ed06bd2aee39c87b307b2182412781c90ed20c840ff4ab98dc20d9c3834ab79e6234e255acea309da3aca559c7870ed12ac60498684937726ec7f39064955f482c6af8ecb08c2354a441cc531d6913062608e84892b12544414aab9a9a359c2768d6c95533d4c5e44887a10615ca24fc241093d215e06c8868892f021482b44738f7e3eba21ec88710ae125c21e847321592a9e1ea913c91bf1ce43b4483b81b61242112c2250f310bde2d5869105ee20ec46f8ad490471bb41ad42f987320be44119002899f15842af84ce953b0fac1f3836c8b03009c2c04a9b8126429254bc7bb07fd09e62e78278952b024c2484a938dae1db2547c65116e515be3d2856e87bf0e0c49d424d849a0f7c8124a8d88ba3bca238c3c508e12a1e6b680ed1a1d2a06155884e94ff0bec19c4a7d843e085c0ff4a798c9e12223b7c0e50edd0dee1bd83fe94ef0dec376835d042e355a2f8c58d0b2a17c41174a6d838a05240ff4a67a1ae44140fe4a638482127c4598dbc94c349841a04a5d946e34444c74a5b8492458a1bccd211bd1094e12987bf06f23f12064c249019119a6334884e94af406c4774a55a27e3e6c1704a518f3215245244a4d8b722662524c69f09cd29163d88c40947b14342824a3b8bba1bdc8fc4a2b8eba)) (q (ReplayFast.packedGroup 6 0x388470d523187c60c3c918530b8c3a0afa984c61d0f314c1e3db85f1232a1a04394864b0d7d16fe2df8410a007019c8018230a60b2c1495f53038ba61be2980c25125ae415a97fc0a305860b040e6865122494526614838906560ca48a452fd8506461289dd13b20654bee31e826f0236092c69192d8a5f303e407f8f79113247e4884909aa5ef1a9419c52bd820a04048859174a30b18b43178fc9253d0b4e3db85fd054e09bc08d91850b7a19d495387991a3a46844c482d2a54f1d74308863885a717f4153826f02361edc515800d00260194142915b23320b4c6bd920ea30b1edc2fe91a50be243dc2e092bc98ab46149534b8798aa2e1a95ac7b115610b4e62090a1054e0a241698cf9256949f63d8927c945709bc08d828914563e6297ac38904d60b3a979d18722e122d645a82a89c1703fc70552f18be619cc33d85b10b32484c3098878947305a451c918ca5df0e2419e52eba5d63bc2976c5b10c714bae1eb8c0886ff14dc1bf8358809f0fbc0278d270a094b960d392e4a47b028c91e4a77863229da974d0391ee24b62973c51f0df249c669392708c4318842cc52e583520a7a971c21b045206ca8a5d14b07c54b8605182c2a59b16c49664e0b81f2048479b4e078b5616bc7038e0aa4df0ef439e926ea5bf163c64452dd813a124296dc199257d4b662eb8d20a5af054c16752d58c1e18d2866c18d21994b4e17d83e2a4b7026c92d91c6a5a31e2c1568cc68e831cf43a0857ea597466c0f881f9016a02dc23a8df30a72006426a813306361412963c3f10f3242ce64690b2a583053400c4e9d8536462431e84751be600ec74e824b204249b406051e986b61e1c9654f6d8f623db43cc514b861e0ef24e4c3f101020214343810501fa12bc2588537258e272405482310dc647a47d6507184961ef433e810d0a72092c8a591869ffb0cbc03d8ffd182e4b04838824b259d3ff618b85bd065e0a3408280fd095e3ff496790709ab3115c6ac52cfa21607f2966c60f0c6541be83787290dda0a22965c6210de94b268f58504a58f27240be82309ffb0fc44e48231077a1e1c3a0873d0b323ff42f152318e8648c2962c7990e8b183c3a252c38f621a02960c317077a07440e6895ea57f20f406052bd8c9644d2905c0132415487e0f8883d243e267a95dc00d1f313db62608f6d086d150634f84e480ef1a1c03b8540a57349745158434a56f086c1168106a56b41c46209287077935566aa82a2a0e30f8c8388772982f1df460b52b386ee0aa2958c067086d4abe954883d03ad4ab664e8d20a557357c477490f8dc2243a952c6fd04324a92954c10301f608c2953c6fd241e45c412592a5a422164c69052a3843237447aa52a18c5a1ec4317875d253f1bd43cc529986ea1afc3944c018026300294bc6f70a6d4a566f284f31c094a469178f16a51b35bc2799046a33f0e248cf52878c2242ce39e8598980300348594b0f8ad23002105c20b161d4a0e5f485050a1e14da5f1c38917c52436120890ca3ef15ec28d91f6a4f714d42bd8517046149c634f8504a4df1d042cc52618b261c726d3c03b244d346e66384e492a7254c6d34d179a2a346c22e8d1687530ea40f883e2a4bf364473c84f31d35497626084348deb1bd43788598a4b30b0c925c5970619490e30d879882e305c492152378c3e406c35f9260a46b1354099471d8b2e1be2389c7130e3a1e62917c4f31dad48a635f86110e35486e37c87989187230c16e520b802e06128fbc2310a6a15ac0c28cc70a0947a628b8536a3c7145c3cc4a15942a356a392c75d0ec21e6238bc7170e4a1e628e9c5bd131218e28d6cf830a6d468e879876aa33f08641138dd10365195632a901306c20b0a8c9c61d0d11462610d822d021d460604f80e6a2fb199c29b4f93996a3e4c04351638f0a1e5c3405153849e452251eca3d0a6d452629b8a3d0a7144f630988989823304409f513b839244627e3cfc70c71341e26a8d06a26b1edc35f9133a3421ca2898c199034608c2897c149230d44ae3b487870bc63f2288ed20f23b9446e1dd87410a11430e861878715e1446604d8b55057944460528bf8a20b41547a88de8a1f71be430750f79846469287ac221043247440fd4d438f622212380c7011a854346137811b0d420d5c867c60f0b31430e36587af0ecd40be2de902ea1730adc284c26d0a1142ce00a9124984b05a41228c25231942be28e841ca15b088410c81fea14f1e1c3be87288dbf040c36f430781b20fd405b81c90c12334c1838db702fa3cf474250978c3a1c6a52ac05f24922952848cd270d420cfa36fc0391aae1b7c6db5083830a08c2840c5b90c723e1e31787b116421d6c7c3505d87ea0b5c2eb85ff2097468464d503b8ebe349a817c9890c6940b665a8086a04b0a2469081c922d140162c68593126d400e28a84329fff16341444ffd8a2a1b727f9c37124193f9e62082889fc7095c0864fdf869a48327d8cfa31a8b06740d682308e031c046a24fa98c2232227cfc5b1245217fa7cdc6bf18453e6664e82889f2706747c5c83d01793e1e64e85989f03440c1184f7d824a006271fccfb1c7d3dbe1f88301107a00627aec91f12360d9c4974f5382fa14627a2c2110aa93cc60498c9a9e4b086c116810c9e3b02a400c4f1b99f61542767c77f0f1e1a12759c015026605cc5374e858252) (q (ReplayFast.packedGroup 6 0x36c4cb93548eef305c34182ff04de193406787730eee042c31e915d12a227945028a0313862e941df83c30776275a3bbc2ff0d0601ec7f342ff8c9a033c17f8683096245f417f8683019e124c153806d09621dcc3bb469da6ae253a17fc64d019e0bfc25882a1054e45f42de86390c2a12bc080806d0cea19f42588493019e1dcc0d0853913923ff44b692bd26ae08fc43a42ff8c9a033c48382a1054e16f434e866706b60bfc82789cb0a6d1a762de806d019e19343b9869d0f7a38cc4a788b326ad38ce32680cf006a16f434e87bd0f0a1dcc0d0807b00da38cc29b8951047e21d4125907101f24422719c5bd0d3a1ef4459cde9227a434a34ec96501a519362fe80cf0c9a4c1a07ec10501fa08c2326c64d0d3a31043db84b1092609bc08d80cf0ee64a64144805d055237a430786eb140a25444f289ff138627ec719836511651a76067868312ca2502326c5fd019e0a841538b0f096201b434e87b70ee64c1c3268de90c2234743bb4919923243623bbc95113ca28144e189ff0f420d948d4469d89261a7424987b7019e17f448386870e52192c3bb4b0f8f6e193434340cf87120e0c06749918f6209bc08d92fc8bb72c3c3cc4495892a2752067c3710bb60e2c067828b0962124c1b189909b9f27046ad89f294bb275c46b8a5d0786347e6ad89d2948b4ccc5d245db819e09bc08d85db1a3e09446aa829105260df483d863d0d06305c06c8f99148a34822edc0cf0f7e095c148828b05264acc86e863d0bb643826aac26f0236017431e8db69a3f033c149927d019e0a4c60b82910c7a09bc08d8d1f04b22a3c3de83712559347e067829105160d8c1b8838b1a3e48346918bb484c3427c1304d1f9ef233e68698990937342645134745913226e45938d1f2139033e1c4874520be0d8c0678fe9053a0a641b8838b19f2466c31e92b50c5a042c2f78d9f231211d46f985f90be63fa46aa895b139a28bc4f789871b9e33526aac63d256a18b408585ef1b3e17944a882411aa9373e23a863d021602d405b80190b32052418292349aab3fa44f293251322373c68f90d2819f0dc43a2836305320e2c1c180cf19f3124c2588991932227fa067c74507160e0c14c829d019e2ed64a88a03138627949958986819f466c0674a5d946e0f0c4f049e3a66a253a067c539021617e405b84110c7a462423a8cf92596033a4c8c9511406270c99182410f4a0efc5cb4745a59e1d1482f8991054649f4258849306c635546a18fe9062218b424e934293234b3c151919b1aaa0ca41c5826b0f2a087c881914912511d161c1899109621d1497c4959842a087c95f920e8e8b264425889ff0706417c967899106c60a8c1c5826b1aaa0c441958329223a03ec05a913b0e8a440490289588e8b30a4258867d0cea25943ca92830e89256650289d712b227924c8d2cf20be0d8c085863d0d06305c055915d265a08cc12b82590496452c1dd82a30b7a00ec1c5909b11321a0c311896512da034c3cd89911462262c47d89dc932325f44fa897f13aa260e1e28bb892fb29744be89911426278c1e08bb492fb34444c1897d07862ed2996d2cf0216462423a883d054600ec6aa8329021618f43ca80c0a59f4b3c12b8259020a092c93e92f986c64d52967c371259d01de3de8076a59f4be41c584b109260d8c967806d1fd2280c4f287a726a125b64a7895b266a25b2967c4b1095e124c036836307064b3c44d932d10eb4d4c0b489cd138221d44e9532d929e256c996896ca6a7064c3f8885d26a64d5e4e089f31dfa27ba9a9d32f04be431c1fd52cf820214e40ae92cea5f34be49a95355930228144ff8d1113c94be604992f900da0d8c4e5868721a61e6c9a852f98d06020403d88990c9e426c3438d1f0f0a310497c53538716020408689b90612024c483868313961a1c3d88c41230e4754683535192a2270c8d489fea69f30b4907534d8d360cfa9a5c0b5016e00629a4cf5b11dd47ce8f989f4a68f14dc29c84f917611dd64ff8fb713c907763ba8fb703b94d16996894ea687251c9914b63820e2d8c118474583961d129a0cc410d014cfe0c09108a67b45a4085533b87ee4cac991533991322c4c7b4531da63a0d0297dc29525f525b64b688d6a3e747cc4bf4cd3931e0f1c51b4585871a05442c28b049233058c0b48cd31232274a99bc7890ed5125624a89eca66b25841e1894ca23f447c518533387862772998c14902b20062997c7a70f4228da067c24b02ba033a996c961078e250a3a2c223044a07243a2532b940a0f1c4c05329a2c22772993c153028a0062986c75b0c71466629b86f711e13e6e881930c970b420c118856b17092bc68cc86e915e11936325864d1f354c964f28a03125a270a64ec11b19394c8e4f288d713fd32362c985970df23232990c4c12561285e27a8fdc83bb28c44ad8a2f142e07744c5477593de27cc4a789f50eea27a298fcecd2012353298ec159225d0ec61d88230a63708041018033220539d61118e749e7f087c0548f3ea633440c2b540cf819e07fa98bc3b1025a0c3298acc370d261b8a108c211251d4a66376860f253125063db8907128216e4394531382420582841ccb521054c4669386d888cb11946354d13805a344a379c6f30bc54c3e74584651a713ab60108eac877b0f8c17d83bca61b38241f14e278b1a165436c4e219c4e) (ReplayFast.packedGroup 6 0x115c74747738d263f5a3a2c7bf1f4d1c2e4328408819f033c7798d6108be3b32384c8c90c551a76525897306ca2992326c45d1d0504b609682308c8f323c2348b1c8c531edc39444d391ae124c269462180961734651460ba61e39e22f8c3010769161618183b68aef4b2419f44b1875e0cfa257c5970c3a4c0c3cc44978d3e3c6a17fd04f0c410b4e823928d20b635ba035c17d0a1a01aa0dfccc71491033e98f90091ab101de0df8077019e16120dfc1bf019e1dcc169819505f90b4e06781bf0ee60b4c17eca0313ca0d9c4e142d38aee033c03b80850f6e17f415382a905a60bf48d290f720fa2c8c19a8496837f01dc06781bf05fe15dc25886770cf619fc25790f30c1617c44ff460b810a09441f98f710f321bdc29785010ec917c617f80cf037e15dc24985e50ee627945018a691385161612880851ee205dc1f9870b02a6051495f9187218912be03b80cf095e15de0678077010a09442a3d07b01aa035c96b8de085ff151c03b808504a2033c15382a905fe12c40df849304de046c3b989e5140627fc99190e31156024c6a1883f132218b44e186e10696058c1358b05260a25647ce8e008a8f01dc04280cf054e0bfc257c4b109261dcc4f2870b26750bfe03b8251019e41ec23a8d5501aa4c020dfc5fd0f6e01dc12880cf010a0a9c15481bf1be20a047b8833520dd06fe03b80cf010a0aa415381950f6e09440df82d3260e0bf604282a704de046c15482511882474c1448d210b0a37720dfd0870d0e35543b84077819e1dcc0df8d7905fe06fc03b87b105fa0fcc25784b10cee4a5c879879885fb06fc06782fd095f01dc95a919b00ee0bfc33981bf0be6033c25790d317da151a257c2ff0ce606fc2f980770e8a14dc10d849e85ff06fc03b87b1019e0bfc2bb84af096217c48ca868102fe41fc29b8b870a7117c61f987b10c5e18b433a91850dea264415386670dba178a2bbd27d00ed151e29b849f8c5e1ec48368fc90ad11256114851885ff06fc03b80cf24fa0bf624984b1116906fe0678077032b17f457887b122c646542f890f711ce1b1a03bc07720be033c3b98195037e08fe13d81a0837f01dc82f827b00ee06fc0ca905f151e194485080cf0ee60a54147827d0a6e0bf45da41bf80ee417c13d819500ee417c13780d9151e42840678773037e124c2578f5b0a6e14e413e82ff00da1a7411f895085ff417c13e86512142033c1548c2905fa474c13589110ce10bf606c83f5049631548119106847f08fc997849300da0414080808110ea0bf48818a2f139a45d41df8ba4837f065403b8a8f019e1dcc34189890c7216f467c819500ee2a3c0678683131218e429b85390b7a305c850877311322f9c7fc8bb4832b17f403b87b720be19441fa80cf0d0e1a044c490810c72429c92785bd1a3a417c06c90a107ea033c13e82a9020a020497f8b8482d740846fa90be80ef466c06787730c9a35e40ca80770bca19340678773037e124c257867b12a2125492482ff13de27cc4fa89ad13ce090424f816b114e27ac44081830c8e466474c845d1cf10bfe4ff80cf032a06fc2578951047e19349978077092a0a3c2fc82810bae0bfc33f867709260fcc2f288d70aee0efc45588e5140648e438486db0d564b1c4be833904964c741aa8b62892b065432680cf22f90bfe067819500ee193414a917c837f06543268077019e06fc17f8e770a7214dc2758667051e2d846e542ff832a01dc067877321a63de417f8b2704964d5217fc2950cce11020cac64d019e25440ca849311650bf648c88d6832b01dc0ca85d705f9065617f81bf0c9a033c3b981a100ee197c074849521a639dc7478e0f0a72169c2758195165a33820cacdf51cfa065422e8e2f186e3a0224ac0cf0ee6193403b85e512a206842a3806d140612544e1454780ee3de42ea864f019e042c74e829e892b182c4d089ee85ff19340678773034201dc32f80e90cf24bb462085b1267218548698e2f17da183c29b85131cfa065470782fd852a4bec99e8288832b0b244ed40778c9a033c3b982ff00ee12bc2589249139225440ca899713de26b44f38537217a370c24a419580ee033c0ca87730c9a12c417e89c912a227fc4f280cf092612bc88082a9232a235c1df80cf04d6151c470897d01aa02d48b84195819e1dcc3268077092612bc25882ff1392254417e919504de046c02e9063020a0a346ba808100da2544470819513de27d44d689e704821e7c2bb90d9114e058c44088f30c5106560ca89fe9393193403b84b10926033c45ac951116727fc50187778316270a17ec64d00ee0bfc25784b1019e19f433a8c4105fa1ddc15485bd21a246b23bbc0cf0ee6193417f8077095e12c433e867505fa3104249826f03420a24154800d002637a48ad861112a21ddc4f789c1031627ca3bbc777145e28c44e68ba5077e447c1e193288eef046c46b8a5d077e450c4ac911a85fb3104924826f0236017414489650a6e42f437b8dc32589065699788d7032a0efc09a8277066e0bec4be407785fe1ddc14082830d06188c483826f0236033c3b9896500ee11d4154810b116a16f417e82fb209e4d2c4eb8947139628144ff8bb9130101de34180770c9a033c3b98d791165265e1b58a0291670bfc14681bf0c9a033c4598dcb1cee2d4429c48b385fe02043bb828104de046c067877321a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49d2271ced509c637ac2cf8de69a2b14442878d14a1ef009c9104a5d804e2972878cc2f091d33863ad8ce0a1c7060429b50dd9e424832862c72723992b0e28d8ac29e434164790414f829e038407284328617240c18582da9e434314924858d24cd366628d914498ab07cc62a4d9581f645da699c75b0ebe34ca682cd051ac2388c6fb804b02810b6e83382da958715dc8548ac2894b483c69044a19e421294250893e953f056498c4a6b9ac203b4682421d8b9a0872520ca6b153e0b945204cc3998603b468c496397f2482c4b14d8fa0b22f9c3b7414ba41e052c8ee4d839ff603b455540e381c60a2253dcd8f094229ea6bfc50f05a532f66c18d951b3232f45078d7ea1b3416406c88b2a18b41649248903222a0b6a85fc27b054507ee110821903f5056e137811a8297052c0ad92f298d3419c16f4a5381422fe2372c6e518d2294c1cb83c50dc942f60308490a17714dc27c842b0a3122de32188b6a10f421c3cc4c2f81be30ba85bd1b10d652b663c08ad8a14304a43fa4ac395860cfa559c77f15653e567ca86e28de710a4379508791e61972595c0130d7902a6054817c962f2c5c2768b2a98cf014463a84ed18cd40a67e487689e2b143478a4ed589c616b42d18edc84d326845d18b3f04d2168c76a4efb8d3e40a2634d14f14d52ad670292331bc928a655a8eb68d4f1dfc84346a3a0c231a21dbc6930d4e0edc1da86a3145135a676a8d6908be3bea782cf051e1213b4766509d801a49e2843c7870f1e176a83fc6a511e540d609790348ee70cfc28287730aed41f6309928ea0f71a9c9a684e693b3284c4f383c313b141ce30d8ec4a0e3437c815506383e63e2a716c0a31c59313e30e83af189e1fd282fc7bd1109416e110822d264134fe7948d3e9bb71e946ed87a50e05411e0bc8d34905344fc414504388fe31ea3a1d1eb0e861a9a72cc4ab086128be4f78e59145d40be12a8f708e8b3f243b342b7853e0adc3a2807704d640bc0a28e8f247d40be15b8de11ec61d1403b923e93531ec48d14367935a0d9c4d450098dea42da803c9c714360d9c4f44d6b813e35aa6e0cd2714c132e665c8dc09753144c6cd4317886210cc2c98ba8856f0a9c18b85fd056e3f646bc4317862e19ec15b90070c1524b64e18947140624b44f250078cf63ef603b90e7017d0c5e2fe9007062e3ef47bc8534a00f0a7c74a8077007602f404e864c9f2343cc7c84a518a1e29427fec0ed19e90c5e7de8317156335e474a431795620adc7de829f0bf219dc03b80bf0076369c127815d017a026404e81ff062e47a47ebc1a10c992ac615b87bd15613ef67ec82b7856e0a9a7dac879253a038c21b43c992160f2448f44198832254215bc5fd056d288e30b8fc0830306045114f67a5ee3a725cbc09725b90ade15b895114060da429b866713850ade15b82a6916b09045cb42b79ece19ec15b8c2700ee248215bcf670cf219cc03b8921056e3d844d782e323b6279215bc5b122ba222c89f82b7242622d2511c0e31445062e485892f1256062c48d4f679ece124c29b866711693e9e8ec930917113d9e14f80771ecd3cfe1138f3e9f43247c497836b12153e7605082309d2b39e469c84691d3136b67428dac8c9b3a643268e7898ab052c0f6806700310ade15b8c550dea0ebc1ad47058e0a3a527bcc66703413d9e69e84571e3b00ec92b46d38d821b4c2cc4f158d3e138277acd2708013a7619c921d06813a3e32891409d0f444c0f24e8386ae0cf273dcef504c9115e22b8e7b20e639da740d03d1972406a2eed2490bb938ce03b84b49c0317549584d159a2a08c2613d007184d338e67185989be31bd41af45dd8cce10c47ea85dd06bd37760be8e849b8701dc05f4dc1a1e216626d8c3d10ef5366e3cc84c10df1364e37a835a9aeb04a418646b98242126a359c6b90b061aca6b7c15f258135661db83b9056a3e826a9cd53086d355e8348768943b3ef4233c0d11dae119c6a64985943a27a41e389849aab35340f18d9c9aa73fdc2604d4383ee07c41184d2d87e604a48a84d1d91ba04a2096c02d208504a6094812c9a2f01dc31b425b8e26096a4a9cd1712a611842348d9a9a2b15340df4d138c2e114a67cc7af0e51334e6698ed48c2f185c9214b8590b22e12389c61d0c321c4a582cb05186d338636b85db0a692ae60178ab8983330646964cd39b623c52651c7af22652a0e99589e4947f2a0c51f82e514bd2dae23b8b6b23a932763d7876898ab0fcc94f4bb9a2063c725dac975151d2e1e3318be6970b33f43cc4b6387d605a40dd90ba965b416480d876e964f1bb47da4b05a2be3d6a578c34125a60cf2258c61d245a12c416142c58f3222fc16240298052344a55cc0270056345212ec3d504b92a3e5f3866324311aa63c486a90bcd29a626b8f1a94a70f1c5294a659de2429252ec055090d292e3c586a893b716e43af92d4939723cc2cc47e38b2e1f8a4e4c0930e4926866f78de508be34924cbc077205d25f607d8d56873b0dc41ce439b8f3a0e6a473c09711cd0b5616a92a492ef00b46c949738f4e2ae239ec4f3228d161639e8584847708ec7b3495982ee370248cc7b320d51a96352931691e709bc64e439b86d20e6a473c0131aa505060108140919301dc92648b380ee455244cc4f723e122061cc8b0090eb334c4f9445788ae118c4bb44579d0e) (ReplayFast.packedGroup 6 0x277c1e091f2908f3ca443f454f80f201dc66e43c185ca25e41e089aa89bb01dc1c5832304da137431b810b00ee1d9c2bc854f0c6913768eb920f021601e43b38259095a041c29a80d509b91d9e03c85388e1b024c4f48a19117e0b944d944dd8af223bc95585c310b2137452846cd80f201dc4ae8a2d146647f44f840798e1a01e22fbc07701d2378c5418a851bbd16de4a38a830e721ecc3b3454f9566183a260c4c1086d0bde08d8bf317a631dc64a834505ed151e2488525814a153c1124381a02a10347ff82a2810b036c1c04079810a01e21c6c2d313f10e0603b84b284a31b347c1407984a2335c03c8381021e462423a838d0a8d0e062db8cd701f601e4296852504a201dc44f803b0bee0a3c1c0899b033245a425980c1237202744238490933700ec12892e320722d7c04d809d0126365244fc0790bee17d439187150b6e335c296852504a20a7c137811b1b5e10741288077134a12cc32d807f1f5a2cb22fbc5b719ae01e4296852504a20aa4153803b04de046c44f8f550bed227e01d92da8bef09bc08d825100ee415c81c8b5f013602742598d9520b22c8a2dbc38d00f1151e6f08039257d01e612883890a8e0e2403c8251133616dc7ec8861065e227a2dbc5f700ee266c2db85ff0baa131466b828f0c6a0e24804807904a2329c0cc8335028a24a44af883d0f0a1e343b2890e994f335c03c85f7194e0e2403b899b051e16dc26290090c6a00ec7c2809d05fa19324cdccd701f60e2403c8251053e09bc08d899b1fb214bc44f8c2d1e9d266e1c4829f04de046c66b8251133636be01c92da8e971d2c4c6499b8bee01dc1c4829f0bae17fc2d98cd700f2329c2f2825120ae3d541a0833d02f20efc81f82d3133533b61fc83fc8bef0e241538ced21b60aa403c826f0236335c01d8251257e087c0bb81991b5e0cc418f85f705fa39ba6d7d1d705fa497c4fc4ced84a2335c1c482a900760a9c137811b00f214bc0bc92be99af094408380d701aa233c1c49300950b33b475c8cd71d55291e11283b31f4d266e52f8a47133636bc542490f93f2270c4f28a031302243c5024e079c0e3f6a3f6c7ed1ee937667368e7309da399a64dcdd91d5e33a466b8ea88cbb197464d49a584de046c7b890391a41153e2a784528b3b0c6c93741cf8e6e073a28fcfc919390eb60518129075a49621f9ca8b0a3101fe0a78d8e80f31c344d2859d00fe01e428f817704a20fcc41e8b37003116760ab8f1f0a3f021428f45038a06167476e85a51db516762ce8e1090ff21fc7534e118b3e3b7a2c2cf510b0938063c2912090ff3a946728e110c4238d22fbc947204e2a0a28fc1570712415c23a89a502ae0e248b4852b0a52147c03b84b320724b8c82b82510bee09b497a809b013a41646ca8b2310fd17de81c92e304a217dc7854d9580ee365470090dd054d3c2e03b825109660aa414f85d7217217fc82c8b2d0b66298272ec49d232d391e964833a934b02144d24d9fa4a2124263ecf0d1c8e3c2c72e80091d5d296e2d58c7c8e7f04bc39f49a58a520944428c07710a2042a39fc0a50a9626922fbce01083a0a921d2c3a5249617da1b9ca5b061e07fc0e28373061915468c5901b05861cfc2a8496b8c6e48ac814485190a2041a2c2c5850b31091631b8c71180a367a029c053048924d6029896b047a24d2771c1c71e5e49846894e25844e04cc617494992923892268c4d119f6486a274cc831dc613a28b1c91b125e1b848b1890a92d7014c122896aa2c724ac65f892e963b11746d249ed8126340c1fa8798921b48ac63886450df21c92232c46516390ff64f589c113da0ff44ea439b9382253c4f9839b13e90916122890ca19f00648b180b8a10f47b4309920908a1418e05f803920c526f66af8552936f424437c90ce930726f44bc89ab130626da5d4c6111752183a071c0e309212a8e30790868ef315742b085631545082e105877894d723cc144401d8b420072141c26f023619f433a82830fe9178e3cc85e319f503c60788a6a85070a0c8685175a34218a249ec93d06813d7e29e89931ebe1af25dcc2031e5605245dc5163a20604ca054c0a90a3142e614a90b89f0f18b47c34df39be62d1a00ec0230039455603b8634964f0dd459346f38f661da230cc6570de50b5611082d485b3186416c51538a4e47da8a8c77f25cd446e93d8be8a04b09248a9470786d21c1a035c00d00d51bf608192ae8dbf1bf436f4307816a0c1a1f8c3f1204912be30c84ae8c431994310494192821a0a85cd2e325d1356603b92f0809f1efc02746558caa1fea34cd0b92235022e2d98698803b1734045400b803a002a619c09d18650c0e1818d58a29f4a1c8b040a9843e089c05451458dea45128a5cad91035452617088c30442409a7fecffd1a99451e881820081e303d40788cb0a28b3cfc1ae513d8126230c681449d8c2a12748725115a0d240c2331cd8f0cc62cb2492d115124944ee5a780bf21fe0c3288fcc4f0f3144564f482e91431444e04982dd1a0541f64958a2d05d227ba830c7b320c1259e4b38c3685b30b649084f9da0fa3e7435e4d9f9b3e0c32480c0b11201441e0bb8bbf8dea2efa82dc22d0f2e21e273ac21920b5125e2ca8e75092d440643c848b0cae10da76ac7b320513ac627c8eb083eb07d40f78cb49bd715e43e141a5806606940434de78022)) (q (ReplayFast.packedGroup 6 0x2e4a1f8c25901b612b4087430f803a0e2c1c18371077e0a4c14c8093117e052a122d1bd19e637f448941818af2024c68a8764829706042a7401d80ee0dc41f8830f048a00741258a6d154e1db4638830c803b052c00e810a841301e403b898d131e25ec4a18a15131500761f882450b8a45a403b922b003a0dc40a582a30512082415145c5861e1db2122c3f1029600742e28077061e0e0c1c5837100f203a4151810b0c7a11d41378ff31be60a242ef85f71b8e326c1e08245269517de151863d1fe60c3c1c182591e9201dc31b85f68b8b0c3c1c1838b06e201e403b82a3021618f46918ef704de09fc3e186370b8a188453d83c08c4301dc31b83b50c41171624690590cb641442e28e80894b0e2c51e8be287e30074151826f067e0efc1c1838b06e201e436643ad8bb614da122c0791a0d08261378ef7108d052e1048077245631c400e82a30126052c19f837107e212cc1228ff3051220ec00980150d7a30dc6244245841201dc638801d05460914252809302960cfc1b8827d214a0eb402291150963005c1808ef0875b024c852801d054609f41f880770966036c104814b067e0dc403c810311160eb46d692a9048a0fc48bc8be2848b00740a5833f06e2082403b85bb18de184403b8c05245631c415189890512003400a830d048a481490744a59a2e08221d8c37121420e2c5f18537250614143cc85110761052e1b88209094a01dc00e82a30962483c9158d2104ae0efc1f88493054609bc1b1838b0295129610480770c6e262463783f10716272403c928287e301dc10484ad003a216443f885b0c6e1ecc915825906e20cfc1f884a505450fc607d82a307e2428243fc01d041201dc42c80d904b242fc31b833f025241a43794859841201dc25686370ec21d749158259003a12c47d980770546483c55183531a4112c610480770c6e007415184b10ec20dc41f09169145512c610480770c6e0f5c049888b21490ea64ca851b11f108261c183710412007415183a9096209bc4234851939e28cc45a8a2c908f0e2c268c3710a6512c619f8093054612c408180fb0252024c03c80770af21fd455383f122d216342ef88f321163eb4352876522a62922258c10301f60cfc151807904fa408c85284b1075a4aa4742857923c50ea6249801d054609bc1d4837107160d8c1df814a87530e2c1b88209003a0a8c1d4857909a2496c32992ba89a3024c08180fb00f201dc2bc88470b8a1d942688d150a69134634f8cc70a36320c60184d124620a149a54847a11600f42c68d7b1a411d96169866d8a0a28fa1d4c0790546024c07d827d04fe429433683a88d9b280c4e189e5174a25421d4c5790eca1e641d4911b22a6146c91d908a8cdb1e2432990a484130074104866d054612b4924920f23ba1db42fb446b88d627c2336c01d04120e2c1b882a3241e4774137849306c601e432ac14b0eda0f02299c07900ee270c50189ff12a2285450043c192a221d48638d5b12f634244e0420987160dc400e83bf00f225440c0ca031386261c4f2414b80f227fc4a888d71b9d0076145814b007606042de837107160e0c19183110126082431e85330f2a319445f863d16aa426c5cf84eb08ea01dc31b922b257e3b5411980770a9e1d2c6e3801d2082277c66a83c10aba49144d689c113aa279c5b188a6803b3abc7508e13003a33a2299c14b03020c8c188828b06e20e2c1c182090c7a00ec3ca8475257e09643b342098b7a024c45f915d007601dc31b91052456082476a908b020601e42998795108e440a299cb370e1a1412104c5bd00ee18d43088637012622fc8ae803b23ae08243ca91030ed21ecc423420980ee03a428f854f0e9604dc65e89df078227920c0c14b00760a2c191838b070609b418881810c7a14cc10484110c7a1e54275863d16aa446423a8077257e030412c809d1b8e33cc63e862113be19b400e89488c43255c366420982960c8c18881810c7a14cc88c91d7041114ce14580d9117e390c3c4850a876b01dc53d42098622060423a863d05160c8c1c583830412092c67f83b51baa01dc074851f0c421d9c887841313b2275c4f28a411bc6332c4fe42098c7a0ed46ea807701d2147c2a7874b0c4204dc6d589de83030c44136838307160c8c0a5803b0516060484580fb0412040c07d8077012614cc32a84130eda14146f5851b1905195605a8093020603ec03b876d0f2a14143e181cb220601ac64145339baa01dc3a580c101320ed429989df078227541e2876d13e914ce060809d110506060a580fb062209b4191803b05160604104c09b206603040e48655117e2d520c0c28b029600ec19183830622475c428838b06c6375408180fb00ee024c51f876d030216dc20982d31bd606fa0c0c54f00ee28fc08180fb092602ac03c8209030214ca104d0c70e9629c477081370411214608180e90a3e024c31088bf01360af488c821f03924afa310ccbd10fe13cc70a8ebd19de38dc3108eba830312cc0c091088e971d2c4bf484780f201dc87184b28e1b45a465b92be8a3f01dc38644dd8a22346a0a5c14b09ba010e021921489bb052c03b86370296137419185050b7a01dc8a5810b00f248ac31a8ed50a3e184c42884b30a6e08642868490829730a426e83230eda052c12b8fef10a1052e0a5920f051601dc07488ef16d20c4461b83b5108e) (ReplayFast.packedGroup 6 0xc8c1ea888b20b20a8c1b88a2a813f0dc402280bf013e09a425e86750cfa12d4054831107120e2c14584d081530cfc848838907160a8c5f18537015209148ae8c4f1ff2363a134c09f008a02fc2bc8fcb03020efc191837107120e2c27182a2830302fc2bd8aa70af22d3c5a381ff220600ec19f8371061a1a943b4896481532d1c82c913b1fcd011604f83c104ea19f433a80a907120dc41c5828b17c60604022826909d212d42828cab09aa363c6178a2b16561242274c389094909a604f83c104ea19f433a80a906e20a2c0c0838907162f8c1c183630cea09bc2499283040615dc0ef826885871dbc24882210432089c2b392ac848b3f7c7908513223d06062dd9215058612d4006801121220cfc122905906a21a940c040a9813e0f0413a838906e20e2c1c1828b01520efc271c26f0d9911d648f891b125e261c48540a98956492433a857b0cfa080c848833f08ea011427185350152294c8f69315214102a6487862f0ed22acc12287430151138e28d8ac31eb61dca23ac33f212216ec90a840d048a004428d835120fe26da13ac4bd0782027c1b8838b07060a2c13a85790c6e31c491584b70eba0f5c23a89ed0df2143c28d851305a62cb451f44758c6e16ec206851b121909d62bc857b067e18dc91584b712d62b643b48ab30b1e313c13a43c1813e0f041c4837107160e0c1518323062211d4268c53704d619d433e84b50c32127c6f489650c26183c5d484910a1e08847124475854609ac90a85bd0cea19f42bd84ab040611d4487914920c244ac1a48f1505a511d628d92710a0a11d48a4906109d111d66f48c4121f50f9e30c849e878312f42bc82a3064616f44b543b187d60f9c52143818c3233ea02bcd0b00ae32c21a8c33f21220c3465c901f18810b0e2dd92a7242a12d4006800f1f324bac82c42459eca177c88f409f813e00e4913832520c602fc92b8245044e41e40b6923e848b089c25b863724562b646cf42098f4a22d204fc209097a0c942bc82450ed218445598ad9013e15ec104832906e212dc91582758546416486e82891a4201842a3409f8af215ec7a581a906260c9430a9173048a2b643b4849d0e724b8416180130a7a027c8a9823106a24522122c63704130c4c192820904ea12d41229059061f0e0c91f4245896a18b43178675093a091489f8069190a3db213ac209092606a4194837107160e0c1518be304de05741e086cc848b12d41228663242109a61e08774848b12d42488663151d082633e865f1e960c9425582090ed24184399906d0dc6171c19484e3048908261c58f4b0cfa19d425582750b1e3104192865f0652138c0d4837105464924843830f04d213ac0a6815f18d20a24023820884d33fbc134430f8cea31044b2857b0cfa3d2c16a9173061e14d437c87991c5a0d4e2bd8db722a50c3e7f7851b121d09d619286390c221c5c1b88c4112ca3d9431c860f1fde1be428d8269921e05240ac8c69247d09166b491c504d108266b489a104d22d8440587cb0d5a33c46a380ed11fd05ae70c88031c71052e1c5801c81af164c96f401d82d601dc7cf801d029605ac90788cf064a0dc4085832900ee09d412c8fb30462131406a80d7127235bc1c088ee83031e641a98f9882d7052c085801d029605ac0a4815925e505ae0b5801d06520c4c1b8814b00f201dc0c0853d213a18dc91580930546483c144827314c906060b5801d02960c9403b863715660ca40a6815f230e0604104922b06e20a8c14488cf029a057c8c38079217622ca104c0770c6e024c9158c71029a057c8c3832906260dc409a8363058e22fc6dc90a5241e09bc139901b00f203a46b482690412203441782ef05d619ac54489bf13c2277450a894c83030964083416b803a0c940a5920f02d6092c100416b803a0ca4151826f02960c94249838306e20d8c0b5876d121d05ae03c814d02be461c08382590ca9052e187829302d60e0c00e832906e2052c03b824504b2371c0c0430f861e007419482a304de1342187c01d02d60964122c03908ea043c89792be82d705ac00e814b061e0a4c1c1832904890c3e0b5801d01f6040c090832906e200e403b82a3185a1b7c9548db70032027425990dd20b22414248416b803a0ca41b88c2d255200e403c83b1061e05aa1d8c0b502ba05f429a430fa11230b407d8103024200e403c816122d2454a0b5cc2d01f6040c090803900f20a8c6db8019269615ac28d853c82970c9400ec01d0e4e007403b8f9f003a05ac085830f029609d6249829305320dc41c18181812622fc0c0414b803a0c3c0b5829906e209647d9911d1fde16dc0a5418180ee0602122c37100ee124c259913f0303153c2fb82410ae222ac0c089450f5228ca0c0c85103021c1c418418184ea27ca0b5c383061e00740c0863d08ea37cc03b84c505260a641b8865b0c7a1e5459b80770b160cfc18684c51a0242240b580e918920eec7e08789173e29ec810824482d711d431e8077098a162c844807904b20fc4835816b1d8a1dfc3be85570c4236649234181861e007403b84c51a021db4844829901f6040c0c087c300f20cfc04983b08303007403b84c507e23b1408180fb061e162c844829305320dc419f8129061a42a40c0865b933a17ba0c0c33f1baa04a403c80770c4236640c046219b3214d22fbc9ef198a28b22e2c8f70592))) (q (q (ReplayFast.packedGroup 6 0x92c08680d5263a0efc269814919810ab606180771531061614e8295018205541848ad522d606120c7c07713e201e403b8459139d061603c841882cb006489183051495058e79285f50e1e1c6435f86170c1e35220aac0c10e3e059407f80f90156036c06085fb22d617d406182950536020414e83b502aa0ab419e82f7025220540b180771e0a19b20b1c0790e2a1c347988af082ab0ed403c80f901fe020405583ab0d72147403c80f901fe01ec6678dd5026a45ac44d808100da01dc0c28f7d11ce153c2fb816302aa063a0c2c0ff01f2048403c807b1046061441e8e0a87571bec0288b7511ba31d45e7802f1ee6319c60e42f781fe03e405582ad13620cf2106c6eb1ea50596060829b053a059405a80ff01f202ac03d808100f22c9c092875503e20ab419e8ddd046104961a08339024a3cda0b3d0b71161059638f80c081b7030438f843b00f6036c0b2820d20b5059606085f50876036c07f81651e6d036e21d80ff0156036c68e829b01b601ec21d80ff002e02ac96880c1010217ec0b39293088205f41d58b9f01821c8c03d80db01fe005c14d80ab25a21bec14e844b05ee0142225c07b01fe020411886170421059e3c781670d5110ee06085fb018601ec040843b002e1c7c22585e708ae0c1426c44578bce1e3c03c853109be0c14354444b81823c9421d8017173e112c2cb86890e76114a225cf25173e15fc30d8688887703042fa85fb1e6e287422591a11e4a01dc798863087b728fc2a781370e95073e26285b1239a4a2494d40d79c82256a060c295133a024c03b84c500f20a74040829b052a030c8f38d01039e12d42f780ff01f2371c03d845701ae081c1ed80c1013a49b46fa843b2379035e03c80c3052a0a7406b445797da115c04e85371fa2426a25ac0791a7a352449c85371fc63de20e7c0c3052a01dc259913f0202131468091e700f60a7407481cf07ee081c7c783d1057e23bc18784b51c9638a41a88eec896b01dc6f143518b9e01542e241cf80f2030c14a80770202131468091e7053a3a5406bd17d0341030e03c829d00ee3f6406b810123ce030c2628d011561030e06180d700ee17ec60284ad1eb6479c08088ee81870a546ea85fb0bea035c25691e7020201dc0618fbb053a3f6406b8101095a479c2fa85fb0f720a546ea85270a42030c38a871f00ee340431b8c710c1e073c2708051134e2c5c28f40c391de01dc67e80c31912191c02840d7852a035c1a889c512de479c06a84b50bea17ec3dc87151e4a375403b8b851a92183c32e92cc896b0d444b780d523ce0a747ec829500f6020403b84c5003205ec03c80771272340425f435180f20a747ec825900ee0d4404e80b523ce12d429f90ab0a4e18dc26844b5896a1c7c1a8807923ce027414e8fd900ee131468084d19af2115a25fc1a108ad12d614e829b06a2027405a91e71fb2096403b857d12321ee431b8af109690d4679b835104b20a7414a80f91a5a3f6403d829b010201dc2be877d0f0a1ee40908129198e13147a2833d236a3f0425ac0791fad10ee7668b3f101220d45468eeb1c923884337816e878316cc62e435180ee352c31b40d784b20a7414a8351078203e414d807701ae0fd445f81210252174419e40d787820d4400b80770bde1fec8ec8b2901ad0f061a8801704b23fb479283c10ff6464c16043c180ee0d4400b84c504b23fb416043518102461c79b809b12dd0cde3c09336861f1754469430d80663f3213ac5f30cf6403413a86790be610ec2dc8f6500ee0c3416185f320da17f42dc86d90cf240343398077061e0a7c5ec8031168e1d34043430f82ba0cdc7b2914f108643443fa8011002a2d3c5dc430d8526240c91f42c3851e0a6c15b427580ee02fc0674269829e1dba122c71f0115083e2de8c0505160a6430a80771ec647941108045182e142a0d2c26f247e27fc4e18a0312a212349098d5a813f069404f80450cbe0e0c1c5837107120d8c04986870f6248fc4ff89c31242280c4a88a05058e1b840b484a30a8a1abc65f910d0bda356a0d2c38324d5027e1c1926b008a305c48387bd01261e62022c04507ea0fbc91f4045808a19ec1c58f9e808b011404f8291227e0c3a04fc4b5008a027c0188b471889027e04f80450362379c7d1857b1876088414881c921aa0c3a04fc04507060a4404f81a5227e340a0d2c09f096d064e6ab833e813f011482281b1071615e433a84ab013e18bc3168ce10522064c46183d711bd064e0d88fa307060e2c148837100da0d8c8ad81a522560efc192875d0bb614d428284bf038625448bf891503262e843f789c113d6225c367409f808a0e2c14b8371041e0c9c196809e841f12ac0229045036219d44b28fa317f20e0c1c582971bce0a441b8830f1d1e230c01990a91b32139c169898514be286c4aa8987138d06967d182971bce0dc402f91d524ba4ae42b281a50e6e075c1a840a9968e16e425b86372456276c3228b7309210116022832b01520e241b88be31e5a1b1415184bd0cfa19d42dc8c410c7212d47b2900d0c22416486e90bd1f3102a602285b9065a0cac19387210af20e241b8809f0dae1b0c3ad853505463e1c4798645096e18d44ed900d1752143c161409f8af216e40548b210cea1b64620809e815316e4107881b05ea027e28d89b6808b01145a380bf04d212f425a867d013e) (ReplayFast.packedGroup 6 0x2745b5415b807205846f380a701fe03e435c815b0541126e05489b8860716e41818d3280b7069c6f38a6f0a72126c02d8059049e35ca06ac5b105ea0352245c7590b661a6c82742d989120b6424544d382960aa2268c1290fea382484144b58c2631ba134c3f50c5a18bc33a81650d4e053c33e9059227e01fc1348b2d04fe07541eb8e80896730a415644b1892a1da431c44958c223f1a243c5f3055111ae2798da288b7078c4c0413d8d1e04643f488cd1eb204f435a879d031a1e421adca3b06b5116607a88fe88af00cc0d38f72889712f47ec926a88830114154436d831a0fe41b6442f834636ba215c5a317b62f821b3c367038510a6107915a884f0a5c0a543cd814a3ec20fbc1f72086350a1d5d1c90732209442983cc874302a429c43378f5e17d42fd87448587109c026805519990ab614c82c2824b0cb415b40a9824a02a43d983e1234622120ffc5a91cf506fe0088015169e30e2092c125037e0f8410141bf81520f8419b81bf024a443c3d9857b03fe43f45239059221e06fc256812507c2104c3d980a90ed60cdc619857b03fe088424882ad0daa3f242148201070a340a185c51326410ab6054925283032e240c042859b66093658e8d9c837f443c0df84b684031b5c15641bf824a443c2bd83e103fe07143d980a90ed61db453e820302024d2c100824d2492443c09280790af607fc11080a9066e38043b684130f661b5c14281bf0855093603c89290d960932100c1250406443c2bd81ff038a4d2c08080790f6602a43b5876d14fa1c841008929049b1b5c36a8535085e3f22100c0a90eda1c84092910f0af607fc0e280790442104c924832b0dae41ec2158534839f15ec01881011f2502a61f080a8830348f40fe40a9824a443c2bd820314fa07fc11181c723c202a403b862d18ca3e2c01d81812102011415b40a9824a080c88780a91bf215ec0ff81c911160e848528cde8153443c25b8125221e15ec1f081ff044608841018a7d095a2e740e780a91f1600ec0c0c1810681073e092910f0af6184c7978c6c824b073c887830b0c263cbc2bd812519020802092c30b173a31c40e7910f08f62e7418587b3024a09343c68aea849b073c887830b0c263cbc0ae857b0462137479d824d04030f84100435189ba08c2185c7b324a60c2c27d83e11f850c2e0e787b31e760c2c0fc8c3286173cec0e7910f0af61ecc1f082011c0243f40e38d12849b481c0fc876c839f05441f0815d039e09343b682ad8d9614d2126c15102ba073c1f0910f049a14d43658c9d214e1cd431f428587c21ecc03b85350d96327485392530b6225aa126c15d02a20e2c29a41cfa1320f84887857b14da0d440ac87b30616073c19682ad24a61da4559896b095a461c3c683af0a3208c4846934e839f0c2c290909907c2443c2bd8a6d06a205640a882851e9609341d584ad230e0df40e784410f261252220c3af046230b421dc1a1156d10ae887857b21fa380428c83afa67e3cca0e7c3e1221e15ec5369187095a14843d98515039e1db43b58e010daa08c47e4842f2205073e92481cf2456475415243ab849a0f8418583a102b2443c2bd8a6d096e30bc24885150856451c83183f51a050e863c7879715b2276c19b430ba1320f84887857b14da0d4403b8b9d055a0df4126830a86fb17745d8430b80ee0ab429081511e963f5c03b82ad07c20564887857b02a20a143d986750c5a18bc33d8a8b15760df41008223044a0c2c7b3437d80ee02f47d182a8855b443c196804524a50a161f08285066a443c2bd87b304021db456c876915660ca439c87351f4e34ac7d78077055a48fa142c03f066a443c7a587b3044607bc881876d15b21da4559860f065216f47e4863f1a560a148958b9d056e10bc36e43518f6613e427d86a2861714043ad85db0e3614d2182ce9d06720c041d7903086071ec42d9875b0c5a19cc81d8ce285ef16cc3cc90f326210b162558f6884e716f413983a1118509ce13585bd0616185413986510c6909ce2de830b0c2a45040e684b104e637a215dc5bd00760b1415d888b0c2a026c39c83d705ca267405e42e584fa09fc1818598858b00ec2de82c5204618dc03b80bc858b194440d42bb807616f454d8b4f074231a2156c03b20460b7c6348c6104320f8453641df9c6612ca0c8c37d04f621a40bd92a30106419a0c2c62d0c5e2efa0b2c3f50f621e640ef8fc904fe47920b1c691022e30420aac7a50f3e28da092c6130fb1036e12088870321030630382b280532ae401440a7810203042fd8411014d030e03c8950814f0a5403b80c3014e12cc89f80c122d6337a06ac81b1f522c32053c0c101860a5414d829d00ee036c6fa815502c6061406a80a714f63a4473e8e0f1b9634dc2d682e50b9e2972053c185053a0a6c14a80c30182036c6fa815502c63c948b5807701d2218c7488e7d1c1e372c69b85ad0b9e0d4402a80271c5e121c16380a7024a1c5439187fb058903560c2829d05360a5406180c102aa058c2fd916b00ee03a40b280d510c6372c73b82f1213e2cfa0b2c30920a601ec04088bf1baa404c3c7878902ca029e053845a81ab03048b582ad0a9e0614036829d05360a5406080db02aa058c1848ad51e4a414c2fd916b0bea01dc06a82f7077e11ac4ef81250126412c15d901e85ef1eb446b909502d2293a06acf2520a6)) (q (ReplayFast.packedGroup 6 0x16ec1c090e50e7230dc8ae8ad9093a1da43d980790626129441d81df019d00762de858d003a185416080a721ca004c152849d05f60a2415042a587ae439200ed0e50e720e0400e83d7193900761d683810c2a0b0400991cf1a02301491585bd0512007415243ad8c2a0b040518dc921c905965458164860f092c31b830722ba43941ec901c860f18dc1f080d90c6e092c1c0861522e62b64445830705c10e062dc8c0486ff013c8704367849230e201ac65710f2037c24485d50bc22e7c24683671a0632cc68185930b1a0dfc14b80351276428c05c8633082235221bfcd0306df0e0c15343678cae12242ea9004869b228415342b3867a29848f5427588ee077a129c02f0b462f6c7d242338062495a116c7cb190d088e2868d6681c731044b286391eca184c86e905901c5086e1c085da842f01dc0278045013e06163c2818481a70884797910080ab0154614862f235e013c03b82a9008a30a48d782a30552104400687b10d0e034c49986c10ee20d3450b405580aa1ec40278077013e01140c2c7970d0d05968d0853680ab015403b862f0c5a061433a878702ca085c91f40558dae086c317862d0f6201dc0c28675042e1da4197805504e648fa10dc1850cea1ec4027807705520a8413788f3023641b421f9270842f061433a862d0c5e085c3d883ef21961dec46a87570759085e8d086c915ed0616317862d009e24da02ac26f02361d7493889ca809f19ec02a80770b6217cc24a804f001e104400b8013030a19cc33d9213045a49b4878896506ce3db2027c1850be616c4339867b0cf201dc24a837f06de165c4b28217009e114c13a9213043621e453c8a8b1ce9013e33c85b10be60dbc2cb837f12ca085c2598253030a17f4339867b092e3efc15984d7231608cc1108223091e1204027436f8b6217cc24a818506dd0dfe2d885f3092a06141bf836f84ea08b66ac822d06dd0dfe33c81850bfa4054297807704a602fc2d885f3092a19cc33d856906cf11940284253830a17f42f985b10ce619e424a84b304a614bc80a8367187e15a41de4367830a17f4900825382ba06142d885f3092a094c259836706fd0ef60c285b10be61254259837f987e09d41b7cc9300ee17cc2d885990c2619ec33c8d592426088410c830b14f10d9e0c28c6504ea356411082db843207f213ac67b00a9094e2d885f30cf2165c4b283e1042d08ce27c8cfb0566155412982211516123c29b841d25c9086e339867b0e4a114c82d404f809e47d428242178da612c20c2c5fd0be616c4339867b0cf22de42be821b030a14d424f8b130cf6439c03b80bf0cf6061480a80ce830b061410b84fd0d8a09d210bc5fd0cf619e42be821b05b61e1c0c2821712ca146c16d818500ee17f433d90e70be616c42cc86f9096602fc30984c31e82033a10bc3030de5061616d851b0cf619e42be8215226e439c2fe85f30b620d9c33d86790afa085c119913721ce17f42f2818507ae24b21b3c78712ca30241de86f885b719e433d857d043619cc16d879884a733ec1128fbe81e30e0c1b8838908e901562f2807700aa0d8c14e87270526094c7a08c65053236a46b080f11a0a061c1c1837122c611d4873845a85c703c449042539d9a01542d882931c4617cc2598df7167e16bc404880f103e233412989650c723d943098e4516163bca129c0550e4e31ac33986790e8e0c0c8368f090d161a7c78286b680ab0b8c2128c6b0b6219cc33c807721d617cc12983671c46199c1b786a10b323d9405f84b30c2639146b08df71d0e0b242c080551dcd0dbe333904d06fd0d9e13d923e84a717cc33990eb0b6219e41298fd90a6e0dbc8688f8285c710947458c6b0b6219cc33c862300ee43ac2f982e303420ffc7ec8fc507ba062c29b8217043236c41b390e5090e2ba44c14367918644e44cc92491a690b8e2f9867321d610947458c6b0b6219e403b90cb1eba11341718367052a0a3c8cf80f1133241e42178dc086cf09cc16e92e51b823d92171cf5d18d616c41b382e31382121c71183450592396c72286a11ec9113603b867321d619e48658f5d0be6113487283671c8a0b247118487852a0a2490180f0889b19cc4618295233e03c44459078884b31ac226842485b716c416d444d889a3a2c38a893b05f911368738c6b0b6219cc03b844d0e2a174c37b86f50de2185430985371f6a449c0bb824912b205443a6808300fa487c61c444d98d610962d88c9305b717cc24a42b38b2a3efc8888a68845741e42438288845302fc18e8329065e08ac1478f41056605240f981ed00ea00e48e88229199e0b6a159c2ad2032340a115c039017a05740a88329065e08ac1c38ff10a7108ae03a833506520c740f681f302a2057415984251a0609b400991d7056e113441e80970a7202a43de822b0a6a400c2888bb11fba4d04144444d8f6e41ba212c1ed02a207cc03a80392059100e74d8e9309da39e2159c1f300ea07b48e88149063a0cbc01c8229199e024c63442299b6e100c226914080eb0fd403a83ef19bd01d603b87970f0a01d43408687008a046c13782a7168e485a03ac4b300ee00e4114908900a202f404e8074845317cc2fe8077023609bc1148797045a1e1410d87930072109492b92e510f215f429c853709f214645a3902080eb316422e8c8e800322f4460881f0fb60acc000807489ab) (q (ReplayFast.packedGroup 6 0x1f3204ac09103c6045c279812c81231a4400f81171aa213cc096840907460784432875111f60302012c04900021d4c021832b1852140c04781850652024404a8cd3004902563a986910746353a048c04900021d4c614808f0d22061404880950746353204ac75303c60eac39e8e38812301240008753011e061404881e304e20e5c80d8c29012201240008753011e06140f1873d012a0a2c60c40959852010c1958503009200043a98091012a061404781e304e20e5c004804b1e9a0b1c04780010d220614004801f022e0afc15e860101121ffa04ac1850002012404781e304e20e5c004801f06460ca440e87df051626040fd9033011203b4059409180920004021832b1852140c047818500120ca404884f31a9902463a98691003e058c2588d5480030004021832b012a0614024809108b635c204ac09106460ca410140918656000402180911b4e393c01d81850012007c047811724ae3c0c14582991c563c64025821c81230cac02180011942109a000c299012200ec419800112420cac004800101220334213811b00a2327c5078bc28123000414b832b049a2482000c009065603b46b6829901d200ec6148185011e045c021832b0652140c0008edd08ba3c0404e80bb03b2334c09640018012010c1958c290a0603a46d38049011e0614726800107060c4c7908ec31e3a117477240018c0e0e6433280eb01e603d400f804d0d5a22f4000881f0f8e02440c48095055e108c1f682cd11110126191832b1d6e0c8c0c2808f001230a41688ea309e60122168c04306463ad2024cc0d0b4a1a4400f842908d638743a7874910ca0124433400987d60c8c0048297185233941958185062211a422e8cad19ce00ec84d81d9077100261f58185011e0a5c19582d11a1e30a42d2875319ea13cc39e8009004a0764654803b08ba426c66842d187d630a40c2808f052e0c8c19583291a1e1d4c202873d05a110160ec822d19d50fae14b80431a190e8e01684f308510d4e1cc827085a30a5c67a422d80761012066c32b0969009601281e302c502be02685cf11ed023e14c831106463944188832b1cca010c04787531cc5023e188818500860a5c1958e651cc2336c73180af1a6200ec04788331ca9023e00f859f09e612c42048587045a219a024c977121208d408891cb03763d5c348811709e600b406683a30c0e201402483530b922f1a024c049011e1f12066c6e107d605a408b802d10962134424883f11ca084c45c8c4b102e03342e486610c060b44324413d827a132a138c2712395030608891ca812b0e6404a80c0841f13cc107441182321fb21edc025003e00b465743538f0623ac40b410983c6009408b86910732042409f42f980120be4764420f8b56045c3488b7a80870a5c02185bd06460c4419583830516083c1ed821706a644f21dcccef19ca25dc66c404386560114021801d00ee0ee42de818506460c4414c8297084e18d408d8afb00a22bcc56b8acf15a618042e685ab11010ee61dc84108853296c584441180da0cac1c1828b049a09cc10b8d0287b7462421343b987060aec18943b780ee0f6a126d2b7084d083e14c85bd06460c4400e8429041e01140518e5d21ca305c1dc4185865209346d985bd052e09ac208838305320edc022809f0f261e143c6818513d90ede14c832b065203a4213801d023601445998b57141e2b12126c3b708d20ca41268d18876f30a41948d9c849b0edc1948b83049912d66d391d9084d0ede195832909b20c4419184b5098613448eb8db50ea6188c3b684d705a60edc6c2839914b1136619483111b15130e268832b065236d41918311096a1364194831109860a646c644c386220c8c25a84eb06560ca46da84d10ea6199426c8d810c0e495426188c511961a3c40f883510d636240028d7d052213d465d88ed1b0d136627584d780123612268c3290646365a261c5a50e121ada25ac61f170e2e22258c6b720ee23b2252c5390a6a3f647c181a0893f16a49108894800f47040038eac85f3045c34882f8893b2f14266406b802601aa03ac0751c1510be03a842e892f1684356448f88c62a32246c04f1351122603a897c890f01d466743f787ee0c4a162c7bd058912061c18db08053101c014447581be45b20e6c1cd0be1014e49a856d00a507ce913801d80ee007205cc039017207cc03a8d7288cb14ac8a8444d82a22a7a212c1f320490ffe01c8c5487af29442a043bd86d228e21c0c077003a0d4e7a890550c650c4e91f807719bd0c2e343804f0d090c2605587e0860f1a1c022868085af35ac16041659cb214ba00ec637003a26740b2801d132e0e041fa86151a02134c03d8081245603646388db90f660964183807905ae0a4413d8911021a0c1491e872501fa0d4c28b931309a235720b2c165003a18dc4cb831282cb18dc053801d01b20e0403c86150616024c1708291077a16ec25a8c6519460594246830914aa23c21dec01d07020c2c049830701020f5c1de8b051222033a1ebc0d901260b84148827b04de029c67c85328617024c082801d07fe01ec04080d905c20a4413d81df003a0fd41c0861518e20c143ae8761247a0f5c392830b16590ffe146899c86270c4c00e43bd8a26053a1d6cd0105510c4e1fa83810c2a052c154829f0b62417200ec01d0c6d0a966b78538803b301487283d7003a) (ReplayFast.packedGroup 6 0x7c40e381b302a247841c4903682eb067c0d980c902a2092403c84b70af202a41e781af1bae08c415b8175154e0b5a0cfc1510366092411081fd044e073c1c4902a819306cc2bc81510a4614a41248079039603241a88373033e06bc1888385037e13421c2c55308f626f21b9c1b302a203241a884130a52072c2bc852300f2073c5a78de109a215542a990730ca612ac1bc851886a31e2484990b085b311ec8498549096e0d44138854f1ec209ec98141b3a1ce01e489b926a82e702a431b40d3934a0ada031c5230492018c069822108fe1512069c52300c604242bc81510a5202a412480d30462109c033817308fa13442a98aa709b1034e03185790a4602a40e481cb01a610c47fb82d881a7054410f824900c615e429180a90392072c26c805f036614a4084852d0956034c2cb8add015214a4006840f0c6e09240a888ef06e60e12069c0630af2148c05481c903961364216847d0956087c294800d081e042429680d30b3218c422182c111de0e160a884af0129034e031847d0af2148c05481c90396136402f852d0b223fd44ac84d680c7148c294824901a6018c1d48a67081e103411081c7039600342c784532201034e0a88523049201e41c2819d00be47e436e859301a607f4067c03101dd018e0a88249033e018c06480ce80c7067c124857d0f020544296852901521374033806303e2155c43c8f2f0b2e2b7427845578a52137403185230492019c0f8819f02a214b405484310b2a389c278c373012913762918433086e164c06985230866067c1249137046203941894385849215f43be81510a4614a40d98de1207205d49288fcf1faa164c2ca910109ba15547e040cf943a13c406742d785ae3fdc53543798f820e1209cc95306f204e4557454f8f7a1a02096c08300fa04b22a3c47f00be04b22a2c0670865150e049830a8a83469c29c44b5896a45c2295c0a90a61146604982df1a0508e632c82de846f260411c8237123d00960128d748437009410d4515804a4c4a285c0251f61016e012805a89a7009426940d5804a0352181c02506050f9e01283e683eb00940fa41f7804a07da1e6c025079914260128d6a85ef009417b41cf804a073a1d7c025075d052e012814a848b009412244c1804a130204fc025013d137601284dc84b7009412d4503804a3b8a27ec025254113ee01285e289e300947ce44e9804a34521ffc02507fd139e0128efa889b009422643d7804a0f5a271c025208d13860128a2289bf009477a44d9804a354a26bc0251b3513460128540898700946894129804a04a225ac02524ed12c60128712895f00946a1448f804a2e12242c0250c2d119601284ae81fb009407e445b804a176a221c025262110a60129082884f00948014405804a1bf2200c02524e10fd6012846487df009496c43ed804a4aa21f5c02522610f3e0128d44878b009495643c1804a412a1dcc0251b6d022e012808a8767009463d4067804a019a1d5c0250bb10e8e0128c1e86a7009438d4351804a267a19fc0250c1d0cee0128a48835f00940d74329804a1cb2191c0250fe90c5e01292728623009441e42f9804a1a7a172c0251a4d0b6601288d085af009469042d1804a3d3a0cbc025032d0b0601286a0857f009466342bd804a32d2157c02520150a660128c98852f00946444121804a0482138c0250f3108c6012823084d700941a8424d804a093404d826b054e387c84b82c104fe1afa135c24d0136389c56e8b8905820aa4136826b066214241d982e5054d093638f8add08020f0403b8b8906c202fa11ac9af12420b9c5004225844e2d6a10ec6930a8641d4372420f804a1a220f1c7872165078611a8d2e830b0094914862882c736f44b982f30d560252096c02504923e0208dc2551ea9010e11d88ab11ca190c45788a70aba1e8c1b48a630dc205a450a881723563d0c02180db0b9a17a43958b00822f009484984770212077c83990030a2615e4112410988ee0c5a077c0251f15033600e80be818316741f140b3891e3c1a04ac33f00020cea048d15f186e0b62002c81f106a0012047c09324d642941894051804a0b5a025c07d0365012634784f102322eea021c3ed116d00961fa83ef0625007e28683ce8013024c24240018532007c0c28001011e1a4402480090ea60e8c02181d900a200941958427017d010e02181850002007c0478691009200243a983a31c721d4c1a94043819a009200fcb8300490026012803b1066009401d8001011e061404880090112007c8e588390fd62bf4451401f811e00043488049030a0e8c1e28976801300040c280490012007c0478043012a012c059811123960e64066828b1c1902ce432846a812b045c3e287cd0fca236441b820e812302440218001245e0612048c1850002023c01280952396044402180490122002204ac049011e010c1cc80cd1c75024601d801f022e1f9409f81d9045a38ec84d82f8804b023c000869100920614004801f022e010c1958c290a06009404881e3012a3b6c0608109027e38ec3f287c701663b0402685cb08462b84402846d08863d6c76440b3830a01240f18009003e023c08b813f0fce1f5c02180b305163b4470d80ef009601ca060c043004a06140008c29245d02ce0c2804903c60004004801f011e045c0218109027e38ec3f491ff05163b2470d808d0096))))) (q (q (q (ReplayFast.packedGroup 6 0x35419a8af9159600bc133408d911e21c411c8175112a204c2038067011a06fc5728af5159a16cc38f80d50bae2be42ff82ad0b4e2f8456541bf811a223c4388239112a204c1458b99051a2df42d78be081ab035403341b3846606cc30980670b7206fc5f8428b82ea08e457782951729035638f867b06060352141c4ef24c509a603b893e846705dc58f845f18b5073e2b1855f0ac2157455284ab1541071e2428450836705dc58f8469192106063af875b0982144c1384177822e30aa0b9c33500cd05b620f817515e9047e34a811f099d045e2378066811b05b487c406b8c220a62033c5630abe325c0e38067011a01ac57f811723ae405488b8b03164a2b0455f88090f8e22342118b11081e1034006858d086e13342868b18822f071c04680670302071c046806b15fe325c2af8117093a2c0a08bcc2900cd023603381cf00ce422486b8c2909ea023463c8c971ef62254409914d191502360358b5300ce435c614808d022e019c6148b76822f2fc4080806721ae13d464b8c790056157c0d9841103b2061c5a2408d80ce325c2af85eb093a2b2a035cf4b00cf30ac0bb811700d62fc40e3808d192e13b40b98c91163e31e41148b771fca20243e3817508ba019a0fcc03924ad05de615826900d605dc01c808d1922117492b8c5a82ef30ac08b8c9716a605dc145888d188e3dec5f8808d192231e422e810918b505de61581170046325c2d5870a822f30ac1348aef011a3244035845d0466316a081cb5904522df2035c283185601b403c8bf1038e023464b856102ee045c2768173163e31e401c810301f63dcc15f81f903da4d2c9298c0d077201ac3a98a24822f008c5f88c9704d2117408180fb18b6045c62381751f1a2c22145c1751f1a11aa033cc5b00ce311a141cbf104d204045774269838e2c7a066c09d01360332117cbeb07f2301a016c023005a2b1a0e7c4eb21ad071e5f8817708d205dc6158c29038e13d40e741c784d2316c615822f192e157c29d8c290506071c63c8b77093a13fa0e3c561202a445c2058c7f038e2b9a141c87311223dec63c426988c205da11cc5630ac22ab2117c22f02ee11a461541f588ae069c7d181f50f15073e2b18b77039e423a117c4eb23ae325c0bb85631e962ddc5a988b1039f11844048c5b0f8e14ec80a9117188e322c2118aee838f470c62141b398263dea033c50d08ee10cc3bc873f0af6019a0bbc08d192103365d3860d184102360d98c5b019a023458f845f1855059e33d85b10c7e48ac3228611052d02365f88c97019a071c0d981cf02ce3e24614808d16fa19ec0bb863e811b22c42dd85630abe2024437822f0cf6317c0df808d0c021112117c80f119a202443790b509d616ec6378637180a1d1c35986fb098a317c3068bbc82cf2c545928c290cf618fc80a841b1606131427587470df6059a0e7c1cf09522bfa0e7c5bb0ac6157c6148fab00362d645a48b2f0c7e02342d68601088a43dc43e41c789522d4c64b90b5185216ec8d78aef16ee2afc2af8809111a133427a8c7883672fc430981bf175a16f431f85630abe15740e38a0b144e2f9c22985c30366363c25685790af6146400980a11fde3f141bb8a2b0545071e30981bf175a024c2b081c70c6e1cdc0e7857920c209c4117847b095a08e44938a2105ce0ba44da89eb07a62cb211cc4ad012611d439b857904e2143c2a890a30a3108be2b185611412143c7ca41cf838e18dc049855d097a00748528fe90bed071e2ae89ff0ac612ac4fb41bf8126158c2b0855d0c6a18e433e81b30e6e116c50484ab143d06ce2b1855f0aba282c2558a26830313d458c41778c22083c26241098a1a04220b6cf8d083d03360b6855d030218dc06686131f7618d42de8177123227fa0bbc10109a503360c080cd02da18dc632807917e206cc0498177037e429429f8b431fd20eda0dfc5630ac206fc2af85610aba287c6058a26836706045f88101192e03340b686370aba06cc0e381df20b217dc0a58f8e838f158c2b081bf895a146c53a41b38ac606cc94584ad14e506ce31b80790aba05cc29f8feb01522a6c2fb418182da033431b81811902416405f819f9fd6340a0c0c0bf02ef157c2ae849a82e713cc5a9416d82e601dc066855d02ee077c82c80bf02da12620bbc1730956320403b8c970ac6157c2b080bf1416282484c851b0a42284c50386b1142105ce7de80cd00ee158c2ae8093141a41641bf8498819b00742ae817702e628b449582e9019a18dc7f589ee82e705cc06641778126158c2ae89f713fe12ac3de830a82eb158c2b08420814302841e641518cf6193c0ba87870eb61ce4134930b02a22bdc145839507ce14c20bac62f0c5a193c138845b234214ba0a8d0ff0c5e19ec03b875b02a22d1c5a78229008a02543a68283069905469008202825b013422c411b814e3ecc1f740c9886e120c168406386f206cc0ba82490a4615e4064806302a214b40bb81fd0442046c2818a94823705440bb824903fa08847e7812d023505de0d98249030205dc18891e112b1060603c806302ea06cc255852d0a4615e40648d0301ca1dbc5f38fc109c208e438e417580f206cc25b8175033e0924291857902a214b44349079037e1d345538180837f163c2cb861508ca08ba0bac38902a205d47e7824903fa067c0d7c12d207105d629490d702ea) (ReplayFast.packedGroup 6 0x7e3db803b00ee0aec00082ad0e5202fc85386ed168e02f45359103012e0a9c1e7834c8037188c03b85d5000a006c04c82ad1bca16a4477801f04ca20443f58089006a46e40f28165240612ac27583ff03b214dc6ce8187027500d631180050036026433f8605055a3794477801f0b5201dc132880d118e2024446865f03fe1d1c2ea92510cee141c2868ed3006a012476c925500ce3a8a024c5b305ca1b6418a84eb236e395201ac6770cfe144c138850d0112188c002801b013218141568de511de007c2d4807702ea33d4132880d118e203c42288cd10221fac404888d0baa193415b8035011a187486e834301763e0a01aced30b52494403b865f1db2495475180352182367428280488113188c002801b013218141568de511de007c2d4807702ea33d4132880f108a202440f85d524a20224009809b062246e471c82b10592386414990dd0c9a0d0c7c180bb084a370a05dc321063636741b68882801733246df8dff1b7635dc6928119001502668f385b521163d04614846f1e8e4054652800d09d646e428384611a32088c6928d6d02321a3c24f84ca8037188c002801b11de16d47a08c2908de46bc7a3901518ae329400684eb2372141c6f785a904ca20244468eff1df22d2c6d2408d8b660b942cc4067817e00d60f881f6803f00840158cf515920a1200dc00521123b1a002c67f061e11dc00981e50a26071a001cbf1000a000c03385b30baa1c7c2ff80770366007c00d8cfb1fc202fa00dc0050006019c2d985d50e3e17fc33b867f0abe15740e78513250a0bda001c003188d00160018c47006a006c0368005055100d60bb8bf11916019c19687210036007c63c811f16a5007e0d980670ac6158427b850d003e29d429785350022005c25680630175006e00280cd006a2bbc033801b013202345e58721036213dc28685348133006c0d980310006019c5e48c4302021c840d884f7010e14e429a80590af615e404984e88037000c6238067011a2dbc196801b0506224c59f408d8366040404c81ab03360c44081403595de06cc0188c8b019a00140018067011a2f245b7805f01f2006c5a68809111a0a0c5e584f723f6143400f86dd025604bc01a8483062e0f3c04340f98366019c28081a723de056c05a8074819b001400181b300ce03e48da8bfd18362d9402f80cd242e21f45a18813169a30c207cc1b300ce467456d4005800a045c6154005800a01b40b98c8b02da000c5a98c47023e31e45ae82a6800b000c0d98005189a2fdc0df8af4800b06cc0018067000a03e456f8ae5159a1784034841d104e49442898ae308ba2be415d831f055d03e600280f9051a000c0d98b8b171e2e6c26a845d171900160b6826f000a0a9c07cc1b30076019c2e0822f0006024c0c08593046603e4080807b179221e421a4233836600ec01641818366024c03385c1007600b400181b300ce01dc080807b0c6606045e4422f8c26455492b400584de05b403381b3066200ec002809b063e0a9c119845d176a08ba119c26f000606cc6288be517fe30545ee835b00be04041fc8232845f09bc00181b3187a2f5c5f5822f179a0d6c02f810104670d1404391911381001600181b3000a2ecc5d58bc115a2135422e8bae800b000c0d9800518a22be45f281bf820205d602d8102800b173400288bd190d05b61958066823f13bc93488ec822f019c0d9803b0b7d040e08080990062040a066cbfd0366040404c8031019a040e79e915900c6151c0ef40d584aa093c4c9409980be29ba035c06b1f720262035c2f500d50266181875b053101ae7dc85b3239a01ac2cc402d80b602f2001c00318f2045c0168c2a811b02340d9402d97e206cc016808d820201ce8f0805b812e0264285402d805a019c02d816d15ea21dc3ee8813011a2cfc5fd832b16f9016e03384f700b600b406a91f117e2157c2ae80730a7249fc548848b00f2143c39b84bd0cfe09c2039c06709ee016c01680d523e206cc0548aef004605d402688770fba459c03940d580ce1c8438f8bfb02da2bd443b87dd102602360268023036601cc5bf8b3f01d2040a016c02d083e1f1c45e85cb00b6019c27b869b17e2105c0d98031011900b6016841f10ee204c06a8b3b15950356016841f10ee204c8a6402d883e21dc42a87dd0b42016c03384f703661584198832b066a0c7c06a802d15de013408f8b3d1b2e2ce455486fb00e62dc48f880e906d61d1c6d383cb07322cd208fc41f10ee1f745bf8bf481ab06cc01d841f0f8e22f42e5805b00ce13dc34d8bf1082e02360808497202e197c37d84bd096e47c405485e7172e02ea02dc08d083e21ec02d408d80ce16cc645405b80ce17042dc8bf1083e21dc409808d1702035402d8c6281ab06cc3068bc101362afc8f08af8811b107c43b881300ce170422e805b167e2db202dc41f10ee204c03385c10b1e13dc34d8bf10366424c7e08ec516ee15242a5847b06a609ac2bd805b157e2bba02dc3cf0a71000e0d98003007a16fc03340039856000c277808d023e2254447881310e2016a046cb5300ce0c845ea40038006219443687c7111a204c931805a8007157c2b0808d0992131c00185830811023644a888f102621c4046805b883e08e40d9806701aa06fc38f8295014e2cc4280805a837f06cc5ac8bf71732040421f40d582ea2b1c0b6806715ca)) (q (ReplayFast.packedGroup 6 0x33f41384097812e23bc8d38de1012601dc05c80d30af6032457883f481930d246bf852e81733d6c83c409980c20a542fe8293234e378433f84930126013c2f980770bca1aac04688ef012e121430f86db20f208dc0e180d31bb615ec24c408b8a02022a030c04f052a17f4149828f1e8202640308069143a19dc33f91a7030e01dc0ef85230a52139c0458e071d2a029455a8ffb11fa2aaa052c34904f6401a045c5fd011501a60278f4100c217f40348501143a022e0458333091901a60308f410526013c74a8099034601a41f583b901be4c9a034c06901720e5c03080991e82013c09180cd03ae0294477406981720e5c02782c50c9e02640cc85fd0bf217cc064822103a6072c0ab80690a5d02e602782c5013217f405c8731019208840ea81cb03a617cc2fc864f01320664034c0d5206a111c1f98069264d0356248850d1e3503262f985f9009e0b1404c85fd07d6051c2978cfb0aaa136c48b40b9809e0b14030809903463d042fe82930be602e41f583b9028e0394144852f04a2032447740b9809e0b1403080991e8204d414785fd05260a540da8123019a02e40e88f910346469c09a8077130208dc06a83bf02a60b3c0f382810ff228bc4548155209103568d3807702ae29fc2ad90071b063d72066c1ef0e9902e611081b5058a01dc0eb80a5157a124c4f0891d13ba26043d2890080c3026403b819903460c4421780b900c2437a04cc5fd052602644a88a031af20da446a877b063246b44e140999e8204d42fe8293052a09bc0278077019a25444908a03047a309c1de89c304f60a0418988d5013223ba066c5fd0526013c01c813504de01dc4a88921140610e411e83bd0a7214d44e182c50502060c7c1837d1efa0354188405b93ae43bc5024051853a016c3bd804f0be601442808295236a01dc38f86ab0bca00b41018e95046e260404988ef0142259c4ba8467143a070c33f808d090a1b6c6ed84990a520b147d0844f0162087469f402d806200b2060c04f0be616cc50e88ef012619fc172903c80b7013c028850109ee0a748da80770e3e016c0608fd90a523a540d091b5053a0144027807709ee140402d80c1052a14a41628fa306360d6410f92aa81831c7c14a829d0182199c29b831b2099030602886d70b661c7c03b805109ee140402d80cd0be60a7406080db08e6068206dc0770b660a7402885f30e3e13dc280805b0182033435581a10902260406b8a050892275a060c50109ee01dc041807d035a06748d380971f3608c4362831b0182413c0998e250a1244948c0405b8062016c91188a5057a006418d8eb2819b013c14e91b51d29014638f80510f7a033404984de819b013c028829d01b61a5c76781030199036e2f9871f0b661b0c1d1405180a2043c08b405185360a5438f853925ca469c03e80830a5e05e414e85f300ee16cc5c8889915ba043c744893d105206b406d8f9b00a20d9c06041178be61c7c2d987b107460bdc34d89a31d11043e14a871f0a72469c297829d0cce1dfc3c784df05fa0332081c71f0cf643f418d829d052a12948268523260503ee7448be3056e093486e40f9960e441c29a40db80b6433a066ce310f62013c24680770e3e16cc22183e108de02fc74a40bd860224b205dc34f06ae0a7a001c003235502d6001912c812b000c3e940858006084a03ac0030fa100f60018806804b009436b80250d960e841f0874c804b00f405a802507c20d02012d25307c202d405e80750176009456c82030076025404287b1169e0c8a05ec0b500ea00f40128feb24a616f46818093132218b427e8a7d1be102ee87f83d922ba080a02fc05f054d02d605a802500ea067a05ac03d004a02a43d880b501260c2c3408055016e0cbc0a881de816f0a8421f82a8816b013c7c8409b832e0eb204bc24903fa3f3c11081ae80eb0f849298ad900ea09b415d82731e5609fc16f8fc90ed21ec46024075807a0f8456c8ab322521d340128341067247440a4815920d20b8416f8c9d0ed209fc13e83050f624cc42c88fa30fa900f61f0803d012e080a01ec001012e00941f0837100ea025c1f0809506e2009405a803d0136021454940b586e20e241f080010716025c0128feb0152494c8568ad9008a14e42bb85050e72450c655915d240e0694170409b807a489c7bf913a81330c3c9a34097815205745f1408583e631c489d40758f622d3c0c9402581320f8404b8c35010a092c536934b00ea03ec05a80b700f202a404d8e9f00ee1db404a8ab318e22384012409b95261b5c6328ab302fe391a04cc3e1012e02141258a6d00ea0404054809902961b5c3b3409980021ebc36583750325025e04283e100ea07b41f6824b01f60ebc0ae80790a5502261c590c2810b02248b8807501520212044c24b00f60f8498d407f82fa01fa03ac24b00ea04341f08f2a80eb01d406c80b7230e02248e383010c1102267f58077011d01d6125810f016a442c03a87c880cf0154297404b8aaa087c81c804b01063d12024c90b04820124455857280930124370836902d21e943f8883f11ca460c1a5881700da09bc2f2836e8093247c1b481691f6e419406d83bf115604d441f88e502c500d66b186651ac9007e0248035003e1c7c58740498e42007a01ac675003e16e41a986112619007e6328077006a19ec00f8073088100d62fe809321d1) (q (ReplayFast.packedGroup 6 0x395475186951e1d029632f87470da618040ff4083862a227203ec09500eb0c9c2464071815e206441783f715d9011e44c84f7004a2d0402b401b80160ab46f2800b000e024c01081350bf217cc00d84eb05a6011c3de8be2808f13ac03b8b4f00ad006e010804f00160ab47038be1101a231c40788110fb6202444688350056001c149802d00ee197c67a80750c4e020c70c8ed91d46006c057816f04f231cc71c82c706861a4472a8b4f0749006e0058ed9009e0ab470385fd0bca3afc038801b1da6150c766850d0f7a03d402340758042013c00582ad1c0e2f8440788cd0056001c149865f03fe162430286070d6e3b2c4b38e3c800f002c73c807700fa00b400582b700420ab42fe80750166001c94a80a4800f01d4027800b055a01f4703802d056e024c01081350bf217cc67a800705a62d7475f812d1d9a0cf433f813100ad001e010865f005a002c03e804f055a381c5f08cf5031a20443f580ab0bf217cc0038bdf02323b4a03ac04f00160ab403e8e07005a02ac01081350bf217cc32f84eb0a0a01a467a800797c22034463880f108a233440887eb005606345ef86ef000e2a7409d8115036e03cc07580750fee02b4313808303d102b60ff85890c021adc0de8e6480fb01dc03e809300160ab404a84eb015a16a46f240ad801639e400582ad1bca17f42fc88990042002c0168cf51da6063445d40958bf217f444c800b005a013c12284df15ba3b3c3de80f901f5022e03b807d804a02fa010c02100d3002c1568de48043002c156802d009e01a4162807d00c20adc1968ed71c0e0adc0108ba304ca202440f934902d63532010c039064a381c03b865f24ae314c67a802104ca203446380830c0a3b1a041d2551db101f60058d9c80d3002c0348d9d00e7002c15685fd00ee018497284390a7101a6016800b17460ab42fe804f11de28746ce81df000a01a4972808b08da14dc703850704ca20243e38ebf0586173c70c4047a37214dc023862480e31a3c08c813c80df0cf41ea832280af0f5c268833b1c2e143c2a6400ba02a13ac8448f41005a12cc652846f18ae3d1c2f2805700162a1c6618083016216b445881190d1e40043b186ff2366202411e818d00de06243ce888d1ca6132c0dc80ad018e490458d88e50129002e80a807d00e6013c16284b318ae11bc7a3800d09d602f4844802d00ae19fc03b8f91001e3d0465285f90bfa17cc32f85e5001636d46bb8db31b4234648478051009a1184408880d1b4a1f6c417848f00e20bc436d8923125d002e02782c5096600b4652800b1e2e35b47898e051dde118408c85a917c2013477f88091eb6076c726400b809e12cc01685f90be602ec6928e0308c237bc2478d5f1eb6088400582931d0608aa05dc65f1162203441782ef05e20b1c1fb407d8966315c2378f47001a40542758073017a422401680571e8217f405d807c817b3d0420385fd009e46e400d85071c063c4478b8db3116204643478bd081772a1c66180831162202444680b102321a3c80084cb030e4992058c0ed1acd020e0768d2480fb01cc249807718ae17f403e91a70a6e2ec41c1818a80fb01cc259804f092601dc2378f911e8e003c0068c571e8200b42fe85e504d224bc48f856f11562394143891b06e22ec414f8af1067a14dc1aa907080e701dc844802d05c501463a98930805b013c0398ecf052a0a742fe8077005a199c08e835f0a6e089c058402d80ee00b414e808300a20a6c1a0807d0bfa0a74041877b009e06840398f411a79020e03b807d009e01cc7678295053a17f404191ef03ea0164842853701633f6472b408380fa01cc0288295053a0a6c2fe804f0be63b3c03b80930a861efc3de8537247e0b7489f8f630566089203ed1e700e60a740ce81ad234e020c02785fd00ee03bc17e8d3c80e701dc0168073034e01f404180b106ce02ea058c5f3009e17e433f867700e6020c03e80510536069c977829d052a0b040698341074e0f3c058811323ce061c2cc91a70bfa02f498181d9090a04e2069c19d035a01f40418077023a06440bd82fb0f0e0ca400c80a105fd02f62f985f90b3217f4646930307460f8a05dc6770cfe01cc028829b034e4bbc160829d0682469c03e8083052a17e42fe804f0be601dc2f28667074e0f3c11b80bd01630b042cc80190646078c4b84073852a0a74069866700ee379c33b867f23ce124c028829b0bfa013c03980bb11aa11cc3bd848107ba0efc191833d031628144c0813501623a540f580d6817701dc0398295053a034c33385fd034202ea069c07723ce0a742fe804f0a6e3f640398ab08177013c14e91e71d2902ce46a854080cb12cc2fc85fd009e17cc03b82950526492405d8ecf0a861efc3de85390a6e484c0598e5f06fa0894032822b1eb612fa059ccab1fa602cc76640bb8bfa0adc25985f9009e17cc33f80b9812601dc0ef8fd90af648fc05c864d04f609f48118f5b091e11447e9822b0b2e088411383850a1e0b6205ccfd9047e48fa04bc0970cfe17f40498293009e17cc47780bb011a121405c80cd80ee09ec37b85371fb248fa05cc0b903bd03264a88a031386356c4ff40bb809e23bc04b867f0bfa024c030828f0bf20a4c14a85f3067a0b042cc8485250602ec05ccfd903423a5204bc09900c20a542fe85f9052619fc049828f009e17cc4778f91012e) (ReplayFast.packedGroup 6 0x36442b807709260414030806513ca1eac9a840658d3a01b40b48a7102e204d43688341067a14747cd8129085101860368077145a27c40c7825e80af45ac04988bf04fe09f485280d910ae01e402b838b00c2092c0ac844d2662121c88184b50572046c086852100da1afc249924f0f3610649a8406181b2015c1c5916b012622fc13e90a510ae006c03c89810a7a017c12c806100ca029c08284191d19019602b80790a7e024c8b580d9214a22fc13e805700f214f402f8215071609fc00d8065002201a4154832f0d32475c52b406987160eac1478cf700460f8a032c0790a7a0e2c049816112be010415485fb000b0014477405f8242121c79b810680af27e48b58093117e09fc13e90a510ae006c03c801500be260409b841900ad018603b8a2d13e228d40c78d1080bf024c45f827d01b2215c00d824b22e24d2c15f89f922d601e403b841921ae378c16987210e0900568b5807900ee0a3405380810522280420c8d911d1a04dc0828101002a260413b92370ce1017604988571385016636583370111015e1c58d9080a31e9c3d189f0809f0e0c04980010006005c18387bd0f6212647b18219044e013c06790f4809f27bc8638986809b024c03b8003060e1ef44ff8077071200041b1804912a2012e6128208808f270417489ce806f000c82f40318706081a017c38b06e21be2016c06b0b161aec3f140058e461c54002402b80623dba014c5b10f9d008e3a0820e803f235c4ad4015802a46d474d40158d563a6c6c88c29222e13d47498015030e40046e64015806e479c614911709ea46bc2cd84eb208a3a6c150805d010e01dc6e68263101e23347498f591d321d1c6f140138786235a005c36308e6002c0d08003073a0d8c23983128017002c1b180030b22165c2ca91348017002c01180251881002e001802300ee0d8c4a08675030a1c4437680290f6e009401585bd1bd2184c00a852703be038c15388a10016004a00ac003004601dc1b189410cea06143db80290dda1c4401585bd18521bac00f802f054e00b400a81c505120b6c4cc402f80ee379c016c4e5071900ae15483411bce01ba014c15d06c6000c01187b708e601dc0148629249e429c61186e90dda1b9c2738f4b016e16f419791331eca00ac8b0861317de0d246768a28805747444cc402986c6000c19a807705420c34154402380060d8c98340218bae16c4868401b803a429200bc0030545004e02c84908017000c03b805f0699001e024891a800b09c467d84c2800717f402785f3005a002c00180050026001c15b826f143a034447780930cfe026404b808d058a121406680c8800f004c002800b009e001c50e80750489001e00283150026001c001800b055a17e402785f30182005c19383831e522f642c286e4802f13ac0148077004a005c5b0882d1a51005e23480a51a49004e0018017000a004c0498b5100f9005e009829300160ab402791bd013a25d41c183128027004c027800b055a380c00985fd000e024c016800b000a000c15685f90be601dc2d38cc91aee37340c684631bee19fc0238f771bfd004e0038003167e20443ed802f005a002c15b804f002636cc6868e99219a06347888b5d16e23bb2009c003167e203446385af012600142f9801316a20252009c65f0e8e1ec404686010c55001e002800b005a01840924005800e002c15685f9009e17cc00287bd058a46f400b8ded002610c200bc04f00160b1415691bd1c06000c2348d251d8a165c7ad8dbf01261ef42f985f919fa09c47e9809d0a8615ec0168cc90cbe006c1498061002e378481c902f00960fd4135401b92ea01c46dd40178bfa150c00582ad005a17e402785f3052602e2002c00300160ab401680071992008c2fe8093009e380c70285f90be6005c6f6846308d246f46fb8d250cfe01cc6bb800508d6166443684850fba3e5c94140178006002c1568007009e380c23191bd04ea37da003c003000e2d82009c5132042004c24740078036013c00585f90bfa17cc03b84eb05a6024c00385390a6a1ef4162850f0a86015c17c82710af6005c00a82bf0b3233f430e80e711de01947b04007800617cc2fc802d00160ab4010801b08c60b4c2758b3f08ba20443ed802f030e00ac8648da90cfe001c977402b9a1e3bfc7848b7102123bba00dc0030042117403b801b1dfe11a40fc8d6c8037002c03082ad25ca000c010845d0bf217f42f9846308d22d8427584ed0a721ef40158d61155619dc00d402b80160ab403092e50bf217f42f980770072150c33b925700363be2010c04f00160ab400185f90bfa17cc0108db31e2e024c03092e500363c442768b60803713e4093801b0a710086001800b009e4a445b04007826206f43258056800b100429c84e30a5d000e027800b055a000c03b8f91000e28742fe88ef000a00ac010802d1bca33d46a68ed91ffa3afc028804d028206340788e948007002c003804f143a19fc47785fd012600ac010802d07b60ab42f980770cbe179435580c1011a180424286db1bca35347fe8e3903fe423c497882110121e7438182cd103e238c00190108057002c0278ed6800f002c02780071dad006e3de8056800f024c003801b00fa13dc2f9801b00d200840158093000e01f418a84eb0b522f8440887eb1012044400585f90cbe020c19386c5027e166430081ff1da6)))) (q (q (ReplayFast.packedGroup 6 0xc02a92c2800b00140078005000610fc15040058c6e00440128d03000a024c0108c6916820534889827b04fe416428c801914a6105401190c5013d008e67b86cb087500866818093000a185431a8c711a021b541ce809f0052300418240199a06024c00281450712374463491410c2a09f499380a3013500466818093000a16f40088145180a31a2008c5bd180a024c0008335007e004400c8d0318d20534093892523ae100a00cc019002208a404985bd063a000419a803f220a008431c861106260b7c82c8c6921ea08840a681270dca156420a8dd9073e39aa010c055082a2ada00cc0930b7a0cd401f8613003218e4309802500aa1ec455985251ebd006630980931a061464889863320b231a411080dd04fe3f2422a81270aa9004604985bd063a000419a80110c26006468191130c66449c13f83c10341006630980930b7a000c8ba81a11b26264431c4011845216f418e8001066a00fc00c800b000600443168f510dca00841ce8f3f0972070c7d08ee90e010086005822907923ba46a040198126000419a803f0032340c28c911320b209f48938c6904420374147827f004e06840a68127039a0d9485389e90ab210d410683fc802345148ba81a0801f000c154400582be0012006c0351a05001600281a900220d8c015800f001a04d41b893310716260401085e5000625a400c802700a2477c7b581e0804300141c5800d001e4cc419281a900220d8c0158093007e00cc09a82a304de008418380230f621ef40ee4021800a0e2c1b88011005625a40108026804708dc4c0838b06e20d8c04983070f621ef443a8985218e01341cd8d1113a50086015800f001a04d49939331003208dc1de4011800a00cc196814a800b00cc01f82a90126010401c8011001e0014010810b241e0fc42bc816711de0f5c9554021806600fc154829f0bae000c0158093008200e40078d03004217ec011820f20b22d9c71f88ee804300cc01f82a9000600ac14f8d0304f6009c13785e512d2014447a815300310016019803f0552000c01580051a060a7c0208039001e00840a985388043000c0498023041e41645b384bb14390016019803f05520a7c2eb8093008200e4007800d00f2233c00a82890a722fa41ae85fb0e460084002402b805601e48d390cb21b61ed431b84bd008200e450e402b807e00cc1c182a9053e000c2eb802b00764734015803b07063f6402080390a6e14e427c8eb1143a23bc23b837c807729dc1bd402b806600fc1c182a9053e175c049800f001a0a24015900f0432008c16f402b87063f64006800f0549007e1e8825c802f00f44534007940600ec001865f06c60054163809307060dc4000830700a61e6c00383bf0056005c00f402b939a235c4e04017930e23a44f782ed0092356c8df882a800f27fc1b8803b000e3d8c13780171ab6270a00bc26f00760dc4026894a800f00ec0498003002a0c1c3d8877d07060dc41b180e50056011c00b80068057088413782d5077625b4015804b139a29144f7404b9ab627044df83c323f900ae68f8a30802f00ec0498003002a0c1c3d8800106e2005c03680470056274c77e89608057005401d80470002005c03680e1044e0864062809300060c1c3d8877d0706014c1b8804b0056491477e88ad138218ec1e383c301ee26044df80ab13a100ae3be934513c627440158f268097005401d80470002005c036837107060d8c024801f803e253a024cefd23fa2702023c371139a013c4ad403b870600d600a8035071625a201ac051002a41f41b1838906e200040298019004e012401a83bf130e27c42538d3b142a303c455826f00da239415185e5102d00d600a804b041209bc89f8f22804f011c48d4019a44a257200ac09310ae22fc13780150a6601e404988bf004e0a440a586ab002a0064012898100ba01dc6fd89511406014436b81c113f1009e00a8019004a260402e8093117e09bc42b801b00f23e3c0d0895114061b340b4918d077e210454987f3072227e200ac0930036215c00c801522d601e420c803526460efc02c40158032009404988bf04fe09f485280d910ae006c03c82590a4e009c4a889f90102145400a4027804a22fc13f90a50076009c0a5403ba14a09647d9822d2046008c154402789621b1a00cc2050126215c45f826f003214cc01380c30032017404988bf04fa09bc852885700f201dc12c8ef707e23ecc5018a01140a1b3424489f7231a0efc5418841082610f44fe40278032030c04988570d1a22fc13e826f214a036400d807900ee029c04082911402279450286cd0a663a341df83c31506096408089d704ee0ad402f40198186015c2938057012622fc13f90a5004e006412d814a8033009c04988bf04fa42940328fb3204601ac154803b00d2036400c82bf220608c4464855100fd01a60328093004e3ecc852806b00d10196125803522d6024c42b807900c9008e0119157041d01ae39180230e2a3e9a034c22d0551019620c806195064c8a01ac0771b8d009e8b5805d012622fc42b801b00ee0b1c146829100d2019407f8dc7014e05a4074806107ca3a3401a8365004e0984175406580d201e404988bf05220204053828d00ae01740b4916b04fa429406c8857003601dc8578091076a01840328e8c80d301e404988bf05220204146806d00ae01740b4916b04fa) (ReplayFast.packedGroup 5 0x235c00f806d0832077c79a80e3054d00360018683234a124c00e400b80160d840e483d500060024189839d13ca24844ff8a050f42003425190ed115620fc0098c410d320aa4002806d0682008c526401393860c4c3288003110a1a0c8d28f2703be0bf450182f3004a44fa005c021002e0024189801303be44fc13e80e513ca27fc50289d7165a0f0c0a788d70286002a009c02100060024189839d1e72279417e89ff140a004c4eb402180120c4c2498020802f00241898017003e008689c90d2803f000c00483131e720e7400e401780060024189839d0926005c00ec2fd00c1005e00483131ba6188c4f289ff140a26ec4eb4009802e000c004800108e612044c08017000600240008fd90f7e150c24990a31242016c4ff4017802e37ec4ff4017803e00742b68f23002e08d44a88a03000e236c3bb401f803a15b4791900f070e1eec10c8093046a260416f90a310020aac010401d87063f6485183df002e08d425089ff140a260489f9059003a0aac54b900f109e007c4eb401790c2432c1c790db0f6a005c49d83d1130208d425089ff140a275c5409058802f432c3da879b21b621841c983d1046a28044fb89ff1242281450189d711b619042ba83e90e5e005c4e14021940a213c4eb401d84de08d413d80c8802f1b8400b401b80620062008c0111d2a2adc30980290c6a004474a802900362adc30582b70cea19f4413801d06263ebc4168d38803b184c13f91ed1b1e166482c847505f2154200dcab71d2a184c49c801d0022436408382570625004674a8ab70c26182c008801d014e01ec040821101fa006c2569059062601e403b8f8f22f6455417a85bd0a6e46ec150401b8022182c74a8ab70c2601ec040821101fa04140ef8fd90dc6007403c83130036449c3c489630a223d12008ce95156e0044010844b0c15008630584ab1d2a19f433d865f156e184c23b84790142114c73c80210b7a0a3427d821b1626468403340219b9a39fc1298e96802302845fc400d8486091c4954001842e000400883830019000600080210b62027a010c0010b72052c00e80208003000401980350c6e00bc18a83810c8a18d49158495180a1ecc835802d0036096403c827101520dc410085170a1e4a040138021241e0f141514033808a00bc7f786370f66301401940358c6e00bc3d9896a805f18dc60287b3005e246489b80338afa086428c402f8c6e1ecc31a833f064e48ac6388383008a052c8228291064a00bc28d850f05a6147a016c003005900ae05f8b4700c629ba013cb370809009613783468047031418481fa80430a441c18dd50625006600a831280230e0c00e808e801f)) (q (ReplayFast.packedGroup 3 0x6004831300060014000838907161a0c01b8493000d0016001800906260e743288005001e4b0c0ca808b05fa42d4008400580120c4c32880030016153c8c791ed13ca281462087a1001a093c00983bf0786275c0e486990552001401591648027000c0048313073a270c031895102d210641278921231e27dc06589e5048619442a783b107f6217442f883f010a06d41d98013118609bc366916f0a4227ea009c0030cbe0f5434c8e711cd200146e2842b1b2d003649089e5048628143d086231506260441688fb0ffa275c85489fc8017000c0048313073a194400589e512422a0c4ff8981140a1e8400684a30416) (q (ReplayFast.packedGroup 1 0x3f644ff8241002a26bc8bd8a031f1e281403b8a01176e1dfc1df823b0086229c4e183d113ae1cbc00181bb059602d2000c001001249aa001c66908e1) (ReplayFast.packedGroup 0 0x400d80010032000c1ef89808007000403c89510706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32875 : (runProg 6 (evenMask 217) (s32875,get4 s32875 0) p32875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h46 h84 h86 h88 h90 h100 h102 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s32875 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z721 u110 110),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1655,Z6490,Z1655,Z1655⟩,⟨Z2700,(R (R Z7287 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u84 Z179 84),Z3680,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z951 84),(R (R Z5770 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z6666,Z2015,Z2015⟩,⟨(R Z2907 u88 88),Z7660,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨(R u90 Z1267 90),Z6034,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2178 108),Z6860,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3086,Z7816,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,Z6227,Z1430,Z1430⟩,⟨(R u49 Z2510 49),Z7069,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z748 79),(R (R Z5405 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6539,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2750,Z7375,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5823,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u38 Z2044 38),Z6710,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2953 113),Z7690,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R Z6088 u46 46) u110 110),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2274 108),Z6907,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3113 108)⟩,⟨⟨Z602,(R (R Z5153 u36 36) u100 100),Z602,Z602⟩,⟨Z1470,Z6302,Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R (R Z7141 u46 46) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z765 15),(R (R Z5472 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1875 38),Z6578,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2814 63),Z7459,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3799,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5955,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2084,Z6740,Z2084,Z2084⟩,⟨Z2997,Z7739,Z2997,Z2997⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4865 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1340 90),Z6130,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2315,(R (R Z6988 u46 46) u110 110),Z2315,Z2315⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5341 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z6343,Z1503,Z1503⟩,⟨(R u113 Z2576 113),(R (R Z7223 u46 46) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5711 u36 36) u100 100),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1934 38),Z6622,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2860,(R (R Z7627 u46 46) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5998,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u97 97),Z6822,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3025 63),Z7773,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z507,(R (R Z4951 u22 22) u86 86),Z507,Z507⟩,⟨Z1393,Z6182,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7018 u46 46) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3218⟩,⟨⟨Z683,(R (R Z5361 u22 22) u86 86),Z683,Z683⟩,⟨(R u90 Z1545 90),Z6446,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),Z7247,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z5391 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6510,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2717 49),Z7291,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z194,Z3688,Z194,Z194⟩,⟨(R Z969 u81 81),(R (R Z5775 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2024,(R (R Z6690 u46 46) u110 110),Z2024,Z2024⟩,⟨(R Z2911 u88 88),Z7667,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z401,Z3886,Z401,Z401⟩,⟨Z1274,Z6054,Z1274,Z1274⟩,⟨(R Z2212 u44 44),Z6867,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),(R (R Z7829 u46 46) u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z567,(R (R Z5083 u22 22) u86 86),Z567,Z567⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6256,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2518 49),Z7101,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z752 79),(R (R Z5409 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R (R Z6554 u46 46) u110 110),Z1808,Z1808⟩,⟨(R u38 Z2767 38),(R (R Z7393 u46 46) u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨(R (R u84 Z1022 84) u88 88),Z5856,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R Z2055 u36 36),Z6716,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2961,Z7698,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4794 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1328 90),Z6095,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2281 108),Z6915,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3119⟩,⟨⟨(R u108 Z607 108),(R (R Z5314 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1481,Z6314,Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R (R Z7154 u46 46) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z785 79),(R (R Z5612 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R (R Z6588 u46 46) u110 110),Z1912,Z1912⟩,⟨Z2829,Z7472,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),Z5962,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2105 u33 33),(R (R Z6760 u46 46) u110 110),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3003,Z7746,Z3003,Z3003⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4937 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1364,Z6139,Z1364,Z1364⟩,⟨Z2338,Z6993,Z2338,Z2338⟩,Z3182⟩,⟨⟨(R u79 Z647 79),(R (R Z5346 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6414,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z7230,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5715 u36 36) u100 100),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u38 Z1943 38),Z6631,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u24 Z2875 24),Z7634,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z353,Z3863,Z353,Z353⟩,⟨(R u24 Z1202 24),Z6008,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2135 u97 97),Z6832,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3049 127),Z7779,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5007,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z6198,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7031 u46 46) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3226 u110 110)⟩,⟨⟨(R Z695 u46 46),(R (R Z5366 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6462,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,Z7255,Z2658,Z2658⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z737 15),(R (R Z5395 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6522,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2731 113),Z7343,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3703,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1004 84),(R (R Z5779 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2029,(R (R Z6695 u46 46) u110 110),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z7672,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4747,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1316 90),Z6067,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2219 108),Z6881,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),(R (R Z7838 u46 46) u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5087 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1438 84),Z6272,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),(R (R Z7114 u46 46) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z757 79),(R (R Z5414 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6559,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2800 u102 102),Z7431,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z3763,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5903,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2076,(R (R Z6727 u46 46) u110 110),Z2076,Z2076⟩,⟨Z2977,Z7716,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4798 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1332 90),Z6107,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6967 u46 46) u110 110),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u108 Z611 108),(R (R Z5319 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1492,Z6322,Z1492,Z1492⟩,⟨(R u113 Z2568 113),(R (R Z7167 u46 46) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 Z789 79),Z5638,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6595,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7584 u46 46) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3828,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1148,Z5971,Z1148,Z1148⟩,⟨Z2110,Z6785,Z2110,Z2110⟩,⟨(R u90 Z3007 90),Z7752,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1375,(R (R Z6154 u46 46) u110 110),Z1375,Z1375⟩,⟨(R Z2342 u110 110),Z6999,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3190⟩,⟨⟨(R u79 Z658 79),(R (R Z5350 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1527 90),Z6426,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2621 113),Z7236,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3325⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3644,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,Z5751,Z935,Z935⟩,⟨Z1998,Z6643,Z1998,Z1998⟩,⟨Z2880,Z7640,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z369 24),Z3873,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z6016 u46 46) u110 110),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2146,Z6839,Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z7796,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5016 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6210,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7036,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,(R u63 Z3233 63)⟩,⟨⟨Z705,(R (R Z5370 u22 22) u86 86),Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6472,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z7269,Z2678,Z2678⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3501,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z744 79),(R (R Z5400 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,Z6534,Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R (R Z7358 u46 46) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1011 84),(R (R Z5783 u36 36) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u38 Z2034 38),(R (R Z6700 u46 46) u110 110),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2943 113),(R (R Z7683 u46 46) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4784 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),Z6079,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,(R (R Z6897 u46 46) u110 110),Z2241,Z2241⟩,⟨Z3108,Z7852,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5149 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,Z6283,Z1452,Z1452⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7125,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z5432,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u97 97),Z6566,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7449 u46 46) u110 110),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3773,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1065,Z5931,Z1065,Z1065⟩,⟨(R Z2080 u102 102),Z6733,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2991 u26 26),Z7730,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4861 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1336 90),Z6119,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6978 u46 46) u110 110),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5324 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1496,(R (R Z6336 u46 46) u110 110),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z7172,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z793 79),(R (R Z5671 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1927 38),(R (R Z6614 u46 46) u110 110),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2850 127),(R (R Z7608 u46 46) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,Z5990,Z1171,Z1171⟩,⟨Z2119,Z6807,Z2119,Z2119⟩,⟨Z3012,(R (R Z7765 u46 46) u110 110),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4947 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1388,Z6159,Z1388,Z1388⟩,⟨Z2347,(R (R Z7012 u46 46) u110 110),Z2347,Z2347⟩,(R Z3203 u46 46)⟩,⟨⟨Z671,(R (R Z5355 u22 22) u86 86),Z671,Z671⟩,⟨Z1536,Z6438,Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z7241,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3355⟩⟩,⟨⟨⟨Z172,Z3661,Z172,Z172⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5764 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2006,(R (R Z6659 u46 46) u110 110),Z2006,Z2006⟩,⟨Z2896,(R (R Z7648 u46 46) u110 110),Z2896,Z2896⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R (R Z1260 u17 17) u26 26),Z6023,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2166 108),(R (R Z6852 u46 46) u110 110),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3068,(R (R Z7804 u46 46) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5073 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1426,(R (R Z6220 u46 46) u110 110),Z1426,Z1426⟩,⟨(R u108 Z2497 108),Z7051,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u63 Z3242 63)⟩,⟨⟨Z714,(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),Z714,Z714⟩,⟨(R u24 Z1617 24),Z6482,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u84 Z2686 84),Z7275,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z722 u110 110),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1656 u88 88),Z6494,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2701 49),(R (R Z7288 u46 46) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3682,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),(R (R Z5771 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,Z6667,Z2016,Z2016⟩,⟨(R Z2908 u88 88),(R (R Z7663 u46 46) u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z394,Z3883,Z394,Z394⟩,⟨(R u90 Z1268 90),Z6035,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2182,Z6861,Z2182,Z2182⟩,⟨(R Z3092 u44 44),Z7817,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5080 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6228,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2511 49),Z7071,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z749 79),(R (R Z5406 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6543,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2753,(R (R Z7379 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5824,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u38 Z2045 38),Z6712,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2955 113),(R (R Z7693 u46 46) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4791 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1325 90),Z6090,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u108 Z2275 108),Z6909,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u108 Z604 108),(R (R Z5154 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1471,Z6306,Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z7143,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u15 Z766 15),(R (R Z5598 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1887,Z6579,Z1887,Z1887⟩,⟨(R u63 Z2815 63),Z7465,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3800,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5957,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2086,(R (R Z6744 u46 46) u110 110),Z2086,Z2086⟩,⟨(R u90 Z2998 90),Z7740,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z486,(R (R Z4905 u22 22) u86 86),Z486,Z486⟩,⟨Z1341,Z6131,Z1341,Z1341⟩,⟨(R Z2318 u46 46),Z6989,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3166 127)⟩,⟨⟨Z643,(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),Z643,Z643⟩,⟨Z1504,Z6346,Z1504,Z1504⟩,⟨(R u113 Z2577 113),Z7225,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z5712 u36 36) u100 100),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1936 38),Z6623,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2871,(R (R Z7628 u46 46) u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),Z5999,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2131 u97 97),Z6827,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3035 63),Z7774,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,Z4953,Z512,Z512⟩,⟨Z1394,Z6194,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7019,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3221⟩,⟨⟨Z688,(R (R Z5362 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1550 u86 86),Z6450,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2645,Z7249,Z2645,Z2645⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3489,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z732 15),(R (R Z5392 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1758,(R (R Z6518 u46 46) u110 110),Z1758,Z1758⟩,⟨(R u49 Z2718 49),Z7292,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z998 84),(R (R Z5776 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2025,(R (R Z6691 u46 46) u110 110),Z2025,Z2025⟩,⟨Z2912,(R (R Z7669 u46 46) u110 110),Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4735 u22 22) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1280,Z6058,Z1280,Z1280⟩,⟨(R Z2214 u44 44),(R (R Z6870 u46 46) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z7830,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,(R (R Z5084 u22 22) u86 86),Z576,Z576⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6259,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7103 u46 46) u110 110),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z753 79),(R (R Z5410 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R Z6555 u46 46) u110 110),Z1809,Z1809⟩,⟨(R Z2775 u22 22),Z7397,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1023,Z5864,Z1023,Z1023⟩,⟨Z2064,Z6719,Z2064,Z2064⟩,⟨Z2965,Z7703,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4795 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1329 90),Z6098,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2284 108),Z6916,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3126 63)⟩,⟨⟨Z608,(R (R Z5315 u22 22) u86 86),Z608,Z608⟩,⟨Z1482,Z6315,Z1482,Z1482⟩,⟨(R u49 Z2549 49),Z7155,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R (R Z5613 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z6590,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R (R Z7484 u46 46) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1132 24),Z5963,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2107 u33 33),Z6762,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u90 Z3004 90),Z7747,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z492,(R (R Z4939 u22 22) u86 86),Z492,Z492⟩,⟨Z1366,Z6142,Z1366,Z1366⟩,⟨Z2339,Z6994,Z2339,Z2339⟩,Z3184⟩,⟨⟨(R u79 Z648 79),(R (R Z5347 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6418,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z7231,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3320⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5716 u36 36) u100 100),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6638 u46 46) u110 110),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u24 Z2877 24),Z7635,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z359 24),Z3864,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R (R Z6013 u46 46) u110 110),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2136,(R (R Z6835 u46 46) u110 110),Z2136,Z2136⟩,⟨(R u127 Z3050 127),Z7780,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5008,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z6202,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7032 u46 46) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3227 u110 110)⟩,⟨⟨(R Z697 u46 46),(R (R Z5367 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z7256,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R (R Z5396 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6526,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),Z7346,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3704,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u84 Z1005 84),(R (R Z5780 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2030,(R (R Z6696 u46 46) u110 110),Z2030,Z2030⟩,⟨(R u49 Z2930 49),(R (R Z7674 u46 46) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,(R (R Z4752 u22 22) u86 86),Z406,Z406⟩,⟨(R u90 Z1317 90),Z6070,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2223 108),Z6884,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,(R (R Z7839 u46 46) u110 110),Z3101,Z3101⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5128 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1439,(R (R Z6278 u46 46) u110 110),Z1439,Z1439⟩,⟨(R u113 Z2530 113),Z7116,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,(R (R Z5415 u22 22) u86 86),Z758,Z758⟩,⟨(R (R Z1813 u97 97) u100 100),Z6562,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2801 u86 86),Z7432,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3764,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5907,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6728,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2988 u26 26),(R (R Z7719 u46 46) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,(R (R Z4849 u36 36) u100 100),Z455,Z455⟩,⟨(R u90 Z1333 90),Z6110,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2291 108),Z6972,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z612,(R (R Z5320 u22 22) u86 86),Z612,Z612⟩,⟨Z1493,Z6323,Z1493,Z1493⟩,⟨(R u113 Z2569 113),(R (R Z7168 u46 46) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3602,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z790 79),(R (R Z5653 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6596,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2846 127),Z7591,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1155,Z5978,Z1155,Z1155⟩,⟨Z2112,(R (R Z6789 u46 46) u110 110),Z2112,Z2112⟩,⟨Z3008,(R (R Z7755 u46 46) u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4944 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1376,(R (R Z6155 u46 46) u110 110),Z1376,Z1376⟩,⟨(R Z2343 u110 110),Z7000,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3195⟩,⟨⟨(R u79 Z659 79),(R (R Z5351 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R (R Z6434 u46 46) u110 110),Z1530,Z1530⟩,⟨(R u113 Z2622 113),Z7237,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3345⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3647,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z936,(R (R Z5761 u36 36) u100 100),Z936,Z936⟩,⟨Z2001,Z6647,Z2001,Z2001⟩,⟨Z2886,Z7642,Z2886,Z2886⟩⟩,⟨⟨(R u24 Z370 24),Z3874,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1235,Z6018,Z1235,Z1235⟩,⟨Z2156,Z6841,Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R Z7799 u46 46) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5017 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1423 90),Z6212,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7037,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u63 Z3235 63)⟩,⟨⟨Z708,(R (R Z5371 u22 22) u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6478 u46 46) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2680 84),Z7270,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u79 Z745 79),(R (R Z5401 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z6535,Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z7360,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1012 84),(R (R Z5784 u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2038,Z6702,Z2038,Z2038⟩,⟨(R u113 Z2946 113),(R (R Z7684 u46 46) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4786 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1321 90),(R (R Z6085 u46 46) u110 110),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2269 108),Z6899,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z599,(R (R Z5150 u36 36) u100 100),Z599,Z599⟩,⟨Z1454,Z6287,Z1454,Z1454⟩,⟨Z2541,Z7129,Z2541,Z2541⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3561,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z762 15),Z5441,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u102 102),Z7451,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3774,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1069,(R (R Z5938 u46 46) u110 110),Z1069,Z1069⟩,⟨(R Z2081 u100 100),Z6735,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2992,Z7731,Z2992,Z2992⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4862 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1337 90),Z6122,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5325 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z6338,Z1497,Z1497⟩,⟨(R u113 Z2573 113),(R (R Z7184 u46 46) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z794 79),Z5683,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1928 38),(R (R Z6615 u46 46) u110 110),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2852 127),(R (R Z7614 u46 46) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z5991,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R (R Z6814 u46 46) u110 110),Z2121,Z2121⟩,⟨Z3018,Z7766,Z3018,Z3018⟩⟩,⟨⟨Z503,(R (R Z4948 u22 22) u86 86),Z503,Z503⟩,⟨Z1389,Z6162,Z1389,Z1389⟩,⟨Z2401,Z7013,Z2401,Z2401⟩,Z3208⟩,⟨⟨Z676,(R (R Z5357 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1538 90),Z6442,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R (R Z7244 u46 46) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3663,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z948 84),(R (R Z5765 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2007,(R (R Z6660 u46 46) u110 110),Z2007,Z2007⟩,⟨Z2897,Z7650,Z2897,Z2897⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u90 Z1262 90),Z6026,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2172,Z6854,Z2172,Z2172⟩,⟨Z3071,(R (R Z7812 u46 46) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5075 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1427,Z6222,Z1427,Z1427⟩,⟨(R u108 Z2498 108),Z7052,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u63 Z3247 63)⟩,⟨⟨Z718,(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),Z718,Z718⟩,⟨Z1629,Z6483,Z1629,Z1629⟩,⟨(R u84 Z2688 84),Z7276,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z723 u110 110),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1657 u88 88),Z6498,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2706 49),(R (R Z7289 u46 46) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3684,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z953 84),(R (R Z5772 u36 36) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2019,Z6668,Z2019,Z2019⟩,⟨(R Z2909 u88 88),Z7664,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z397,Z3884,Z397,Z397⟩,⟨(R u90 Z1271 90),Z6042,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2187 u110 110),(R (R Z6865 u46 46) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3093,(R (R Z7819 u46 46) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z562,(R (R Z5081 u22 22) u86 86),Z562,Z562⟩,⟨(R u90 Z1432 90),Z6230,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2514 49),(R (R Z7078 u46 46) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z750 79),(R (R Z5407 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6546,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u38 Z2756 38),Z7380,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1020 84),Z5853,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u38 Z2046 38),Z6713,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2956 113),Z7694,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4792 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1326 90),Z6091,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2278 108),(R (R Z6913 u46 46) u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u108 Z3116 108)⟩,⟨⟨Z605,(R (R Z5156 u36 36) u100 100),Z605,Z605⟩,⟨Z1478,Z6310,Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R (R Z7148 u46 46) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨Z87,Z3585,Z87,Z87⟩,⟨(R u15 Z767 15),Z5603,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1897 u33 33),(R (R Z6586 u46 46) u110 110),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2824 63),(R (R Z7470 u46 46) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R Z1075 u81 81),Z5958,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2096,Z6745,Z2096,Z2096⟩,⟨(R u90 Z3001 90),Z7741,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4910,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1343,Z6134,Z1343,Z1343⟩,⟨(R Z2319 u46 46),Z6991,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3175⟩,⟨⟨(R u79 Z645 79),(R (R Z5344 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6402,Z1510,Z1510⟩,⟨Z2593,Z7227,Z2593,Z2593⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5713 u36 36) u100 100),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u38 Z1937 38),Z6626,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u24 Z2872 24),(R (R Z7629 u46 46) u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),Z6003,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2133 u97 97),Z6829,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3037 63),Z7775,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4955,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,Z6195,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7020,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3224 u110 110)⟩,⟨⟨(R Z693 u46 46),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1553,Z6454,Z1553,Z1553⟩,⟨Z2647,(R (R Z7253 u46 46) u110 110),Z2647,Z2647⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z734 15),(R (R Z5393 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z6519 u46 46) u110 110),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z7305,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z999 84),(R (R Z5777 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2027,(R (R Z6692 u46 46) u110 110),Z2027,Z2027⟩,⟨(R u49 Z2917 49),Z7670,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4740,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1287 u81 81),Z6062,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2217 108),(R (R Z6879 u46 46) u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),Z7831,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z579,(R (R Z5085 u22 22) u86 86),Z579,Z579⟩,⟨(R u90 Z1436 90),Z6263,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),Z7104,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z754 79),(R (R Z5412 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1810,(R (R Z6556 u46 46) u110 110),Z1810,Z1810⟩,⟨Z2781,(R (R Z7419 u46 46) u110 110),Z2781,Z2781⟩⟩,⟨⟨Z249,Z3761,Z249,Z249⟩,⟨(R (R Z1044 u17 17) u22 22),Z5872,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2065,Z6720,Z2065,Z2065⟩,⟨Z2968,(R (R Z7708 u46 46) u110 110),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4796 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),Z6102,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2287 108),Z6922,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u108 Z609 108),(R (R Z5316 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1490,Z6318,Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z7156,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),(R (R Z5614 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6591,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z7485 u46 46) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3820,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1133 24),Z5967,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2108 u33 33),Z6769,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3005,(R (R Z7750 u46 46) u110 110),Z3005,Z3005⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4940 u22 22) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1369,Z6143,Z1369,Z1369⟩,⟨Z2340,(R (R Z6997 u46 46) u110 110),Z2340,Z2340⟩,Z3186⟩,⟨⟨(R u79 Z656 79),(R (R Z5348 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6419,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R (R Z7234 u46 46) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3323⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨(R u90 (R u84 Z905 84) 90),Z5738,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1977,(R (R Z6639 u46 46) u110 110),Z1977,Z1977⟩,⟨(R u24 Z2878 24),Z7637,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3866,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R Z6014 u46 46) u110 110),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2144,Z6837,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z7792 u46 46) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5013 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6203,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2454,(R (R Z7033 u46 46) u110 110),Z2454,Z2454⟩,(R Z3228 u110 110)⟩,⟨⟨Z702,(R (R Z5368 u22 22) u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6466,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7261 u46 46) u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R (R Z5398 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6527,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2733 113),Z7352,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1006 84),(R (R Z5781 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u38 Z2032 38),(R (R Z6698 u46 46) u110 110),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2932 49),Z7676,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1318 90),Z6075,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2224 108),Z6891,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),(R (R Z7850 u46 46) u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5138 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u84 Z1440 84),(R (R Z6279 u46 46) u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2531 113),Z7118,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z759 15),(R (R Z5416 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6563,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7434,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3765,Z275,Z275⟩,⟨Z1063,Z5915,Z1063,Z1063⟩,⟨(R (R Z2078 u100 100) u102 102),Z6729,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),(R (R Z7728 u46 46) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z4855,Z459,Z459⟩,⟨(R u90 Z1334 90),Z6111,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6974,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z618,(R (R Z5321 u22 22) u86 86),Z618,Z618⟩,⟨Z1494,Z6326,Z1494,Z1494⟩,⟨(R u113 Z2570 113),(R (R Z7169 u46 46) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R (R Z5666 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1923 u97 97),Z6598,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2847 127),(R (R Z7593 u46 46) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1167,Z5982,Z1167,Z1167⟩,⟨Z2113,Z6790,Z2113,Z2113⟩,⟨(R u90 Z3009 90),(R (R Z7763 u46 46) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z500,(R (R Z4945 u22 22) u86 86),Z500,Z500⟩,⟨Z1381,(R (R Z6156 u46 46) u110 110),Z1381,Z1381⟩,⟨(R Z2344 u110 110),Z7006,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u79 Z660 79),(R (R Z5352 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R (R Z6435 u46 46) u110 110),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2623 113),Z7238,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3649,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5762 u36 36) u100 100),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2002,Z6650,Z2002,Z2002⟩,⟨Z2888,Z7644,Z2888,Z2888⟩⟩,⟨⟨(R u24 Z372 24),Z3875,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6019,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u108 Z2164 108),(R (R Z6844 u46 46) u110 110),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3062 127),Z7800,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5018 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1424 90),(R (R Z6218 u46 46) u110 110),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2478 u46 46),Z7040,(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u63 Z3237 63)⟩,⟨⟨Z709,(R (R Z5372 u22 22) u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6479 u46 46) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2682 84),Z7271,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z746 79),(R (R Z5402 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,Z6536,Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z7363,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1016 84),(R (R Z5785 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2039,Z6703,Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z7685,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4787 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1322 90),(R (R Z6086 u46 46) u110 110),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2271 108),Z6905,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3110⟩,⟨⟨(R u108 Z600 108),(R (R Z5151 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1456,Z6288,Z1456,Z1456⟩,⟨(R u49 Z2542 49),(R (R Z7133 u46 46) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z5462,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),Z6571,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,Z7452,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3793,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5939 u46 46) u110 110),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6737,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2994,Z7732,Z2994,Z2994⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4863 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1338 90),Z6123,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2312,Z6980,Z2312,Z2312⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5326 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z6339,Z1499,Z1499⟩,⟨(R u113 Z2574 113),Z7186,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z810,Z5693,Z810,Z810⟩,⟨(R u38 Z1930 38),(R (R Z6616 u46 46) u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,Z7615,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5994,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,Z6819,Z2122,Z2122⟩,⟨(R u63 Z3023 63),Z7767,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4949 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1390,Z6163,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7014,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3212⟩,⟨⟨Z677,(R (R Z5359 u22 22) u86 86),Z677,Z677⟩,⟨(R u90 Z1539 90),Z6443,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),Z7245,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3670,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z949 84),(R (R Z5768 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2009,Z6662,Z2009,Z2009⟩,⟨Z2899,Z7653,Z2899,Z2899⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨(R u90 Z1264 90),Z6030,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2176 108),Z6856,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3073,(R (R Z7813 u46 46) u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5076 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1428 84),Z6223,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u110 110),Z7055,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z719 u110 110),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1653 u88 88),Z6486,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u84 Z2691 84),Z7277,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),(R (R Z5390 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z6503,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z7290,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3686,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z960,(R (R Z5774 u36 36) u100 100),Z960,Z960⟩,⟨Z2022,Z6670,Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z7665,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1273,Z6050,Z1273,Z1273⟩,⟨Z2189,Z6866,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R (R Z7828 u46 46) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z565,(R (R Z5082 u22 22) u86 86),Z565,Z565⟩,⟨(R u90 Z1433 90),Z6232,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),Z7097,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z751 79),(R (R Z5408 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1791 u33 33),Z6548,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u38 Z2761 38),Z7381,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5855,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2050,Z6714,Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z7695,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4793 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1327 90),Z6094,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2280 108),Z6914,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u108 Z606 108),Z5178,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1479,Z6311,Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z7150,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u15 Z768 15),(R (R Z5610 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R (R Z6587 u46 46) u110 110),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z7471,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1129,Z5959,Z1129,Z1129⟩,⟨(R Z2104 u33 33),Z6746,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3002,(R (R Z7744 u46 46) u110 110),Z3002,Z3002⟩⟩,⟨⟨Z489,Z4917,Z489,Z489⟩,⟨Z1363,Z6138,Z1363,Z1363⟩,⟨Z2321,Z6992,Z2321,Z2321⟩,Z3177⟩,⟨⟨(R u79 Z646 79),(R (R Z5345 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6410,Z1516,Z1516⟩,⟨Z2594,Z7228,Z2594,Z2594⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5714 u36 36) u100 100),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u38 Z1940 38),Z6630,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u24 Z2874 24),Z7633,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z349,Z3861,Z349,Z349⟩,⟨(R u24 Z1192 24),Z6007,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2134 u97 97),Z6831,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3045 127),(R (R Z7778 u46 46) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4986,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1401,Z6196,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7023 u46 46) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3225⟩,⟨⟨(R Z694 u46 46),(R (R Z5365 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6458,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z7254,Z2652,Z2652⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),(R (R Z5394 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z6520 u46 46) u110 110),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2727 113),Z7336,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3699,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1000 84),(R (R Z5778 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2028,(R (R Z6694 u46 46) u110 110),Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z7671,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4741 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1315 90),Z6066,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2218 108),(R (R Z6880 u46 46) u110 110),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3099,Z7832,Z3099,Z3099⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5086 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u84 Z1437 84),Z6267,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2526 113),Z7111,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z755 79),(R (R Z5413 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1811,Z6558,Z1811,Z1811⟩,⟨Z2790,Z7427,Z2790,Z2790⟩⟩,⟨⟨(R u38 Z256 38),Z3762,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5883,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2066,Z6721,Z2066,Z2066⟩,⟨Z2976,Z7715,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4797 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1331 90),Z6103,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6929,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u108 Z610 108),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1491,Z6319,Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R (R Z7159 u46 46) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z788 79),Z5629,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6594,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7488,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3823,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1135 24),Z5970,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2109 u33 33),Z6777,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u90 Z3006 90),Z7751,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z496,(R (R Z4941 u22 22) u86 86),Z496,Z496⟩,⟨Z1371,Z6146,Z1371,Z1371⟩,⟨Z2341,Z6998,Z2341,Z2341⟩,Z3188⟩,⟨⟨(R u79 Z657 79),(R (R Z5349 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6422,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z7235,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3324⟩⟩,⟨⟨⟨Z146,Z3642,Z146,Z146⟩,⟨Z917,Z5747,Z917,Z917⟩,⟨Z1978,(R (R Z6640 u46 46) u110 110),Z1978,Z1978⟩,⟨(R u24 Z2879 24),(R (R Z7639 u46 46) u110 110),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R (R Z6015 u46 46) u110 110),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2145,Z6838,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z7793 u46 46) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5015 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1421 90),Z6207,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2475 u44 44) u46 46),Z7034,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,(R Z3229 u110 110)⟩,⟨⟨Z703,(R (R Z5369 u22 22) u86 86),Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6470,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7268 u46 46) u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R (R Z5399 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6530,Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z7354,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1010 84),(R (R Z5782 u36 36) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u38 Z2033 38),(R (R Z6699 u46 46) u110 110),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2940 113),(R (R Z7682 u46 46) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4758 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1319 90),Z6078,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2225 108),Z6893,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3107 108),(R (R Z7851 u46 46) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z593,Z5144,Z593,Z593⟩,⟨Z1447,(R (R Z6280 u46 46) u110 110),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z7124 u46 46) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R (R Z5417 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6564,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7443,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨Z1064,Z5919,Z1064,Z1064⟩,⟨(R (R Z2079 u100 100) u102 102),Z6731,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),(R (R Z7729 u46 46) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,(R (R Z4860 u36 36) u100 100),Z472,Z472⟩,⟨(R u90 Z1335 90),Z6118,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6975,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z619 15),(R (R Z5323 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1495,(R (R Z6334 u46 46) u110 110),Z1495,Z1495⟩,⟨(R u113 Z2571 113),Z7170,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z113,Z3613,Z113,Z113⟩,⟨(R u79 Z792 79),(R (R Z5667 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1925 38),Z6603,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),(R (R Z7601 u46 46) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1168,Z5986,Z1168,Z1168⟩,⟨Z2115,Z6791,Z2115,Z2115⟩,⟨(R u90 Z3010 90),(R (R Z7764 u46 46) u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4946 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1382,Z6158,Z1382,Z1382⟩,⟨(R Z2345 u110 110),Z7009,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3201 u46 46)⟩,⟨⟨Z669,(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),Z669,Z669⟩,⟨(R u90 Z1533 90),(R (R Z6436 u46 46) u110 110),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2624 113),Z7240,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3651,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5763 u36 36) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2004,(R (R Z6658 u46 46) u110 110),Z2004,Z2004⟩,⟨Z2891,Z7645,Z2891,Z2891⟩⟩,⟨⟨Z375,Z3876,Z375,Z375⟩,⟨(R (R Z1259 u17 17) u26 26),Z6022,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2165 108),Z6845,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3063 127),Z7801,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5042,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1425 84),(R (R Z6219 u46 46) u110 110),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2479 u44 44),(R (R Z7049 u46 46) u110 110),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3239 63)⟩,⟨⟨Z711,(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),Z711,Z711⟩,⟨Z1606,(R (R Z6480 u46 46) u110 110),Z1606,Z1606⟩,⟨Z2684,(R (R Z7274 u46 46) u110 110),Z2684,Z2684⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z747 79),(R (R Z5404 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6538,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),Z7374,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5787 u36 36) u100 100),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2040,Z6706,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z7687,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4788 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1323 90),(R (R Z6087 u46 46) u110 110),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2272 108),Z6906,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u108 Z601 108),(R (R Z5152 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1466,Z6292,Z1466,Z1466⟩,⟨(R u49 Z2543 49),Z7135,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z764 15),(R (R Z5466 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1874 38),Z6575,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2808 63),Z7458,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3794,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5954,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨(R u90 Z2995 90),(R (R Z7737 u46 46) u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4864 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1339 90),Z6126,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2313,Z6982,Z2313,Z2313⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5340 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R (R Z7198 u46 46) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z864,(R (R Z5710 u36 36) u100 100),Z864,Z864⟩,⟨(R u38 Z1931 38),Z6619,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2859,(R (R Z7619 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5995,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,Z6821,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z7768,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4950 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1392,Z6164,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3214⟩,⟨⟨Z682,(R (R Z5360 u22 22) u86 86),Z682,Z682⟩,⟨Z1542,Z6444,Z1542,Z1542⟩,⟨(R u113 Z2635 113),Z7246,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3378⟩⟩,⟨⟨⟨Z178,Z3677,Z178,Z178⟩,⟨(R u84 Z950 84),(R (R Z5769 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2010,Z6663,Z2010,Z2010⟩,⟨Z2902,(R (R Z7656 u46 46) u110 110),Z2902,Z2902⟩⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨(R u90 Z1265 90),Z6031,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2177 108),(R (R Z6859 u46 46) u110 110),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3082,(R (R Z7814 u46 46) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5077 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),Z6226,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z7057,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z720 u110 110),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1654 u88 88),Z6487,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2694 u100 100),(R (R Z7279 u46 46) u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32875 ok32875)
