import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s15419 : Store4 := (node (node (node (node (node (lf 90117) (lf 1646665) (lf 16980598971) (lf 1826908)) (node (lf 112710479093899) (lf 133605092909203) (lf 3211559) (lf 972854491231846412)) (node (lf 12550627467) (lf 53332622934104) (lf 9298140877041540218896) (lf 129753781469226)) (node (lf 1974447) (lf 13429788191944845590604) (lf 123159932829786) (lf 1974447))) (node (node (lf 4630585349) (lf 12175328519692063703115) (lf 141304224719085) (lf 1062926485121237000)) (node (lf 9731956871) (lf 118211661586583) (lf 3162439) (lf 8707836057283482812428)) (node (lf 846764701413228692) (lf 1925351) (lf 8043699236229295472668) (lf 13154091076)) (node (lf 1126004373065261210) (lf 7584211047) (lf 123159127523406) (lf 1126004373065261210))) (node (node (lf 13355901063) (lf 59928551710789) (lf 2023663) (lf 93464662720520)) (node (lf 172051) (lf 14564376776) (lf 3342685) (lf 81370840530964)) (node (lf 1564823) (lf 15906676933) (lf 109962840309806) (lf 134153975529546)) (node (lf 1459221259950293061) (lf 7584202860) (lf 12818546696) (lf 1459221259950293061))) (node (node (lf 13624254603) (lf 129756131049612) (lf 3211529) (lf 753672)) (node (lf 14429642899) (lf 68725718605853) (lf 3178869) (lf 753700)) (node (lf 1342130966965370923) (lf 16040960235) (lf 138551887888456) (lf 16375513192)) (node (lf 12027736546106405347334) (lf 1675407238955417700) (lf 11409285162) (lf 12027736546106405347334)))) (node (node (node (lf 1161938600137375748) (lf 57729259986953) (lf 16846250171) (lf 15839518828)) (node (lf 702640716170477700) (lf 133055538421906) (lf 3162419) (lf 107761535320076)) (node (lf 33537050976269) (lf 140752589668568) (lf 113260167282716) (lf 108864268189756)) (node (lf 1548437) (lf 139104127639757) (lf 9298167921729048674362) (lf 1548437))) (node (node (lf 2483200005) (lf 12175328519692063694858) (lf 1153060609606975676) (lf 909808493555515400)) (node (lf 11745222791) (lf 9076798002144061472918) (lf 3162443) (lf 103364025614356)) (node (lf 778255) (lf 1876069) (lf 7896134290838605381660) (lf 1098986069003403332)) (node (lf 4094124061) (lf 16175194347) (lf 123159664394326) (lf 4094124061))) (node (node (lf 4899020807) (lf 59928551710733) (lf 17249050865) (lf 891820483057057800)) (node (lf 10134659219) (lf 67626072694811) (lf 3260771) (lf 12616957988)) (node (lf 15100813469) (lf 843847) (lf 138550143057966) (lf 14093615186)) (node (lf 125907840344261) (lf 140753663541484) (lf 12818939916) (lf 125907840344261))) (node (node (lf 13624500363) (lf 495447641359433742) (lf 3293453) (lf 118753430536200)) (node (lf 720916) (lf 68725718491165) (lf 3252619) (lf 118753430536228)) (node (lf 102266259726474) (lf 16040943787) (lf 119860458373196) (lf 1062968266563846232)) (node (lf 127007486189767) (lf 16577880279) (lf 13154115652) (lf 127007486189767)))) (node (node (node (lf 1138823) (lf 57730333745161) (lf 68727732084829) (lf 666609712007053320)) (node (lf 918820095555379332) (lf 51682952798278) (lf 3244349) (lf 118756651761676)) (node (lf 414364153013288972) (lf 876645) (lf 131951865233436) (lf 12617220156)) (node (lf 16376103060) (lf 139104127590605) (lf 138551887888456) (lf 16376103060))) (node (node (lf 13221601413) (lf 120410282221707) (lf 8188182622) (lf 1062930883167813640)) (node (lf 1187857) (lf 5973401673) (lf 3162451) (lf 909808495569223700)) (node (lf 1319055) (lf 7047258149) (lf 119857237147676) (lf 13288407110)) (node (lf 12685107357) (lf 16040943791) (lf 138553498501216) (lf 12685107357))) (node (node (lf 1812045835) (lf 59929625468941) (lf 3162371) (lf 108857825738760)) (node (lf 14161240211) (lf 999919527894007962) (lf 3211625) (lf 107759119400996)) (node (lf 19596607525) (lf 7584161895) (lf 123157785346106) (lf 14496268376)) (node (lf 125358017413317) (lf 1007731) (lf 105013292859412) (lf 125358017413317))) (node (node (lf 42333143965709) (lf 1071978770998018190) (lf 3326229) (lf 134148203970568)) (node (lf 3959644171) (lf 794719) (lf 1179664) (lf 134148204068900)) (node (lf 1053944579064422538) (lf 9224444023324234301610) (lf 123159127523406) (lf 1053944579064422538)) (node (lf 127007083520135) (lf 950360) (lf 13288333382) (lf 127007083520135)))) (node (node (node (lf 1089541) (lf 14497161414) (lf 68726792364093) (lf 9395339272)) (node (lf 5301739535) (lf 135804250415303) (lf 3227973) (lf 134149814779916)) (node (lf 103914654638221) (lf 1594336947366314084) (lf 8043681221830785957916) (lf 108864805060676)) (node (lf 103916399583387) (lf 1135037413930598604) (lf 123158993305676) (lf 103916399583387))) (node (node (lf 73735) (lf 1053962173263995018) (lf 2105535) (lf 294920)) (node (lf 9731956877) (lf 729161) (lf 3342675) (lf 9932963860)) (node (lf 1269903) (lf 7852564549) (lf 8265105201110486532124) (lf 118760812511306)) (node (lf 138551150198940) (lf 8855513644349823500462) (lf 105013292728328) (lf 138551150198940))) (node (node (lf 5033517067) (lf 130305886871693) (lf 3293443) (lf 111057654333448)) (node (lf 1243008891726479364) (lf 68725987057755) (lf 3195245) (lf 13556596772)) (node (lf 385031) (lf 1925227) (lf 113263120072776) (lf 852060)) (node (lf 125358017388676) (lf 16443662547) (lf 105013293318164) (lf 125358017388676))) (node (node (lf 9887797112474035109892) (lf 1522279351986053138) (lf 3260709) (lf 81373255860236)) (node (lf 12550643867) (lf 1843423) (lf 8043699229632225706000) (lf 9002920928561263624234)) (node (lf 11745452175) (lf 110016824881924623630630988) (lf 1785946) (lf 11745452175)) (node (lf 963883583378350214) (lf 8255135803) (lf 14497079384) (lf 963883583378350214))))) (node (node (node (node (lf 90119) (lf 57729259987013) (lf 16846315739) (lf 1564776)) (node (lf 86321394720901) (lf 133055538446547) (lf 3309863) (lf 1062926485121433612)) (node (lf 14698111115) (lf 6510329948) (lf 9298167898639304491024) (lf 134151828045866)) (node (lf 1974417) (lf 13429788193594314358860) (lf 138553095848026) (lf 1974417))) (node (node (lf 1409392645) (lf 12175256455500821782538) (lf 141304224653501) (lf 1098955282677071880)) (node (lf 13892722831) (lf 9076798002144061571270) (lf 3227975) (lf 9002983962463372509196)) (node (lf 846764701413228684) (lf 1990887) (lf 8265060165114212745244) (lf 13154189380)) (node (lf 9224227824150619963546) (lf 7584211023) (lf 9298140911126400680014) (lf 9224227824150619963546))) (node (node (lf 108861718642823) (lf 42336231399437) (lf 2023615) (lf 1062942977795899400)) (node (lf 5570207763) (lf 15034163400) (lf 3318163) (lf 1062930883168501780)) (node (lf 1564815) (lf 16443547845) (lf 1425454) (lf 972888576361168970)) (node (lf 11953940561512800755716) (lf 7584202856) (lf 12818645000) (lf 11953940561512800755716))) (node (node (lf 11476787339) (lf 129756131000460) (lf 3260681) (lf 851976)) (node (lf 14429642887) (lf 68725987057741) (lf 3277173) (lf 852004)) (node (lf 1342130966965346314) (lf 16846266603) (lf 113263388508236) (lf 134156257230956)) (node (lf 12027736550504451858438) (lf 16980549875) (lf 12819333180) (lf 12027736550504451858438)))) (node (node (node (lf 1106053) (lf 57730333745221) (lf 16846119099) (lf 16376127604)) (node (lf 918813498284261508) (lf 1761367) (lf 3227955) (lf 108861046964236)) (node (lf 51129237020685) (lf 123709958062240) (lf 1277980) (lf 111063291478076)) (node (lf 2007229) (lf 139104396091621) (lf 112163608428616) (lf 2007229))) (node (node (lf 4630683653) (lf 120410416455883) (lf 1153060609606910140) (lf 9932275720)) (node (lf 13892706439) (lf 9076798001593970114710) (lf 3244363) (lf 107762072190996)) (node (lf 6308446222) (lf 7315726437) (lf 8043708243428550230044) (lf 111063962566726)) (node (lf 8389107771) (lf 16175194343) (lf 138552827412566) (lf 8389107771))) (node (node (lf 4899086345) (lf 59929625468997) (lf 17249050849) (lf 13153894408)) (node (lf 10403094675) (lf 4501428942933745811482) (lf 3309923) (lf 972880879511109668)) (node (lf 15100813457) (lf 16040911047) (lf 109963645616186) (lf 14093713490)) (node (lf 112713432342661) (lf 8255348851) (lf 9396019212) (lf 112713432342661))) (node (node (lf 7453250302387237781643) (lf 1071978770998051014) (lf 3326221) (lf 1062968266563715080)) (node (lf 720904) (lf 12839492374438441861196) (lf 3187075) (lf 118754235842596)) (node (lf 128655344124075) (lf 16846250187) (lf 123158993305676) (lf 1099008059235991656)) (node (lf 113812943986823) (lf 16577781975) (lf 14966882372) (lf 113812943986823)))) (node (node (node (lf 1204359) (lf 119310502125765) (lf 68727329366109) (lf 76968229961736)) (node (lf 1171471) (lf 119311441748167) (lf 3350935) (lf 9395994636)) (node (lf 86322065875085) (lf 876647) (lf 138548935098396) (lf 12617318460)) (node (lf 1531963) (lf 1135039063399416036) (lf 8265105225299742343240) (lf 1531963))) (node (node (lf 13221666949) (lf 1053962173398221003) (lf 2105595) (lf 1098959680723648520)) (node (lf 9346855575561) (lf 729175) (lf 3227987) (lf 115458653700116)) (node (lf 1564833) (lf 7852630117) (lf 123155772080156) (lf 129755660517446)) (node (lf 16980091067) (lf 16040911055) (lf 9298167939321234718810) (lf 16980091067))) (node (node (lf 2885787659) (lf 414373501882368012) (lf 3187075) (lf 108858631045128)) (node (lf 945840594210685075) (lf 1126021967331868826) (lf 3228009) (lf 1098986069003108388)) (node (lf 160535408844804) (lf 62129454243913) (lf 131953878499386) (lf 14496366680)) (node (lf 112163609419908) (lf 942163) (lf 860290892853379092) (lf 112163609419908))) (node (node (lf 81000833945388945089052676) (lf 8781650092016033906830) (lf 3178789) (lf 129749620686856)) (node (lf 6107389979) (lf 778331) (lf 123154966773776) (lf 1099008059235991588)) (node (lf 1433647) (lf 1941613) (lf 131955220676686) (lf 1433647)) (node (lf 127008023109831) (lf 852056) (lf 13556768842) (lf 127008023109831)))) (node (node (node (lf 872488965) (lf 14497161412) (lf 563017030879117372) (lf 972854491231649800)) (node (lf 3154239499) (lf 119311441649815) (lf 3260741) (lf 7969939272735994298380)) (node (lf 103914386137229) (lf 1892581) (lf 8265042150715703230492) (lf 111063828348996)) (node (lf 138001394393259) (lf 1135039063399366860) (lf 8265123241897275113548) (lf 138001394393259))) (node (node (lf 4764803079) (lf 1053962173398212746) (lf 2056439) (lf 118753161674760)) (node (lf 10805715085) (lf 123709622509769) (lf 3178845) (lf 129752305074196)) (node (lf 1564827) (lf 7852564517) (lf 8265123215508996046876) (lf 13556744266)) (node (lf 1564859) (lf 1974385) (lf 105014769303560) (lf 1564859))) (node (node (lf 9597722763) (lf 130305886822541) (lf 3318163) (lf 1062960569982205960)) (node (lf 10537312403) (lf 53332555816989) (lf 3244397) (lf 972888576092618788)) (node (lf 843823) (lf 7315742795) (lf 1638472) (lf 15838576732)) (node (lf 1630279) (lf 16577880275) (lf 1564708) (lf 1630279))) (node (node (lf 9887797112474236461060) (lf 1522279352254488594) (lf 3309861) (lf 846753699786424332)) (node (lf 14698127515) (lf 1827035) (lf 8265060158517142978576) (lf 118758665027626)) (node (lf 16040452267) (lf 13429788193594314408036) (lf 1835104) (lf 16040452267)) (node (lf 1035941177416278150) (lf 16980599027) (lf 14496292952) (lf 1035941177416278150))))) (node (node (node (node (lf 155655) (lf 40136939708425) (lf 16846315707) (lf 852063)) (node (lf 112710479126669) (lf 119861130453138) (lf 3162411) (lf 103363488743436)) (node (lf 14698373275) (lf 6510329944) (lf 109961632350236) (lf 107764756545596)) (node (lf 16107552912) (lf 139104396091627) (lf 131956428636256) (lf 16107552912))) (node (node (lf 2483134469) (lf 12175328513094859710474) (lf 139104664527037) (lf 81366276538376)) (node (lf 11745222795) (lf 8191327264458147414166) (lf 3293511) (lf 9932406804)) (node (lf 846763051944411276) (lf 1990891) (lf 9298077833243826683932) (lf 129755526299716)) (node (lf 1126004372998013082) (lf 7584210991) (lf 9298167932724164952142) (lf 1126004372998013082))) (node (node (lf 1140924423) (lf 59929625469003) (lf 1958079) (lf 882808885621522440)) (node (lf 5570256915) (lf 1794139) (lf 3162467) (lf 11408850980)) (node (lf 8191210140627507527822) (lf 7047274567) (lf 123156980039726) (lf 972888577166475338)) (node (lf 1459221259681832964) (lf 16175194349) (lf 860268902083624972) (lf 1459221259681832964))) (node (node (lf 13624270987) (lf 1695823) (lf 3293449) (lf 15838576648)) (node (lf 117657878806662) (lf 53332555702301) (lf 3309941) (lf 15838576676)) (node (lf 102816082649227) (lf 15906726091) (lf 1671244) (lf 118754235875416)) (node (lf 12027736550504854511622) (lf 16980549861) (lf 12617244732) (lf 12027736550504854511622)))) (node (node (node (lf 1138821) (lf 48933166948361) (lf 2072701) (lf 16375513183)) (node (lf 918820095555379338) (lf 48934106587207) (lf 3309875) (lf 111060070252556)) (node (lf 51131384569877) (lf 140752589668512) (lf 119857237147676) (lf 115461338054716)) (node (lf 2007189) (lf 132507057823949) (lf 117661166649416) (lf 2007189))) (node (node (lf 4630814725) (lf 113813212455051) (lf 1139548161054703804) (lf 81370034634760)) (node (lf 13892968591) (lf 1777753) (lf 3260747) (lf 108861583835156)) (node (lf 1319067) (lf 7852597349) (lf 8265069172313467502620) (lf 118760544075846)) (node (lf 8389107741) (lf 16175194319) (lf 123159932829786) (lf 8389107741))) (node (node (lf 9740205138888510980100) (lf 51132458639373) (lf 17248952545) (lf 972885277557686280)) (node (lf 14161191059) (lf 138003407855819) (lf 3342691) (lf 13153894436)) (node (lf 123156108116112) (lf 16577781959) (lf 112162668904506) (lf 129756465823826)) (node (lf 125907571875973) (lf 7852679251) (lf 14966423564) (lf 125907571875973))) (node (node (lf 1155085) (lf 999912930287337614) (lf 3277077) (lf 6980075528)) (node (lf 3959660571) (lf 12839366271999406604316) (lf 3219847) (lf 1062968266563715108)) (node (lf 128654538793098) (lf 16846250155) (lf 131955086458956) (lf 128654538793098)) (node (lf 127008023060679) (lf 135805928259798) (lf 1062972120760156228) (lf 127008023060679)))) (node (node (node (lf 1204363) (lf 118760746303684) (lf 68727329366077) (lf 882782497342062600)) (node (lf 1140973579) (lf 135804250415315) (lf 3178821) (lf 9396092940)) (node (lf 103914386186381) (lf 942183) (lf 8264979100320919928860) (lf 129754989428796)) (node (lf 4094124075) (lf 1080994218402152652) (lf 9298086866831360507980) (lf 4094124075))) (node (node (lf 107762072780933) (lf 981897982156300426) (lf 2105591) (lf 103358119837704)) (node (lf 1140965388) (lf 6510288969) (lf 3277139) (lf 118757188632596)) (node (lf 1826977) (lf 7315693637) (lf 138548935098396) (lf 8707836089169320017990)) (node (lf 139100906021021) (lf 16040911023) (lf 105014769737770) (lf 139100906021021))) (node (node (lf 5033271307) (lf 130305886871749) (lf 3219847) (lf 1062958370958917640)) (node (lf 1220629) (lf 1126021967331803290) (lf 3309929) (lf 13288128548)) (node (lf 160535408844804) (lf 7584161865) (lf 138550948364346) (lf 129756868477016)) (node (lf 1026932878649892996) (lf 16577896691) (lf 12819005460) (lf 1026932878649892996))) (node (node (lf 9887797105876965343236) (lf 1728595) (lf 3195173) (lf 134148204068872)) (node (lf 10537361555) (lf 778327) (lf 138548129792016) (lf 107763548586026)) (node (lf 7449468971) (lf 68727060930667) (lf 138552290541646) (lf 7449468971)) (node (lf 118211393151111) (lf 2056315) (lf 14966931530) (lf 118211393151111)))) (node (node (node (lf 1409359877) (lf 1663051) (lf 139105067245805) (lf 76971988058120)) (node (lf 5301985295) (lf 135804250415255) (lf 3293509) (lf 972854491500707852)) (node (lf 6936696433977169445004) (lf 1925349) (lf 112160655638556) (lf 115461874925636)) (node (lf 855787295844155546) (lf 1957999) (lf 9298140910026889052236) (lf 855787295844155546))) (node (node (lf 581639) (lf 1679437) (lf 2056431) (lf 6979616776)) (node (lf 87970662170764) (lf 123159866687688) (lf 3244381) (lf 134150351650836)) (node (lf 1826971) (lf 6778560549) (lf 9298140883638609985564) (lf 13556842570)) (node (lf 1564847) (lf 62129856946281) (lf 1564680) (lf 1564847))) (node (node (lf 10403029131) (lf 129756131049668) (lf 3326211) (lf 14093533192)) (node (lf 10537312389) (lf 68725718605901) (lf 3342701) (lf 14093533220)) (node (lf 161635054764038) (lf 7315742763) (lf 123158724870216) (lf 16375513180)) (node (lf 12027736550504854519879) (lf 16846315731) (lf 778276) (lf 12027736550504854519879))) (node (node (lf 86321394720907) (lf 12470512453668972421138) (lf 3326245) (lf 882782497342259212)) (node (lf 12550627475) (lf 1827031) (lf 9298077826646756917264) (lf 11409260586)) (node (lf 1071961176664260750) (lf 13429734148749317144652) (lf 1966192) (lf 1071961176664260750)) (node (lf 1035945575462789254) (lf 16980599019) (lf 1564764) (lf 1035945575462789254))))) (node (node (node (node (lf 155659) (lf 48933166964745) (lf 16846250203) (lf 15838576735)) (node (lf 112710479093893) (lf 133055269986450) (lf 3244331) (lf 846753702739410956)) (node (lf 1286173) (lf 141302345441441) (lf 112160655638556) (lf 7969876248729490063420)) (node (lf 168232929935378) (lf 132507057873101) (lf 138553498501216) (lf 168232929935378))) (node (node (lf 4630618117) (lf 12175328519691929477130) (lf 1153060609606975724) (lf 882786895388639240)) (node (lf 13892706443) (lf 9076798002144061571222) (lf 3342663) (lf 93468420816916)) (node (lf 846764701413179532) (lf 133056612319460) (lf 113260167282716) (lf 134153572876356)) (node (lf 1548349) (lf 7449731119) (lf 119861129461846) (lf 1548349))) (node (node (lf 40133315338247) (lf 51132458688525) (lf 9445859000902036996286) (lf 12616957960)) (node (lf 679955) (lf 51133398278219) (lf 3228003) (lf 882808885621522468)) (node (lf 10805813393) (lf 860263) (lf 131953073193006) (lf 118761349382226)) (node (lf 1459221259950268420) (lf 17248952557) (lf 1004410478438940684) (lf 1459221259950268420))) (node (node (lf 11476885643) (lf 495447641359466510) (lf 3244301) (lf 16375513096)) (node (lf 5972860937) (lf 68725987057693) (lf 3342709) (lf 16375513124)) (node (lf 129205167022219) (lf 15906726059) (lf 117661435084876) (lf 1062968266563747928)) (node (lf 118211393167559) (lf 138554908754148) (lf 13154902084) (lf 118211393167559)))) (node (node (node (lf 1204357) (lf 57729259970569) (lf 68727732084845) (lf 134153237332072)) (node (lf 918820095354028164) (lf 51682952798290) (lf 3326259) (lf 115458116829196)) (node (lf 51131384569869) (lf 1153045214564909216) (lf 123155772080156) (lf 118759872987196)) (node (lf 16443220117) (lf 139104396091597) (lf 123158724870216) (lf 16443220117))) (node (node (lf 10000375941) (lf 129207314784459) (lf 1153060609204256956) (lf 81370839941128)) (node (lf 7600842263877932630150) (lf 6510288983) (lf 3342667) (lf 111060607123476)) (node (lf 1319063) (lf 7047258181) (lf 117658213859356) (lf 13288308806)) (node (lf 1423205656064114716) (lf 16040943823) (lf 131956428636256) (lf 1423205656064114716))) (node (node (lf 1138699) (lf 59928551661581) (lf 141304157569248) (lf 13288128520)) (node (lf 14161207443) (lf 1126021967331868874) (lf 3178857) (lf 972885277557686308)) (node (lf 19596091396) (lf 135255904018630) (lf 113262180548666) (lf 134154512400466)) (node (lf 125907840311429) (lf 958579) (lf 1062972117002059788) (lf 125907840311429))) (node (node (lf 42333143932939) (lf 1071978770998050958) (lf 3293461) (lf 129749620588552)) (node (lf 6107144219) (lf 12839492372788972978204) (lf 109960827043856) (lf 129749620686884)) (node (lf 128655344099466) (lf 15772246187) (lf 1687630) (lf 128655344099466)) (node (lf 118210990497927) (lf 7852597337) (lf 13289119814) (lf 118210990497927)))) (node (node (node (lf 80273610948740) (lf 13490503876) (lf 68727329235005) (lf 909804095508938760)) (node (lf 3154255887) (lf 119311441748119) (lf 3195205) (lf 129751768203276)) (node (lf 88521223348365) (lf 942187) (lf 7600959364060951412764) (lf 134153036005436)) (node (lf 549472143847800858) (lf 1135039063399416012) (lf 119860458373196) (lf 549472143847800858))) (node (node (lf 1006706695) (lf 1053955576194228362) (lf 2105583) (lf 107756703219720)) (node (lf 1140965384) (lf 794713) (lf 3293523) (lf 9932865556)) (node (lf 1269911) (lf 7315693605) (lf 8043744272225569259548) (lf 115462277578826)) (node (lf 16980091037) (lf 16040714415) (lf 105012755791880) (lf 16980091037))) (node (node (lf 2885804043) (lf 112713566560397) (lf 3285391) (lf 13556596744)) (node (lf 1946329107) (lf 53332555817037) (lf 3178861) (lf 972886377069330468)) (node (lf 160535408844804) (lf 13282160193960349040712) (lf 112163608428616) (lf 134154915053656)) (node (lf 125357748953220) (lf 16846332147) (lf 9932890132) (lf 125357748953220))) (node (node (lf 9887797112474236461066) (lf 1522279352254513235) (lf 3227941) (lf 666609713080860684)) (node (lf 10537361547) (lf 778319) (lf 9298059812248247402512) (lf 111062083518506)) (node (lf 60476293988366) (lf 68727060930637) (lf 1753174) (lf 60476293988366)) (node (lf 1035945575865450695) (lf 8389615731) (lf 111063492952138) (lf 1035945575865450695)))) (node (node (node (lf 2483101701) (lf 50033081294923) (lf 139105067180221) (lf 76972793364488)) (node (lf 9731956875) (lf 135804116164807) (lf 3342661) (lf 972854492306014220)) (node (lf 720662262378037388) (lf 1990885) (lf 7896125283639350624284) (lf 118760409858116)) (node (lf 1126004373065261226) (lf 7584211051) (lf 9298167931624653324364) (lf 1126004373065261226))) (node (node (lf 13355835527) (lf 51132458688581) (lf 2056383) (lf 11408850952)) (node (lf 1204243) (lf 15034163414) (lf 3277149) (lf 972858890352525332)) (node (lf 1237135) (lf 16443613413) (lf 9298167905236374257692) (lf 129755928952906)) (node (lf 1613893) (lf 62129789829224) (lf 778248) (lf 1613893))) (node (node (lf 11476770955) (lf 112713499443340) (lf 3178761) (lf 14496235528)) (node (lf 85771907383428) (lf 51133398229021) (lf 3285391) (lf 14496235556)) (node (lf 58827831894059) (lf 7181262891) (lf 131954818023496) (lf 15838576744)) (node (lf 12027664488512367419398) (lf 2007157) (lf 12819185706) (lf 12027664488512367419398))) (node (node (lf 112709673787531) (lf 133605361377491) (lf 3162407) (lf 9395535884)) (node (lf 14698111123) (lf 1827023) (lf 8265123208911926280208) (lf 11409358890)) (node (lf 1433745) (lf 13429788193594314408012) (lf 2064508) (lf 1433745)) (node (lf 1035945575865442438) (lf 16980599003) (lf 778332) (lf 1035945575865442438))))))
set_option maxRecDepth 524288 in
private def p15419 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x224e22c847a91230d943da488f86820762446c33702a61e943c3488b88b6071a444c47d02a5221e1be84dd08fa0542442c055110711ec234807891030d140ee487f84b6076243ec3d907cd21ee01881d890f3136c1bd4467829e119c03a41d584b6075243bc1bb037a21aa43ac1bb037a205a439c82700f121c6029807890df0654436c35d0fb1119e233847690d7017c0b44869821603620f1c209068a00ec0f1446d88da054a433c3c910cb06f40c2486385261f82430c4c908f11f961ec87e490bf0acc147485d85020aaa42dc14702452166082840b05a5215e04f80a1002d2156225830c90a705241bf485182960dfa3e6c47d099516a61ef81908b270cf40e245838f9a161229ec2b30b51144e15985928a1b0ae42ae40d181a2160c16d851281a30b64173850c819f03440678144823b0b8c17282d70a7903e607c81b10239213e0dd80f9028908be07d822f05a921361db80ad04e1212e02f884986ce05b2423c0f909a9211602580ea90870db40b7484181f2048241fc22b086610dc41ec2d502721e0a22ec039068e117241dc02f011120e609c82d4906f115424b480d82da05a41b7880c906b060c1cb4833887a0f22418c14910310b2e16581c4905f026405a47bf81061efa416c0f501ee005a415c3d90fc120a621a843b0855209e23584dc904b112c200842a90470fa42234177874e05da410c45508e9207e20481a2903b11442398152903703b40d4811090331134186481786ce05aa40ac34303ad204e225880890230e941e0449f8062074a1fcc44b0ffd0b2e23e849e843f0fe410f82ca84d30274134480f880a03f40d2480d820a0b52405c34103a120260a4830c900f03ec16a4805827202f2401c3370ff620063d283808fff052c18647b3820a102c16a47b180c2023a3d6c3ff05a91ea612186cc8f4707fc10b47a180c601a43c1445d88b211723c5c3ad079102de04c80b689d7007c3d444e980461e2a271c3330f41137e19987a2899b1ecc3d8412787fa049a261c0290f19124e01587ac85970bcc165426785ee099a004c493001111f6249847c88d7124c235448f8926123a22cc4c308b111a62618468896f130c25b44c989be138a25fc4df097d12f627484bc895713a4255449189d21242233c4e908cd131627584c488a313ac22844b189d612c218cc4c90631131e2638318898b131418c44cb899a0c6222ec4cb0631002622e800888b31164004445188a200220abc33302ad1ff601981d8851f0bd4147429185ea0a42134c2f704d102a617d80a88fdb06ec3f6478985f61e22187c2f9061d13560dd84d48faf0d7c3eb47fb866e1e7a0bec1bd02f909ce17f8272859f0bec167426d85fe09b2135c2ff04d509c617f8270834b06ec0d2419f8376067a0cec1bb03390aae17e82aa85530bf415442a785fa0a9a151c2fd05450a9617e82a485a70bec16942d185f60b4216ac2fb05a90c2e17c830a86130be4184430d85f20c323fcc0330ef51fde01581c48feb05e43f9c06302d9139623784e48fe30e141c583268153040c3c440a58152029400b47ef87fe10a23f6c401033d0c16178830487530eac1d483268fd710d421d84268fd30bf41f581ed05510c0617883008fcf00bc1c141a1837606823f2c0cd05111f8e17d82fd05051f86066828689ab10040d041278892049a232c4d5098611920d1c1bb03451f7e07c81228fbb0dbc034816e8fb70ed41d883268fb3014c0b1430f889a0c3a2c9c2b90b251f5e02c81628fab0cd40e3449d89861272237c4c308dd1f4e24f8471892611c2137c2f9014609ba04bc3a5012e05da3e8c01f02a51f3e2428472891313ac24447cd8ad60ddc2c347cb814602f2230c461092d1f2601081c28f8f00fc05681fe8f8b1c7c12587508f87018411a47c181f603dc11a47bf85fa0e6c00b80f5028915a6099814301790fee1fe83fb064d024616d8568811b023400680908f7b018411b47b78f7a1c943db871a8f7b1ef412182410d2d1ef639f824f0d191eee33282410cad1ee61ff842a8f6f09241208688885f0bfc056842e8f6b018411c47b38f661c9412686968f67092c12886888f631a4c3ad824f0e410c0e17883028f5f06ec20481278752111a092c125025a049a3d6c0c101b1055619881548f570d2401e81e28f53054c276c04d08ea118627684608f4f0c443d2c4db08ed1e8e209825107011e8620983e08f3f00940ab479d86b60df23cdc10701b11e661ae837c8f2f126426dc4e909b5116e24e845b0f2b11ec0a9445788ae138c1f044a9895213ac24a4793895213ac2394791867200ac0e3478f818603623c6c33b02ad11b623c84df08d91e2e085825100f51e261ff82d28707017c044437f85f20c3a188c38306220dfa3c3c35b048a0e023c2c31306ad1dfe06580c9028911fe3bf847e885f0edc137442d885a10cc217478385fe09ba3c0c483094b130c25244a189d612a2229c45309411dfe27584ce8efb096c372448589d6121225ac457096913461a281e088ab1154268448189da12023bdc34303b1122e275847e890f122c2748486873703840718016872f0e6c18e83968ef30ffc07d82d28eef092c3304775825e04dc091477381ee03ec11c4771826204e4091476d80621db233bc76f0ee2006c00f86768ee31dbc31280250c211dbe00e80230052184a3b6c25703b1) (q (ReplayFast.packedGroup 6 0xe4a47dc361072913b600f84ed113d21fe1d9887e91f30d541f948f7805e037a1a8c35109890ac6158857691eb0e6c15448f3818611b2478c0710a090c3e15d830e91df1bfc10786f491db186434a820f0d11120e241815c91d70b9c18048e985aa0b3c07f828691cf18e4366820f0dc5071e01681c691cb1dfc07248e38afe0b8c2b248e183ce0ee246fc40f0861237600f889f041200ec27648bd917a11ca45cc6650ebe0824399445b805a116a43cc87908ed05761a4815c88b7116c45c48db804a09d445148d9804a09d400047938f26089a46bc1b1011d235608281a491a700e4230447f868e01bc23f835691a30c142d747ab856e16ba2c5c041053607f2252c00b0b15120e24184a50f551f261248266856b017408a808e80f70adc1824077856a0c12000c07b000201da230c021009a11843e448cf80be022a45fc3cf0182061a13ec27d038522ae06c800700f1221e19b888688b30f4c467427988b209e2308c3e91155134619e84d08973009c308421f804e12e2079c0f3043d22e619e88b88c2b00b430a485d87d221723bcc2fb0ef122e601681c28f6300c412b87b091570e6c00b81ef0551227607d82d2912f0524185427f880609fa445c137025e047a13fc0fb04fe0b4a38cc44508820bf407182a90c9300fc0a242038c92080c44582090e45080e101864a8c931c6410186488e33222c38c4895818211b2445c20f040a1cc2101c6630406193a259c2ff01460512177c23f058e056c17784bd096521fe1d78326907f08ac41f830d025a04c416a843d0f0520de02f816e900b10dc21e84268fc7030c45f446d805211b23e7c33f06ce1f3a3ecc82102a51f3e21283928f2b126426d83788ecf017c0b641dd847e07720eac341006207523a1c03103ad1bae195889c8db7005400680de8daf00e427546ad82fa0612350c34706ad1a0e1b3816e8cb30d9c1c9465386621e7a0adc2c702b518f60ca87d683c300f41a481e08c6700c41a0887e8a7b0adc29e462d88ae126a312c31b1155187612d87f88c2f0d043fe46118486071a2cbc06906de08ea2c5c0110111139617d82ff046a08cc006831d03b11346016888a897309340e344b789ca0f82248c42b0316109a247c09d02ed1236123810b0a3d11c61d183c288b30f643f14285819a0a121a9c2fb05fe0b161b28232851b06cc26a427d906e0d5a13cc0cf050d09de096880482bb00f40ae427588d21e52132c441079107761638596839b0d9c1cc417186ce0e52062c365046d01461b78238800b00c401983430682073c0e68004809301541248074808f03140288450800b0064006800b03ba011c02480050cf101be1a3803902b9001635d831d06520c6c35286bd02a611dc26d8473079a0014357835b049213141be83530b1500161e6815308e612c42298239046e0b14132827b04ee001414581fd04fa1ab2024c3290c6218943198611079a1fec23c84c907c2104c3164047863a0064006800b0092011c31c83cd018601bc0b8827b058a08e430b82c70c3905c645c84b880df19941e682750ff611e426483ef09c619a2023c3cd01860c74194828d00de054c239847b096211bc234827904f6039c3c7828b058a042c16082390ece011c3a1406f879a030c18e8329063605c423784b70f1e11c4104803b0b1601bc22c42a3868a082401d81e082e30f3437283ef01860a8c25a848d030e064c24183470072057418c817306ba05c4362447184f20a2c0fe86d4854709e413d828b058a07f411c82c10dda1b6c36b82490412162a146c3cd01ce0a34350868102a611e426484e30d390a361e680c305820a2c13c84b9096211c4247847d09c21e3c0c3815507c2206c209868280931a640248666808f0154124845100ea011c2c5404986521b9c06180190092054a13ec20909a1012613e80490ab509f644b856483bb0c7418d800d00161ae40ee8761079a09f43b486eb098611e426484e30ec909f63718275879a030c2618473096209ce13c828b0581081e1ae81530f9e1f620eec1dd03fa0a2c06180e704e507760ee80e70ca50776061828d03ba081c139c6750c7a0f3413c88950985077614682ad04ea162c2c680e70ce619d431e861f0492077423d84c283bb0a3415182a5088204fc0ee82370d62039c32c41dd896e1294132827303be077411c8005062a0b1413e41af82a606bc24884768c2b009400f8614919f031c0c388cd02a512062408474919b1224239446d88da03620adc0c702b5132e19e802d02a5056e1e9827a82b306ec0de815b02b2132c22883591197013c0b848c9800e061a463c365073115560d68554918b033406f48c3863a230619283e6917f0b1c13d48bd8916057245dc00f002a022a444c0110115139e44484e6914b0c7c452489184b2224245cc47d02a922de1ae84de8bab175443848b58f4a0df2459c37d11121372232c04d08ca0d5a3e8c3370fa1219e222843910cd22c61a28356915f11a443845d1805217442dc48ad87b20a1a446c419111917be10285ee91570c841cc48a986360c841ca48a786ca1ef2452c3250731228e029807491430dbc0348170913f007c0aa486190c2138a410c82106ad22761ae84c48ba3007c00e85d091370a1c00781d88bab17f408585d491330bdc04e812a8c1f0cec307489788e611ec228846f00de036244ac4b708f5) (ReplayFast.packedGroup 6 0xbe42bd80d505fa0abc2bb42d98afe0b642bc44f989fa0b6427c451d85ce149416c852086a70d4c2b242e785b60b9c2ce409181221472272c325063e0e521a9c3530bea08fc2f585c706a617d412386330b990d4e1a984e48b9f002c44445c789ca182412285f489cb0bec17f87c309ca173c2f682510b8d173e125824d0b9d26960dd82f9089610041a544e183a60744005831b03f508a61e38228871b0e1c1c6832687c30f3c199841506ba0f8427084850912058a4d1c3390496104c31687d487ff0ffc2134649808219224d0c82d023d20ce2198832933f02ac00b49358086005a485c05d12150d2e1a589348f031e040ae499d857e08624cdc339043d240619e89009333017c421427987b209e24cbc33506f1028e0518782932b204c15f47b988961ee24b9c44912e51a3612282510d190ec61d8817c8f2b09dc041882c8b5303a41f880d50b5106860d0819d06da1d9a157c2af01d11aa618987948d0b1a14388810b0d51264e19c81c4932310ec214484183622102077c1ad01dd121e1e980c7032a061c24387d6903b009402a881c8f9b0cdc1ad87cd02a5263e00f88b3866e22ca120c2410e7504de09b812f024126361d6826a931706040b640f581ea036c0904989867e0e52166c447059a2602298c2d705ca14c21b0c36106c6111a4c3c3d9051126161b681a0914f0964453407580aa01d2140c0a3013e08da070c1ed01c20a9c140832691930cbc1a3827c82c706544648162800b074c00281d091e30e8c04c826689df23c4277498380d20dbc0b64981927e0a22437c20103a1208e437848508e61fea088c2fd104503be07782e1022125fe20281a0824703ec42387b90242048c486c25912a5018e0b48063121925f619881508f531ea436c497b86ca08e2472c8e5028925e612f893704c52406197890092ef093c37248b5866e22d43fd48e186ba0e02413c82710e1014e029845089cf0cec27388e092eb030c13dc3cd04f522f645e815292e70e3c1e4497192b60d0c185812d10fa0b4c219830881ff040c07f496d92da0f2224cc49905d925be201835f05a925b622483e692d7052c1854969842620e2082c105081606824b3c133061925961a1876c90730d0c0e841f3876607cc138435f867e0d7a07fc0ff002d101e135826d087a20e2201c403080e0c9a4b1c0a304e1258601981d692bf0d8c1b282ce86bf0d941934229878a111a02cc2f705e601641af822892bb112c428495b88960c224acc221097625324abc01301bd255623e87fa92a70184017808a92a30184045422385ee0bcc111494d85e60bc44a6494f80260a1a4a6c41305d5088617b82f306b60882440c2f705ea2202111c0550445252e08582ec9293088c25dc4a10975251e12d808c8fd307243f44945889a0c223c5c44d0f15250e01d81de844f0d6c11347a1875a1e84424484585722112028c06900a1250622683ad061a04c413848438336210a49fc3dd07b6111a49ec3e9088e0f7415543d787ae0f54223493b86ce20da159c2b3052124be15d81e7043122660c280ad076e24ba164c1e710990a3e1d382f3113210c4164828e9273051c08f408781ba021c092493786ca08ea49ac34d088d24ce130825f12630d040eb492f885e1f740be492d867e2306460839292570f64141492987460f02493c31b06420e4a492c03303a5224e1b1839290bb224c0a74269874e09a2423c3ff100d1446070885c845f101c11741b5836a211a0e0c3790f2e0702233c02508cd141e28885068e0f1c7c12686908d971c1c22d86ca88c71b7c34886fb08c61d4a491c7dd04bd12f61758499897a1262490c23f0d1916b616f82e50b591f2e0a587ca923f0c0c2ae4917860215ea054c0a9018924561a088fa8597132c19e802d0595240619c86f091df0f3c1f048e1879a0f82313c3e507c60ea22d7c8ef0c7d12463238713041e1c12075c0eb092113ae01c84ea89db00e427644eb866e13aa233c05308cd154e01486268a9b0cdc0a942b1856224522a5c5050352152a248c43d086e1242288c1a90a990f2e1e5851087870d541e14515829602f2231c33111b5116e19e845a87730ee428743cb8352154a1dcc1a90aa103ae2d785150772060c0bf836101d60ab410c88e10a7903ae100840d016210f421b839d0796086c12d87ed0852062433b857b05e203aa1e5c40d120206242bd82f104020d84058839d057e238410b825b0cee03ae1f983f108620cb41e580eb007201341f084c908c5240648187ed87be0fc22d7c5150a1a060c28a8305123d163e3f6890109a90efe097813f01790ee628a817f03060d841ca83b90682163c28a83730a1a060c1ce83be8b1f085c48b821a877f0c142d783bf06aa163a48fc55d0b1323e42c24515886e1ffa0d5c589035606b428a45898b1206a429f48e1869623823f4c7e9064d24760fd82aa923704b4186491983ea010a286c2b70a19245e0f382be81430284021472d8cbe1cb41048752922b0acc2c6459b8cbe1c7c107875287730c6c1dc4513856e144a0eec7390e3e1d1c0ee875087730c741dc42e985d20b842cd491380ba016c0a249118062022201fc03f03f5243e1b4816c921b019c0a2490b8226023a484c00b0022023a483c02f011e005406f4905871e2012481c43d086e10a2475c8eb0a152406080816c91ff0adc2bd48fd86c2))) (q (ReplayFast.packedGroup 6 0x3dc0354275864609d430446d38e1e1c4c1f787168d0b1d741f78758850b1f4c342420d850a03ec10646d18e522404369832d0da126c64ec86de845b1b6c46289d0814f005c053822c93030f043d544b3896626022f7c5e70bde16f22d9c6ab0d72083c315459f82620c3216fc59f05be16ca3e9c10d021e19e21d7c271075e1f4a223c0dd088d14ce29989128b3704b44d8420d8fc20a1419184b48417166c106820b0422192a106c723041a198a4cfc41709cd029e053899e9323043c4c84a178ec21c9c107866693231c8416586e0850710d44c840a981520b12062c283050e031447449cd8f8e05f2243c9f7139a0b2c2434a158e7a083c32b4a13868e22f2508c3fb0851283e1498a088e53240419d83310e5127de36482cb0e0914ce21e89f68a630d4c3f04091812214cc29844878dea1c6c243871c932f10ec220844312251e5e1a5832686fb023406e81170f2509fe3cb837c845f08bc13f83269233179c22d85da8f4b0c443d2851c89df13bc2ab47d5853220ea2c3c4130fa9038e18285868157038c05548b386ba22ca3eac9970fa902ae05589188f031e040f0436d90ee0db441b4a0d860a13ca3f8c06504711e5e3cb81c28f831f0420e834b0fe11aa60c0898284fb070c354827c932f1e5c4cb4a0b85961c92504c3530505281e00581fc940b1d5434882510ea106ae15b81aa94070aa41584a01850e21624f8c65f0dbe13ac3aa49e3823602324abc89f0903120403748f7876e02b40be483b85f20d2c1f643b18016255a065c1310761032647b86db019603243bf883a921f05ec48749d7864a278a3ecc331068e1f62407c9d7101e27c22d6c72108b61b82299c5ad0a650c0e181857a8ed70cec3b549ff8e921bf4243873a93fb15fc4fdc1ad0a152486028842e901f093449040fd81fa203a4fcc119022a05124fbc8ef07f50e361c683ab069d27d619f8361083a0e4a4f9c6cd12ee19fa4f8c689048e1c6a4f7c72708b61b9a4f5c72313d61cf24f6c6910e72091c3a846938e221a4c08486b693d7090c34a49e98afa0ddc2bf48eb8af623ac2bf49e780f615aa4f2c6b50d22042438747a7882a1e9a4f1c31f072521fe43f827093c310f413849df867e10841b0839493bb03ac42744938056124a173c33711c108c617282e68207040c1184593805a164a4edc2f502552766268871e93af1cec34982430e41275608e830293a71c1c3a8460986a618224e8c39b054d033e06784fc939f1984390820f0eb104461c584490fe20fec088491392260be24e6c6dd0db21b1424386c88abb0c142ae49cb922e03442bd408380fa020c00b48e391c615ea4e4c0e30f7d15560d48554851f0a3c2bc49c7887a10aa4e2c0db01ba005a05ec147010a02f2282c561035a14124e1c3050ad521e643c8152938304543bf47cd879e1f324dfc27704c2260c0d248c784aa231a441c2090c7120b60f681ef11051e5607f82d084eb04ec13a4447905a111a090c79502410f9e19f83e686930cfc1a440c5802a03124dec2771271166617d80de8a631664048c53101211e863d08849002207fa1a4c34907cd26ee1f5834e93730c9c477c3eb11dd1ea63d4867e936f046c4d44265886a09924dac4c30d7526ce46a81b883830cd420981c09263039c3524735879e1b9a1b6c36d05f11bb633587690dda237439a4321863a07420b6c32102d9242e1a481908733107c1b183988c2300cc49845118c2203842884409834a1014204409d813a099a46bc02f121521ae02f88d710d524f60c480d285fb06ec17c82fd127926c620281a48f7f01f43df49ad86da26b246ac40b11a926be03383670fe605124d6c19b02d526ae1a98286935306940dc422d845a1e0a4d3c8e90505260609a81f8927f19fc1658688927b1014193491382220fac19348ef83da0d3a407c80f034a1026204832691cb0d4c455c0cf050d222642685969107100c42bc0ff05a906661f682f880cf06640338682909f107c21182f8896f009c13e40d9896e03623fbc6470e26082438441a180be06840b447c38f861c123f1c1390fa704c409047c38e2208fc38547c188420d223d7c03104b6022a13ec32f04f9119601c834708c91e4e1e9808a8eff02ec05c81448ee704e409f80d28c930fec21346018c0211ea304c403059d1806011846f08d222aa2fac883029d17b620c84170ec509d621f82d480eb009413a802500e917ae1ad879284770dac11d45cd88320c42263c7470df61c3c2438738896b100c16a4319879a1f8a113c33306b60b1c1e684c7063212ac25a82268b8f1b84085867e846308c4168433d90ae02f20e3c33d038d1676052817c875f04e43e08773075e09c2292c20f0595148619c87f68927124c3e98992846f157c2ab83770ac108d611b823506d60b4a28ec33702a104d609a8648869704d41a54229826a08a21b0c13506c10b3609a82cc89fb04d44c04447826a2392031c13500c50f5e09a893c87a704d44894353826a24fa1a4c13507ad0bfe09a884e819f04d40674127826a049a17ec1350f5d0bee09a877e85f304d42234145826a051208ec11d0a390b6e1a484c4855f11d422a88b0830f0f4c0c3427b849e116a09ac1350c01089e113800704f504f619d88ee826b0bec2bc81350a160be416d857a826b0d4c09a813d05fe15bc157811f00da021441784f0855f) (q (ReplayFast.packedGroup 6 0x804109896b03060e5c058807b0b0619943af86e501cb0b2436b40bf822a02fc28040418082039205fc115017602e40c88213006221ac15a8183072e02fc4d98231023a160c3ad40bf826a041c3df80830a7a02fc0e042319366275208ac20112d6084c0c1839709f627a42b240e3813a05fc0c880e3022a00d41e18277077e052c4b58405067a0a4c49e411581c602740bf83c30f961382071c191013a127c0c1839702fe038c161820b046e14343aa40e380da1ffc4b5843704d209bc4c180e3022a26cc07740e38efe0a6c160409d82fe064407181b701d60a0410b82b704320ab44b183f90162153c118821d13ce143c2c2854505ca0e9404e42318162153c13b83f904610ade1fc80b100621ec415a87ad0b2d0a061fc83c281c705fc15b821701c609dc10c82ad03060e5c058854f0a7e0c142c187cb0a2a0aec140868d0ac9038e10c82ad0306038c190c0b103060e5c29f854f006208043ff843703b2258c18e87bd064209142b243218db213ac32b42b783220adc2a489bd078609dc28a87ff086626a419087f48aa308243454549893e0ade0c183970162080c11b853e81e7279c15b80f28a8f157c494855881c715144e188d1074a038c1bb83c084d3076c0c185b1057209a42ab88f90ad909a62a4826911f20ddc2d342698a8e09a42b940f3860a03ca15bc9e7056e03ce2b88581012203cc2a8409d813a15c21e1c50d0a8a16142ae83a5078517d649c89a8896b1eb449384b48b6308dc2d34297852e22aa2a4c57504d2152214fc29f069a0f6c1f64585830601ec2c245ad8a7a245a2d5c7f3130a018a2d3c55f102215022d0c34b03f9165e048854e8503027c1408235063a0c9444d454f8eb2198439788dd0dc103be2bf857901de142a29fc7330cca1b9446e875e8a6b1b24389864711ba1c22284c34312c106a628481a90a9d148e1aa858483d3060c0f445118d360aaa281c24b09a113ee50586e48967248432c441b867218b2202c2770ad212ca1f3c43b086627d21d0c2c90dde0ccc37842c986620cb419586f281970b24065436382a615343b540cb91fa249c065434f877a237a180c3ab11dd031606280a8859322a427288fb07da213a088c11105920c0419f8421083a0f8c0c2821b042e06f43ed87d506c50c061648111010e06cc44c8a18859304444eb83e7043604441cb808703120b2449389d704020ab415d8185042e06f43e38301101205240d88437115622644e681ff06ce20dc009834e8603076c1cb823d124e275c0dc8301107e16b428184fa860307fc0088013094a28044bc42c98436044416441e991a224a40f441118602085c1e28201052207b41d081108523085c10d81db055a0a442bb430186021404418821b0576085c0ed82ad040210140c484fb047a27ec4e8440590620f1c1e2818108360c8c3d083a1121606e4202891b0349106e1b983a110760fd42d489ad0835140e148852f05c2169a280c9d9043513ee15985aa8603086c18084f98312121e15685a8860322941f3821b055a085c0c083730402121c15d829909f2069c1d0822907ea238c18044f9914a0f9c0c844878c4a1e8445283ed057e0f1c1b98831061a04cc11483f50322106e4d982868743179c16585da85a308d4168436386c21e5a1a7c035126d0c06180841b0b610b761b187d506c1089e1a9883a83831ad43a982270dbd04760e0811d0a4614fc16e853a85c70b8c27f834f09f50b8e17184f8869f0b7428142e385c60b5c28042df82fa1dcc2ce406580ca21fa118c7ad0121089e198846c841b091411341c184620b7a0ccc31f0a2104860a3812082f30cfc4b740df84960702065c9d71126113c0cc40a5873e0e842624087810e121c0528341039609541068185019606140de814d0322037c46282fb02f224fa106c0a50682121c04389f704aa072c12d823d06e6041c44b8771024a036c3c181850b3a19640da8683009e083417fc7ab13020e8c0f4420d8dbe17d434840cb92b60c2c1c98659019507a603d85a081eb083418f87e0814b086c043c087090e0e44164844b08520fec14188550802240c3518131014a084c1a740a5830a085c0f4817d0b2e24ec12f408785920aec243823d0402061404380a50cb207243d180f4850f15fc285857913f60b8420d40f58b5a27bc4e88a1b082e043c29a40a5830a0dcc47b87d2810f275c0a48809010e03d421b8287014a167432c86930392097c040893b002e0bfc020821684d7097c109826a94371a2422d867e94330dcc3e949f7920623f2164c373030a0afc16487d28beb00942fa4545860a1512241c4830e5d2766156890093a31c1422d86c88f47129412c8927109610bc3d149cd830a273410b49378d26097a487c8f70309216648782f88d271f74034898310b224dc00b81eb10990a16142869293230e242c7493f91fe131a243c1910c2e086c24382bb11520e5c351819110261b6c4bd83b10c2e1e8c2178184890f121c0c8808d0c2e0ab4100850f127e26444fb450f860a143a243c191057e03741cb8617055a1394100821710c6079c3bc82c51386203c4678486932f01c4278492186ce163c40b4901860a15ea3f7c92111ed1f4e2b789290af91ca64e681848d47112c3f7469b886a265a174c34104350b7e17482de8c131a8c34084e70d350ece104872e81ef07a41d9826a80d7) (ReplayFast.packedGroup 6 0xcd413f428d828e1efa119c4490f81059612585868193010c06440658472019411940fd81de03f41c8836702ca1a6c160425f8dc6220c36a416586fe112c07e83af030a21d40bd82f881fb03f43ee836702d610bc50c40fd81fa09541bf811081fb0dfc0c280ef06fe03f412f821303962154098812f02ca24d442a812d051903f6409884b00be2444252842f01fa085a1d7c40112761f741d7868281df256c077428d802a0a3434140ef8cb20ba41a080ee876324ec491437f90ea0dfc03143af801a24ca1bfc17f0f9e0cfc259436b8682231a147c56f0a860a3c2bb42a9803e00a4315422d8422195a0ffc04b141906ae00c80890ced06a612480550ff617ac1ad824903fe0b8440141438c32154434a41418c32192c121865681470a14285409d827204c408f40838736144200bc017026a0e6c38c81a88087010c21c896680870dac4328083031206341b58043087e111421c8429106a249c11e808504b224640518201013a17ba041c18d087e10e4213813b10ee10fc4db81bb0bc6020c04288e30bf9020e0d585a8808710e4099830d045a0dac0a08143088600bc16182bf0426010c15580cd01062312116c13308720dfc1d785f906d60504221802f0a7a0a9c11682a9019a07bc041c08310c90ebe21c813306fe14342fc430581620c121b5c18310ce10e41b585f90266060c1868633022214321b5c1330872060c186863302220b0a19ec63302210b5e2ca85a305ae1692190c79d00aa21ca185c7590cc21b842928720860b176c30184ed0b790b96223859885ab08f43bd42cd804a228a152c36505490b2612a880a856f005400681650b390ad61a18742855f007427342a3916223c415142a5868209541ca429b82e6260a001c00311790826198889f04120aba140c35d06b61be2137c3af0f7909a619b8878848307440e9831b140d08de14b8144846327243ba40cb8882111448189df019507fe01288850f3d02661d1809883d3265c2b241a985520a9421a843b05aa13f20d2c12513ca142a06cc3cf0182036204cc09907821f2405a40f78456097c41e80f70392100a0cec3651311052e2b4806281cb210c42c40e18e4a1c6c122872081bb092c12040cb886e271a04fc7c50ea902761d881fa80ff082c2ab406380c6069403f814701b6037419e407f80c606240bf81a501c20dcc065823d030602c41d886db109209dc0ce814b0402027410d821701ca0f2c03f82bf03ce06a203fc18307f21f2c493807e813b062404f809c8297062436d884904ee067411e80b10c2207a40a580e483d307a424841a9925206a20f4c183016207a41e541c1810a03220a5c5051322152a070c063034a09dc0e08063031202740708063034a032c0c48263013f0fe44b580b10426027a070c0cb034a018c0c4817f01c209dc1df823d0162052c28a85ab017e156c0f4c3550dc61a5423386fe8383062442d41a581960214064806281c314342d440cb8196018c0c1818904ee216c0708373106a22a41d88617030602743e5895d00fe085c0cdc2030a8d03860658063076206242168565099a1ff418d809d0f9625ac03f80e08197018c01780cb11ae06940a3807d01b618cc00b8135042e080c2ad416d87f20e5a065c06302da00bc46b819b017202ec3bf82fb034a01f4041839b026a10b415f853d0432032a0d2c90700c5066e03188d7005e052c05c877f05f6241c44b807d1026020c1cd813505820c8410b416d8312018a07ec9a500fd039636880e501fa116c01c8634822b199436b86e481fb1244072846108b618d2072c0e50d8d03e6342875081e71cb42ae40e58dae1912071c21304c50386058809f93fa14d204ec8ff0b5101fe0fd82bb03fd018e0c8817f013a018c1fc807f013e0a0447f8201036608f405880e3102e118a068c423083e0e24489409f87f20a0410d825b11fe0804071407f81ca018e04e817f00fe03441df809f028e03e444b8063047a23fc0588462813f08f40c880b103720384368821b041603f42868277077e21443e58515086a10cc04f80f302da069207ec0fd08b61b5c32640fd8d9e234c31d40e1832206e40c1896b089e03f429e818304ee04541df8261137e0dac21d843d05520a9c28682cd0392038207ec18304ee06e408a896b01f9045649383410cb2102207ec9bf0816272a079c03f14050346068821b01df082c2ad40d181760c2c47f8191010a095c12d80bb061606e43d9818301c6034448b40e3816227c203fc09d02fe0644156807f01c603bc16182bf042e079c131837303d103be4de80ee81c726f413b81910372038c46a840b13060b52071c19103720efc0c180f3089e0b0c15f81c90426038c21d843d03360aac47780fd09f903ce0c880ef8372052c13b83bf0ffe10cc2fa89af137d0346068858881c709dc0c185f50cb226fa03fc09d02fe064403f80850372038c46a840b1019038e04e808500da03ba065c183072e02c439682370dd902fe0c1857c813b027405f80e30196086c072c2ad07f22402065c191036e03ac0d9811504ee084c10083f9036606dc0c180e513ba0d04065829f03ce1e2407940e587f202c407289e711fe0702072c7590cc2039437041c18d2209443aa411587f202e401887b1056a1eb43c180f281c702fc1fc817f078502fe04e817f03060e5c07180bf022a04762668564822b)))) (q (q (ReplayFast.packedGroup 6 0x14ac29482bb12e1088e2e585ff0216016417982f5125e123428f85370be609444b8860712d2250415241e782160bdc17a82f10a5a14e40f382ea804701641a182f705e60bd417880230396088c296853b0a7208ac416840684470bdc17a8527125e14ba011c2f705e60bc428b851b107e1462004c1070b96175c01185ff024a06dc0d885dd0182091c19c837d0446095425785f300aa00242df437d8b96181c13087fb0fba11ec45785e086730bdc17a82f10ad6158c2ab892f0acd091e12382510be60dac3034221831a01620c7c18f0bc90816255822083cb0bdc17a894280b3183402c86070bfe07942f4824b129a071e25f849b038d07962ff80590c0e183410285cb05ee0bd4018833903a6177430283ef0bf6084c2df85f1113e00ec0f24339847a095c4ac85f28593046c064420580b2183430385ff040a1772121c10b0c02130a074c21301d108161028955098108ee02a82f705e6091c4a482c8840b09444a640598c1a016410285e90476172a102c2050402090c10982eb8c0a16fc2f88881049b129c23e889f0bb9088e11e8255044617ca121c5fb0c1a0fbc3024205849a17a4121860d0672081402c85ca8487090c2f942c985e60bc4123894a849b090c02c83410b9617cc2ff82f305e2091c11184ad097e25844a585d68487016430685cb04760b242f4423b8bfe0bcc178899b049a08ec24d8417097e1794176810b0312175a11dc2f305e2266c12684bc840b090c11184a9097104a62e585ff049a17a202cc23b00b2081409482f107f215ea094c397047a096412d85e10be60ff42f440598476081403682f305e20df41da83ff081a04a4046823d0bc217fc2f9805909760baa1ffc397047a17842f983fd80b2128424a81c7838e17721dac06d076a04a41cb825b0bd10ed64a385e882530bcc09482f11026211c05a84fe86fb08ec102890f114d08ee31985dd0bd208142f0860d005a08ec1be85f300b212bc23e878c86fb060c12c8831011908ee0c182f109e601b409480b4840b0cd402f87af0bd207ee2df85dd0a4a18120efc2f705ea00ec10281de839f104c09e410586fa1d7a053c84d0309026e19b880102a501a604d80690c4e25ca04dc95b00d2041415a88150582003400783e3031601a4053844b061a04b40978131013607ec0e7838904aa144425a8986839f112c3dc843f0855026e14c829301361e2418281f304760f5c1304105842601a440983f903160ed407e8105039d0ed61fc80a700d20f8c42a838382620d8e0c287db0d59073e0e5838304c105be0aa836280d3073c1fc806906e609540c2842f0fa501a6225830d0262073c05383f9085a109c32481b307fa07d40b7899900d209820fdc59f10fd07d60e48184839f24144b941c9876a05f2053c3910686112c2138401088620143f583ff039e072418e831b07f20c241868833025a04bc09882c101a6029c13040d3906e1ab2053c1fb04e2106c0fa80d3014d07ee11d8011002a07ec155c2f90555110e1c88343031210b221fc23b04c10dfe21283488137026c1bf40178136005a172c09b05c910e604d85988383026c0e040e581360392118c09b0461034604d80d08867026c2d0429781360a5a16ec09b05b9089e04d82268693026c1a44429813614c220dc09b141d102e04d8532880b026c5044233813608ca1f3c09b0f250f8604d89aa851b026c14643d781360f9a1e9c09b13f1033e04d80ce8787026c42743618136244a1a9c09b13810d2e04d877e860b026c1a54229813608a217dc09b06c10be604d84fc84f3026c1eb427381360f4a124c09b06a5049e04d8126847f026c17d423781360be20a2c09b028907a604d88e4837b026c11b41358136044c4e28117026906ee10c8742835f155428541978662284a0b4c3e307ca0c9a0afc09b052609e20acc029035d037606e873f047e1d6a09dc25712a1018e04d806281870f340618272826707a4285411f841e1d7a04dc09b0bb503b602a835b08b9026e08f809b01da065c284834303ae1d0c41c85c30ba20034198815308f611a411e85b701da065c28485b9037606f40b481590b75047e0cb80ed01360d0c3a18509026604ec08f815f0a1617142ec810f0316174a0afc603032e03b41a187430b92030444f847b08de0cc407681971072007c01c8509103a057c43485f682bf227c23d8469003e092204dc60b0c06026c2de415990e2042c2e040e992c20c7c431409b8bb60f0c156830501d2007c0a98473091601bc244847d00720d1c1e780c1117e1314228815902be03c404d85b502550f0e1f785f8860b0cc430741ff83fe1572124c23d037606f445085d50bbd065e1008197060a219a0cbc1970c6603b20cbc5c90ad221941dd82010c060d1c2ed83311042194a076c6030b7a179c29285da80e70a4c45640138026036c4d04037879e00741e18521081e00dc24a405784921e7201bc493091222fc07680c10056065c095803700ae1142022c20f119100262358009008a01ca1e5c7570df61d541f0870e8787106c4c941058fba260c082888882c7121424483cf02c50efe15486a5003a18e21d7c50d03490dfe19383fb06c210aa18ac69504a21d620f2c47308f2114c26481e5062a138a1bec73d048a1d620ccc325033106a619b81a88087010c1be436788960ffa19ac18306fd09f6195827c84ff) (q (ReplayFast.packedGroup 6 0x1d8a081c4f5108a1582013c0270c2a18dc00d867c81f7034c26240ed871e0762032c01b065603b200ac0fb026e06340c48065010e1b6c0c08849002901960c4810301f60634032808710622672081c0fb022204dc032811900660d040818387078a0f1c34d8189027e09e41c6413f825e04fc3ba8438820706340a5406581f6044409b8119042601940f6801302060f1c227410382220634019834102060e1c0a5c189010d040e1c9869b064e0f141248199054e06243ba86da80cb019409b814b070e03ec08883c5078e10a41dd821300260464100898b020614f40b3869d0dd21d94334801b0fb101960a583c501f604441e3842906d6084c009818900c9052e07d81110682196449388fd0e5104de07d86170221046619e80fb83060e5c0e0818d029501c6038850a81a70fdc02c408f90c2130a021c66107661d6200cc0310ef600140de80d301f6127c0478043025e04fc09b86170ffa08fc18e831f05121ed409f88cf026e04bc00c85cf05c9006609f826d026e006403682bb03a204640a6404381f6034c018877b008606420a6c70d0e2e1c4c3858715068e083208cc2e30bda20bc16b40d380621dec0318031037a053409f81190236041c43d8329063a0c7c0db81b1052e0774418830d086e034a0eec8e30dc21adc479874883a327fc38841bd811a03ee018877b00c5023e0478031000a21ec319831d063e03ec09d808b0f66201c02d843d1066034a07dc0fb017202ec03e81bd113a2784168408f8062023404789090f6202e405d805d10ae1e541ee81bc829b0d4c08c83e681ef18c4086866e800b084c405814d01ee1d341098004829b084c149824081ef25a4109849f000a074418d81d3001607f414989250d1e03dc0a68748836b00a4446414d8d661b74121874e81ef1d24128868e80270ba44a2896b12b60e5c32c89d7002502be2258396802b0f141e38111070e096c12a81cb068206d407b8275064e004c18088e908760e340f8879507c20054057814d03d106d61e283c702220e1c1a081c7036a06e40e481dd1032166c00941dd8a7a23aa0e4c8ef0d360bf20e3c405049226e20dac9fd02220954388870b0e1a0b1c2bc40138222004c40c812d128a084c41883bb036a10ec1c641b59352068c0d786470d921c4c10487088027044412d81cb0682275c32c889311fa24b4043818506c6167409c8131002626a20b3c2d90af504ee018813a80471024011414788261c42095c8270f31009e0138021005a184a094c1af020225fc1938167103d048e3ad84150eb900d64148035050502d605a84f6824301ec27940e1882609a206ec479062e115a067c01f0aa5029e17c83e1052a029a062c029098611ec23784730962139c4ba82e10f1d02f606e80e0814f100c11b40a1884a02843b8841d084200d411b8229067e23ec05e8185083a108401a8237067e0f8c3ed40a1883a108401a823704520cfc47d808504b6029c08880a0814f10742108035046e08a419f88fb010a0f643ed8184814310742108035046e08a419f88fb04b60964409840d020e143416180a080cb14f42634035884a00d40c68124806b01941ea8425006a045c08980a701720d2c042823111520fb2053c0350c3a048c3f28891018a0cfc409840d020e029c1c4869b057e0282053c0350c3a048c3f28891018a204c20681070086028414e82be81431d1c3a8873905de1c7a01ac1230252028401a80a1084a1f8c09184410842051c06740a1884a04ac090812311220cfc0328129072a04dc0508123018a0f5422084250842029c16e81dc82570194094833f02e210943f183d506c504a603284250fc60e24042833f07aa0c9c0c281c9036a24ea091c3d508821094423877906be0d941a683eb1056049412c826e818b031419f83890d36204c29e40c580ca0f54212833f102605c4062834d06be048c094853d03de1432094c77100d627140924123902614f428681ef067a02e414640c5884a029c1568813042a1432032c3d508820cfc1c282330d3610941c2838f03060cfc20e8421014e265410c80c505620192062c84702460314098887e80cb019449581dc814f18cc30b8124806f258c0534009801200da07fc009069d01fe004812a80b3002421840359176261a00cc11b085900461e2838b03060d9420f8361084a103402c822701520044169889d025a023440c81890032202c28982bd13a601fa00cc08d03d603fc00c8035042614f4099860880230d940c18239001a00440ec8111086501661e1836500b20f6c054827102721e243f8405983060d941c5841f06c201940628271128204e43c483e1001e22ec0ec8111058214344e989b080470f4c0dc4009804617c40fd81290bd2002402c8031031f084c40a41298bf604a407385be825308842eb40238b7e181401185e9049a077a011c02300b20d0c3a1800880470804004803100b20d0c2df81e50c661dec3b684a30c0e08f410285f28013008c2eb8059031e17fc00481bf0252172c17982f1021e071c17640238c0a00240df85cb05e60bc419781290bfe042c24c821e8013172c02c8009040217a428480230bae17742ff810b047a0bcc178823b05da17cc260825508fa1fec303402380b217a41a1886f001308842e580590bd2175c00485ff0216008c41c85cb0bfe042c011805905ee0bcc17a81e70446) (ReplayFast.packedGroup 6 0x152c200836105820ac401f4015802a004c00583c50022080c1198190802b004c00583c50022080c119849104160e141c780930302060c36d82c30b1e1a8c283897b0069004e008809313fa12442ad40118026002c0c18067128e020400a80110145004e00583c5078e0e3c1a08081070a102c041800f001a02140098213055a0f840c0830d128204b4168828e810b002c1e383c50682019c0408011070a060c205838f0c2e251c47f82bf03490046042841f00160e3c1e38011078a0d041c280810816020c00783e1059e019c0c0808700260ab4109898d051d021e04885ac810b02040338341001602140e683990c4a229411489a907da04b4187814c810b019c00581b906d602040c18947068206041e283c7070e07243d9814d00260ab4135828e81070d04076800a8103002c1a089610306019c4a380a31016002c1e38081061a04b41c78341070e075c006898b00ce0dcc4d989a907ea0a1a040c00b10160e3c033814c80d719ec3ec868680cf002c0c18067078e01ac429807d8a1a032a035c067001620c416140678682002c1e283c70306019c409838f070a102c19e80b50aca003400783e10ef225ec15f88130a7a27b2033c00b03060cf4005883100ce159409f830280cf002c00a8125111602741b58831068206041e283c7070e072c0d8816b00d6019c10982bf010626ec11781c680cf020429e8900807f1a7c3ec86808017019c049803f0682002c03e8397124e275c32c839311fa113c00a81cb05f60fb40558295053e086203ec067012601f410982ad007e021404381b70846002c1008373030a05cc054828b0906029c068839d07822342053c34103b222a448a83950122003c053895e815301f400582be80fb019c005803f030a05cc04280870312024c03b86330cee01f419d815308e6122c05081b311320dcc17f40a18ea601bc32f4085807e019c049818b031a04da03ec6e70ec2255c333406185260182033c00b0a1a00fc0058067019501de36f89310c71019e00582c280831c8c037864a807f00fc0318041010a028441a4041866a018c03e803f07ae062c0cf81d5001601dc2488041047a2742020c07d033a0b0c3e1850d0d9500fe031807d001600fc21282c3031a0eba005c00b07f200fe4968062801702a401f80690016109442a812d026213541d883e3067e0d8a01fc92d001702a4020834104b601a412a88930cb223f449389d7015a080403381d70016003c01f88971012201c445809d058210d41448783123900fe1008363121e04e401f89a9034606bc3fb40ad81520104034834111fa196412d80670ab602b404380a9008201a44eb83410cb2224c4d4813906c502b604e86ac80cf0d0400a8960808302a411e80410722256c07e809300ce1034160890f01260dcc2a38203077e239c50b829309ce134438e406790aa04c44ad881308961b6c0c480c914221a8c16081f312f101060498185008210dc21e817b101202b40c481b91352064c08081ab015e156a020c18500ce024c1b98041015a06240dc8193056e06ac0578546815b024c054823d015902be3688a1711ce06f42d940ad815a27f424840ad8a0a2742020c18500ce249c04980a906e6052402083b102fa00fc0cd406780ce052444c804183620102033c093015e0b0449380db04060a642c58185121e226405683b7056e27f4248806701ca0c1c0a240db8126156a057c0ef121d02a606d833f072e02a4351881302da0d040c287ef058a02342b2813313d605043d485250d1102a606d83970682024c0b680eb030a0edc0578813011a0dcc16080a90526066a054c0a9101e1592075c0db072e02bc1a0809306e60f0c1608299040600dc2a340db872e13940b8844b07f20e0c18640cd86c20b02021c759008622c43974077877201dc2a540af928a02bc18440cb83fe197a05ac88f012502ae16f8184813f005c3f3409380fa0442040c1cb03321fa203ec06300fa0fe405081830162024c04088a909ca027c109801904ee05e42cb409f80fa10940c1808101960cfc1ca80930842052c10b4081812601f41fc841d08420cfc1c48080812701f420e842104320c14049838902d1024e10d807d07f210943fc863311fe0692040c0eb06c20afa03ec33f03062302030c1f703f20c8c4a740418fbe005c4204035847a0234407402f8f72062c1b34017808213e444b811b022e036c0c6801700fa016c040806100be09cc07a82a10d5a07044818396802f13e444b811701b6033408d8113005e063409a82190a1a1cb44e2806d00c6027c1cd801701e602ac0a288a701261c3c3a885ed006a02d204fc0db031a018c09a84f9112e086428687e101ea0c7c0dd890d013e26c206dc18d09f2036c0d081350431068627c88970236018402f893e81b7225c286811b0dbe1c3c32f87510eae1d1c00f899e8083010427c88970236044c08b818d01b609940c081a101e6018413981c1054224fa0e0c2190a1a0f2a079c02f026a23d206dc183067a13e444b850d0c66082c2ae404189f2225c29e80db0226045c0e08145008203ca0e0c8970a7a016c09a80f3933a03ca0dec153119a22fa06fc0df062e268a022c3370f310086010804483330fa40cc40cf805a033a0a6c8ff11d5052e19282dc81a30e44068413f847a238a051c125014504de050850b128e0a1208cc33b066e))) (q (q (ReplayFast.packedGroup 6 0x6e005802b0c720084020805504be084436f800504c200ac02a825f0042010431c82110dbe001411e804703121a94049801b0302007400580610776260c2e3812b0d890156015800b011600ac04986390036060400e800b00c20eec35084cf09a6128426d87990d8a260c36c846508fe01541ad8225016605da010c02b0c72024c00583bb12ee0082023c02b012618e400d801d00160eec02389770155011e364802b012602a43528109001618e400d801d00c20eec020804704be084436f8005047a04ac19086c50d521b62023c0410d9200ac049800b0c72006c00e806107761a8426784d309b602b420684150dce0d0c01c8465016621f436e804700fd02b6015800b003a0eec04583108153002c015808b0016007403083bb015a00cc040820101520c42056c02b012618e400d801d077602ae107827f062612da015c02b0d4a01d600b80c8805701d405580410056002c03081c5092e11541dd86a081571b84055800b068602b41ec83a912d902b6370818302761b6403a800b00c20eec36e80ad099e1a82056c4b102b502ae03a801d001601840c183bb0dce02b4020813b01561b62056c6e70056037a055c41306b609141bc80a9815e136203ac01d0016018441981830776080412f863911ce083c108813b00661b7c36c86a5000a0ad41ad823d0dc21b9c209837909ae12c418c86dd05261d0c18f89a6803b002c37280ad01560104198800b0cca02a445c8005047a007404981810016012c46d80750e02260c39f401d801602ac054820100661aec056801d0cc902a600580a90cc902be22a86a0815b002c3aa8665042202a600f80a88157002c055820f0cc902ae01680a8803b002c00e82011172083c02082b50eb61d8c062874d007e0a4c3c582bc803b0074054c3bb0fb102761dd808701020274054408781261fec23a845508ee136c0128087062a0c42054c0930ff611d422a833707761a8435c409d81261fec23a8455066e0eec35080930ff611cc22980950082002c0c083bb0cc6039c3a980a9079211342ae854504261cc40f083a7013902a6073875301261fec23b84db066e0254020818107760e741d6809d0e620c5410987990ab2123c2a0409d89d602cc3fd847709b611cc2458453066e07840ae87c90139029e38487130412191a04ac1bf03020eec0498095049e22d413d835b06ba28544c185ae812b002c3af8665041e06fc04a40a180160eec35d87990d4d02763cc848e80c30cc403040938016024c33f81bf11da0256266845a812700ec348809501261a6204ac67f012a027433c4095831a1a6401d869101270fbc34a403b8076063433f8679013a00ee33f86950d320284053868f06761a2406380930cf200cc10981510c321a2c239801f00762374229845910ba078c078809513b5029e34c833b0d121a5405080930cf203a4005868b0d2e054430c834508e611d400f88dd08a611543e682a2814308040198679098611cc25880c30d1e0b04149814281271a643b7815508ea115423984530662028434588b100161a5c30c809310be078a050c69907de1a44344821303b61dbc0aa84730962030c34782930566163204ec0c1013a0354236818b05090276198869481270cb41e6889f055e11cc1ba835081231aec3a680c50eb5022e33f86e504a21b8202dc50d00b5021e195878504d102060c4800b010e063403ec07d0101021e38a818d00f90216063818681070d7437b40338082062427c80328103051c38b40338a121b4c284803303a6075c1948081001610b407c85ed05721642040c23d00161d5c36f87530eaa10544be847308ee122c26d838111c20d6c37d80a105361ce203ec5ed0245019e207805880c30cac372405d8eda195a020c00b0e4a1b34030868900ce002c39286cd00c21a243fd84730916017402086f480cf1c6c0d48720808301044c1406180ba1bd436687230c96227c239848b00c20dbc005825d017a1592030c05d0dea1d9c020c1730081017602e800b0e490176325805d0d121b3400f806106ba0cdc1648705031a054c393816308e50176366801f00ba0cdc10340618c9601741ae86cd066e1c8c44f847308ee121426d816102e605d41a386eb00c20eec0338705030a01ae0c5806280cf1aac39186cd066e192c44f847709b6017423984850fae21b4033815905ce0434129406788321c82030c0d306f501760ca870503161b3402e86ab00520cdc0a9847909921c9c1e784e30e41017602e8689032a0b24382405d80ba01840ca870480c3062c393405d8d9a009419b815308ee136c45b872080b723e42ae403f84260182011c3a50f01005602f805d00b6008a009c031011500463bb86648017004c005801101260f141e38015007e0e141c5841f019900fe00a80130016004404983c5078e0b0c1bf8831031206e40c986d1006a033c0a984730912156c50b88bf0b6500d6473855a802b002c4a280150022024c28640158016060c0088093128a032a009c00b0022024c1e38013006a214c00a80170a1a00fc38389b0807f00fc00583c7002600d442980110126247a00ac01500160f141e38349032100d60098035001500fe00580110416004c01ac8310022024c16140158022024c00580131026060c161807c8027002c0088093078a0f1c0c183bb00260e3c1c2838b011a009c00a84ef00d6) (ReplayFast.packedGroup 6 0x122c01b4039837e00ea01bc05d00dd00c647f8900805f06b402a402b80b6006a014c0130091005608c88d88027003400d82ad002615fc2b783a308e20f0407f83f080270054014800b00250056006801b02e61594015802f076e0052017c565001600a40178031006d00be015800d0aca006c0b98015805e0ddc00a40318426133200ac01d0016020400a402b8aca002c014802b099900be00d8045013215d2014c00705760a42009c0e31099003e128805e801b002c225830d025e256c014802f1026012c00682bb023a20e40e980050fd6201400782aa801b256c160844b061a04c401c8029102604b44ad802f0062012c1f183e512561594266877b04260124009800d10fe1f6c11a8062807300a4409804b12b600bc02880390126159403887b70426153c346853e80730b044ad402980d209741318855026200a401883e307ca013a018c805009900a622587dd0366010a00cc7a702ad001e00383df055a0fc2003c01904ae08f431980070e821d8c1ad802901021b9c333801f013500a600386bd0dce00a4024866702e600e40cb8760800f01d400c82ad000e1df437084130afe01a448040078032095c11e80310c660464033800700b21cec35b875902a20d6c0148473110e026c1de803f0e5e0d14016403f807e10bc02440598826011c03d86ae808f104c014808f062e026a003c06d0d761cfc3ad80290986006c239847b08f2128423784c9027a10440038047073e0162023c047105e0892033c63301220064319811904ae08f400d8067082601cc03dc35b0552026a039c6af018a1cda033c7490e761adc0a883cd06b600a423980a500ce026a00ac01509021d7a035c3cf011d010e414882500850186199806080bb05cc02440238746008a009c01300b900de0098036809f004c027404d80260132031c3fb06e20c9a030c10b0826036202fc41300bd01260098048805f002c017405f866e1fec06e880280130024372401180220482003c011000d017600881f480af004404f40558022040a027c01106c5013600886ac80970044046404980220612023c01109e1011600884f4808720dc1b4836c805700643fc818b0145006e009857c802301ec00d801100560ab44ae857e8023004431c802b01ce0204352401b817e004400586e50dc60ef4021801100161b940bf801b0c7200e437183470656018c0c180b1098a117c291804d031a0efa021c3d100b1006e1ad835d0db2260c3624011817e006c00883550cc5006e023801b066e010c031818d077e054c2398489017602e40368049008a1ae406080e70ea60ad402082030a06057c3a58085103611b2024c0b109d6006a023c20100360cdc05886d70021011610782b50081006e021800b003601d435d401b8016199400d80e70ea9006e00586650ebe0cc4058853f00860114020820f00350116018818f00c5010e0358063031a028a016c37501f500ae3f680628023004400580630cca18e41a1817f00560634315866100d6191c0da805c8057024c33280b1004a1fec23d84690092195c4c1863f059a00861288660803b002c33240118016010431c801108b5006e0588114800f001c027879b01110026373863900121a9200ac6e5136a1d8a009c1810016004c3af86e3066e0eec33187d108ee136c00a873d13061bfc022801b0016004c3af818304a2092c34a813b0081006e0098758802b002c009875f07760874082879c8027060400d801d0776005404a801300660204100808680270054049801d002609443308015003602540058013047a0104010821100560014502402b802a024c00e82510036002c030879f08ea11541dd80428043006c00a809d0039004e00d80150126002c03080130f3e11d422a847709b611ec234801d077622d40508799062618fc1ab86fd009613a200ac02d002a0104010801300360074005806103060eec265847b093a00ac2c9823d011a041c45d80410406083c105807311e61972015c4cb08ee136c015402d802a0104009801b003a0eec265847709b600ac020800b030608f412580bd12a61ada015c45b008a16ba00ac183001620cc018813b004200b41a1801b077600ac2268945106220641e48019056a084c488812f075601a400a8129014d00b642b8807094900ae0108183027600c400d801d001601841dd802b081a02041df815308ee136c3bd8167047a1e7439d402b803600741dd87a500620b52010c021002600ac00d801d001601840c183bb005a0104040813b008e0d6c041404786f6137423e897c805b006c016801d0016060c1dd804706ba116c134823d13c601f2023c7030dfa092c209827c8043004c0c18021027608040df8033077e006c00e83bb008e01543a0875d0cce0a04122898e80ab015437e86611166084411e80190ea101560708317011d011e1df801b003a0eec35e86af0d6e0d6c0704021803a16bc1ae801b008200b400e83bb142e05944e740138042002c1328767024e230c01087670016060c02f809f008e0c744c1801b003a0efc2a6847b093a015400980410b66285c10787bb0f21015611e8055008216cc3c88a1680ab08043a140478042060c04f802b80360eec1df87d88043006c00e809d1306006c04a83bb0016018400e80930f3e11dc26d80570082195c015820900421caa015c22d0e71008600582610009)) (q (ReplayFast.packedGroup 5 0x4c01840058002000c0028007001200d2002c00503160052002c00100120e84002802711ce27cc008801b0082003c0e183bd092a0d1c01680170ac1001600080050d92002400182c3001a0062002c003031206fc33b8004803300bc2854017801a00aa004c009002b121c001401180021b92007c0010dc500261008003034e06240c5800f000e0022007c18b0312069c00782010006002400082010426012400d850b002205cc39a80930c721b8c35286e50daa035c03280b30046099c3c0400f8052000a004c00100120102002c00100761b9c35286e500c21b82001c0010dbe000c0c4800511fe003444b89fc800b0004364400380ee000600180010039000e00282cb0005001600180010016047a000c0030a06000418540038082000600580050002000c323800f031a015c00b81190f6205442398479090a1324010865b0c7a190a007c6470322259400a86730cda0cdc00740158662005407b88950c6100561988661001f147423b84db08321e1c00786288007000403a8005000200dc3898007001606444b280430686007c2a6847709b6000c00a80e70d81005619b84190f0e1ac4007c10d1129000e00386bf0eca06d43b687448003001400580390c8e0054339861f001e063433a851d08ee136c23d8469004a0cdc411866d04a2043c26f8019000201e418980970005005601c800b0cca00e400a800f031a197c1f78666804319840e78666802b024c01c8021001e024c4be818d08e6114c00580050072191c0df86610066043c1008213002a02dc0f0864e803300642e686708073002c01b875f006e007c0a78479099200e40c68759039e1d8201cc005006e00e40d280e70d7100e615683f3006f00dc44f400f81460016005818903160014003804902e6003c01c862f0ce619d4035866c80731994333862b07de01ac334400f803e05bc23c84c9001e1d84021803901ce01ac3b24039839e1b02007c01f090205ba002c00b031600fc002800f0ec619cc1f7866a801f00fc0c580390c3e19d4007866c807300fc0c58667031600fc0028039001e0fbc33440398c460fbc30d4005807e062c00581890cee05bc239848b0232011411e8005007218843188655018200f40ae8053103a05cc32189830cb500e6333823d000a122433b83cf0072094431580c1117e064c2458651007a0b6c0ae805310ba0d640b988cb0c81011601f800b0cca00fc0c58667031200fc31580470cc1010e3b480e70d8500fe01f804303121ae407387528087010c0c5800b031219dc0b7847b08de00e435d80c110d21d6a021c039031600fc3ac800f0ec100fe0c5800b031219dc0b7803788e6) (ReplayFast.packedGroup 0 0x2c0018487000200140c581b7000e015437286e708261b82003c0490006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15419 : (runProg 6 (evenMask 217) (s15419,get4 s15419 0) p15419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h42 h76 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u90 := (R (R (R (R (R Z5333 u22 22) u26 26) u42 42) u86 86) u106 106)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u27 := (R (R (R (R (R Z5345 u22 22) u42 42) u86 86) u91 91) u106 106)
  have u32 := (R (R (R (R (R Z5366 u22 22) u42 42) u86 86) u96 96) u106 106)
  have u60 := (R (R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106) u124 124)
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u59 := (R u63 (R u60 (R u27 Z3025 27) 60) 63)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u160 := (R (R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u25 := (R (R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59) u155 155)
  have u19 := (R (R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59) u155 155)
  have u89 := (R u25 Z1235 25)
  have good : Claims4 f s15419 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1818,(R u127 Z3154 127),(R (R (R Z6640 u40 40) u104 104) u110 110)⟩,⟨Z282,Z2125,Z3500,(R Z6912 u82 82)⟩,⟨(R u79 Z658 79),(R (R (R Z2477 u16 16) u64 64) u176 176),Z4897,(R (R Z7472 u40 40) u104 104)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z2778 u22 22),(R (R Z5408 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1892 u33 33),Z3214,(R Z6729 u68 68)⟩,⟨(R u79 Z331 79),Z2230,Z3642,Z7029⟩,⟨(R Z720 u110 110),(R u113 Z2530 113),Z5160,(R (R (R Z7750 u40 40) u104 104) u110 110)⟩,⟨(R Z1496 u89 89),(R u63 Z2811 63),(R (R Z5819 u42 42) u106 106),(R Z1496 u89 89)⟩⟩,⟨⟨(R u65 Z129 65),Z1930,(R u127 Z3257 127),(R (R Z6789 u68 68) u110 110)⟩,⟨(R u25 (R u1 Z414 1) 25),(R (R (R Z2292 u76 76) u106 106) u124 124),Z3749,(R (R Z7167 u110 110) u116 116)⟩,⟨(R u79 Z752 79),(R u113 Z2573 113),(R (R Z5317 u22 22) u86 86),(R (R Z7802 u40 40) u104 104)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R (R (R Z2883 u24 24) u40 40) u64 64) u184 184),(R (R Z6014 u68 68) u110 110),(R (R Z1733 u33 33) u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1974 u104 104) u110 110),Z3352,(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110)⟩,⟨(R u79 Z551 79),Z2358,Z3842,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110)⟩,⟨(R (R Z1045 u17 17) u22 22),(R u113 Z2727 113),(R (R Z5381 u22 22) u86 86),(R (R (R Z7831 u40 40) u104 104) u116 116)⟩,⟨(R Z1788 u33 33),(R (R Z2990 u26 26) u42 42),(R (R Z6323 u40 40) u104 104),(R Z1788 u33 33)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1828,(R u127 Z3165 127),(R (R Z6648 u40 40) u104 104)⟩,⟨(R Z294 u86 86),(R (R Z2134 u97 97) u106 106),Z3553,(R (R Z6994 u40 40) u104 104)⟩,⟨Z688,(R (R Z2501 u104 104) u110 110),(R (R Z5080 u22 22) u86 86),(R (R Z7698 u40 40) u104 104)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2787,Z5704,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1897 u33 33),(R Z3226 u110 110),(R Z6740 u68 68)⟩,⟨(R u79 Z343 79),Z2240,Z3661,(R (R Z7121 u40 40) u104 104)⟩,⟨(R u15 Z739 15),Z2541,Z5166,(R Z7767 u116 116)⟩,⟨(R u32 Z1503 32),(R u127 Z2834 127),(R (R Z5839 u42 42) u106 106),(R u32 Z1503 32)⟩⟩,⟨⟨(R u12 Z150 12),Z1934,(R u127 Z3292 127),(R Z6839 u68 68)⟩,⟨(R u65 Z434 65),Z2314,Z3771,(R (R (R Z7241 u40 40) u82 82) u104 104)⟩,⟨(R u79 Z788 79),(R u49 (R u19 Z2610 19) 49),(R (R Z5326 u22 22) u86 86),(R (R (R Z7819 u40 40) u104 104) u110 110)⟩,⟨Z1750,(R (R Z2906 u104 104) u116 116),(R (R Z6074 u40 40) u104 104),Z1750⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2002 u40 40) u167 167),Z3378,(R (R Z6874 u68 68) u110 110)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u140 140),Z2368,Z3854,(R (R Z7283 u82 82) u110 110)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u113 Z2739 113),(R (R Z5385 u22 22) u86 86),(R Z7846 u116 116)⟩,⟨Z1797,(R u127 Z3056 127),(R (R Z6543 u40 40) u104 104),Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1838,Z3183,(R Z6713 u68 68)⟩,⟨(R Z299 u86 86),(R (R (R Z2214 u11 11) u59 59) u171 171),Z3601,(R (R Z7017 u40 40) u104 104)⟩,⟨(R (R Z695 u16 16) u142 142),(R u49 Z2510 49),(R (R Z5085 u22 22) u86 86),(R (R (R Z7714 u40 40) u104 104) u110 110)⟩,⟨(R u90 (R (R Z1339 u82 82) u89 89) 90),Z2796,(R (R Z5773 u42 42) u106 106),(R u90 (R (R Z1339 u82 82) u89 89) 90)⟩⟩,⟨⟨(R u65 Z68 65),Z1906,(R (R (R u63 (R (R Z3247 u31 31) u59 59) 63) u64 64) u191 191),(R Z6746 u68 68)⟩,⟨Z353,(R u60 Z2250 60),Z3697,(R Z7149 u116 116)⟩,⟨(R u79 Z744 79),(R u49 Z2545 49),(R (R Z5173 u42 42) u106 106),(R (R (R Z7779 u40 40) u104 104) u116 116)⟩,⟨(R u90 Z1532 90),(R u127 Z2847 127),(R (R Z5849 u42 42) u106 106),(R u90 Z1532 90)⟩⟩,⟨⟨(R u1 Z199 1),Z1944,Z3317,(R (R Z6852 u68 68) u110 110)⟩,⟨(R u65 Z450 65),(R Z2343 u110 110),Z3794,(R (R Z7254 u82 82) u116 116)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R u60 Z2652 60),(R (R Z5359 u22 22) u86 86),(R (R (R Z7823 u40 40) u104 104) u110 110)⟩,⟨(R (R Z1759 u97 97) u106 106),(R u49 (R u25 Z2930 25) 49),(R Z6102 u82 82),(R (R Z1759 u97 97) u106 106)⟩⟩,⟨⟨Z262,(R Z2028 u104 104),Z3420,(R (R Z6880 u68 68) u110 110)⟩,⟨(R u15 Z632 15),(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),(R (R Z7291 u82 82) u116 116)⟩,⟨(R Z1075 u81 81),Z2750,(R (R Z5393 u22 22) u86 86),(R Z1075 u81 81)⟩,⟨Z1801,(R (R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64) u188 188),(R (R Z6575 u40 40) u104 104),Z1801⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1869 u68 68) u104 104) u116 116),Z3197,(R (R (R Z6724 u40 40) u68 68) u104 104)⟩,⟨(R u15 Z309 15),Z2223,Z3635,(R (R Z7021 u40 40) u104 104)⟩,⟨Z711,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z5152,(R (R Z7734 u40 40) u104 104)⟩,⟨Z1481,(R Z2804 u86 86),(R (R Z5798 u42 42) u106 106),Z1481⟩⟩,⟨⟨(R u19 (R u1 Z91 1) 19),(R Z1922 u97 97),(R u127 Z3252 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104)⟩,⟨(R u88 Z382 88),(R u60 (R u12 Z2262 12) 60),Z3706,(R (R (R Z7155 u40 40) u104 104) u116 116)⟩,⟨(R u79 Z748 79),(R u49 Z2549 49),Z5179,(R (R Z7798 u40 40) u104 104)⟩,⟨(R (R Z1550 u86 86) u96 96),Z2855,(R Z5958 u68 68),(R (R Z1550 u86 86) u96 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1960,Z3325,(R (R Z6860 u68 68) u116 116)⟩,⟨(R (R Z484 u26 26) u42 42),Z2351,Z3811,(R (R (R Z7265 u40 40) u82 82) u104 104)⟩,⟨(R u27 (R u19 Z934 19) 27),Z2700,(R (R Z5374 u22 22) u86 86),(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116)⟩,⟨(R (R Z1763 u97 97) u106 106),(R u113 Z2946 113),(R Z6154 u110 110),(R (R Z1763 u97 97) u106 106)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z2107 u33 33) u42 42),Z3493,(R (R Z6894 u40 40) u104 104)⟩,⟨(R u79 Z647 79),(R u127 (R u79 Z2437 79) 127),Z4871,Z7467⟩,⟨(R u88 Z1158 88),Z2774,(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u88 Z1158 88)⟩,⟨(R Z1813 u97 97),(R u63 Z3140 63),(R (R Z6634 u40 40) u104 104),(R Z1813 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1821,(R u127 Z3162 127),(R (R (R Z6642 u40 40) u104 104) u116 116)⟩,⟨Z284,(R (R Z2130 u97 97) u106 106),Z3505,(R Z6915 u82 82)⟩,⟨(R u79 Z659 79),(R (R (R (R Z2478 u16 16) u40 40) u64 64) u176 176),Z4900,(R (R Z7473 u40 40) u104 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z2779 u22 22),(R (R Z5411 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1893 u33 33),Z3218,(R Z6730 u68 68)⟩,⟨(R u79 Z335 79),Z2236,Z3645,Z7030⟩,⟨(R Z721 u110 110),(R u113 Z2531 113),Z5161,(R (R (R Z7751 u40 40) u104 104) u116 116)⟩,⟨Z1497,(R u63 Z2814 63),Z5831,Z1497⟩⟩,⟨⟨(R (R Z139 u68 68) u83 83),Z1931,(R u127 Z3259 127),(R Z6791 u68 68)⟩,⟨(R u1 Z415 1),(R (R (R Z2294 u76 76) u106 106) u124 124),Z3756,(R Z7170 u116 116)⟩,⟨(R u79 Z754 79),(R u113 Z2575 113),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R Z7808 u110 110)⟩,⟨(R Z1735 u33 33),(R (R (R (R Z2884 u24 24) u40 40) u64 64) u184 184),(R (R Z6018 u68 68) u116 116),(R Z1735 u33 33)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1976 u104 104) u110 110),Z3355,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116)⟩,⟨(R u79 Z556 79),Z2362,Z3847,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2731 113),(R (R Z5382 u22 22) u86 86),(R (R Z7832 u40 40) u104 104)⟩,⟨(R Z1789 u33 33),(R u90 Z2998 90),(R (R Z6506 u40 40) u104 104),(R Z1789 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1832,(R u127 Z3166 127),(R (R Z6650 u40 40) u104 104)⟩,⟨(R Z296 u86 86),Z2189,Z3557,(R (R Z7002 u40 40) u104 104)⟩,⟨Z689,(R (R Z2502 u104 104) u110 110),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),(R (R Z7705 u40 40) u104 104)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z2790,(R (R Z5754 u42 42) u106 106),(R u92 (R u90 Z1327 90) 92)⟩⟩,⟨⟨(R u1 Z44 1),Z1899,(R Z3227 u110 110),(R (R (R Z6741 u40 40) u68 68) u104 104)⟩,⟨(R u79 Z344 79),Z2241,Z3665,(R (R Z7130 u40 40) u104 104)⟩,⟨(R (R (R (R u15 (R Z741 u11 11) 15) u16 16) u31 31) u143 143),(R u49 Z2542 49),Z5167,(R (R Z7769 u40 40) u104 104)⟩,⟨(R u32 Z1504 32),(R u127 Z2837 127),(R (R Z5842 u42 42) u106 106),(R u32 Z1504 32)⟩⟩,⟨⟨(R u12 Z159 12),Z1941,(R u127 Z3293 127),(R (R (R Z6841 u40 40) u68 68) u104 104)⟩,⟨(R u65 Z437 65),(R Z2319 u173 173),Z3773,(R Z7243 u82 82)⟩,⟨(R u79 Z793 79),(R u113 Z2632 113),(R (R Z5353 u22 22) u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116)⟩,⟨Z1751,(R u49 Z2917 49),(R (R Z6075 u40 40) u104 104),Z1751⟩⟩,⟨⟨Z244,(R Z2024 u104 104),Z3380,(R Z6876 u68 68)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u140 140),(R Z2369 u42 42),Z3866,(R (R Z7284 u82 82) u116 116)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2743 113),(R (R Z5386 u22 22) u86 86),(R Z7852 u116 116)⟩,⟨Z1798,(R u127 Z3061 127),(R (R Z6544 u40 40) u104 104),Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1846,Z3194,(R (R Z6714 u68 68) u82 82)⟩,⟨Z300,Z2217,Z3613,(R (R (R Z7018 u40 40) u104 104) u110 110)⟩,⟨Z702,(R u49 Z2514 49),(R (R Z5087 u22 22) u86 86),(R (R (R Z7715 u40 40) u104 104) u116 116)⟩,⟨Z1447,(R Z2801 u86 86),Z5775,Z1447⟩⟩,⟨⟨(R u65 Z70 65),(R Z1918 u97 97),(R u127 Z3248 127),(R Z6747 u68 68)⟩,⟨Z354,(R u60 (R u12 Z2252 12) 60),Z3701,(R (R Z7152 u40 40) u104 104)⟩,⟨(R u79 Z745 79),(R u49 Z2546 49),(R (R Z5174 u42 42) u106 106),(R (R Z7780 u40 40) u104 104)⟩,⟨(R u90 Z1533 90),(R u127 Z2849 127),Z5865,(R u90 Z1533 90)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1946 u40 40) u166 166),Z3318,(R (R Z6853 u68 68) u116 116)⟩,⟨(R Z455 u89 89),(R Z2344 u110 110),Z3795,(R Z7256 u82 82)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z2653,(R (R Z5360 u22 22) u86 86),(R (R (R Z7824 u40 40) u104 104) u116 116)⟩,⟨(R (R Z1760 u97 97) u106 106),(R u49 (R u25 Z2932 25) 49),Z6126,(R (R Z1760 u97 97) u106 106)⟩⟩,⟨⟨Z269,Z2029,Z3488,(R (R Z6881 u68 68) u116 116)⟩,⟨(R u15 Z634 15),(R u63 (R u15 Z2417 15) 63),(R (R Z4795 u22 22) u86 86),(R Z7292 u82 82)⟩,⟨Z1129,Z2753,(R (R Z5394 u22 22) u86 86),Z1129⟩,⟨Z1808,(R (R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64) u188 188),(R (R Z6603 u40 40) u104 104),Z1808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z3201 u64 64) u190 190),(R Z6726 u68 68)⟩,⟨(R u15 Z314 15),Z2224,Z3637,Z7022⟩,⟨Z714,(R u113 Z2525 113),Z5153,(R (R Z7741 u40 40) u104 104)⟩,⟨Z1482,(R Z2805 u86 86),Z5807,Z1482⟩⟩,⟨⟨(R u1 Z92 1),(R Z1923 u97 97),(R u127 Z3253 127),(R (R Z6759 u68 68) u82 82)⟩,⟨(R u88 Z393 88),Z2273,Z3742,(R (R Z7156 u40 40) u104 104)⟩,⟨(R u79 Z749 79),(R u49 Z2550 49),Z5183,(R (R (R Z7799 u40 40) u104 104) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z2859,(R Z5970 u68 68),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z1969,Z3326,(R Z6861 u68 68)⟩,⟨(R u90 Z491 90),Z2352,Z3813,(R Z7267 u82 82)⟩,⟨(R u27 (R u19 Z935 19) 27),(R u49 Z2706 49),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R (R (R Z7828 u40 40) u104 104) u110 110)⟩,⟨Z1765,(R u113 Z2952 113),(R (R (R Z6206 u40 40) u82 82) u104 104),Z1765⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z2108 u33 33) u42 42),Z3495,(R Z6906 u82 82)⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z2443 79) 127),Z4872,(R (R Z7469 u40 40) u104 104)⟩,⟨(R u88 Z1159 88),(R Z2775 u22 22),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R u88 Z1159 88)⟩,⟨(R Z1814 u97 97),(R u127 Z3151 127),(R (R Z6635 u40 40) u104 104),(R Z1814 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1822,(R u127 Z3163 127),(R (R (R Z6643 u40 40) u104 104) u116 116)⟩,⟨Z288,(R (R Z2131 u97 97) u106 106),Z3517,(R (R Z6985 u40 40) u104 104)⟩,⟨(R u79 Z660 79),(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176),(R (R Z5078 u22 22) u86 86),(R (R Z7690 u40 40) u104 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z2781,(R (R Z5412 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1894 u33 33),Z3221,(R (R Z6731 u68 68) u82 82)⟩,⟨(R u79 Z340 79),Z2237,Z3649,(R (R (R Z7046 u40 40) u82 82) u104 104)⟩,⟨(R Z722 u110 110),(R u113 Z2534 113),Z5164,(R (R Z7752 u40 40) u104 104)⟩,⟨(R Z1499 u89 89),(R u63 Z2815 63),Z5834,(R Z1499 u89 89)⟩⟩,⟨⟨(R u12 Z146 12),Z1932,(R u127 Z3261 127),(R Z6829 u68 68)⟩,⟨(R u1 Z424 1),Z2295,Z3765,(R (R (R Z7195 u40 40) u82 82) u104 104)⟩,⟨(R u79 Z757 79),(R u49 Z2597 49),(R (R Z5323 u22 22) u86 86),(R Z7809 u116 116)⟩,⟨(R (R Z1736 u33 33) u42 42),(R u88 Z2889 88),Z6030,(R (R Z1736 u33 33) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z1977,Z3357,(R (R (R Z6867 u40 40) u68 68) u104 104)⟩,⟨(R (R Z562 u76 76) u91 91),Z2363,Z3848,(R (R (R Z7276 u40 40) u82 82) u104 104)⟩,⟨Z1063,(R u113 Z2732 113),(R (R (R (R Z5383 u22 22) u42 42) u86 86) u106 106),(R (R Z7843 u110 110) u116 116)⟩,⟨(R Z1791 u33 33),(R u90 Z3009 90),(R (R Z6507 u40 40) u104 104),(R Z1791 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1833,Z3177,(R (R Z6651 u40 40) u104 104)⟩,⟨(R Z297 u86 86),Z2191,Z3560,(R (R Z7009 u40 40) u104 104)⟩,⟨Z690,(R (R Z2504 u104 104) u110 110),(R (R Z5083 u22 22) u86 86),(R (R Z7712 u40 40) u104 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z2791,(R (R Z5768 u42 42) u106 106),(R u92 (R u90 Z1330 90) 92)⟩⟩,⟨⟨(R u1 Z45 1),Z1901,(R Z3228 u110 110),(R (R Z6744 u68 68) u110 110)⟩,⟨(R u79 Z346 79),Z2242,Z3666,(R (R Z7138 u40 40) u104 104)⟩,⟨(R u79 Z742 79),(R u49 Z2543 49),Z5168,(R (R Z7777 u40 40) u104 104)⟩,⟨(R u32 Z1516 32),(R u127 Z2840 127),(R (R Z5843 u42 42) u106 106),(R u32 Z1516 32)⟩⟩,⟨⟨(R Z164 u20 20),Z1942,(R u127 Z3298 127),(R Z6843 u68 68)⟩,⟨(R u65 Z441 65),Z2338,Z3774,(R (R (R Z7250 u40 40) u82 82) u104 104)⟩,⟨(R (R Z810 u76 76) u96 96),(R u113 Z2634 113),(R (R Z5354 u22 22) u86 86),(R (R Z7821 u40 40) u104 104)⟩,⟨Z1754,(R u49 Z2920 49),(R (R Z6076 u40 40) u104 104),Z1754⟩⟩,⟨⟨Z247,(R Z2025 u104 104),Z3417,(R (R (R Z6878 u68 68) u110 110) u116 116)⟩,⟨(R u15 Z621 15),(R Z2370 u42 42),Z3868,(R Z7285 u82 82)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u113 Z2744 113),(R (R Z5387 u22 22) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1799,(R (R Z3068 u91 91) u124 124),Z6564,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1866 u68 68) u104 104),Z3195,(R Z6721 u68 68)⟩,⟨(R u15 Z302 15),Z2218,Z3632,(R (R (R Z7019 u40 40) u104 104) u116 116)⟩,⟨Z705,(R u49 Z2515 49),Z5134,(R (R Z7716 u40 40) u104 104)⟩,⟨(R u25 Z1452 25),(R Z2802 u86 86),Z5795,(R u25 Z1452 25)⟩⟩,⟨⟨(R (R Z87 u68 68) u82 82),(R Z1919 u97 97),(R u127 Z3249 127),(R (R Z6753 u68 68) u82 82)⟩,⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R u60 Z2259 60),Z3703,(R (R Z7153 u40 40) u104 104)⟩,⟨(R u79 Z746 79),(R u49 Z2547 49),(R (R Z5177 u42 42) u106 106),Z7789⟩,⟨Z1536,(R u127 Z2850 127),Z5895,Z1536⟩⟩,⟨⟨(R u1 Z201 1),Z1956,Z3320,(R Z6854 u68 68)⟩,⟨Z459,(R Z2345 u110 110),Z3799,(R (R (R Z7258 u40 40) u82 82) u104 104)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R u60 Z2664 60),(R (R Z5362 u22 22) u86 86),(R (R Z7825 u40 40) u104 104)⟩,⟨(R Z1761 u97 97),(R u113 Z2940 113),(R (R Z6142 u40 40) u104 104),(R Z1761 u97 97)⟩⟩,⟨⟨(R Z270 u22 22),Z2083,Z3489,(R (R Z6882 u68 68) u116 116)⟩,⟨(R u79 Z645 79),(R u63 (R u15 Z2420 15) 63),(R (R Z4798 u22 22) u86 86),(R (R Z7446 u40 40) u104 104)⟩,⟨(R u19 Z1142 19),Z2755,(R (R Z5396 u22 22) u86 86),(R u19 Z1142 19)⟩,⟨Z1809,Z3124,(R (R Z6604 u40 40) u104 104),Z1809⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1871,Z3208,(R (R Z6727 u68 68) u110 110)⟩,⟨(R u15 Z320 15),Z2225,Z3639,(R Z7027 u110 110)⟩,⟨Z718,(R u113 Z2526 113),(R (R Z5158 u42 42) u106 106),(R (R Z7748 u40 40) u104 104)⟩,⟨(R Z1494 u89 89),Z2806,Z5810,(R Z1494 u89 89)⟩⟩,⟨⟨(R u19 (R u1 Z104 1) 19),Z1924,(R u127 Z3254 127),(R (R (R Z6761 u68 68) u82 82) u116 116)⟩,⟨(R (R Z401 u68 68) u104 104),(R (R Z2289 u106 106) u124 124),Z3745,(R (R Z7157 u40 40) u104 104)⟩,⟨(R u79 Z750 79),(R u49 Z2551 49),Z5186,(R (R (R Z7800 u40 40) u104 104) u116 116)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z2860,(R (R (R Z6002 u40 40) u68 68) u104 104),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1971 u104 104) u110 110),Z3327,(R (R (R Z6863 u40 40) u68 68) u104 104)⟩,⟨(R u90 Z502 90),Z2356,Z3817,(R (R (R Z7272 u40 40) u82 82) u104 104)⟩,⟨(R (R u19 (R Z940 u17 17) 19) u20 20),(R u49 Z2707 49),(R (R Z5378 u22 22) u86 86),(R (R (R Z7829 u40 40) u104 104) u110 110)⟩,⟨(R Z1786 u33 33),(R u113 Z2955 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1786 u33 33)⟩⟩,⟨⟨Z275,(R Z2109 u33 33),Z3496,(R Z6907 u82 82)⟩,⟨(R u79 Z656 79),(R u127 (R u79 Z2446 79) 127),Z4875,(R (R (R Z7470 u40 40) u104 104) u110 110)⟩,⟨(R Z1181 u83 83),(R Z2776 u22 22),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R Z1181 u83 83)⟩,⟨(R Z1815 u97 97),(R u127 Z3152 127),(R (R (R Z6638 u40 40) u104 104) u110 110),(R Z1815 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1827,(R u127 Z3164 127),(R (R Z6647 u40 40) u104 104)⟩,⟨Z291,(R (R Z2133 u97 97) u106 106),Z3521,(R Z6989 u116 116)⟩,⟨Z671,Z2499,(R (R Z5079 u22 22) u86 86),Z7692⟩,⟨(R (R u25 (R Z1260 u17 17) 25) u26 26),Z2782,(R (R Z5414 u22 22) u86 86),(R (R u25 (R Z1260 u17 17) 25) u26 26)⟩⟩,⟨⟨(R u1 Z42 1),(R Z1896 u33 33),(R Z3224 u110 110),(R Z6738 u68 68)⟩,⟨(R u79 Z341 79),Z2238,Z3651,(R (R Z7075 u40 40) u104 104)⟩,⟨(R Z723 u110 110),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z5165 u42 42) u106 106),(R (R Z7753 u40 40) u104 104)⟩,⟨Z1500,(R u63 Z2826 63),(R (R Z5838 u42 42) u106 106),Z1500⟩⟩,⟨⟨Z148,Z1933,(R u127 Z3263 127),(R (R (R Z6832 u40 40) u68 68) u104 104)⟩,⟨(R u25 (R u1 Z426 1) 25),Z2300,Z3769,(R Z7238 u82 82)⟩,⟨(R u79 Z786 79),(R u49 (R u19 Z2598 19) 49),(R (R Z5324 u22 22) u86 86),(R (R Z7818 u40 40) u104 104)⟩,⟨(R (R Z1737 u33 33) u42 42),(R u88 Z2900 88),Z6064,(R (R Z1737 u33 33) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2001 u40 40) u167 167),Z3375,(R (R (R Z6868 u40 40) u68 68) u104 104)⟩,⟨(R u12 Z580 12),Z2364,Z3849,(R (R (R Z7277 u40 40) u82 82) u104 104)⟩,⟨Z1069,(R u113 Z2733 113),(R (R Z5384 u22 22) u86 86),(R Z7844 u110 110)⟩,⟨Z1796,(R (R Z3012 u106 106) u124 124),(R (R Z6542 u40 40) u104 104),Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1834,Z3182,(R Z6706 u116 116)⟩,⟨(R Z298 u86 86),(R (R (R Z2212 u11 11) u59 59) u171 171),Z3561,(R (R Z7016 u40 40) u104 104)⟩,⟨Z691,(R Z2505 u104 104),(R (R Z5084 u22 22) u86 86),(R (R Z7713 u40 40) u104 104)⟩,⟨(R u90 Z1333 90),Z2793,(R (R Z5770 u42 42) u106 106),(R u90 Z1333 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1905,(R Z3229 u110 110),(R (R Z6745 u68 68) u116 116)⟩,⟨Z349,(R u12 Z2249 12),Z3670,(R (R Z7145 u40 40) u104 104)⟩,⟨(R u79 Z743 79),(R u49 Z2544 49),(R (R Z5172 u42 42) u106 106),(R (R (R Z7778 u40 40) u104 104) u110 110)⟩,⟨(R (R Z1525 u22 22) u26 26),(R u127 Z2846 127),(R (R Z5847 u42 42) u106 106),(R (R Z1525 u22 22) u26 26)⟩⟩,⟨⟨Z194,Z1943,(R (R Z3316 u96 96) u124 124),(R (R (R Z6849 u40 40) u68 68) u104 104)⟩,⟨(R u65 Z447 65),(R Z2342 u110 110),Z3793,(R Z7252 u82 82)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z2645 u83 83) u116 116),(R (R Z5355 u22 22) u86 86),(R (R Z7822 u40 40) u104 104)⟩,⟨Z1757,(R u49 (R u25 Z2921 25) 49),Z6096,Z1757⟩⟩,⟨⟨Z256,(R Z2027 u104 104),Z3418,(R (R Z6879 u68 68) u110 110)⟩,⟨(R u15 Z622 15),(R Z2373 u42 42),(R (R Z4789 u22 22) u86 86),(R (R Z7290 u82 82) u116 116)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u113 Z2745 113),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1800,(R u60 Z3085 60),(R (R Z6574 u40 40) u104 104),Z1800⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z1867 u68 68) u104 104) u116 116),Z3196,(R Z6723 u68 68)⟩,⟨(R u15 Z308 15),Z2219,Z3633,(R (R Z7020 u40 40) u104 104)⟩,⟨Z708,(R u49 Z2518 49),Z5149,(R (R Z7717 u40 40) u104 104)⟩,⟨(R (R Z1471 u31 31) u157 157),(R Z2803 u86 86),(R (R Z5797 u42 42) u106 106),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1920 u97 97),(R u127 Z3250 127),(R (R Z6754 u68 68) u82 82)⟩,⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R u60 (R u12 Z2261 12) 60),Z3704,(R (R (R Z7154 u40 40) u104 104) u110 110)⟩,⟨(R u79 Z747 79),(R u49 Z2548 49),Z5178,(R (R Z7797 u40 40) u104 104)⟩,⟨(R u90 Z1545 90),(R u127 Z2852 127),(R Z5954 u68 68),(R u90 Z1545 90)⟩⟩,⟨⟨(R u1 Z206 1),Z1957,Z3324,(R (R (R Z6856 u40 40) u68 68) u104 104)⟩,⟨(R u12 Z460 12),Z2350,Z3810,(R Z7260 u82 82)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R Z2670 u20 20),(R (R Z5373 u22 22) u86 86),(R (R Z7826 u40 40) u104 104)⟩,⟨(R (R Z1762 u97 97) u106 106),(R u113 Z2943 113),(R (R Z6143 u40 40) u104 104),(R (R Z1762 u97 97) u106 106)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z2104 u33 33) u42 42),Z3491,(R Z6884 u82 82)⟩,⟨(R u79 Z646 79),(R u63 (R u15 Z2421 15) 63),Z4867,(R (R Z7461 u40 40) u104 104)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u151 151),Z2767,(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R (R (R Z1153 u24 24) u31 31) u151 151)⟩,⟨(R Z1812 u97 97),(R u63 Z3125 63),(R Z6614 u110 110),(R Z1812 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1873,Z3212,(R (R Z6728 u68 68) u116 116)⟩,⟨(R u79 Z328 79),Z2229,Z3641,(R Z7028 u116 116)⟩,⟨(R Z719 u110 110),(R u113 Z2527 113),Z5159,(R (R Z7749 u40 40) u104 104)⟩,⟨(R Z1495 u89 89),(R u63 Z2808 63),Z5813,(R Z1495 u89 89)⟩⟩,⟨⟨(R u65 Z127 65),Z1929,(R u127 Z3256 127),(R (R (R Z6786 u40 40) u68 68) u104 104)⟩,⟨Z406,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3746,(R Z7164 u116 116)⟩,⟨(R u79 Z751 79),(R u113 Z2572 113),Z5189,(R (R Z7801 u40 40) u104 104)⟩,⟨Z1712,(R (R (R Z2881 u24 24) u64 64) u184 184),(R (R (R Z6003 u40 40) u68 68) u104 104),Z1712⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1972 u104 104) u110 110),Z3351,(R (R (R Z6864 u40 40) u68 68) u104 104)⟩,⟨(R (R Z507 u76 76) u106 106),Z2357,Z3823,(R (R (R Z7273 u40 40) u82 82) u104 104)⟩,⟨Z1038,(R u49 Z2719 49),(R (R Z5379 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116)⟩,⟨(R Z1787 u33 33),Z2965,(R (R Z6322 u40 40) u104 104),(R Z1787 u33 33)⟩⟩,⟨⟨Z277,Z2121,Z3498,(R (R (R Z6910 u40 40) u82 82) u104 104)⟩,⟨(R u79 Z657 79),(R u127 (R u79 Z2447 79) 127),Z4894,(R (R (R Z7471 u40 40) u104 104) u116 116)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z2777 u22 22),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1817 u97 97),(R u127 Z3153 127),(R (R (R Z6639 u40 40) u104 104) u110 110),(R Z1817 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15419 ok15419)
