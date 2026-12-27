import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952513) (lf 1099008059235991588) (lf 57349)) (node (lf 12953329809) (lf 1135014319756378152) (lf 12953329809) (lf 12953329809)) (node (lf 15637979273) (lf 136350717116456) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803241) (lf 129757338239012) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342520453) (lf 3162419) (lf 111063023042616) (lf 11342520453)) (node (lf 58827026571307) (lf 102265520816186) (lf 58827026571307) (lf 58827026571307)) (node (lf 981902380672499858) (lf 864786791604420654) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946257) (lf 1004418178241675324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422740499) (lf 3211609) (lf 846777890921480248) (lf 3422740499)) (node (lf 101717107957927) (lf 6862891436130552741904) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 8265006138411358617658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 74772696563720) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 92369916026920) (lf 9003002015344788996178) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 95667980976156) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 8855446081551400173658) (lf 1892515) (lf 1892515)) (node (lf 139105067245789) (lf 909808494495481876) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3375377) (lf 7231970444888118886438) (lf 1204363)) (node (lf 10773348921001831055364) (lf 1135001675037114412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 8043744278822639026216) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3522875) (lf 129754989428796) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 1008911880586788928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076821) (lf 117660227125306) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 3490145) (lf 9002893916859104002108) (lf 10182981046450943836164)) (node (lf 1405189058262908968) (lf 95667175669776) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12839492374438441861204) (lf 1135012667535818816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445950943288) (lf 9127526408) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684894365) (lf 107212048072720) (lf 12684894365) (lf 12684894365)) (node (lf 1564859) (lf 8264979100320919928860) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 909832137216704520) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513899808129212) (lf 909820588183601188) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1220741) (lf 3473693) (lf 8707854085975643488294) (lf 1220741)) (node (lf 6715398561535624495238) (lf 13826023502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806795) (lf 119858310889516) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484331) (lf 13557555274) (lf 16980484331) (lf 16980484331))) (node (node (lf 1417373) (lf 3342661) (lf 13556645962) (lf 1417373)) (node (lf 11142328850567594852366) (lf 117660831105108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151174) (lf 123159127523406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 1099000918181838922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 3244397) (lf 1062952873400926268) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 7600923328666862616592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 8855401038958056620110) (lf 778327) (lf 778327)) (node (lf 1153058410315186360) (lf 882786895388770324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 516111) (lf 878304192388087836) (lf 516111) (lf 516111)) (node (lf 1597507) (lf 1080949679992766492) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118569510) (lf 860285395295158292) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2105583) (lf 846774590507466788) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3375401) (lf 8707709972986590625834) (lf 11208417415)) (node (lf 10920724715757726105608) (lf 16912769148) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62127843434513) (lf 8855364991469339918380) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 15839256684) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3244369) (lf 134154512400466) (lf 1187857)) (node (lf 102816619585683) (lf 1008926176385433690) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549291054346977364) (lf 131956025983066) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1135043461982863588) (lf 129755190755416) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402568) (lf 3506553) (lf 1062957271447437380) (lf 101165808402568)) (node (lf 35738222026797) (lf 9150548910053085855760) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668512) (lf 1080983764853276756) (lf 140752589668512) (lf 140752589668512)) (node (lf 9298289549712696230074) (lf 9932767252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 774711505823563816) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 7600833269868454576168) (lf 1613957) (lf 1613957)) (node (lf 13282196222757368004648) (lf 1826852) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 8658067553) (lf 1044942872669356068) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 97867675353126) (lf 90119)) (node (lf 303139) (lf 837764099630121004) (lf 303139) (lf 303139)) (node (lf 127556637982856) (lf 837761895305265192) (lf 127556637982856) (lf 127556637982856)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 3359031) (lf 120958627840056) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 981891933633462330) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076883) (lf 1135002771931168814) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577312605488510992464) (lf 1004411581708681284) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 3391835) (lf 9002857885863061717048) (lf 10134659219)) (node (lf 135801968418983) (lf 8264843985735028801552) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 8265105217603160948794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 747672310840082440) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 878294295977984016) (lf 1099008059235991640) (lf 51131384569877)) (node (lf 139100905906333) (lf 105563585773596) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 9298276037806919712880) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 9002956945263654748180) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3522833) (lf 8560136018197622521894) (lf 1597587)) (node (lf 56628003282983) (lf 927848737299611694) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906463941) (lf 8855446054063609479208) (lf 15906463941) (lf 15906463941)) (node (lf 62129722712109) (lf 1098983323848310826) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1187979) (lf 3375425) (lf 13153992772) (lf 1187979)) (node (lf 59926403964965) (lf 113262784577614) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 138550948364346) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 122608834773062) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678521843716) (lf 3309923) (lf 909830484728037436) (lf 1243039678521843716)) (node (lf 12416639145) (lf 113259361976336) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 8855446067257749012544) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955257345633878072) (lf 134149546344456) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730837) (lf 1008895936393117712) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 864776895999770652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 1004418174752014344) (lf 16443580645) (lf 16443580645)) (node (lf 1056887) (lf 12348489764) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 107763548586026) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 138550008840236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 1826896) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3260743) (lf 129755928952906) (lf 5301739535)) (node (lf 131403384971407) (lf 131948912214051) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 14362001492) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867109) (lf 122610311200848) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 3482023) (lf 9003002003250161090620) (lf 14429905047)) (node (lf 138001394393267) (lf 9298023783451228373008) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 9150566958536455831630) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 1098959680723779604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 89620667334684) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 9150548916650155622428) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 891794096455729172) (lf 15638257831) (lf 15638257831)) (node (lf 2056431) (lf 891816085010481188) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3244331) (lf 101167015591986) (lf 1122313)) (node (lf 101716168335497) (lf 927848737836482614) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099088) (lf 9298122878036193493036) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449731119) (lf 16376389748) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225023080250851336) (lf 3162451) (lf 16375513176) (lf 1225023080250851336)) (node (lf 837769598262853778) (lf 1135026963804553306) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 138555110105316) (lf 1062972122370768988) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 6107144219) (lf 3375485) (lf 9003056050843736145988) (lf 6107144219)) (node (lf 68723570860077) (lf 9298167898639304491024) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 1117015860944044116) (lf 876647) (lf 876647)) (node (lf 70926889492573) (lf 127553281785876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346525) (lf 819747502097350696) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 8855211866882985787432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 122608163455012) (lf 16175145191) (lf 16175145191)) (node (lf 8658034753) (lf 111056580591652) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 108862791794726) (lf 1138821)) (node (lf 1368227) (lf 963864889196724268) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 927833887852838952) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 1004413778718703654) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3178809) (lf 107764756545596) (lf 5033517067)) (node (lf 102815948431499) (lf 1080971125435793466) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 12214501430) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 122608700489796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 3539291) (lf 945857082723811384) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7600815242275805528080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 8043708263219759530048) (lf 53332555816989) (lf 53332555816989)) (node (lf 2039929) (lf 97865662087176) (lf 2039929) (lf 2039929))) (node (node (lf 10537361557) (lf 13087408144) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401632412) (lf 119857237147676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 1004393985495842824) (lf 1876069) (lf 1876069)) (node (lf 141304224522429) (lf 9003001981259928535060) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 8707745999584586399782) (lf 2483101701)) (node (lf 56628540203047) (lf 1008913530592428078) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941707) (lf 9298239969427482083368) (lf 1941707) (lf 1941707)) (node (lf 110016824881924623630630956) (lf 14966784056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537279621) (lf 3506497) (lf 127556503011396) (lf 10537279621)) (node (lf 1351139265865949220) (lf 1008919577168183374) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 102762974726248130400632900) (lf 119859653066816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 111063492853834) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 3539303) (lf 103359999246396) (lf 1237015)) (node (lf 136902151184553) (lf 123154966773776) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980386013) (lf 963883575726997582) (lf 16980386013) (lf 16980386013)) (node (lf 141303956283625) (lf 9002893888271801679880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270359) (lf 1134996725959720976) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 9298023790048298139676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1062954524547579912) (lf 16443547845) (lf 16443547845)) (node (lf 1007727) (lf 13556596772) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 115460130095146) (lf 4764917767)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532684431) (lf 9150404810258172526636) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 778328) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745239183) (lf 3195211) (lf 14764703824) (lf 11745239183)) (node (lf 1071961176664260750) (lf 981902379597906006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951382) (lf 16643981396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582389332) (lf 122609640079442) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805747849) (lf 3195253) (lf 8707773037675025088580) (lf 10805747849)) (node (lf 138001260109995) (lf 963849490866536464) (lf 138001260109995) (lf 138001260109995)) (node (lf 106389051217826615441096736) (lf 9298167932724164952142) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980599019) (lf 747678907909849108) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 981891931620196380) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8855446047466539712540) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927)) (node (lf 2023647) (lf 103359999082532) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1188972292462395396) (lf 3391789) (lf 115460666966066) (lf 1188972292462395396)) (node (lf 101166412513416) (lf 1008906383028650038) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 105564793733166) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 1004413779524010034) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3342675) (lf 129757942218856) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 1117015865977405536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 138555109113976) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147479) (lf 81372987424776) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 3506557) (lf 1098987168514900038) (lf 10537361547)) (node (lf 68723839311901) (lf 7084306414808068325404) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1135043453861691476) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 846758099712180244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092321) (lf 927848736896958504) (lf 6510092321) (lf 6510092321)) (node (lf 15503843527) (lf 100066832859176) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 122609103093796) (lf 15638257833) (lf 15638257833)) (node (lf 17249050873) (lf 120952453791780) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 120957419880486) (lf 1138823)) (node (lf 55528357437477) (lf 1008913530458210348) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698537163) (lf 1008898681950863400) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819))) (node (node (lf 1400971) (lf 3391803) (lf 115461338054716) (lf 1400971)) (node (lf 129204361715851) (lf 927847087293972544) (lf 129204361715851) (lf 129204361715851)) (node (lf 46734814781461) (lf 136351656640566) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 122608700555332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161436819) (lf 3375457) (lf 9003074058645175894072) (lf 14161436819)) (node (lf 66524816023607) (lf 8855193839290336739344) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 981890277923520576) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528306077753) (lf 108860778528776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832345243) (lf 864780748316999696) (lf 14832345243) (lf 14832345243)) (node (lf 516155) (lf 138548935098396) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 860288693024784392) (lf 7047258149) (lf 7047258149)) (node (lf 139104127525053) (lf 990883183660941348) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3227927) (lf 9002956955159259398182) (lf 4630814725)) (node (lf 127005338443943) (lf 13087752250) (lf 127005338443943) (lf 127005338443943)) (node (lf 1941725) (lf 105564659515436) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314358828) (lf 13154115652) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1417361) (lf 3195205) (lf 13288276038) (lf 1417361)) (node (lf 129754989961386) (lf 1117005968225271886) (lf 129754989961386) (lf 129754989961386)) (node (lf 65426915254355) (lf 138551351017536) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880243) (lf 122609103208522) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237139) (lf 3309929) (lf 945859281747066940) (lf 1237139)) (node (lf 1531963) (lf 819734302656217104) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 1117005965339295822) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153058410315284712) (lf 8560280116893024223240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221199) (lf 10940022812) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 8855364982673246896156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 909407) (lf 14764703780) (lf 909407) (lf 909407)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 129753781469226) (lf 11208302727)) (node (lf 31338833158153) (lf 16644333688) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 864785692092792876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484269) (lf 14967079004) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 3490127) (lf 14093582418) (lf 11745222791)) (node (lf 63225878470707) (lf 1080981571400237142) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 131955757547606) (lf 66526426882133) (lf 66526426882133)) (node (lf 13724936103172250566740) (lf 1099000918718709842) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 828750302433935496) (lf 3252619) (lf 8117513256112264724548) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 1116971880478834704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 1008923970718318676) (lf 140752589668572) (lf 140752589668572)) (node (lf 16846315707) (lf 97866467393556) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 1116982328255512604) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 94569274638376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 122606955348004) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445859000902036996286) (lf 1098981670956531748) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11342520455) (lf 3408175) (lf 129754318340146) (lf 11342520455)) (node (lf 127555698237576) (lf 1135007172595253302) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953375891) (lf 136351119769646) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 1004411580903374904) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3408215) (lf 9003001997752602951730) (lf 1543675923)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 8265123229802647207990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 9002677715489687502856) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 3408255) (lf 134148203937872) (lf 14698111123)) (node (lf 106115557187741) (lf 8855193845887406506012) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 9298140915524447191126) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672121417788) (lf 8117450179329202356244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 1008913530189774888) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 11274977320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 14965997604) (lf 16712016101) (lf 16712016101)) (node (lf 17249018097) (lf 1044956066809085988) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 93469628776486) (lf 90117)) (node (lf 15100813457) (lf 11544059948) (lf 15100813457) (lf 15100813457)) (node (lf 15570878660) (lf 138549740404776) (lf 15570878660) (lf 15570878660)) (node (lf 16175145129) (lf 134155384815652) (lf 16175145129) (lf 16175145129))) (node (node (lf 1122437) (lf 3227955) (lf 12348686392) (lf 1122437)) (node (lf 32438613270539) (lf 107214866645050) (lf 32438613270539) (lf 32438613270539)) (node (lf 1089988771729391762) (lf 927837186387722286) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913489) (lf 1099000917242314812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570224147) (lf 3277145) (lf 8117414170323392626744) (lf 5570224147)) (node (lf 135802102669491) (lf 7084252365015470014480) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 9150449853951027707962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130743) (lf 990866690986508296) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1335363) (lf 9003074072938827055186) (lf 1286173)) (node (lf 106115557073053) (lf 783712102706954268) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 139105067245757) (lf 945837291514511380) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3408145) (lf 7453331373773036159014) (lf 1335435)) (node (lf 10773348923200854310916) (lf 11678277678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 8265105207707556298792) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 945860936517435434) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3178813) (lf 134153036005436) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 1080969474624847936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 123157785346106) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 909835982755938374) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243039678521843730) (lf 3514795) (lf 891816085681651772) (lf 1243039678521843730)) (node (lf 1405189058732695592) (lf 100065222246416) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 12839492372788973043740) (lf 8043744292016778559552) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950812216) (lf 120955406614536) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832378013) (lf 963877532305375248) (lf 14832378013) (lf 14832378013)) (node (lf 1564855) (lf 9150422815860589019164) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 909801897895477256) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 93463857414180) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1613957) (lf 3490077) (lf 97867943788586) (lf 1613957)) (node (lf 8486322024707362447522) (lf 1335380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 123156845821996) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 655423) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907479498884) (lf 3162439) (lf 13556711498) (lf 774704907479498884)) (node (lf 11142328850567594819598) (lf 119859854393428) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 131955220676686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 115461539381328) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 3285391) (lf 1098981670956761148) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 864770298930003984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 1153058410180968632) (lf 81369229459476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 778255) (lf 864780749122306076) (lf 778255) (lf 778255)) (node (lf 565315) (lf 1116978477548601372) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 801722103908155412) (lf 16040927463) (lf 16040927463)) (node (lf 2105567) (lf 101160975794212) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 882798991359115306) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 16913031292) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 62128917192721) (lf 1008900880974118956) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 15838576735) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361898505) (lf 3260753) (lf 14764703832) (lf 44531361898505)) (node (lf 133603213631667) (lf 1080983768276009050) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510676) (lf 136354072559706) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 138555110105330) (lf 129757338239064) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 101165808386184) (lf 3539321) (lf 1098986069003272260) (lf 101165808386184)) (node (lf 35738222026781) (lf 8265123208911926280208) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1117012562409111636) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 115458653700116) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 878297596123529256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 774711500521963560) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 122607492284452) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 8658067521) (lf 1062957271447273508) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 101166210285606) (lf 155655)) (node (lf 319523) (lf 864785697394393132) (lf 319523) (lf 319523)) (node (lf 15570878600) (lf 864783493069537320) (lf 15570878600) (lf 15570878600)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342585993) (lf 3424567) (lf 127555697705016) (lf 11342585993)) (node (lf 102816082665643) (lf 1008908582051905594) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972369477) (lf 8265123225404600696878) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242064) (lf 909834889686761540) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403094675) (lf 3440987) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8855139796094808195088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 8117315064743311228936) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 774708755769425936) (lf 9003074085033454960744) (lf 85837127663781805736280084)) (node (lf 864795044787617948) (lf 113260167282716) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990819) (lf 105012487553032) (lf 1990819) (lf 1990819)) (node (lf 141304224719069) (lf 990873288056700948) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3424531) (lf 8707709970787567370278) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 107214061338670) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663173) (lf 9150593959243499175976) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 12819251250) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611119755) (lf 3408193) (lf 115461874925636) (lf 11611119755)) (node (lf 59927477723179) (lf 963883583041880142) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 113262583201856) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896947) (lf 990900776048754758) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 3342691) (lf 8117477222917199183932) (lf 10537312403)) (node (lf 136901614297257) (lf 9664364560) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353243) (lf 9150593972437638709312) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 8560136001704948105224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832607389) (lf 1008913528579162128) (lf 14832607389) (lf 14832607389)) (node (lf 11806492703664705601592) (lf 8043645193033766928412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 74773166751752) (lf 15638241477) (lf 15638241477)) (node (lf 1056879) (lf 12616957988) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 108863060230186) (lf 2617319431)) (node (lf 1384489) (lf 14631067738) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 6863008545114027376684) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 14094426194) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301985295) (lf 3293511) (lf 134153975529546) (lf 5301985295)) (node (lf 131403384938639) (lf 131954482479188) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 14630469716) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 129757338239056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659209) (lf 3506545) (lf 9003056046445689634876) (lf 10134659209)) (node (lf 103916399583387) (lf 927820693713305616) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 9298140911126400680014) (lf 1827023) (lf 1827023)) (node (lf 8255266907) (lf 91269397528596) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319055) (lf 107212853379100) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047)) (node (lf 2056415) (lf 909830483788398628) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293831) (lf 3309867) (lf 103366038880306) (lf 22541129293831)) (node (lf 128105521160359) (lf 100066497560630) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271053890756624) (lf 8855446056262632734764) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023081257508878) (lf 3227987) (lf 127558113624156) (lf 1225023081257508878)) (node (lf 1089973376620322978) (lf 1135026965952036954) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 138553498501216) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 1098999263142838335) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 3391869) (lf 9003074065242245660740) (lf 3959644179)) (node (lf 68723570860061) (lf 9150666003643397701648) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1135030259721961556) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 129752305074196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 837761900606865448) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 9150359772062875484200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 122608700391460) (lf 132506789404841) (lf 132506789404841)) (node (lf 8657969249) (lf 5906235428) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 11140726822) (lf 1204357)) (node (lf 1400995) (lf 981879287706239020) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8265069178910537269288) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1004418176765280294) (lf 16846266603) (lf 16846266603))) (node (node (lf 9814001136677396004875) (lf 3211577) (lf 108864268189756) (lf 9814001136677396004875)) (node (lf 129205167038635) (lf 1116994973108994106) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 117659958689846) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347177) (lf 945863680263340100) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 3244381) (lf 990893079266000952) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 756683907872915472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 8265069192104676802624) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440295481) (lf 101164197019656) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186389) (lf 878301992559493136) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135011022429847708) (lf 123155772080156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315726437) (lf 860280996443275272) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527069) (lf 11140382756) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 12215148598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 95669054717996) (lf 15906611397) (lf 15906611397)) (node (lf 13429734148749317144620) (lf 12819333180) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187973) (lf 3522881) (lf 129755526299716) (lf 1187973)) (node (lf 12684992683) (lf 1008919579315667022) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 122609103142986) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659591) (lf 3178857) (lf 1044938474622943292) (lf 5838659591)) (node (lf 16711688377) (lf 131951059927056) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 981897974504915022) (lf 15101304989) (lf 15101304989)) (node (lf 141303956283577) (lf 945830694042075144) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270351) (lf 1135014318145765392) (lf 270351) (lf 270351)) (node (lf 106115557171361) (lf 927827290783072284) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611204) (lf 1062924286098661384) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1007711) (lf 655396) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 11409227818) (lf 4765048839)) (node (lf 31338833174537) (lf 16107462768) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 7084387488397454164012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484325) (lf 1826904) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892722831) (lf 3244363) (lf 15570108496) (lf 13892722831)) (node (lf 1071961176664227982) (lf 1008923975214694486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 16912449620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724936103172250681428) (lf 1004423677276291154) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12416458901) (lf 3277173) (lf 945863679390908484) (lf 12416458901)) (node (lf 138001260044443) (lf 981863889644453904) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 9150666037728258162766) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599003) (lf 9002758786880050085908) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 1008895937198424092) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1098983322371915796) (lf 15503777959) (lf 15503777959)) (node (lf 2023615) (lf 990895278289027108) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1188972292932182020) (lf 3457325) (lf 11946098738) (lf 1188972292932182020)) (node (lf 127555698237606) (lf 1008913531129298998) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 11677630510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 105015306551346) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 3375445) (lf 134155988795496) (lf 10805715081)) (node (lf 1499191) (lf 1135030262339436640) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 837769591886659638) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 3539325) (lf 9003002008747719229510) (lf 12550643867)) (node (lf 68723570745373) (lf 756690504942682140) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 8265123247394833252438) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 9002857866071852417044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 107213658685480) (lf 1319069) (lf 1319069)) (node (lf 13893165191) (lf 102265856147496) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 14965932068) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249050865) (lf 127550328864804) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 127554489745446) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1080958479508570156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772278987) (lf 1080956277062533160) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 12819185706) (lf 16040943787) (lf 16040943787))) (node (node (lf 1663115) (lf 3440955) (lf 12617187388) (lf 1663115)) (node (lf 6862972516324592599178) (lf 927848738507571264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 138550679928886) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541484) (lf 990899676537126980) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 882808886963765308) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 94567664025616) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 1008911876090396736) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528305946681) (lf 111059801817096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805813397) (lf 927831143100301328) (lf 10805813397) (lf 10805813397)) (node (lf 516151) (lf 819740899725983772) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 882810539452432392) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131228) (lf 1062940778772611108) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3375389) (lf 1044926379995103270) (lf 1122437)) (node (lf 100616656707719) (lf 12886237248) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682628) (lf 113261241024556) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091627) (lf 14966882372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119749) (lf 3227973) (lf 120959567364166) (lf 11611119749)) (node (lf 1433647) (lf 1117005970372755534) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 13825114190) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237127) (lf 3342697) (lf 8117513251714218213436) (lf 1237127)) (node (lf 33539064487979) (lf 7084387473004291375120) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1135020364117213262) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 9932406804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778267) (lf 13087506460) (lf 778267) (lf 778267)) (node (lf 9445602264933595545760) (lf 963856087936303132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798663) (lf 12819005460) (lf 7986798663) (lf 7986798663)) (node (lf 115457138689183988937637950) (lf 15570108452) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 134151828045866) (lf 13355786375)) (node (lf 57728185999397) (lf 16643981379) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 9150449846254446313516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 15570821224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706439) (lf 3539279) (lf 120960372670546) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 1117010368419266646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769431) (lf 136353804124246) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028083) (lf 120952655151192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970997764232) (lf 3375481) (lf 8707809066472044118084) (lf 87970997764232)) (node (lf 9224227824150619963546) (lf 1134986279256752144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 1080981565829988436) (lf 123709958095008) (lf 123709958095008)) (node (lf 16846250203) (lf 101165002326036) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 1116999920441557020) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 6715389554328785485864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 516132) (lf 66528037642281) (lf 66528037642281)) (node (lf 2105473) (lf 945863679390810148) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122439) (lf 3440943) (lf 103366441533496) (lf 1122439)) (node (lf 1400875) (lf 864793393975787578) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 138550143057966) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 1004418177973239864) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3424599) (lf 7305757431078695960632) (lf 1812111379)) (node (lf 65424633258007) (lf 1135039060579942512) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 9150593966940080570422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 9127100424) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 3473791) (lf 990907372917162066) (lf 12550627467)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 8707745989688981749780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319057) (lf 1080956280485314600) (lf 1319057) (lf 1319057)) (node (lf 15637995717) (lf 119858042454056) (lf 15637995717) (lf 15637995717)) (node (lf 136904835899561) (lf 122610311200804) (lf 136904835899561) (lf 136904835899561)) (node (lf 17249018081) (lf 1098999263142838308) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155653) (lf 9482761497348356702400) (lf 6936741474914936373286) (lf 155653)) (node (lf 15101075617) (lf 13087637548) (lf 15101075617) (lf 15101075617)) (node (lf 13289160840) (lf 8264961092519480180776) (lf 13289160840) (lf 13289160840)) (node (lf 16712016041) (lf 12819152934) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520453) (lf 3309875) (lf 115461069619256) (lf 11342520453)) (node (lf 58827831877675) (lf 963877535123947578) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089990970752647314) (lf 963865983540953134) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695761) (lf 891820491177246788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3293529) (lf 8560136028093227171896) (lf 5570453523)) (node (lf 101717107859607) (lf 7600761199080276983824) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 9298023806540972556346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 91268592222216) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537051025429) (lf 734172510832263184) (lf 1098999263142838360) (lf 33537051025429)) (node (lf 139101174472877) (lf 100066027552796) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925315) (lf 9150666047623862812768) (lf 1925315) (lf 1925315)) (node (lf 139105067180221) (lf 8117513229723985657876) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597579) (lf 3457297) (lf 846767995316830246) (lf 1597579)) (node (lf 1368103) (lf 13087653934) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9150548923247225389096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 1004418177033715754) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3277117) (lf 108864805060676) (lf 13624500363)) (node (lf 1417261) (lf 1135012670153392192) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 131953878499386) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255348851) (lf 1004418178912763974) (lf 8255348851) (lf 8255348851))) (node (node (lf 1243039678052057092) (lf 3539297) (lf 8707755018878469062716) (lf 1243039678052057092)) (node (lf 12953526455) (lf 102264245534736) (lf 12953526455) (lf 12953526455)) (node (lf 12839492374438441811996) (lf 8265105220901695832128) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643491687329514818043960) (lf 127552476479496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12684861589) (lf 981874338628845584) (lf 12684861589) (lf 12684861589)) (node (lf 1564847) (lf 9297996768450533867548) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 105012487913480) (lf 6778560549) (lf 6778560549)) (node (lf 9445872510601273245884) (lf 93464394285092) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 101166478721066) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1597524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 131952938975276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 1564752) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 3211591) (lf 120959835799626) (lf 1171471)) (node (lf 96218744414351) (lf 123156241842260) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 136353267253326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306159701) (lf 122609640030288) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 3375473) (lf 8560280145480326545468) (lf 12282159239)) (node (lf 103916399648939) (lf 8265006115321614434320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 945837291111481364) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 927831143905607708) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1134992876326518812) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 828743701672427540) (lf 16577798375) (lf 16577798375)) (node (lf 2105535) (lf 990893079265738788) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 1098971775352111146) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 864791194952532022) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756686) (lf 1080958476085788716) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584210991) (lf 16376127604) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 3293521) (lf 15570108504) (lf 1224996691971784712)) (node (lf 133602945163411) (lf 1080983770423492698) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297302) (lf 138553095848026) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136355885498596) (lf 134148203937855) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1269787) (lf 3187075) (lf 9003002007648207601732) (lf 1269787)) (node (lf 68723839311931) (lf 9298140877041540218896) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1135026961187029076) (lf 876645) (lf 876645)) (node (lf 68727732084845) (lf 9932832788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 11275624488) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 8043555127638289121320) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 105015708942372) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 8658034801) (lf 1098986069003108388) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 103365233573926) (lf 77978150488493595035746308)) (node (lf 352291) (lf 927836092177694764) (lf 352291) (lf 352291)) (node (lf 15570862216) (lf 8265006128515753967656) (lf 15570862216) (lf 15570862216)) (node (lf 7315742763) (lf 1004410480183771174) (lf 7315742763) (lf 7315742763))) (node (node (lf 1384585) (lf 3473719) (lf 129754720993336) (lf 1384585)) (node (lf 96218878664843) (lf 1008913531397734458) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610195) (lf 102266795671606) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323209296) (lf 1004413780731969604) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 3473755) (lf 882806687940509752) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9297861653864642740240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 9298276008120105762874) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 93467615510536) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239958042) (lf 878297594512916496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135012671898730668) (lf 10469670940) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1597603) (lf 74773166325768) (lf 1597603) (lf 1597603)) (node (lf 141304224719037) (lf 1062930883168370708) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3490067) (lf 7748515307749944885286) (lf 1089541)) (node (lf 56628540153895) (lf 963877534318641198) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906611403) (lf 9298167911833444024360) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930605) (lf 14966734898) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1286283) (lf 3440961) (lf 13154058308) (lf 1286283)) (node (lf 59927477723173) (lf 981897979403911246) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045589) (lf 12885590080) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 3424615) (lf 8707773033276978577468) (lf 10537312389)) (node (lf 16711622839) (lf 117657408552976) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 9298167925027583557696) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554745) (lf 7748515291257270468616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414157133615939732) (lf 1080953530431176720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 8265006121918684200988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 122604674023432) (lf 16443613413) (lf 16443613413)) (node (lf 1056863) (lf 13153894436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 111062083518506) (lf 4764803079)) (node (lf 31338833174565) (lf 14631329882) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 7084369473998944649260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517101) (lf 14966997074) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956875) (lf 3342663) (lf 14093533264) (lf 9731956875)) (node (lf 855780147877691534) (lf 136352529055828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 15033172052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306045013) (lf 134155384815696) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416376981) (lf 3539313) (lf 891820484265033796) (lf 12416376981)) (node (lf 138001394393259) (lf 9150512881256066826256) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800657) (lf 8855446074954330406990) (lf 53332555800657) (lf 53332555800657)) (node (lf 8255135803) (lf 7231871355800711905300) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 963877533110681628) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 8855419025868775440412) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 122605479329812) (lf 16040911015) (lf 16040911015)) (node (lf 2056383) (lf 103359462211620) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1188959098322862084) (lf 3326251) (lf 107764085456946) (lf 1188959098322862084)) (node (lf 128104447402121) (lf 107214598209590) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 9298167914032467279916) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1004410480989077554) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3277139) (lf 129757136912476) (lf 10035389081661512728584)) (node (lf 1089971177395601554) (lf 1080987066810892384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 136355548954736) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147507) (lf 1099000919389798492) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107389979) (lf 3416479) (lf 945864779305205830) (lf 6107389979)) (node (lf 35738221912093) (lf 9298239956233342550032) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 1117024657037197396) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 134150351650836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346513) (lf 864783498371137576) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 9297933724652820332584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 122608834625572) (lf 16712016103) (lf 16712016103)) (node (lf 8657969217) (lf 115454627168292) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 115459861659686) (lf 1335429)) (node (lf 1466531) (lf 981891932693938220) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 8855364989270316662824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 122606687289382) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 3326265) (lf 111063291478076) (lf 1171595)) (node (lf 102816082649227) (lf 1135009371618508858) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 123157516910646) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 1004418178778546244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013756563) (lf 3277149) (lf 1098979471933505592) (lf 12013756563)) (node (lf 1515577) (lf 7895963147455695224848) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 8855365002464456196160) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621122649) (lf 103363220307976) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 121506572230805) (lf 837759150552727568) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898615964) (lf 131951865233436) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7852597349) (lf 12818907144) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527037) (lf 846767993437601828) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 8707773021182350671910) (lf 2483200005)) (node (lf 100617059377319) (lf 13087719478) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810629) (lf 100067101294636) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314407980) (lf 12617244732) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11611119761) (lf 3547567) (lf 134153572876356) (lf 11611119761)) (node (lf 15906218155) (lf 1080977171206242382) (lf 15906218155) (lf 15906218155)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1004418179181199434) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3211625) (lf 1062952873400860732) (lf 5838921751)) (node (lf 16711622825) (lf 136349106503696) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 1008919572671791182) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905641238713) (lf 9002956938666584981512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778273) (lf 756694358065217564) (lf 778273) (lf 778273)) (node (lf 141300197728441) (lf 8043708243428550230044) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 122605478903828) (lf 1892455) (lf 1892455)) (node (lf 974959) (lf 14093533220) (lf 974959) (lf 974959)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 120957688315946) (lf 9597689991)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 837764094328520748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127590573) (lf 14765514844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 3260747) (lf 15838576720) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 119861129461846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918087124272316500) (lf 1062972121699680338) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416360585) (lf 3309941) (lf 107758045757508) (lf 12416360585)) (node (lf 7010609527555859234970) (lf 1008885487811330064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 9298239990318203011150) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980598971) (lf 93468420816916) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 1008913529384468508) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 9298167905236374257692) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 1099000914557960212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1958111) (lf 1044938474622779428) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9731907719) (lf 3506477) (lf 120958225186866) (lf 9731907719)) (node (lf 127554691580040) (lf 1080963977066709046) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 123156980039726) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 1062954527366152242) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3424597) (lf 134156257230956) (lf 87970662170760)) (node (lf 31339772796967) (lf 1135030264486920288) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 8265006136212335362102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986896983) (lf 666607517010395144) (lf 7986896983) (lf 7986896983))) (node (node (lf 14698127515) (lf 3359103) (lf 9002956974950468698186) (lf 14698127515)) (node (lf 11658900734477227884572) (lf 8043537106642709839900) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990885) (lf 8855419057754612645974) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 7748515297854340235284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813393) (lf 981877088682983464) (lf 10805813393) (lf 10805813393)) (node (lf 15503909063) (lf 105564391079976) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 122609640030244) (lf 16175145189) (lf 16175145189)) (node (lf 17249050849) (lf 129749620555812) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 129753513033766) (lf 1335431)) (node (lf 10773348923201055662114) (lf 1116987276527599660) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893197963) (lf 1116985074618368040) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3473723) (lf 120958896275516) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 105564055699520) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133264076869) (lf 105565599039546) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663541480) (lf 1062972120760156228) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 3440993) (lf 8117450201319434911804) (lf 1220629)) (node (lf 66524816023593) (lf 774698306382430224) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1080969471202066496) (lf 68725987057693) (lf 68725987057693)) (node (lf 66527500640313) (lf 9127460872) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638229) (lf 927848735286345744) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 7084387479601361141788) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 891817738707189768) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131196) (lf 11408850980) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 1098969576328855590) (lf 10000343173)) (node (lf 100617059360903) (lf 13087801408) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 11543412780) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 13289119814) (lf 16175177963) (lf 16175177963))) (node (node (lf 1286277) (lf 3260741) (lf 127556637229126) (lf 1286277)) (node (lf 25841409253391) (lf 1135020366734786638) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 117661569302606) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 1062960575552520266) (lf 16846315699) (lf 16846315699))) (node (node (lf 1499287) (lf 3178861) (lf 990895278289256508) (lf 1499287)) (node (lf 32439015923739) (lf 837748701165731856) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 8043744299713359953998) (lf 794719) (lf 794719)) (node (lf 1153058410315284664) (lf 828743699055018004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 188431) (lf 819744752848519196) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 981870486714220572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 9932890132) (lf 7986798631) (lf 7986798631)) (node (lf 2105595) (lf 15838576676) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 7453331375972059414570) (lf 11208351879)) (node (lf 57727112224777) (lf 16644595832) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 9298023798844391161900) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 15570108511) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3178833) (lf 127557442535506) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 1135024766928781398) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769429) (lf 138552827412566) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 122610311200856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101165808402580) (lf 3424633) (lf 9002956971651933814852) (lf 101165808402580)) (node (lf 9224227823600260169882) (lf 8265105194513416765456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1135024762163740756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846250171) (lf 103364025614356) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826967) (lf 1134996726765027356) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 6862963506918730334248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 1564708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8658067577) (lf 107758045659172) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11342520455) (lf 3457327) (lf 107764488110136) (lf 11342520455)) (node (lf 32438747504683) (lf 927843788759089210) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361344659) (lf 819750795330633774) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 1004410481660166204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3490135) (lf 7453331383668640809016) (lf 3422724115)) (node (lf 65424633159703) (lf 1135043458626453624) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 7600923351756606799930) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 846751500763168776) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 3506559) (lf 1062964968028831826) (lf 14698111115)) (node (lf 103916399599773) (lf 94568469331996) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 9150593984532266614870) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 9002893894868871446548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1581217) (lf 1080971124227833896) (lf 1581217) (lf 1581217)) (node (lf 13356277897) (lf 123156577386536) (lf 13356277897) (lf 13356277897)) (node (lf 15638241449) (lf 127550328922148) (lf 15638241449) (lf 15638241449)) (node (lf 17249018049) (lf 1062977062656868388) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 8707628905994274553894) (lf 548869)) (node (lf 1335331) (lf 819749701120606252) (lf 1335331) (lf 1335331)) (node (lf 127556637982856) (lf 7084387486198430908456) (lf 127556637982856) (lf 127556637982856)) (node (lf 9150666052579048063144) (lf 14966636582) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342585993) (lf 3326259) (lf 12348751928) (lf 11342585993)) (node (lf 58827831894059) (lf 981886984287633466) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1116988373153251374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 891820484734795844) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 8707709980683172020280) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 702640712344371216) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1135009369000935482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 6936723444023752441864) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 756694357259911184) (lf 1062977062656868440) (lf 33537319477269)) (node (lf 139101174472861) (lf 102265050841116) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283)) (node (lf 139105067049149) (lf 8707809040083765051412) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3490065) (lf 8117414160427787976742) (lf 1335443)) (node (lf 30239724216359) (lf 878301994572759086) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 8265123222106065813544) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930667) (lf 990896932791222314) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537279627) (lf 3350935) (lf 111063828348996) (lf 10537279627)) (node (lf 33538124898341) (lf 113260637093966) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610133) (lf 136351925076026) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 108858027212870) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 3162467) (lf 909830484191166524) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 105562780467216) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 8265123235300205346880) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445145505848) (lf 129751499767816) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832345237) (lf 981891930814890000) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 7600923335263932383260) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 945860934235734024) (lf 15906709733) (lf 15906709733)) (node (lf 1056891) (lf 11945787428) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3359007) (lf 103365502009386) (lf 1105927)) (node (lf 8486322021408760414342) (lf 14362632278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 136350985551916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 778320) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3227975) (lf 127556905664586) (lf 3154255887)) (node (lf 131403384971431) (lf 123158389325908) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 138552290541646) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 14965997648) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642887) (lf 3457393) (lf 8707854098070271393852) (lf 14429642887)) (node (lf 103916399648923) (lf 8855301925681393827856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 8855419053356566134862) (lf 1827035) (lf 1827035)) (node (lf 8389615707) (lf 81369766330388) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 927848736091652124) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 8265105201110486532124) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1004410478975811604) (lf 15638257863) (lf 15638257863)) (node (lf 2056439) (lf 1098979471933243428) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 9003001993354556440618) (lf 7305658333200028598407)) (node (lf 10920940896786378424328) (lf 927841589735833654) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1513262256791076880) (lf 1135001672419541036) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449927727) (lf 16375513183) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389081661512728584) (lf 3342673) (lf 15838576728) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 1117012567442522202) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297300) (lf 131956428636256) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 138554908754148) (lf 134155384815704) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3959660571) (lf 3219847) (lf 8707908145663846449220) (lf 3959660571)) (node (lf 33539064438813) (lf 9150593946049359642640) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 1080987063388209236) (lf 942181) (lf 942181)) (node (lf 68727732019293) (lf 120956211920916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214830097) (lf 13087604776) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 8264916056523206393896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 122607894986788) (lf 136905372803303) (lf 136905372803303)) (node (lf 8658034785) (lf 108857557303332) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 107763280150566) (lf 1106053)) (node (lf 417827) (lf 107213927120940) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9298023796645367906344) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3522871) (lf 134152767569976) (lf 1138699)) (node (lf 129204361732267) (lf 1080966176089964602) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972369429) (lf 105565330604086) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132188991568) (lf 107764957970500) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161191059) (lf 3490139) (lf 909828285704781880) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 92368640737296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 927847081992372288) (lf 68725987057755) (lf 68725987057755)) (node (lf 9150697582724241866934) (lf 7231889363602151653384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958036) (lf 10939924496) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1135012671898730652) (lf 117658213859356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 122604673597448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224653501) (lf 1098959680724205588) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 882796792335859750) (lf 1409359877)) (node (lf 30239724199943) (lf 981891932828155950) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810635) (lf 9150666016837537234984) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 12819300408) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1417355) (lf 3473729) (lf 120959433146436) (lf 1417355)) (node (lf 1351139265865949226) (lf 981897981551394894) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 64327135043605) (lf 117660629778496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771907383428) (lf 3506535) (lf 9002920938456868274236) (lf 85771907383428)) (node (lf 12953526441) (lf 119856431841296) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 9298276011418640646208) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775456441) (lf 8707745983091911983112) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270363) (lf 1116982327450206224) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 9150449837458353291292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 990896930509520904) (lf 15906676933) (lf 15906676933)) (node (lf 1007735) (lf 13288128548) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 11409162282) (lf 2617434119)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 819749695819005996) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 1564760) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956871) (lf 3162443) (lf 720976) (lf 9731956871)) (node (lf 1071961176664260774) (lf 138551552344148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 16107044948) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329300565) (lf 115455096979538) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12416376969) (lf 3178869) (lf 909834882774548548) (lf 12416376969)) (node (lf 102816351084699) (lf 9298086833846011674640) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 9150593980134220103758) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980599027) (lf 7748380189865518874644) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 981874339434151964) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1044916484390510612) (lf 16577781959) (lf 16577781959)) (node (lf 2023663) (lf 945859281344233508) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061023700435124228) (lf 3375405) (lf 11946033202) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 981884785264377910) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618231379) (lf 102266258800686) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023081257508872) (lf 3293523) (lf 134155183489116) (lf 1225023081257508872)) (node (lf 1089973376418857106) (lf 1080987068958376032) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 138554572243056) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147495) (lf 1099008066416705644) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 3441021) (lf 9002956972751445442630) (lf 10537361555)) (node (lf 68723839311917) (lf 92369446043676) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 1135039055815114836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329235005) (lf 7231970434992514236436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830161) (lf 927833893154439208) (lf 6509830161) (lf 6509830161)) (node (lf 14430101703) (lf 95668786282536) (lf 14430101703) (lf 14430101703)) (node (lf 136904835915945) (lf 111057050353700) (lf 136904835915945) (lf 136904835915945)) (node (lf 8657838145) (lf 1098993765584617508) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 11140792358) (lf 1597573)) (node (lf 24741763391493) (lf 1008900885470511148) (lf 24741763391493) (lf 24741763391493)) (node (lf 12175328519691862294538) (lf 963862685006069800) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 1004423674323501094) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3359035) (lf 12617121852) (lf 1269899)) (node (lf 129205167055019) (lf 1135014320964337722) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 131953610063926) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 107758515585092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 3318163) (lf 8707908139066776682552) (lf 14161240211)) (node (lf 35737953558569) (lf 8264898028930557345808) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 9298086860234290741312) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528306077785) (lf 107761266884616) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684861595) (lf 878304191582781456) (lf 12684861595) (lf 12684861595)) (node (lf 532543) (lf 136349911810076) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 14966390792) (lf 7047258181) (lf 7047258181)) (node (lf 139104664395965) (lf 91265370996772) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 1098969576328790054) (lf 4630683653)) (node (lf 96218610196615) (lf 12483584058) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941701) (lf 102266124582956) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 13154902084) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286289) (lf 3178821) (lf 13288210502) (lf 1286289)) (node (lf 15906349229) (lf 1080977173353726030) (lf 15906349229) (lf 15906349229)) (node (lf 48934106587207) (lf 136352327729216) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 111057050468426) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 3228009) (lf 1098981670956695612) (lf 10256777044238822162438)) (node (lf 1116998273120780456) (lf 138548129792016) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353181) (lf 1080977167783460942) (lf 16980353181) (lf 16980353181)) (node (lf 141303956185273) (lf 1044909887320686600) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221207) (lf 774708756574732316) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 8265069172313467502620) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274567) (lf 747678908379611156) (lf 7047274567) (lf 7047274567)) (node (lf 974943) (lf 720932) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 127554758180906) (lf 10134560903)) (node (lf 57727112241161) (lf 16643981347) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 9297996777246626889772) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906676909) (lf 14764728412) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706443) (lf 3293515) (lf 16375513168) (lf 13892706443)) (node (lf 1466419) (lf 1080981569252753494) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 123159664394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781798484) (lf 1098993770618060882) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416458889) (lf 3342709) (lf 945863679793578052) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 1080943082922999824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 981902372551442516) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16846315739) (lf 7231889370199221420052) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 1080953531236483100) (lf 1826971) (lf 1826971)) (node (lf 1459212463387459588) (lf 9298275991627431346204) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 122606686879780) (lf 1908841) (lf 1908841)) (node (lf 1958079) (lf 1062952873400696868) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9731907719) (lf 3359023) (lf 127555295051826) (lf 9731907719)) (node (lf 1044936279962468488) (lf 1080971125167358006) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 131953073193006) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 1004410481391730744) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3359063) (lf 8117414167024857743410) (lf 1204243)) (node (lf 30239992635415) (lf 1117024662070427760) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 1135007169977679926) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986896951) (lf 7748299118475156291592) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627475) (lf 3383707) (lf 1098989367538155594) (lf 12550627475)) (node (lf 106115557187757) (lf 8264898035527627112476) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 9150566962934502342742) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 882786896731209748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329821) (lf 1008898686447255592) (lf 12953329821) (lf 12953329821)) (node (lf 14430036103) (lf 113260972589096) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 6376063012) (lf 132506789388457) (lf 132506789388457)) (node (lf 17249050817) (lf 134148203937828) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597575) (lf 3440907) (lf 134151559610406) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1116999921515298860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772377291) (lf 1134999473396285480) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 909820589593149482) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3506491) (lf 127555966140476) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 981890282822516800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672078421) (lf 12482936890) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753663525096) (lf 1098986074036666436) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1243008891726479364) (lf 3473761) (lf 8707746011679214305340) (lf 1243008891726479364)) (node (lf 1405189058732695606) (lf 8855211853688846254096) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718556701) (lf 1116998268757901376) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943320) (lf 115457848393736) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121506840682645) (lf 89619862028304) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 837755298235498524) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1004411577682149384) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345000124) (lf 846770192460890148) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 8560280133385698639910) (lf 13221568645)) (node (lf 127005875364007) (lf 13825761358) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 117659287601196) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 14966898758) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1417349) (lf 3293509) (lf 129755660517446) (lf 1417349)) (node (lf 61026049810471) (lf 1135020368882270286) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 119860592590926) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 1761431) (lf 3195245) (lf 1044938474623008828) (lf 1761431)) (node (lf 67623924949035) (lf 9297996761853464100880) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 8265105228598277226574) (lf 778331) (lf 778331)) (node (lf 1121531563521933496) (lf 846758097832935444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 778263) (lf 837759151358033948) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 1008892084881096732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 14966489108) (lf 6912794663) (lf 6912794663)) (node (lf 2105591) (lf 16375513124) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 8117414162626811232298) (lf 13355835527)) (node (lf 57728185999369) (lf 16912449571) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 927836086876094508) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211051) (lf 15571083368) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 3211601) (lf 129756465823826) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 1008926174237950042) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449987498068) (lf 123159932829786) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1135043461982863588) (lf 127550328922200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165137297544) (lf 3449251) (lf 990899676335767620) (lf 101165137297544)) (node (lf 1548349) (lf 8855401004873196158992) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1008926169741606996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846119099) (lf 107762072190996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 1135014318951071772) (lf 1564815) (lf 1564815)) (node (lf 1876165) (lf 7084324435803647606824) (lf 1876165) (lf 1876165)) (node (lf 13282160193960349040680) (lf 778276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 8658067569) (lf 990899676335603748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9731907717) (lf 3506479) (lf 108863999754296) (lf 9731907717)) (node (lf 25841543503883) (lf 927848738104918074) (lf 25841543503883) (lf 25841543503883)) (node (lf 1089990970954113218) (lf 837765193840148526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 1004413780195098684) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3178841) (lf 846777890384609336) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 85771570872336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 864793388674187322) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 74772159692808) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 3539327) (lf 1098993765584666706) (lf 14698373275)) (node (lf 139100906021037) (lf 774704903452196892) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 9298167937122211463254) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 9002902902068126203924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1843361) (lf 1134999476013858856) (lf 1843361) (lf 1843361)) (node (lf 15637995657) (lf 131952670539816) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 129749620613156) (lf 16712081641) (lf 16712081641)) (node (lf 17248952545) (lf 1099005860212703268) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p37781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a040d884c2908b22d442252cf83e24b3a97dc16d0e9a11bc27c52f9811207ec0ac52f78eaa0d5a97ac29706ad4bce26e84d91a49155e29e8556a5e3137426c8c22a5df19b4335858ea5db0e8c09e830aa5d707ac28d853d0fce4a0438f92e9923a25764af895ca5cf14f40f5851b0aa54b962e48606a5c73df48b1848f22b945967c8916509324602970c7bf0f8e1e6a96fc3c3006e049494383daa5a31afc96852dd8fe6193c3ce52db8a921c241fa84d2a5b315248d392bd0e12134a96bcf532072126481952d5a16a3db424c90e0a5a707fc0ae52d18232120a967c53d0fde154c91283aea59b05a423784f6a5970f3c310858ea59315fc00f82468abb15140ff87f50ab90d661d08358a58f07fc2ae486d914e21b2962d2b5258707cc0e881aca583043c24252bfa57e12442448fdca57f3fb424e8fdaa57b016412352bb8a8e152423f52b98ba217343ec52b785160d5a16ec20f05b94ad60f98158a5630f440878482a2774ac489d52b38eaa0d6289dd13b091e44f2958c4a1092a062489c52198fe64862957c7f707754ab61e88482a55716dc02685e100e24aa649c881b922e206a953c1fb02c1470604b802b03020f441e787530a56140243bc2110b92090a40ad1c110ed1aae06382c28b7b16f435582f90ade08cc40a892a86b70e841ad52a587421d541ad52a38c42029415042d3874a0b4a950c39f03ee0eda94fc5970bc14546306860f22a14a76167929b8cf219d42c75299896e138a1ebc3c307ad15863ff8560a52f1f1c3de8740a52b1f7c3bb5293827e1342435c3c70c1e21ac9465291838e07440ad528f87421ac435a8356a51b0834048828887bb16741ee48bf922e22fa945c1c703a2058241ac91710694a262d687950dc14a1e4608837914e20da942c1f90f961ef4299855ea34f174c8d352838f921f2c1f78452a50313742a9527f9006157a93ec7f70f4149ee23181ef24f3031c93bc91f104b252441280eaa4eb200c10283bca4e719941ce80c7058149c61c3926f8fee0ef2936c6650c5a1a2a935c7e3075949a629e87eb08c61552933c201077949961e1859d07b146f62cd91bca4c7219c42752618d52129c07e812505ba2204417525fa4821fc43ec525d879a152c2a483f8a4b3200c92c525b8e5e1cdc3ec488192ca220292cc545040a158292bd2570b46167c8b552579fc6166c7f241639f5a093c807415f82be07240b152558232121a929c03307b201b440cc819117148861cb9220a4a300cc1ec524f879a017c06e83f8a49b0c048d3524b80560504172830ea4470e5c3f59223245222a4924c97710ed491e79d824f1e95491648d883d92da20f2921c13f02c149063a8874f0b1d48fe100923d81a203d291dcfb32026093c78e52398c3219f2122c2110489469e10891a6a46f0e7c3fe8327077d48d61cf83bea46716a439a8606a46306e4075522f8ea614bc3d0522d82d213ea915c6650d1948a633282270585115e2a580dd08ad489e29e81f124421554912c8b11243248c490522387360c5c910c1f10761487e02091c90055487609e81fd064a058290dc3a10eba486633587d8a42f1afc08c82eca42b1abc2c792138dfe1b92908c59904410fb62df805307d9483e037920d90a220664b38818a41719c434d5209855a088a903c10d240b01040d2812ea40708244278220a403019420447438eaa1f6239fc7430f7e1cfa8ffc7f30f3547f64a08852a3f7097410f51f9901222da8fbc56f127a259449351f58d0a47ce3058632a3e307cc0ae51ef818606440cd81e2a3db0d2c0f151eb87b218dc8f4c8bb128325644a051e7834203cc061480d901a254c36b51e58e1a052418748cf919e259445b51e382a2052c0f151e18b4200dc25783dca3bf1a4c34887d8a3bb126c07f8126a3b7168c11151d98e1a052426851d7824e475642a8833928620ca8e9c72b0e621f628e8c66f0d35473e33882d291131c9c444897712b547363a98504a397026406146398a8a158231ac5c904d60c1403082468acb18e42b286348d3f05340f146998d321f0434f51c9821604240f151c7910225944a744578cf6115a8cfc3a505a11e962a5867b08b51e8e3d187bd0f49235e10a919e800f001c00188d690bf152c22b4815902a217a8e2c85d1197245c46551c38f761a344ba91c192ee2512461c965119d202640488c29f4318343058fa090cf259443351bf918a23428dec76d0c6d46ee09f81e2912b205444a48ed901a23b28dcc007000216dc1f549358bc2202e4058934a36f17842b586d0918b202c46248d78c161052435c415102221aa441c8cf12ca24f2166c3a50599204640888d690b7259442d48699106256443451b5821e04ba8d9c91f2363252441251af8286051c0154141828a050401551ad827604e401543bd873e0ef28d5c75302ea14128d4c69b0b4e1a728d3c065048d46962a3841908ad468e1bc81f7077907060e081b90e920d0c3bc889712ee25a21d7c397075d1ba608682ec8dc71ba42ba86e2a3432d645aa84db16a1442e8d08489093a442a8d0d10d092244428cfc10d0d6a0bb28cec1f3027a058210fc209043d466e3e287bd02e60d628ccd0a10d0a427a8cbc7c50f86465602e806103c5464e020812ea323122c24e8f84810b0f0c25283d680fb162c2c4807d010a00aa8c7c2ab055a3e728c6c1f10759) (ReplayFast.packedGroup 6 0x239648b88e491df245c47749319292251a43ec94910f921ce4a488729097257c425481392be204a47ac95f11e923ee4af88fa925f25b44b5490992da242244cc96d113121c64b68870909b25dc426481f92ee207a483c977120d23de4bb88f6912f25dc44b492d9286254a48ac9431229240e4a18902914b250c452491392b2244a470c95911c1234e4ac88d29203259c48048df92ce237a449c967112515be4b2856e900f259440348e992ca23a23ddc97b0f7524ae4bf87ba925325e43dd492792fa1eea426c9750f75170649885c0909724b42e04849925e17022b7c9270add211e495856e907324a42b741c590960712416c849038920ae42681c4903f211c0e24137907204da083c82d020d204e41581068127207c049400d90260032407c80f0019201e403800ca41308242cd920886830e641a0434387320d0a27cc53f09f113062a084c08987150426144c58a821312224c5430891111e2a18446882f0f1c20b4413878e104a23ac3c908e9154e29e85528a9f14f42a745518a7a15428c8c4a523214bde0f89308a5b30e8497b51cd8a8e47322b0c5450ac14abe1cf92aea57b084495e52938a924a4a965c21325954ace1d092b2a5830f44960524d8ba64932934c1ef24d148863f79220a51b183c94652558d7e49528f0c3c323c10fb61e283eca39f0e948e751ab8a5e46aa167c3a5059d0b561d282d488b7152c22d429b84260a6a14fc213053d0a76109829c8a03151c2804425879e1092374c2150dd111562a5845488a7152c22944598a961162186c3a306190c461d1831086270e8c189447f87a211fa1aec3a106b90d5e1d0835686ab0e841aa42478422091a121c2110485092610882488543084c15042e9842a0ba2176c21505d9121e1e8848689030f4424042418422090226ac54909a9134e2a484d289a31524268430b87460c2a187c3a3061d468e1d091a285e3085417842eb842a0baa177c21505dd0a8e10982a287f30f341fc448587a21212266c5490999133e2a484ce87730e7c1dc43bb873e0eea1dbc39f076d4b2633791a48a13151c28445058a8e1412281c5470a05141e2a385068ab715142ad45598a8a15622afc5450abd4b1e1e69310a5770cb498552a387a24aea938c213254516362c692c8a42f07dc93851d98a9247628f2c215242d37a61d191e48c6b084431a46c799e21b8c66886c71f7d37862d486e0911b19c434e488b81ea219602e8244877f1b8c6688fb71e76129c7df426191160e7c0fe8261077d120e098813d027e4d0c64c4261911637a452c8c01064a32641cd8de1090601a40a78f9304c24b644468864890707f47c991a71f5e297452c815b1f6e4c0409d813919b6091c25b857d09063ed26f0ccf102aa37848198b9703523ee49638cd10a3233a2168c241048e1734168533d8a2e14746718ce90a8e4b1a819ccf11df63edc99e932d0dc633448198fbf09463ef42198faca65b3784963932d1f714c969928fac911737a499f8863980232dc67887e306be0e5c1d588ad12be218c130806911160e540f99341233a05849218c9902624d0e66d86fb05fd4d066008cb7072a0e340b981f319e20d7c19b87e3072e0eac456895f10c60984034813d02b606a4096812b19a23e4c6f093411f6d4cfe7d4933f1bd14d0609e83a314ba296496381e319d24c5c26b930319b54cfe19b813d07460bcc6008cb719e21f8c1af8397075622b44af886304c201a445988b512e6295c7c98fb706023e9c15b82b31f7a4cfc060929102b63cec5cb838f06ba07fc01792610e8a33a428e8776a67f3edc819933d808a3eb437193251f7d40ce67886e319a23efc3b5848d1f723ed40d491b49ea73d347a9903d094a40ca99dc15508194ce608791c92526493a99bc03707b54cd60939333a50e0f6a998c51d172d4cbe2d486070afa1b826f4c6e319e237a47c94f3f92be218a6f4cfa91bd24c6c79f5301827e4b640ad48fd924623f27ecc95f11153cfe6008cb7066e1f8c17983011e7e3f061b78371188e03045cb4f3f872e295c7ec8f3f07563f04456895f10c6098401792611fa137a67d48153077a37a2446ccdb12921bec09a888d05fd37a60a9814d023a297452c8cb7066e0e8c180830726022e5c096812b19a237a41b78365188e329c0b9835506b20a443e5802b1f9f01740f14de99fb237a47e8849f1fa606540f193170afa174c7e75301872e0dc40f4926b1162248c421932f0a164c040c58ca702ca05a41ac875f19c54cbe6f492c71fa64cb628e8ce8a38f471c16e532589464c92995c6710d2d4ca6068932783f603d2992c03326471b54990c3db263f22fc4aa52d781fa4b7a7a7cf4f25ad21869248860a63b07dc1de531b83fa0ef298cc83512a94c5e02e930f04894c5631d86470b1d3f3e2698fd1255a12347e7520180b24802989c7d90596078a988c0650ba60fe2987c0d901aa00aa1edc3c307b54c362bf801f04894c2e1d18703027a0c3a984c53d0fde154a983d2ef0d2940b6816848d094e128c7ba52d186c64c1a816d02d0936125c7bb502d9f0612bc8ab4f5187a24b427a6cf4d205e12bc7a84f4d894e128c7a64f4fa6123d3c257902ca613126c24b8f4ca60f146c9675305874a03448e75303827e4b6a980c1e906c6059c0c552ff8936456297ec7e70a824bec2378907121225dc4b6891911f2)) (q (ReplayFast.packedGroup 6 0x4e666768cf12712250c674835f070625d6623862d272e02dc59a92e312e94d2620c845692eb1f7c9be9268928b1d244ba866504fa2514924889726920b029cbc463272b02dc59a41c18e921de40e0896924920b029c4cced19e21f7c1af8b972712218c674851d03d615549b5937d196e4cc63169331188d4e4e4a5868ca71333b49c4839524b233a49c6c46308ba2cd49c68cc4a72310649c7c17f0ebe141a9c6c0d30402022407a538b87de11529c4cced01722cd4231886319d14e1e28f8cd0a70b0fbc22c93838f9e134a3d5c2030c711a3e231925919d11a2634787ab0d114e060f58554a6ff07a4158537d9236247c49789310ef21ec434542b18fda0eba130d37d166a0ac4130853726f633a49ba8fb2a6fb02dc158537b83f2157a9bcc82711614dbe068919ea6af1fbc1d742b185622e5c9ab935d19d10ac65cb935719d209849b782b116694dde934935fa48a0632158c1eb06be4dd49b58cb7070a0dec6238ca702ce0634420883d236221cc48d80eb056249a4064862526bd4dd622f846319da33149b9c64d23a14dbe9b78260a6e307ac3f5845d198a034c217818d08aa20f41f7891b19b6135c2a9536f9f7202cc21a87971f5a3efc6688497095e3ed48da8f3aa6db03449a0536b8fde4d9c1d7536982be04f419b5367a44a15529b2c0c908894d8e06992c8a6c324c4346535f99da4744662535d8a3633429add31f0db14d66421818ca6af09849aac5310ab14d4e3a98506a56f4adc075494d916625329a8c2030abd4d3e84384a320f94d36298855ea6974d0c2ab534983720d0a9a3c1690e8e4d1623784f8a68724844a553418ce2467a99fcc79267b19ec8cf53398cd20b0a998c91b107a0d7c1bb8ca7265b059c0c653259e423c5c2518f28a64703b497ad2f50d194c5e47688bca6131d1c27c51b383b205827e3c7791f8b24bc48d4f3da4d21b1e8d980ec84c31b1c1304dfb84ae3eea431c1ff0c7109866788261261232dc43181f30c7233a49718c0119e21f8c0f8835f075e22c4490855525ee07cc52e8a591e7a0c5c64c83a3233a04f403d80890106057459a812b0352064c22f802b1bf6331406b81e29e7b3f143718cd103523f1c2538f3ca56f0324662494383f218e2431ccf1261232dc3f1826106be0e545cb81e910c6072c0ff8ce90a3a07ec1d78b351162248445392690aaa33b422f8cc50cde4b244a1885e90db21b44234863980233c45cb92b70fc607a41af83af1162248431c8ce90aaa3ea418b8c99027a05840448b3524d2117c4315313909a2462988c05500ae078a407c80f10714c2e2d38606a6130984980c1fd24694bf60e28926a5f703ac34592f5905225327fdc66f08b13f7e0dc818c877f168499142678b4e4b92130cc01077e32dc1af831519e21f8c1d588b112420cdc09e826104ce07cc7ef8089166a18e46748ffb25c714646684ffb83da1f8c1d588b1124233442a984d725c625b27efc1f319e204f43f1815b035215643718cd119d207c428c85531e063fec26b82570946336c7fc8fdf0e1a0fec2694267996e0c5409e839504ce2e5a975c66f0d294b8e22f8cdb198a1c34966c3ef09a54ade285933c9287338c20786cf8e8e250a133c35f19e21f8c1d588ad1e7e4cb428592b70d9e01a40448267166a175c966863919d14b364b6845f08c6331467690338cde1a72367c15b0d9e40ca95bc1ff03f633a459a896d08be118c431ccc519da098e32891d084c330041df8cb706be0c5467887e3075622ac49788ad1e7e098413188630b2a164c3be87750a161d242ac8ca719d20df499843bf877e3edc3718cd11f7e127c2538fb903523cea1dfc6cf077d4a767d685a11f7d4a063f0851d0aa5498624b8f5e877f49840aa83bea4ff19449055261980249841928c99044e31e45cb822507663edc77d903304ae056c7dd81d905a6473c33c92330c0e3efc2d59324a4db19c416748a191422492935c1190d7e0bba930c3150d9e0982929c671128d1b3e67886e319a21b3c7df5251801e006c097524b8eee166c3bc522d874a4ce28e0c1d72381489e1d29312a3df01048f752198746492a8f5c3c323d546de2ca91b685a3084416852118de24bf22dec20b0b79479e1d2929ca3b7083c930518d8786494a4bfc211262d25f626e92ea92f740b497149798a7e4b324bbc7e7250125d63ef926c92db0e5c913496b8a7e4bea4b3c3a525e925963a8921890d7024443546ab873a1aaa4afc3a5256d25662a2927e92a70e5c93543dd87860f724a4c3c324a1251e400869a928714fc9164923806a476a48bc2092421243e01d91e68437082410d43b1872e0ec2160c39d05810a2610682888aab14f42aa43e7878a0f9a17fc39b05fd08ce105823285870e741614415878e1052110c20904410876104821c8447082411142df841e0b7a16dc20f05b522d61cb918c875b0e5c1d643ab872e0eaa1d4c39707510f661e183d8810b00dc04243d587860f52239c3c908e50fa61e283e887d70f141f54471879211c227bc53f09ed13ee29f84fa888b150c22244f58a7e13d2415c8b5105522ce45a88b2914322d4450488f916a223a414c8b51051071649181c4820f248c08348439246210a46cc92311b1229e491890e904f248c413400d914e003242cc8a710b12076453881c910f229c443480f922e203a482c9171209) (q (ReplayFast.packedGroup 6 0x49a448c891b112e20f449783430682062c3bc92952496183435480fd0df20cbc448832321054f1e09e830e8df322042b782dd0df2198442650c5a18a33b49e393d5a78a085a862d3c719e21f7c8628b9706be496465b838f03d202e459a937f116222ac45388d9108624bc9c690d10a2e338c3af817f2662141c662840f26cb198c9b253d3818e4f461d793cfa6f203aa9e5c75927954f3606780f4a79705dc173835ca7930a2c8cf50c5842e431467693c10ca24f1a862d0c5278f49641ca5359920e20ea862d359166a11846628cf10fbe2e5c0f3835f054a4f1c3de87c1100632dc1c7833926fe22c445488ab114e210c924892f271a4cc467185170e8e43143128778a66310640bf8506a18b331436790ed218a217c22b868110d6031499853c78fbe2e5c0f3835f24b232dc9bf88b11156229c421892f271a15629e2c6512783180c34c53598406085c05c8395100647061979234a06721144b94975998a180c819487581a603d2130c16d0e9a0d0a10bc875042e1fcc13089750c9a47045cb838107124d628e0d1c119d24d748e08ce903d6085c43a864d12ea1fcc130835f26d632dc1c2837b26b3311c86a920b0d360aa4335829d209d25d643a82170fe647046749375166a25d405b8b9692eb21d410b87f30c9a482c63c91d1198a032c34d91c119d230049ba8b350cba09841af81eb26ba25d465b9357116222a442192490586093c9e081eb0a56338c0b4818c92eb4704674821710ea1fcc326869b26ba07ac9058c7923a23314065865d06be0e141bd8c47194e059c13e82c126b221fa10bc975238233a410b8cb703e233c49cec35f27394f0e207841919c61d1c27a8777091a33429dfc16d09f54e8e095802a92eb25d48e08ce9042e33c49df838d02e602dc59a845f198a4e8c285850f04314e8e8e08ce9042e25d41af887519e232dc0f89357277e0e3405b8b3508be33140b988ab125e22c441387e1259e4f0c9e293c70c4a1de43a2874727454f1e034866f0d320ffc22c80c501c94f161af81a90a5a338c66887470ef21ddc31284a709461a642008f5ea78725d452e8a59034a068405e80ad235a056a9dfc0c112eb4704674821719e22e5c1ca851d12e94ef61f78cdb09ae3342367c40f08321b3c671497586be47046748cb703e24d5c4588843104e21d405c8b3508be33144ba8069031a063c0b4811d19c64b249dbc1cb03b2056a7ecc13d06213cfe0449326842f33c410b8f3f238233a40d592e321a13cfe10b8cf1172e4edc9de8b3489070164122421999c61d7c9d0421790ea470467493bf166a117c662866f19e22004130839f0fc230041af8a5d14b247448d4869d0c4a194431e85e9188e163c10c821727860de40fb8ca7246a0e643a48315278a4b8c2eb91c119d2117c3f08c0106be1de44b78f3f1fb2120c034840107fe099485790bb00a616fc1ec91f907d5120e791824f090606940ad53c58e921894285852d085a1de46718cd108a625c41f788a712d6336a9e1c54b07261d643ec86b90862217c22b81d301ae0a7c1ae53bf816e4ef643a880104c202e467891c119d22e5c28e8c01277a4efc9e0c0891e454efe100806904ba093c91f80f521d6406406785e904894ef66238801040248d46008089064a48fc07a8c9918f202a421c80cf044e1a6c120866b203a0a7c9ddc2a920054ee632e869aa76f470467481ef0fc20d7c28e93b58aaa246c48f883d236248c6918818ca74f080c9a6539f8b92091229ac1f90a6a157a9c6c50b0a4e338c66881690e8e13e40c5849b0eed4cc61608c78a38321d47efc7ff10c525d67ef80e490eb0d7c6768975196e4e9c67481f110ea1f6c1d788b11242470405b933092eb4cc49d38ce910ea33b41af87f7070625d4678538982ea141a998d3a719d221d43e08ced266220143c8933f86be2e5c65b81eb274a0d7c5cb8cb726fe22c4421846308ba2cd4662939f01a6217c20c933ea6632e5c9d38ce910ea1fdc678851d03d61f6c676938d0aaa4cc49c4538da74e33a49c68ceca74f4e9c9d9c533276307e42ad53a799da21d44018cb70fea33c41af8b9703d24dfc45888ab114e210c49793a7275f07fc2ad53ad8406156a9d5c1690a2e4ea63a384faa74f142c2938ce319a205a43a384f90316126c94a538986be4df243ac35f19da4e2443a83870a6e32dc9bd87ed19d207c41d788b1124202dc8e0cb3508c649a42ab8cd109ae127424f84890a1a336c85490d7219a338c1ef84770dc921d6676938906be2e5c43a8cb703d247046749371274b4d749b5537186be2e5c65b937f1162210c231845d166a33149b8935d273f2e5c65b81e901720e2c3aa939f02ca05a49d1cce327431064283539f86be06329b8c463166a0d7c285852b19c633440b49370a3834d549c44875972e21d48e0539b98f20a749ccc27d209d4dde0f59376a67f144467151c186be33b49c4837b194e4e64674935d03d61fac0b3935f0aa921d69c48b97273233a49ae9389070a311c1bd8ca706be09846768b97273233a42318b3508ba331499f81eb02ce47049ac8875055d4cfe069827b04fa4cfa8e0c0d3172e329c0b38c4714b20aa40c6883b112e0d0c3a2874d19c614ac20c84550a0e0fcc059817923814e6629882050abd4e261af8cf12712250c6749399196e07c49cd939da5c64daa9cdd39719d9) (ReplayFast.packedGroup 6 0x4fd647d891ca62b242448d52b7875e063442188b08d7303240754411842e297452c92b7196e10446238e491c8a425c1b6836f06c22e5c6788ca702e61d5495292b301324fd414f940f0ce21fcc905869d0fb21ae42e29314a81f104495b8cb7166a503c676543da7b20f6aa07c217188e425c1b68b9706c2329c0b9836f19e24a9404c93f5053e14d467487ef281e4ffc312843108ae3314a01c66301924bea9ffd35d212d4fd630b935da1aa0ab47d9441181821042971c7ff24fd24f63f9864f241510465cb82a5256e32dc59a940f042e425c1b8836319e2329c9718c790516413c95281d302fe05ec8cf8ce30cba19c433a867b19da109466287ed21820324208928d01d64bec4338827127a252c31b85930d194b8e59a8b97256e32dc10b909706e233c41b18ca70eaa503c9ff91b1123e4b8c67487f5280633b432793f4a5c71fbc9ae8554a56f2cd410b927519d250f40fb921728360ef46788ced0f7a030462392e30c5a425c63c90d506d2329c0b9835b052e196c2d690d70ede4adaa1ed43d2889511e135869ca88b33b410b944390024c6aa20c6030cde4fb2a1ecb97042e2cd4a1e8c47212e0dcc9fd8cf0a7e34fe414583bd038e072c9f8543f8f924f22a1ecb97287e31e410b927519d24adc28e8cf10cb250f295bd40f24d2434448f842f2362115c95b543f842e49d467487eb281e031c075940b2362189448f926927fa33c4a1ec7f727e550ee11e943985c200aaa1bc80124cd4e6e0b3939aa86b05bc0b8802aa86705dc0f1539b86d64e6a937c20124dd50c628e8373213950be28e8371213920b68d8882ca85b05cc952542b8b621b92a14c0c71053236c41480eaa5c707bc93c92e324d1509e3df87c70f41509613e9046a8471c143ec54218cd21112a0fc75906b2507635c87d8a83707dca0cc8010779505e33482c0a82b1784a09c80b10a1504645889210aad20464088838a81f085c0f681ef196e503693a8ce8a817031c33292faa8131abc372540782ce0d8c0c6540586e21f8c1d75403842e49d465b87ed03ce031c33293d327fe4bec1b688210c4a311c924927304f60ae2a00c1e727fa1be61b586f8a7ff031c07553fd8a3a1f842aa53fb8fee4c6a9fcc28b0f7a1f041ad81d327914fde48f89312362246492480c70cca48ac355825701d94fd629887a0a7e7085c28585110f421d4c67153f1a7924fbe3e4835aa7cb059c9cdc749068546ee3ff855e8647185c14e4217864602dc10b4fc78a9246ea10bcfc70646085c9f58ce884331f8c9f44217a7362cd47e3821706be07bc22f8cc50c0619bc9f68cb726ae22c445588a7125e08649f28cf08433085c7e3860314ae19bc9f683230ec60e340b993f10432085c7e386030cde4fb465b87ef06be143c9f753bda77a114a9f8c2171f8e180c33793ed196e1fbc1af850b27df4b3c66893c309ae114c1f78cdaa7db200434e539b9f8e0c8c9cd93eb8ffe250a9f4c3af0ef24f9e49788aaa7372cd49cd8ce8a73b04b49d1539ba7364e74678539ba73632dc0f7835f26ae22c446c88271f8e085c3f993e5198a032407680690c9a180c205869507c6197422353e59f8e4dce3f99372a73b4e6c65b81ef27394e6e7e38323042e20041c18379188e329c301869d0ce24e6a7e3cfc727660c8a29ac7f50a694f8e40191c0a69714cc0fc89589f8f0c8c05b8b3519da33a47e3835f06460e1c65b81f126964dac28587eb26e233149d28ce30a1a33429d2c75326eb05d49d0537181924f429a5d39706453f1e7e380b706454cc69a5868a9f8f33c46768ce906be2cd40f78fc7196e4b8c4484fc786460d7c1c18379188e329c316874925c61fac7e3926892eb05a40b38ce3194e1d4c99848258c064baa191c323104a25d499fd3a719d125d6191821726ea25d44128323042e1174662808b01a603d4100937092eb25d465b8b9703d60d7c9d2497586464cfc676897506f6329c3f98c470c9a1a6c905939b8cd64e6a9f0c2cd05a619d4150533f972e07ac1af933f274a32da99fd33f2382085a99fc3230f224cfa9bacced0c9a4f02412c323104a43146744825966a0c8c4128ced0fe64dd459a8323104a33b43f9864d23a233140648323104a33b43f98b9703ce085c1af80eb236222bc9ab91c1196d20965cb835f26ba20929efc5a527bb00e49edc3d504424f6642c88c0a7af031c13e80eb24e64924410533f86461f043fb933ea7ab07640ac4975864625d432793c1042d4e9e3fa93a6a76b05041884975817225d29aac0cb088d25d61918975218b1fd49aa497586be33b45cb8323070a32dc59a81e919d24d7444848758a3a2092191ccf1172e43146748323072a0e4c623887519da200410b8975166a20041008a5d14b2180c04586990d3a03d491f86490c7a19b406680cf0166163c14f93cb00554df63af850892eb14743f0821726fa117c4ba537d83d60d7c9da51c183fa470243ac51d042e0d7c4128b3504024df422e8cc5011621d29bec35f0a3a18b43f081eb26fa1552925c08b247d20960f5846324d24ddc48f81b910490c8e19193d519d9296e37d81350989295e32886988df3059c28e81eb26bd0c8e5cb8cf1218a33a428e81eb06be0c8c65b86f91123118c9b5432386461be605c8b3486470ddc653874902ce0e641d3851d0fc207ac29e821704960d7c52d8a5708c6)))) (q (q (ReplayFast.packedGroup 6 0x80c2b0549f8396217aa10c0cb2841527609f815aa9371efc3e78696a93307f41db5497806209642d1949580e2524e9068220a923012c0198071291f20641eb548d82fe1d7c2824fc58fc23f12a45c0cd019e00aa03fc7fb26f501d603f807500554d363fa934ca9134de41d8434182ce1d241a049598a625222102c20512b152263fa865906fe1e82a43c7e10a1e1552a42c3830779465e3e0919705a5520e0f7845f0d71520637d813505fd51d61989474a8ff0b4c9f087c123454f961b9827d27c951f628e818ca8f7147460f547984b23eeaa3bc5a507b551d63fe9234a8e73ef412d90f0a8e33c4c845825d1f51487e04c8213243d4d7e28b85151ad5462e0f581690a2244669af8552a22f446488b871b2315446638b871d223151be0a484d4a8db1bc4391546b822e044c0f154698e8e144c94a5467874205cc0f1546582e60d6a704c175083e141a6a9c7bd0eb21d748d4858e9a9f34e422f8b5896d70a7c3398e08969b2d346c28b6b08be354a5a6cb4d08c611846a74b4d96ce11745a6531f8cf6037422c46d18b420f6498f86d0a8c70ff41fd8274a8c30d84130c27d04c1517e1a1945b075d4d5e13e83610e9a05b49ab945d8686516e44c88aaa8b30264439441188220f62439c617053d21be332836104fa0abc4378873249222bc16081b3056150b61c0942ca8af07c49ab53bf8e9a4efa9d2c52b274951560b992b2a8a71ad4372545183da49cc3f6924911520ec2676c74d19d948c60f38827108648c2a26c0c903ce117c93b93fca8071fac0f79402847b036411e82d2905b20b407554498076030aa0fd41f02f20ba29cbc67b272d511616681d90625507e8f2941f05d550e630f82a0a8631d1c3bc542f8f8e1c1c38692b10a09507e35e8504a81b03041c653f3821a0ba29f8c14909a54f0e09f84d29f8b154c7e28776838309f40e053a3a61e0b4a9d0c3d1079e140a9cbc0dd05a533b613e927319da0d0a9cac45724e213d29c3c42102fa141a99ec41926794bee3ef81e70c5a4bea99fc82b11b54cf63de87c12377141c7e0c1d310bd2cd63df87c1166933c6819818c99db226443c4ce98082472a671c0410185336e9ac818c998b0a348cf4cb7827e4b32623c1d30a0d296611a82cf059a1f3c52c4811888e11142db8811082d2cd611a82d314b30764188468f86ee4fc227ac0dd267910462f0880b1171085ea1c827083f34cfc0fc841119e107e634784f519b607e4674821714b110463478cdb0822085c0608c4706de506c65b4a5d8ca2251a208cfc10d1e13d466d81f919d2085c59a841119e229663f9864d28921b3e3e687a088232cd43478411039607dc6718cb68823104434784f519b607e46748b3508be331410b8a5d14b202f405686cf196e338c0e980db274606b2671c4110d1e13d466d81f919d207bc9ab88ab125e22c445389210fc2117c662866f2592217c671850f27864bda367c68f0d9e336a0fcc1f92375336e6768cdb267f2cd47e0c0b70d1d336e27a868f0822118c9d88ce898030fbc22c44f58d1e02dc27a868f0a6e33c46008fc1196d33461d0941e994f00f4988802a98031044347853319d22cd42318ced0d9f085ca0d44f58d1e14cc674853719e21f842968ce30e8e334428586cf196e07c496783af09ae22c44558cdb114e24bc3bb848d09ea103c9ca841108c6117c6768cc50cde2e5e1f784528d9f1a3c2998ce9042e1b3ca0d8cec92eb450c7b884af22351b3e9cb84108d1f2e5c3478cb712ea33a460086cf0406157c3fa938719e125d699f8cf118021b3c5cb868f196e07a410b80b9188e0db49ab88b1108625d467687f30c9a1e849f98755280e329a4bac68f196e2e5c36780b9188e0db405480b3267e33c43f78c0103d2104422e8cc501a625d495b851119c6106464c885f0f82513299fc68f196e30045cb8217285d30063678c0127424cfa9dec1d301e94e863478cb70fde300428586cf172e07a429580b919c6311c0b4836d256d3826310885e98032e5c3478cb703d233c4a0288b110860dc428586cf288a33a49678cd10112135c66d81fb027e056c08e818e8d9f1b3c6008b35042e382467687f30c9a1e843d187c90e9e1a549c6c5a90dc9382620884630aba33a264cc753274130063678b350d1e300263cc64f0d35300665b84110a6233a4231845f19da33143f9864d0cde512434a83a50746180c2f48c7919320cdc1218c01062e089c70446cf99e22cd43678b970d1e32dc9c3c371270e085c84e46cf8d9e33a45cb868f196e07a4a0288ab125e22c442188a70fc60dc49c646cf972e1a3c65b81e9280a22c445389210822118c22f851d25ee33b4662866f0d9e4ef2347c68f042e2e5ca068217286249bc678544f87e61152a26ca5d14b214449f98ce3086205e422a83f3005550c610b943719da02e462383730c5a50c410b843921411a3e3478b34a893104410b8a5d14b2117c662854b0cde193434a85e90bea49043ce94090fb11a3e0fe868f19da200410b83bc8d1f1a3c208540f827a05729b5c1f126d5104620880b72892503c623544b8ae6160c372540fa81e2e5c208821724de425c1b68cb6a81f503c678543981ea09e406785eb0492163c383921885230a44a1c544981721042a07cb970822085c05c940ea88b50143f188b11156229c421892f2719503e6238373212d) (q (ReplayFast.packedGroup 6 0x8be7328e231ca908ae1158e1b045b0acca76422b9c5636ec115822f1cc908ae07e85a500720f0c6c9820b07420e94354943d124608841528c4f045608b41138c7f05060a144074231831a1c9c4ae883e845f169401c83a1073e3af411783db1182216477082a505520e343ca8dd0845f02446c983a51ce639d407e8231189e31cc2d280390786082c113822f2405313e1d083a3074a33cc63e827d189d39d61d0839f1d1639d275ed3db0b4a00e4a4a93d91d7952561d0839f1d154f6e73984311cc108c62d2803907860a9411853d98552540223ac10508e93b862d28039044539ce1548e288463088c118884e9c531694713c0392a01388e1d0839f03561e5c1c744758d5a11d26cecd9d1c6538163c982d98b5a1b9a118cd9304160e841d183a51922327c63982d9046136766ee8e6b1b3a38da6e0c5a500720f626cecd9d07420e7c64f8cad06c20d8c61e80c1171936766ce8dc1094a39ca6dcc60d0c6d36769ec8db9093212bc25584a51b3a169401c8ee1055a53da6e9c365187136766ce8e291c46389c2d694d89b73169401c8db929da367470282a51ba218242b985830446214c4a091bd0c6e538c6e953d98b4a00e4153822310ae20d46dd833b07420e8c6468d9305f20bd407e8e2f094a12bc1d083a3191a364c1d28c6f044e2fcc1cf8c9d066a047c0fc81870fd21c8c1d889639166258a423c887108d4c863f483b098af0dc462b520d8c4a0ae28f0d3210dad3b5e08791929d3f15cca8f4e8b8f2a0adc1c64e6b9cd63772742c36b19fd39ae16b8e850b4a168c7354e859c6e3a2c6dd8e850e2253c474f84af23c222f449686d50d4e392a74fce9f1cc93b0e30686329d0b53c47428499095e3a7c76b4e859d864f747428d92a37f093c1104ec387460e7c19b803904964f6a758c04b049e525274fc3a10746539a747c0f725bd3a2e1d083a327e508c611882870add3a161268e2e9c0b0e841d295189b43125c36a4d9d87420e9430b95189b27364c7158e9f1c09366e02695469b273774a9b859904123814a8481db0f9a07543e98d9b1b26367421584350a0e550c1e285b71b42087c427885110163a146d88eb10c1615bc35086ad1d86134c23f4e85a41a364a6d0d5371bba3814125825d1b4136c62db85df8d0a177a6cecd9d1b25369603792a90bbd36761e98e851bb9364e71b8d931b363774a9b85991b3a09749ec95449b3b364c6cd8ddd2a6e16647028d9d043e092c6d0d4b71b2936766ee95370b3253726c9cd9b1c0a38dc6c994b704963774a9b859929bd364e6cd8e371c0a0a94a828ddd2a6e1664a8483d9116e230c7458d9d1b260aa46d884311b423694048860f087e1052745c8c110b2366c6ee953704ba245a6cdcddd0072366c71b8ddd00723a16702843708565454a9d4d9b9bba00c401c95370b3238148df8e85119a216410e824b296e10dc6cd4e859c0a54dc6ee80312a2e00e40009509086e3a142188e8b2a8e3a3a8dfce052a6e37740189517007216648df94b704960874428880b2a8254ea8dfcddd006200e4a9b8e052a12366c6ce8db1085636948df8da0aa8f10fc1f555459bba00c41ec54ef867653baa9bd5371cb546fe21f8007237e46e2aa1ce052a1238f2aa0c5930bbe1a14722553f8b6e177aa9ed1bf0829488e0659222aa7738dc906c4371cc1086e906821aaa731acc9565537874638141d2887704da0734135953583b60582a99c0390066362aa98c583054554be40c83daaa5b537410f4839919620e2436c60f10da4a32a82c3a107460e9414e9505053554ae2d687930dbd54a645e86a9125a1b52a93c4af25ad4a7e01c929f044154960268070aa471c640fc5521806a0964a4a551f8b061b82a8ec6b32561546e3ca86e6a53f2144405929e9d3f0e841d183a505d60ba42be801b049139ae1d083a31d3e539c735551981320a8aa8bd50907460e942da85b7049201646ce55158f9a0e843eb83a3074a0a94a8a857b0c46092400c829aaa2b0e841d282a505520a7470d55138c420294151551191fa249aa87c031122d50562cc825b282953e63078414a407201c90148ed8b2a53e2464c8ed119154362cc9415a82a245aa85c54301960712a68c0fd29a153e635494f8aa130e8c1d295078ba6019412455058af6006412455038b4a00e4a7b5501a87a088aa7fc5b707cd53f6048860f082d53ee3cc81ab072153e638b84a70da953dea6e8222a9eb10d40d654f38d661b7aa78c3a10746046435f82f08c63250431854ef80060014144886905bd53b61d083a529a553ae1d083a5064553a609293190da9539e35a82eaa9cb0d8c65454e38ec61b9aa70d4dd0441537e48b94dd90ae22fc1ec54db834e464aa6cc6b30f261b9aa6bcb89170e0d945cc54d58e2e07e2a69c0990535534609291d5122d533e0ed81cd2991533601a812523aa088294fc5b7253d532e38d81f8a99302340b054c78d5a041423954c58446530e36a94c1925a2152a5fc6a90da952f65fc8317195952ee35992c0a9730ffc26954b787460e94a5ac059048152ce332868aa9630e643a4884ca95f1fb49e8c1ed27a152b6459892aa95700e41ea93d9a7b2087a7abc039006a3d5aa54c21304220b3aa53c47b09a9529640091c0a9471fe43008696a83b1af4a0e54a18e921de2662c02b261e331210dc035043515863ff93508407) (ReplayFast.packedGroup 6 0x22d63f788b4a8b30ad4a2c55e781a63fea8d5c54723555796af295e7152a0d8c4ee55e786ca0dc44df55e594f62a941b589c2abc70854109838d072a57860b9835c9c4f16942558e269a9b126c6a655df894a0f6aaeec5a107b5576e9f0829aabb306a409755d78b1616248d7802b07ee134aaead1c9025d107620e80d708a94fc638693f0aba7170c2e287d8a90b07dca4254dd89ba5372ae8c099012a467aae7c4370d3157360ba8504ab971f3c3e486c125dd572630c8424ab8f18442d3858eab8b1f5c3e78549028e134cae1c05f03c508ee11d8310a8f3097ca3c55c181fa475aadfcd93049e3652aded2b9232a091aaddc5110aa556e61b18b92ab6f0d8c5c755b5870a49baad9c6730b1d56c62938419267a157c0e381cb0a0e1f2442f5277818e118c93b926892db1fbc4b655af8c5a1f7c34555a7819211843318446a9c7026415054078f821f243cd53db8fe21ce28eec7fd29c53ba60fb83ba9dbb123c25384a52b4e3a82769c1691d91154626b896b262a1542764c1eb03193aee0f494069ab7249445992209a9b00d48ee4d478d520b726a0d3db2a02383421a8d4708561f543e185490a96175c21b86951a9a3b247698ebb1dd21a1421f84b71a8135363ea87c30bae1a542a2854b1dba563c6ad8eb51a9a3b126adc549096e12242758d5b0d0a3aca76ecedd0faa1f0c2eb86950a8a151c76a8ec50d0a15346c04edd8a92151c25b84891aad351e9ed84350856540470685470a96175c75c8edd1da213ac21b95411dc63b1c342843f1a8d56b625b94c6ab57069404c82b319c556a6192815c982f305c26d8c18ab4f540474a557f8d6a1b828ebc03523ae0882abecc111832117460d54f7a9ee2efaa60d5011c992d5e69b8d6708be2d5aa5ed4bd19214f6e70683e30bae100a6a6c54d0d0a10fc6a651c781fa1aa48e388ec9cf312b42508ee69cdf128424a8ed09c3315242a5957c9c2f0e043cf4e0f821a04ba706ce3f0a9615249638e069c1706946714d9f81fe123c0924d919102083c2b782df0c124f6a2dac5b70b7216d470a4885a98208822dac5b70b7216d473c8e188b6b16dc2dc85b52a02384a2dace0d1c2e2214abf85b90b6e36442b185b50bae00c412e822110ae206c6cf840a910b382c2db85b90ad616d41fe8e0f2b3a09a402c8e7305e639bcabf810505ba221441a95a102aa36faad0c035024938367068e171c16158c2eb95a0ab4b22ecad1c9410c5d5686ad080ff25bd568699d8dbe9c2f16dc2dc95a11c32540470b8e1309163832ad0c5b70b72123425395a31c25385e2db85b92a02384c24484351c2d382e2db85b91c2a56847098e0b0912122c70b84351c19382e2dc85b71c16175cabf825b1c2a1c743e887c30e8207740e794c918395686ad095a3aa1236faad0c1dd039e04740ae4e138a92152c70992c71d4949762a58cba9b3f497402380709b2315242a58d9f258e364273cc6c30b6e16e43e187d10bae1ce4a6a8e149c1715242a58e79258e382aa87c25d2a1d567e10e803110ae206c038559d84d24af2acdc25104ba3642abfc5490a9655faaccc099053d546e2d6951a919b2074466559789123a62acacd330a32352aa70c03929c1564e2a3854b01361092679ccf308053bbe49985dc9ddb20241f64e839dde3bb43b88e82ab230bb41ae558f9d7e13ac76a558d8d0a15346b3558b8a3a357a422c84512555626046840aab0f11bc69a5585887e559a5a6c71d169947ee2cc91faab07185c15055818c1e15baabfc5b90b6e55f66eb92c71bd955ee35a8e04aaf307c43f783b1244a4bda99fd33f088938362a4854b0b7216dc70692c71d1155dea848e94aaeb13c427792fcaae7094448b4e158a92152c70a92c71d513ab626d8d569c3315242a58e19258e3aba70bc5490a9616e42db8e17258e3ab2ab8c6170cb555be28c8ce4aadb13ac23a556b821a0bbaab4c30111ad559e02985bf07d555962a28ccca63314dc0d651dd8d4e4c648ee55638a92151c24092a3003615f492e556183561e72406c80d1179557e22e8d60aaa7554c092555d8a8a151c5e28d650a2235aa8f5c59d23d5556e2a3854b2ab302943108424aaaf0434aaac6b505dd554e41988bd07ad554600c80c2810b20cc45e8084a3c3125c8f0554fa7ce1dd2aa6c5490a8e4952aa5c345071555261279490aa8f049498cd3190dad4dc622f81ef26e155162d092dea82f032ca0b4c21811a3082943d2870241550e48088b8aa831f543e18696aa6f1fb433181ed08c24d869b083b0a6871fac231926926861a329b0d361115d545e9f38776aa2b19fc32d55098a92151ca7d55018d664a8aa7dc10f090149561e89254a9ef2f142878bbca7d31f8c3a393e8a9c707f41999234a9bf084413954dd8a7a1464365897725d21c8a3a1c7f30e8553661948310a92b165ca37c71d04aa1782a1ec7fb26a14f6e19c82a0a7b320d409252b78b9239ca901c7530a013af638b85dc9b63164c6d88e8ba826087a73ac7630ac9366e2db8d9a9ce70c041234e6b8eaa1e72711c5b70bc1374618082ec9b3b1c34a374cf387f2016c206422f820a0b7c117822298ff4c5c1ed4c7d89fa4b02627c03928ed20fe0ad826f02b9203e3f483ad12c61c8a142c2b707420e7ca7d422b845638da117c881109d08ae6ce8ddd1cd608ac6dd84ab095e08ba141c1e9256d))) (q (ReplayFast.packedGroup 6 0x42b4a408fb6a4c31fb43454f63a4c23d8ab7fd08721ca1c6487453318fd64cc2b7ec1f10fde155c9129456adf71fb434356f98fda1a1c4a682b0ad2b4b64b4a92b2adef1bc426056f5879a0f2c2044d0b879a0f2c2024ba19a160d941b88ba09a17342c1b18bd4ade70a2c1bf82b89a1b1d1c0b4851709f12f5e08786c091434ff4450939a97472f5c1b2837117452f5e5eb83631a192d265808b48adbb1f5c3ea861b05465b7404e81e2ade3023413856ef8d96137428c8fc4addb258c39256e9a4d6367259dc05304652c0e1c487c90f8214dcb744b0196022c0c1b58b3aa5b74b6c2c74b0186ca0dc4580546d92c651b2b75c1f10aad5b9e1c296e68cab19542c756e98cb21e82b26d64d00555b3e13c827300f209227e7c7d70faa5b3c7e78248adcf196493e56e582321212b71cb2703f20c6459156e1909a1d9438f5647ac8e18e2a40c5a529015b7e59b837115fd019e1f98066ac9b1f5c3ea81112c995b7605096ccadb700e401a8f769a5b1fa41d64d01975a34041b58d2cadb3172c1fc56d78d6a0bb2b6ac0d308a95b4eb638cb49a531f9c3f48d28ada31f2415983592d995b3e03096b8ad9b186c1514d278a2a349ab65c5712d951ea6b4187a8ad270724b4956c9821a5b220c7c1eb031d5b2e2b9867cad935b24a454c938de2324ab02c59d2c095b262c482ec97032e041b88c7aad8f2e541b18ca4ad731f5c3e487d50f825ae2b62c35d071d5b0e04b809503c55b0602180c2ac331f5c3ea82c7059258628f6c7d70faa5a9cb3691ecad7f003c00880de868f04541a382e8ad7b186c14f56bb8142078ab5cd2b904915ade26e84db19095ad61778312a77b071c9de56b38052009c9e592eead630524b408312ad5f074c1ae56ad8d962e32b55c64d2c255aa60988312ac1b14f4b0695baad4f186c14e56a5803203649f056a3872a0d62b50c7c90f821e7421c879ea88b084c108821528895a7e46c88b0ad3b0844138569b83de117c2ab495383d20dc44a989630e455a6621c8698ad2f15f42c1867c861b2df41b18c36828b0c3c1868145048957de1ab95f706b15a560bd829ead27076407a5691838e0ef20c5c51f03155a3e308865aad1b084410a830cad17186cacc5689a5d21c92b43c9690eed5a162a093470e8e24a648489288b87170c30355b3811609e2259c6c309653e1e33b95b28e471f7436587229ef73e1c2458f7aad070f441e684ccad0308541e886bf0b1d287e50e8a1f0b1d286650b8a190b1d59fe10982112bfd1ea68d784d28e531acc37247258e521ea4392567d86520922b3dc175090959e61b287492cef1b2c3bb5675811a09e2b39c0df03c559c60f58b02acdf14ac283565989a65964266566d813a0a7a819c74702d2062e3bb9033031559ae2fa96649117120c445452f8a5e4e22b34c827113d599e010801b01bd59963248698acc7052418956178112585ab30c13509855856b0a93e0acbf1f043e78738985f1f9c617565d8fc214642a9565b8a4e1562b2cc1430909595e0e88312a65b07ac1b3932cacab141c280817925594d9e3f793671169594e3f58556ac3358640f156518b6e5432a9fc03907b501be026806f2a7d593e3eb87d50f9e0c4c1a781e2ac9b04540f1564b82fe05dc242564980720882a96c95d0e3d520601c952c8c6318c4429488991125202b23c1c909a559160d59406ac8707a41b88952ac8311745f3524582d233c4a1848458a7a2114a3e418f8a3a4ff4922818eac7f12bc714563da58e493c166563b8a1214e2661ccc3166658e622f8ce6963306ac1ca4b1196322c4458bc45d162d58de0308246ac3b025cb0e5635889e10eab19d4e306f2472ab18d26b062558be0b8817b072558b6295879aac5705fc1ae481980ca0912039c81900e5586e030961aac53012cb02561581aa585268acd1508be34a2b13c9630e4d504665a941119cd58660e99619059958961a382eeac271f243e09612ac4718d40f15551801e5542b10c42b08a9587e1ef85b2ac3b065c061485d90ba232c1f6561b860a091aa08c1f1282158661a580a127c1585e0699326ac2b026416656138a621e6aa08c7ef282222d2037d2a900dd58461009234ac1f1c648c4560d8e9a4c4ab05cc4903f21b2c61e56098042030ab03c0b7072908d611a94d8ac0b00ccb024c6188be3182b02c06f2c0720644a4560182e60d62affc0d1059907d606881f501e957f608882ecabf7220416f55f981fa351aafbc0a1053d57d60b7811a8823165c208422f8d5a08ba436c3c710d93316a548cc49aa71f246a9543b842a50ea90cc5892431575e38295d68aa314342a855f38b2e4f722efc5930bbd53763ee94dca9571694a5554d1806a534294fc597253d500e2309402a8fb07aca3e494586d225129e9c1ed27a5484626d9210abe3128caee55c78b86571aaddc1eb2b7549de0f792769da7144476955ef806a088299bc597266d1d0e1d08742a92b16e4a4a51f58b2647d2a85c39d2a154d7e288935ea32f03648cb487586e621d2448c1ef11214d1e28a934692f314544bc49778a7a25da914c39d245157b640092348477051411d55eb86da4dfa8fdc03123f5536609e94d8a94f1c14a53434186d60d024acc75512b138262968e08a80b07a4a0253fd83d64ff264cc52b193157a60ff9242a6eb14b49ba49678eba259a491c2091245) (q (ReplayFast.packedGroup 6 0x17cc2f3858ea32b465412457bb8e12134aa1cc34d28715ee633891cf2f5b5eb416757b7a83a0baaa62c5a329895ed653197b11489588eb1191ceaf67006406a8247239d5ec636581f88d6f1aec35b87d8af5f1c143ec86bb09a95eb606a82a0af573704bd28464af53172412357a788d65e9647088baaf471ac435787d8a8db07b43f4946d07615e860f3837303195e7e3aa835caf3b1d1c2898772af371fe4905579983da0d841d7579786b2046c3af875908fd4ce60659338af2b15242a3854b197a32fc2378cbaa9471bfc37e858e8cab19c432794a28c87190c32a40ed83da03b2991c1ed01921fb4331846126455e4e1968fd8af230fbc966948983b21162076d48901d95e362f6978caf1f1d4c3a787c727b61b74b2c83f52481155e3f58556af1b17e4920578b8fe21e6abc4c3ef263d48ae2ed87e5018e48ac40a9228af0f1ed4346455783de118c2ab57858db64f6abc1c70109a55e061b88282aeff11f428449139226148abbec7fb0ab15dee87490ef093a42d2ba5d74b2e9b5d3412d82551f25173e2e787d8aef3200ca4257778ff6157a0b8c12d02560e9498781e302e24e72bbad4a900564c3c02c82d2aee7084416a577186524672bb7c1ed075d5db6289846f23014756a4480ea82b304f40ac411fa3aa047aa8fc5ad2a3e196abb5c3cf079616142bb865b08755da6359847eae6b42a486884ab1ec140a66568c3d06c2327a795d73520523caa1d6c5830dd1039e0f680e726f20eb279bcf37215e43bc2578f66aecf15c42bd865aaecb1184a57574ba1165d2c7d457638a261b2c8b24dd3986e374c6245761a1ba42c424c8f68ac4f589c1d8575fa15e436c24c8f66aebb0e24badc6590f455d660f3837324895d5e309865aaeab1f243de8696aea717a42fa9240ac6305249f891d9103258c2ba8c227201946668cc9096a8bf1f243de869a837317cc2f39240835f0d8413e87ed0cca06bc16081b30372517a0d7c879249222644548343035e0ac2ba7d4172842236443f57498bd617dc9204d179a82397a680c1ff19fb1fec31c41298ff21a72091c5a5093203fca664005825200140914c2d999e32b459595371975303e2d3857b0c26496c3034c07879a5d225d3cba719fa0dac68b4b7196e2303c1b58c0697432e846804bab8a3614345d54bcd8a3614345e64b77984e30b428b8b7696eb146c5ba55df805e577a6a6c5a31a994d5e0f89356a42314349084ffd8b4a3ff2b86c6252e1934a63f28d28a6ab19a49aa55f1806657c23d5c7fb0f5514be3a9852e9033174c40c54a78286529a704c75b1c1151561c09454aaeb14fcaba533f8a864cfa9ecc0ff27b15d3680d824d1f755d2e128900aae93172c2c75747a3d20f52ba2d6ff0e361c74879574384a24072b9acf2b094612947b656fb95b22b942378acaad635ac48ec54e1829e078a9adcfb31c5242a296ac3ef27e125ee4bd902d094a122c7c4503f84a257ca812d13f204a09447e84ff99f6e439412890169227244c45d4eed9dda22da7a4c5a529c12f865f08be89e8b3d14b9a8f489e8b125c2578f449fab168401b84af1ff13d8e7ea8f6325a93e6667d909e9e6f3cdc7b684a91ebd3cde25684ab21693c267d990d304a2404a67dcfab04a24032606cc0d062e0c7467d4f039e063e6412e824f207d2fae2e68242929b2534b814bdfa6b65c0a5edcbdf17d60c645ed4f019e6e3c241288f00ac8343c4695cf2704ba3ef25f0d64117c125364a696fa99eb4d6c1584c0d9a560c6c67a4c05981a301418c8c2aa9f3096c7db535b929a49827c2c09129f13ce624784a123013c2e253849f091a3e12781cf0b1e06094479c4b758a1a2dd27fcd35b07b13e667fc82571f315d066328c6308ba317ab9fc21305713ffe2d08ffe989b0c7418d8c4c9e0b096478250438552410ab9ec0ff09324b7ab9dc497077d5ce63e487c12e6f10d43cd529d8b4643d27fec59d0b2e3ff28b3c5990b3e16948b34f358b9a0912798c5b91e5b0944a864ef980660efa77bd29d0b46169485a44c989921422779cf2d1de63bdc24b8ef89e5b3cb425784991e693cb6798849b1e595cd624c8feeae672074036520f849e483ab98c6a90dad5cbe1548f54ae5b414c15490e6a05343a42578f649e5742d485684a71ebd3c966fd8f251e563bea6fdd0291bf63e4a814c25d049e406a7edcf2504b63bea20bc8b71186105a7ead2d5093612bc8554f2b84ba09447824f078d4e1b5a77ecfd51e563bf41288f069fab3f6c7ea82571f293f6e127825d2051233e46784149e833f6c7a0849b1fc95cae7938efb05523c32b8dc24f2e355ca68058f13049e3ea2b93cf21202e093c7db5725a1aa0aa482757238bb65bb2b90d057213e0a9c7dd571f9e423edc12e90e4ae3b0d8cb84520f8096483ab8dc04b2e355af616396bcae37167c907c031241e0882b8cd1ad02c1460e24584a31e6901ce4a4803300e545ae8c1916122d612348ad5183ae32122c2519182ae33462424b917cac9b0854b265717809a012c80856e58d7e5b92b8ac0351de55c4e2ce92deae1b167492b518fa31e5c32b88cfbb20ae0aa4878570fa0920aa47d6504b9f5e0aa4825518fa31e41641538fbcae1b411c85082a91f555c2e44b9460ae13059c14156ed8fd25bb41d85707a8d61202b82cf85092e3de2b14c5a52c515c0e3f683b0ae03) (ReplayFast.packedGroup 6 0x2b4e2a0853f19a9204e03e806b0d661f043df83ef1025024e03586b300fa1f043de841901252b169f383ae8127114c049885e9027204c22c496388320fbc3dc408f87e21ee203ec07d011e14fc2a095b119a9240e18c895291c7142c20c852d178e238c1af836b1a1223860bf862f1ea22382471ccf1252923863af8358918f0ccc1dc408f80fa023a2e0c75f26e9119e38092cc80fb1704233807d111f072c31c484987621c864b187208b83170420c8b968b8301f40ec87cf08a2134a03ec06b00fa30042e086b30eb70fbc0a345c18f9e0fbcb2c44c9879e2122209c3cf0b5a104a03ed1a50f9201f40e884190992115203ec7cf259901ae03593af00fa149c03544238f821efcbc842db8bfe1a72047c5410a7a335a035c5410a7a170403583ef19ad01ae2e08e6700fa023c03584230a8214f422984550f9e07649668cd680d717042a0853d111e01ac2e085410a7a231a035c5c100fa01ac2a0853d07a20b6c2e085410a7a223a047c5c100fa01ac2a0853d011e1d6c44783cb0a8214f416dcd5908ee2b1416d48c7828e3562447c3ef1ab1023e3ad8e6700d601f42e08419111e023c46388e107f6114c22a87cf03b2035c06d92cd0b820f2c03e806b0a8214f45698f8708fa0f8401548e19dbe129c6e748c788320f2c2a0853d008a043c46387b907de0fcc569802b0a424e1a463c10f008a14b4097489b87de32dc3e784528eb701f42e08419086a1d6a447c5c100fa0fc433b841908a5212e0bc802a8847108c251849f091a3a6c27e8e9288473a5c24b84a91d9e13f476d42db9f0e114c22c842303b25eec2c7409383a61134284407d8a8614fc2a0853d00fa024c6b98d4505b6051e26784cd03b21f3c22c40938a7e15048628093109635e203ec53f0a8201f40a3888f218a35e2447c07d0a8214fc0a3884b9cce218c3fd8d770d96355a0a3c07d0127399c2a1853f01260fbc65f409383fe33f431c87bf0f821fd426994890a8614fc0498d3280fb14f429f8d5f00d6399c29e853f0a86351416d931f191615046b993f119f22b7c1e8841d1096076408991af028e116424283e12d72101403e803d184e089c7a6484baf764b343e7870508a6212620d858e9047114c22a87cf1027076426a47b988a611543e48c468eb7140428187c91f8118be0bf937c8b8314f42a18cc08ad314ac28040938a8614fc04945218eae1d6c2c744e58cde217a26fc5a309261dbc78344678a7e14f466f42318b8a1c142c741bf8fe61a6a049cd490d96352a047ce6708ce023c34285430a7a08c40df84e501261484a7f84df118d148674384271d45139634285430a7a119446e88e310122454a7f8521093e3a9a049c5951db6024c75544df91c21192118ce6708ce1a1411885430a7a119447189030e2e150429e84e48463399c233808f1d2e0ff46d582311bed023e34285952f56023c6fb44679ca2119c7338595011e38e2233c4371cc5104e30a858e85ff238446342db8a8614fc2a0853d1ae60fbc6a242318d0a150c29e846511ce2164a8741c38ad218ba0dfc5430a7a104c232810791be2342049c5b729fe1c5c4048eee80d70f7c71c8e67012601aa072c2a51dc1024e2c88e51011f150429e84a30e2e0f54aa184de80d7399c0728e5d0b4e31f445b8823118601ac6d98413085e368a035c8b911be22dc46185430a7a398c209846708ca01ac2178dee80d7023c0358f48811f00cc46088592412142c45e8903106e16443db81bb036a1eb42a0853d011e12bc49195210c5a3f546c684e10461023e2a088b71012150c1f480e11186104c01988c110b22074047949700e2092c12780930d5236f46db8ee1054a377c04d80991c3d024e44d85411012150c1f488592412082444083c30b221ee43db87b3037606fc0498ee1055218a41a1856f05b6170444782fe81271504404854307d2216446184130b2237fc1e18ee104121ee43db81bb037e070c1548629012615bc40381071091023e07085411012150c1f482090b2200cc6ff8859103a0f0c3dc87b7037606fca4b80710496093c4258ee1054a18a42b786a9102600340478ddf1b6f37246e28dc3249a36da6efc1a719c536f646088592fb93636257800485b71aa416d4c7d8b2225246d98d8d00724992411c823094612a476d4823917a245473185211cad0396733859101ca22dc6e083d5094637da072c8e901ca125cbed40e59bfa230c20985750b22039441183d518fa22f2411c4a30952208a63ec9151206150429e84e10a42208e76d8ecf18fa3ada072c0e51bbd148629f853d2fad03966fe97cd2f5600e46e088c110b2482445e8915106e01a429f81bb036a070c29e80e5104620f4bef862d1b7a12bc290818d00095f7e6e088c110b2248c6de57dd85523b826fecdfd2f9a5eac03487b9036a070c3d686871296209c0724dff892e5f726fecdff1bf95f761ed93172fb714fc2a086a708e137fe2d38dfeafb3026c01557d78ed6148247fc8e911fd5f5604a97d38136217a209c5430a7e182c20954ff8a861504a7f57d1821e00aa96dc3cb07be4b6abe7c7ff0ab15f362a1853d1b825e9423357ab8a8614f4bd557cb8d5a0b72baec5372eb95f263fb83b889ff13fc24284812f8f1c149e157c5892238a2be1c7eb0aa95f06231846119814d9e0f89366af7f1b6c36e8f86af7b0e8c38187d88be7))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf42ed90ea8d735fdc35c4ec9affe0accc004841900249fa35cc1e70d720634546944d14fd1ae60f38841107a46c448d93fd0d722aca32ac2050d1e294451c845b3006601432a851114c65fe452646558caa0d7c76f465582ce079c9bb8ec9107a246c2aa87e703f2295432a8a62b00b1be49fe580387960f3c21d8651156e2bbc2308ab2956f117c2318ab6b0030f3c1e893a10a02074c3e4919eafff0f3c1e893a10a02071c3de83bcaffb144457557fb860e489abfcc3cf07a2480ab48c7f706f65a4495957f7afee145c28e8ae0afef275428789d0afeb5fd428f851d158d5fd64e5851913a95a0e3809682afe70f341e897f1827e133a2b4c3cf07a21d4c2b457ef8a5a5f9a22dc67b079a0f3c06e845aafdb0f2c1e8917b22be125c8c257eb87960f448bd915f09323e2abf4c66f08a55f9e0ba93a0afcb4facbf1c0c12ed51e9606e87a4afc3466c98e57df94da367456051cdaaaa49ac08a91ccafbb15c42be85e7260d5a1e3a393470fba1b2c48396868d771aec23f57db865a503abecd1a7272d519e0f99466afaf0dc4a6b54e5a9ca535abe8c1fd10020c9491a4b7786ca5bba5bacb7516ed5e96bd28468890b1adc24257cd864a4bb2be5c51b0315184e30886130fb159ceb619672ad630fd438696b0af5716b475546458cae19142c75433858a50ccac157a78f7e48d2bc9d29b0b1e185c8cf57918f7a1b02bc3c7f10e815e06308861726dd31ae22b8cfc98c312947144b1f963e31846354c15982a117c6145773811a2ffabb2d15b02324762ba3c52b23995c2e3fd8942add33f747f684991e8d583e25293dea30f1d043f886e6a2cf1acc2424ffd8f9e1f043a04fe3a2ce3ff47f185931fc1448636d86dd0b1d3dceb0791869edf07cc0b8815c92eb25d48908f6f09463dca890c4a5094e4482b5dc7c126dd309626e84d7184939ae3fb8e6aacc70a7c14d965b8c3e0d62b2cc38527f5549e1fc857b08495486ba38564a9ff1c0c18954238c2e508aa74c5a12a4d3ffe2c18ffe88f70f341fa814309a211ec2c754c98fe61a72a4bd7a707a9104e3598412830b026415c4127830a03ec0934085806e03f42528085024952263df87cf0d39517632782b8a7b3123c9ec5423ab060a7404e82d2a82710e40d653cf806e12ac99a53878cde5b629bed0d7219e128c854537981a61392999c13f259b1c0426852958c9a1a6a93ec617056a538a922c7f90bfe2232915c31b191d48962369292a2db04f4b1b42338d5208ca8b0d3330009456e3869662a2331d741ae4fff851e479a7e2c5b928dd3f060258fc099fb33f49634fc184a601c27c6c24710ee01748cf4f7b8b621b9a7a6c1ff027a0ca4a644f058e065e4a777c4d90e4d03a69bc80e89dbf0cbca4c418d82ce0dac0c64edb8a2e4912463c7fd118d37a6b748de89d9f15cc2c186e69d6f1d8c1c64eab8d661b9a27ec4fd29753a9e2c184849d47032423093ce9d37209c0754e979a2e5e8a749c54928453a1e3ff86510d35399e3ff856108721a6a731c46119e939763f986030d2d204e0fb88129caf1a9c07f94e8957751541ac87590dcd2a6e8229069067641ea0d9ca9b13e20c7455d40ef807a5f42074c0e9036603ba728c7e5115a22bc4ae89312f0e1c9a71cc4a1093e3db270fc1cd03b6056a6ffc7e302d2145c1414dfd81925d926fbc36326fe059ca2e4def883e59526efc45f2025373e40083b89b931d5493e4dc5870a5f226e1d767261536f640096109b6f2fac43b869c9b6715c42be86e69b570a6c04e96ba9b47118c9154d8d849a093c7894d7b9e0a402a6bcc7c90faa1f04ae992329aef155c23192789aeb079c9eb4d73820a5f2a10ec599043917ee2f785fb0b1d355eb8588a89a975a0c26881e3021e522a6a4c5971ffd34f62bd85730c0d2426484914c9a4b10fc4674d238afe15dc3034d118b0215e43034d0984265dca67ed1d9234d33e61d287ff0ce21f62678c08d02bd322e3fc869a98fb00f4aea819523c5311e6238f8d22c212648be4c479ef61294247915a984f0c5c113900a846716e417a82550bc224cc42d88810466002c16e48cf919e3702442c5a3110a3c1a484d171092e45b247cc59904ba47eca098e2291c714740f58fc48f67155c91297028f5b144c4b541bb921223e20dac3a50cf21f620c5c1eb223101f6359929280d7238c92c807d00d61b0c3d985430a7e06ec0da87ad0a82309c69e8d11188e142c63e8d4b03fe33f46a48d330a662ed41b8818b172e047418a813f25a531f629888e2988f4ebc4714c2791c6309c0358d010dc5309e3fa85290ab130863fd965a980301140974ad3807a04ba471c53d0a8601f4660484b82fa212a424c03b2fb1204e1c19418900704fc3dbc1f302b5024e678877680fb01f421187b7012601f403587b3037606d43d685410a7a1ef4361933d26ea142c3c58bc71afe238c6bd88012f0234923dbd5b1012701f440987f515a61c44049806b0dbe01ac2d485b100fa204c40187b715a614fc2a084231a460c74610840c902701f429f853d0a82108c6b947b78a7e14f466f8ad30a8201f43ff853f102635d44018d230f6e01ac42485ad1cc5212603e87f515a61c4404986df00d51ede03586c30f6e06d43d6868510912b4e03e88130a7e150429e8d730ff635da409c42300f9024e049881315a52e5e3bb93e71a59) (q (ReplayFast.packedGroup 6 0xf3c764800d229a453c8ab9163020a168c36a894f110235cc16f82f306725674150902f20c616fcac0400d8b4a00e40064ec99a160554764400d87a23fd47a3820f0d3e0a9468580250b0a0f041e5857f079a0f3c7c0914d229e455c8b181050daa253c4ab88811ae60b7c17983392b3a0a84817800d20c53e061e88ff507b622dc46088811f013fd635686a922fd3e067a3820f0d3e0a9468580250b0a0f042bf83cd079e0f441df917722fe45c40828d7305be0bcc19c959d054240f4832800d80a602440064f47803e0f2c1e88fc3221a444488a80390d5a5cea16bc01f210e342c0aa8f6507a23d1c3cb81f923461cd416b90d91a160f2c2bf83cd215a42e4872929f266e3fe445b959d11020bcc6b942d7841e0f447f686ad05ad3d1e7db869f21360ab421c90e69b430f2c1e783d1221a444488791132216163263fc3cb079e0f447bb8f811f0649bc7c5458d98fe55b216bd153079a3f9c1e78fe907963f7434f82a50b1215dc2c283c1205a1e5c7a386e10e6a3fcc2cb85b7266e22dc45c856f1016182c2ee95151fe9007e2c6801f03673edc1269016803f163412582d7003e15fc1e683cf048e4c3422d818d074e430c85c81b3087e433a0d9d2bb036516366d08d0b079a0f447db90d92172169494f964921ca213c4408d7305e60bd480b826d0b1936861e590ac910f16843548d73110e255c6d053158e7e07e2434c10506760b7c434928ca57f20341ea527f82e60d52937c4eb09220f3c1e88ac32ff24e84bf38501159e071c3de855f2fe9468e2c485770dce3b2250ad7d729c91a7e34f8a1523460e2450251a38b1215dc37393b314c629145288ec90a3240b4bf64a158b1200a42bb8017025e28543738ec91489285634f8017005204bc5028a4524de1e5c764469f9f6e0f2c34f911b1b82230442c83cb1dc2446a34fcfb7142a1a7c2c480290aee0f2c00b83d1140a468c2b48659149a291409796db1d92311c372859f2d06088c524885708de22fc6e09156a34726ec1e783d114c60dac1b88a39147a18bc92c85388d3f28547db83cb079e0f4450289bb24de298c1b58371147228f431782050d3e468a937c3cb079e196421d52678052005c0974a159f6e0f2c1e79267142a540c8a7526787960f44a819156942b3edc50a852d148a492e526846f24fd2856bf3924b09d6030450a524b8796468ea81915ea2a700a41e5801707a24afcb74812f03523fc2816c029002e57627c7d60300e13cce3e387bd0e792cee2df8b3a882f024430784169d930f2c1e8902d22c63e3c24c917e9ccf14dca134afb8fe619349054a558a6e10ea500cf33231a454a4c8c3cd079e5b520e0c36903810c9e28e81eb0fc2135c9a393150aa50b461e683cf2fd106360c6832714020b4451e468f8ce2399a168c58900520b4434782ef01a2007c2bf8ec91322091caff82d30f820acc9334991a3823b7c3e082b326dd0b4692582d126de03441698a550402007c2bf8247064a3b241a283b68d3f5fdc57d89de85a3034410087d5074a1f04b088a55077a0b441a5869f23ba15dc2c483cb07a21b847b18a4485a31f04b0880d1074a007c2bf82cd13220b447398ec8932308043e0961101a2264252ac201004a16141c982a12d760ef2500c327031a28f42b4926f06f600942c295b505424dbc3ea80d127c21fdcb088201074a00a42bf818103c6586c4c8c26901e90c9e05b818d88b628f4193850b1322063450091a31376290452a866308c2511c4f39475129651fcbbc948514a21ff49a185db03f151fe52a8a410cc62814ad7853714c551d6285892124d214cc5285447932229540fb850b0b1215dc2c2921728ea298c37081f90de6511c502865b0c5a5ed487a54478fbe116c52086630a861a3cbbc8a3914a252c448c9268a6ef0de4bf051a385e626ec40086710b0a07dc40991a32bda5ee4a23858c9403063451e832713764ddc500544d860e091a9bbc325146928060d592a0831b28f41938a0103192bde30296f4831b264422d818d019229020c6caf70d1e2644285818d0b1200a41778a351d9307f4192813d2f4e0c3a0c6c45b1d921a3c0c6816714713b261e683d10a82150cbf88aaa831b1a3c0f38ec90736207c41d8a39031a298a98ec7cf059d49febf98a48a46f5fcc56e4ec9826a04c452483cd07a2133a57bc183004a005c0614a018306009400b80c32cb228f24c9ca731b3a2b52420c62d29411d864c98d9d134519563f3854f09b65fcc4d14327932228f432a83268d731ae457887eb15ed1ae63f287e715dd195635c80c12fce07dc2c4801f004a16142bf92170caa19c440091a3246a0a843b097b92c36467c12381d303c25fea32ac841242e1ae40fb8589003e15dc2bf8a01048e48dc36f8655064a0eda32ad7e70ca9280606081f7004a16147649235076e1f041bc8a009d930304012947f0aee485c42086b92fce1624373865503a607dc1e583cd263a06b43fe81551a461022500c2a1059d210690b91dd2f691ae60fb921728ea5ed42c48577242e07dca3a86df2fce0cbc1db8655834a0f2c1e783d11e6e432c87790e109d62b0a193ca3d08b6009400b80c30d1e26ec32a820530063b2435c832715f647744208a00864f162400f85770afe1fdc32c96e71b8a0e141de87c90f46072c1698247064e1b9257dd7fd15e928066918a0115f6) (ReplayFast.packedGroup 6 0x1b7c8b1818b03f20f3c1e886cb152e18bc575846f246d154e2c485770dbe0f3cbda90ca8a9f1f9c2a744978eaa0dfc96e4443a1de436c24b90ae83630c74b91418b831606c441e86b9137506c635c89bb14a206c452297e703f220ec2c4857703161b7c19c8029004a16141e583d10d96146426291650886063417882a321f2419c19d81a5229106c6285852d2fe606c2262c74903e22dda0d8c443107607e403f81b1098a2b544c98ae114e615440dd87ac898b110c47f81b194d207e441d87dd0e920e6403f84d5158e2b0c5608a6d0aae05b455481b11162249c3348a2b031a0d94389444383f220ec3ee8749073201fc1e683d11b3a29a422184d5158e2b0c560816d0aae2aa40d8889f1162249c3348a2b031a0d9445a831d06860c544f9827b14b106c649088fd114e154c2a793a9036210fc262455780fe116c4c882d11456268456585570cca4c4a221c3cd07a2367453481f910761f743a485890aee062c36f8399079e1b2c4928ad513262b843d6846f114e45d48b7892708863e9455982d115dd24961e683d11b3a23fe52481f92422293241ec5332fc920ee0c586b913be5fbc0c586b913be20ec9d98af49077062c57581f9159e484491b4713863222d235cca450b1215dc0c586df07960f447b1818324cd062e2b4818a8cab1bc4494896a89ab07e41e683d10e25062e0c583cb079e14c46ad843a831707e403f84d50caa2b8434f87e700fe0f2c1e7864d05a22abc35c89a7016e10ec4e8850b02ce0d9c0c546b980fe5a6c48c8925249222ccbcc818d145e09f4a0b465589aa07e432a89930c9a1d3429f87f306720e641e583cf0876142c29b86b90fd223fc41d93b910991ae632680250b0a0634151897a8cab07e403f86550d72272c56d8511123620f4996869e8d7319341e583cf14a9195632683cb079e29540fc92110caa5fcc4e6465580fe1954968818c8cab07e490882d1144a07e43f3839900fe19545138669041e583232ac07f0fce0e64379960d0cd2290226ac1f909aa2b2c5778ae524225fcc56c44d5949a1354528455188de598226ac6b903f201fc26a8551132219543318665155228a4908850d031a289c18c95788cab195452247138de21bccbef46558d7213542a8865508ba1d3429f839903f201fc286854f1232083c426465593220e640fc807f1552484451386f32c1a02dc4e345518e9a14fc1cc81f9079a0f3c1e889a1242214344d187610de6154442689190caa1174411899c8aa3198c332899d08b6263226ac16d0e9a14fc1cc81f900fe07bc23185571232135437885510e25135603f8557123214fc0fc83cd07a213545608d9d14da1bcc389c84d0cc619947a38aa889ab01fc2ab89190a7e143426a87130de6213433186651556116c516471380fe155c48c81ef1b4221349a187130f662b340c689da89ab01fc2ab8925123207bc1e683d11aee368442686eb09aa04c441580c7019236426d0c6630cca3646513845b13b535de03f8557123207bc379884d0cc619946bb818d06321eca6bbc3cd079e0f444118a288d17118c3454d5b804a005c29a93a70cb2030a57ecd5b2dd52b762c480290b0a0decb4a92af064a0bb256dc7e72b752b468228fa905524232566c1ef1aed28e61e783d10e921d1c51c862f1499083e1e683d10de21bcc1074a05804a1614566818d053e28f41af8589005228141b48373147226ec0b9946506aa1ef417683251dd12b361b78a0493270f341e886f10de6264a534c5410a7e2b42513c3cd07a229a46ce8aaa8ec30f341e8876093b70f341e88a271b3a28b24bdc07f05be1a7a03fd7f313b601fcbbe8da080ff2b6c03f84d9148901fe56d807f0052005c566812f12f52b6e560807f139a276c2c48577079e0f4457e8ad5040a07fc2af8a3d2eee1f6c3de87f503d22b6c2808add0dbe2b441b8851f0d963ce48194afd80fe273401480170a3604bc4ed83cb07a22b9e8c88f79091e456203fcae71492276c03f8d9095cf2b9c7f34af18cc6398a4bdcfe913b616242bb83cb07a213644bd8af10aba1b7a573cfe913b65f9c2c4857707a21b947fa84d915e22b9c2ae8afd2f6a5db27fad3b3158d3f9e7f393b315a9336e2448f7493b75fcc5248d911a025fcc524850b0a663fd44ed852724b214c45738a3d15fa2b340b481e9268e0dc466d4ff5afe6292426c852724b214c451e89cb159e2b0c7f6c3711bfd3aee169951891ff275475d8a8c88e71ab44344105a53212dc08286ad11fe11ca7f4c4d709b62b327f3cac109ba2b6a57bc08d15ed0f5eaa183d69fbb128c8554fc3866a33c2518c397073a06345184fa58cc61994559845b14613e061e583cd011210124edc53313b5348e1e583cd1fbe100c202808d1a453d1e22d8a2a9d9322a4b814da19492364652284d714a131fe1e583cd0bfe100a51acad9286e268a443c24f1e2116363a387e30eed0f0612c93de85bf5cb47db42d783ae1f62107ca351b3a292200fc0390b4a1632006c3cb003e00341078fc3221a169401c8da0841f2914685815507960f4463f97eb092a12ac8ab400d841e1a7c1528d0b004a0f041e5857f079a0f3c1e882d71e8e3fd40068fdd1fd23fb47f38ff7020a168444384970daa0bcc4a7959d1f2e16fc2b78d910c1e3e92006c3d105ae3fd47a3820f0d3e0a9468580250b0a0f041e5857f079a))) (q (ReplayFast.packedGroup 6 0x7b4837904f20260cf419f82f705f24bf24f8c211042649b2076ca230422084c93680ec93cf1374b2e4823af3e0e2a076ca23136659fc4f380ed13c626b422f8ab481db08441258f091a2247744f38a2329521f3ca22821304220b34062967f104626b45518a750fde0c5c91d806901d9208e4f387eb04223c242eb8a2304260b34062967f24763ecc8098069049a208c0768a3a93cf288cb3f824b135626cc1088ab115da26a44f1923b1f66404c784806904a234448ee93231541208e4d58a23136626a44cd88231331278e4d58a231366278c4edc9db1351278e4d58a231366277e23184611561276e22e899a93ab085410995e093a30d9450449cd94162a941b48a7a9397286c5518361151d01fe18e85db00fd271e4d68999130a26c44cf89af132a4dfc28f93e72cf1270610a821306aa0d5c0e987c91a1126ee1b2976e9367037433d8d08837706ec4b549ab944652a41088213059a072c3e08638934f198c22e926093470fec21d49a184260ae43128eda933b17fc9754997842a084c1bf92d89327162c2bc86e69323145c2c6498d842a084c1be927e93130e14109945c92fb084c4bdc659057124a6108900c90831f7c42044d582fe1352492c3330dc524263f480ec814f0034053939c8efb1fbc076477b8efa1e9c3bd48ff85c20d72449c5a5241d20f62e4826d257920ee1ac83550c3e5662411c1f108ba198c03f47ad84ae09747cb4761872e1fa437895112ded1c4e9788c168dbf3edc2478fb48d8f16e42cc82510bc11ae62d285971f751a7e01b93348be733342318b2a8b133d9471c8f668b0b0944a68457f924600d408f45778fc6545c1d54569801a1d643ae85f28aaf26e452785111495154e24f849d091245722a8c5150a3e146c6c1454f86d632e2279c1eb03d2079c5a244d5842a084c3af835c85b719bc3fc82da898314743bc44b3801a076406b80db02c203bc0ae418d99a60dc45c6407f8fda4d82014c4632815005e3fc932a801b063400b871100fe1624014800d05da41ca22dc7ef15f90f961599438879f194415c418d802e0cb40c6807f210d0f3637d8550836707fc2989776831b063457b8016831b005c6808f81031a31fc00b418d80fe342c034818d131227e44fe81ef0fd62b341f289e308b627c20c6c07f1a1601a40d9845b031a0f344d58ab315de53e499141b380fe4c340d943cd80fe0f341e7845b2172430c8678ab7087e26721f2c0c908be1b1cb4d43cb9b1a35ea107c89310a1062e3e4879e804b047425940179a46083c0fc8569004a02dc0c58017158e275457084f3079605a43f485890aee16142bf80b914320f461b68282802f2914bf9801714910f2e0fd818d147a56d456e401783f2083c2b48025016e1f9c1e5801714990f2e03f92e71375005e23781f90de2009405b83cd0796022420385d700fe00a400b891d11f62574261872702620c5409792f8831700941078991016e03842b48d23031607e403f83cb079a0f445418a8d13822a2426a8a7f0fce4b9cbf98089123a2464542840711f6241c37885d7098225e44be83e5087e1b3450040259a46294410780250a6e153c522807f0b1215dc37297ec8a9f083c52285690a1a2932279c4f30a1a146c4e844f393aa145457043bb83fa0c943fb837b07751356107856903162a0c544846f2fe62a12012c07f004a005c34f82a501850b460198f8e841f0b441078d2315e90b4652281f90d960b442c485770dbe01fc8bc420f841e063403f81f905a2291453185190a9e246c49797b50fce28e43bb8371140a03044dd420f80fe07e41688a4514c614642a7891d12ba1354107872289ab01fc0fc82d1148a298c28c854f123a2574bda87e70b1215dc36f84f30e3e135498689e704aa40da26ac24b09a913ce10781f889ab01fcbda85890aee1b7c1e591631e923fda0dbc46f098606dc98442d1831607e403f83cf07a201ac16884d515062b3c31787dd15861d1c6918ac70aa62aa422f84f31342272c05c918b06e6283a2a9c45b0aae0e7451544f388be02dc4d042d189e61ae4168852724950b4627982d10aa616242bb86df031601fc1e583cd079e0f4429c862f151a1c4c3b08a7e8d731ae42c485770dbe1eb235cc2d103f21b2c1e883cf03162a5c31784f30a72154c2c485770dbe01fc1e583cd0d721d8621f89088d730f341e78abf08a61f0443144f38d7216242bb86df00fe13cc3d684912fd913ce2c485770dbe01fc25497ec85a31d84bf2876110765ed4bf385530b1215dc36f81f907960f341e783d105a228c4570843b0a265d8cbb681a50c4a460456a84f3104620f2168c76110765ed4bf385530b1215dc36f83cd07a214648b99181087e20f416897e2907b20f42378aae907702dc06097e513665dac57a845f05a22afa3b0d7b50ec11eb61e890e08ec316242bb86df07a21d8403f917e8ec314b429986b90aa616242bb86df09321d8441d846f0f591d861e6843f034e3dfa279c44109e611bc91b806b00fe0f341e887dd2f3a25c44b48921109a1bcc4c9845f08ba4bdc3b08a3d286e28d46ce8a768f5b1eb4168883c8f5b1eb441ed7f315551eb61e683cf07a2264441189a30f5a2b5241dc3cd079e0f44557853313220b444118ae1134e1eb623196fa8d7301fc1e583d10d72455a389c99105a2265c2318a908d7301fc1e585890aee) (q (ReplayFast.packedGroup 6 0xbec26094df04260ae41088271086e092c224907b1f56403484882f51dc2213c42d8b3b07fe424a260ca6101821f8c18a82130572189425f89b903d2590c4d088ab125e292c26a8a370e92130452780b90ca256c44c78a531bfa28fa25fc3711371112610a906a885b1814a6f42fb83ee28ea028c1f71476014405c80ed05f626d40fb858b042a15e42c382110b02084c5108a09085a1f8c8068e351f56411c11382bf049a281c1d5915b11522844a5886f1057b3c1450f405185f601444da81f708922884504898b085a1f8c0f6976f1c6a0af2224c1f70892084c15c8211201a3eac8238f99049e183c0488f15086e0ffc84b90911a4a424a17dc9b501da0e7410a8211042627fc4f089eb0b7a1f8c05c8987201a38d4823906b018e07b44dd82bf067a22c445481c5296204c417d86eb062627a2216c9d1141501464da805103ee112410982b908624252028c42d00a226d40fb80ed042a08445058a2113c226dc50487e306ca24a41138a0722b628442a084bf131607b415e976e897f08444f085790b024fac3d58f98885b26d40fb842d141628844f08a09142e1f8c1b2853d03e2515c15ec8b1115203b41ce82150422084c806904720d6089c15f82bd067a281ca5881c50dd65aa2216c9b5097e10b22dec9ff06ca27aa25fc1f708930304af2442d80a207dc21680c1138510b6028842d01822772216c0510fc61124455892f085a03044e985191391112610a82110756515c18a89ad13ed10b63f18051136a084c216920d0ef110b63a480cb818226fa028c9b500a2059c51b405183ee10b402888b1280a28ea028c84303ee26d40c195e5085a0144065947d1541032e51b88db0a3a293a028c42d03ee26d40c195e500a2282c50487e3280a1d24454889727362784076839d042a08440658a1d1252089c15f8a0722b628442a083418de22132065c9e1042240340768211044e3c145034051885a07dc4da81832bca03b47ef89c100a25cfc312909d0a2e032c5438a7b151e56c40f486652df229f457885db132a50f454940cb8a3e2a7428b851f02ce189407681e9280a22c445488af112e24c49cd8449057e0d0406595b115c511261088f95204610a47149020868323643f180ed042a084411382bf057a032c53a8ab522b6150ca85844915ae12fca5840cb8fc6084467d868680a303b44c089ed13d627ec3f181e9280a1d240b386651bee236c45888a911560a1c28b88d92492225c49789f5068256c4b9f89ef0c4a150c065950b08924ce4b7c8775296201442ca85bc938310e4b9f47ab8f56181a4dec51f1501236e3f19708885b07dc4da81832bca288454a88db04260ae484e842d2129236e0b381f7154a07a428589bd14f22704579851115d227cc55e88db08be02e44d849f38832449c2a6912893830854108855b03920c4c3df855891b703b40658669073a08541089421267e236c09888b313820c2a4dec9ff01da0844ba849b594c20854109835502e626e407681f7042a084c1aa817313e626d44f889bd044e13541b88a9f0a2e28041088a0508724062502c3390422084c7cd9007208210bc81a928d10ce213c21a8ee1206128060fb83711416084c90649fd8d5a53bc11749bd94ca0dc44de49b593da0dc44da49f383ee03b450089f3044e27f44f04a01842a084c1aa817313e2135453289f994de37fc4de49f3842a084c1aa817309aa07dc4f989f913fb0854109835502e613544f689f5136a1f8c0f489a093f307dc19c84d5042a084c1aa8173042240140b280ed13f2270c4e787e3062e0eac45888a9114e492499c89fd10d64ea24fec513139127e61088f950426401419c89f9205627f4813842d0866408c810928d24c63b824fec21504260d540e383570f7a1354285851d0a2e157c56f49f983ee135410a821306aa05cc90689f39416284c6ff89b693e30854108821306ae0d543e3965683ef15e42c381f7286e02e432d8a0313c7084c8c748b58c4a00a20fbcedf03ee0f3c93a8a4f118e21844f2898f01da294c0fc8da3146507de93a8a4f01da15e42c382110426510c32d918f13c228844c58a1b0fc207bc23193f724d24ff4a43850b136e284c0fb92a102ea22d40d681551e49218610a82112f99099607681f914a628cc2ed82272452218413249cb849e3c521e7c213079d270618a83a8935b0c5c9768a709357280c51b8367137125ee09f9782916b0ccc68844478fd6198c97a9482888b0a941cdc023067f005406140ed94460cfc076967f13c626ac22f89f1135903b651180ed2cfe263a17bc519133d03b607689e514460bdc51d94a90f82470217bc33f03de14f40768a2313660844109839b088a111ca2b8ea329520b343e7865d018a511417b8a66888f0e6c10a821320de0cec827444586720e9c10989ab13e227ec222835f06ca272c4bd8af8888b03240f78211042652a416687cf0cba1f240e981d9288a29d422283152de111163f78397116a4d9c458850b11b2111c22283e3081e134c2838ad715c61bec09a95748737288c19f839b042a084410994a924da0b343e496af151d26ae4d98211042649b455a439b83de26cc10a839b26d6515c7518a7d09aa2ab4288850f138a515455e439b9366084c1af89c114fa0e6c50482b90c4a500a1cdc21328060aac1568fa2867f26ac52742f78736085410882130fda) (ReplayFast.packedGroup 6 0x29960f796ee90cb0d740f182c510c9298e3cb86b314ab592c9594a5188c607bc79e4a4d88c22c5a42ec5a90d661cd437244cd899a4fc438282ec800300040058124907320e41f545e5a91a10bc31745e390ba2cea2b1c5e50ac6178a524c02f00e1173e2e585ce837706ec1e6400d801a3dba522c00d2f25290600691208c8b00343224643801a190a51ec00d2fb928e600693a2946b00347ff40ef801a03ba2fdc00d0bf5212600688488a4300342904231801a08c2518c00d260d212e006884a945f0034bba4a2d801a50d2515c00d2e9128a6006978c944f0034bc741b9801a06e2512c00d294505c60068170944700349da4a1f801a5efa50dc00d2ea528660069718942b0034b264291801a0a42508c00d1f0d283e00695ca940b0034ae34075801a01d2500c00d198927fe006948a93f700349ce49f9801a487a4fbc00d253527d60068d5293e70034a1d49f1801a329a10bc00d042d25fe006897e93df003497749ed801a479a4f5c00d24bd27a6006921493c700349204141801a05024f0c00d2359276600691ae80570034015458f801a163a4ebc76b0ac927264a789d904223c94ba58fbf1ff2129c4eb494f929e27224ebc1551e7527261088f252e9627240aa89d693930844792974b02aa3d2a4a7c2111ff227640768215129e089c4e482151f763e9c8e38fbe939300d4128907723b643ca4a7c0ed042a08441098f9320364024801901f006a1aa407e88ed0e2e27244a7827d2bf527661088f252e96014407689930f2e05547fc89d91f723e4c79d82270942162c2bc86e5065a29aa4ecc2112e963c947fc815500a2264c3cb89e113ae09444ec90ea93c3084480c8f4b13b3128452149d79e7609447b449d180a2265c1c489be939b00d44e4c6a92989270618d81f8933b1fe44ce49bd8bb639424ddca4f0a1e292a4dac227200526b63e4869c85af075416b44fb842a084419b84fb12f926ae10a821129fd26461b88990803f124400f49a1874e28524c3cd931d2d26063eb8d788f6707c43d94845ac322112420c099108125f6af180508ef3162c3bc48ff82ee23fa4b9d5bf1bb925a63a9966e925316946a448db83da5c0a467c54519f122d60bc977e913f1bf4bc243e581320f9244ec06b1c8d21b600682bb01da4c3a42dc3152e89211630d91ec90835b44b454815842a5b223d5c2b32c650836106886c8ef31c1c90c4775894e3ce2343c5cd1f9d019e06d80668b0313d4b1e44fb8f8e0c4a1e5c3cb1f263ea41298efa8983084c224d7251f650af610a821122b6284450b858b0af2161c2c084db05790be60288389042a515417c83cf81da28dc1d5c27d14050be60c1821104263e748018251049a093c82b90451e1a10040aa905320923d547ab85a5050312948b0405181da084c0288449284a0eaa065c16d19d9014614080b705f201440658361079e280a065c4c11475014610a821300a24b6417c80cb141219348c740cb8502060c10a821300a24b6406542f98502014490b82f88983014490b828085f30a04028853505f1112610a821300a24b6451b42f9842a084c02892d9146e28ec076821306c2293c4c78a0314a60be40f888b505710bee0f696f885030bec011801501860a049d3805085f31fac52942818502014432c973f0503280c17c82150426014496c80ed04fa2a2c10a821300a24b64076827d04fe0a044d58213231e085402892d91f5610c421b864d212a4244547909708ba233a17cc2f90757280c17dc97d00a10be615282150426014496c89ab09f507de33287eb24e6205434540518046005402882a50756030c1d582fb0a160be4530805101da13042b081f704fa26f44df41f78af2161c02882a50cb60eac17c844914c207dc10990610c5a2a3c4eb8aa32736516ca0244c187560bec17c8a6100a203b426089bf0a3a2a2a27dc213208d0eae07680510756130613e82130892411a1d5c05105f2298417d82a50af2161c260865b27d62a2c28c8a8085f70144109877903ee0be41d58a7b05f61124530909d0a6614b45458a8703e24fa21d5c44900a203b410984fa85f70be4224805101da084c17d9425137d0bee17d82f90892298402881f701da0eac53d827d02ce4f9444f889d112e210c43e89692f4221044cc8aa326c6505c54c43ab80a203b453094051152225c9f282f9146d0bee17c844914c201440fb82fb0d0e07dc0288a6108920be417d80ed04260eac53d84fb84fa417c21c84c085f703b44e189cf137e1d1c13e946102da06bc44f889d112e275c453887d115213eca0b82fb081e4de44e24687953e2a1c3f1971c875705a42248a610fc60a0a17cc44914c2085410984d506aa27c40b982f913f21dd410a821306ae1ef41aa817309aa29841d5850b26a216f6343851d0b790eae10a821306aa05cc02882f914c21f8c0b283570e8a112414183ab0ef318948c743ab8fc608643bc81f112e6274c4598d0107560c644ec477580a20854109835502e61112343c9cf0a1e274a2dec51715bd0be617c84c193c6014217cc21504260d540b981f71386298426a8a9f0a2e27c453281c702ca0d5c3de8745089203b41ce82110872157c87b905f204e2a8417c82bf097f1f84422444994c2014415281f7042a084c1b78373139a49fc4e142fb8fc65dbca02898480a3280c17d8051018212fc530405180a2)))) (q (q (ReplayFast.packedGroup 6 0x834198826114a508360c1839a82cb263c10689e500520144011801505f629840b28a3b070e030a0b2c1650fda1fa452981f90cde1804a644165874e01441af821504265dbc45888a91086225c21689b907161354bcf8a4b02ca071c7698283149e142c3fa855e885b280c0768051070228dca3093a514950bee1068a6105f6294c198c051070a28ec2a18463218a293a17dc02904c31fcc32791d0841b263c4f2820d278a09841068029054a03b421e805106be294c51d81ed056222c445488a7249249cc060876300a20e3c4dc833909aa21ac9d58a4a84c308344f2805106be0ddc1308a3703f21d249f18a4f14ca290a106c9e5005201441af80ed041a10b417d837914a6280c51b83cf0c5a032c0fb8a4b2b62293a17dc42d0ec601445298a03072626e43ef862d09aa29b4525420d841a0bec198844509aa26ea222ceb700a10cc64f2820d00521114198852d083205d49ba85030b16009c94192ac866328ec52581ed00a20d7c9f4862506622092222c0510ec60e5217dc023002a4fac061420d8ec600a4028835f01da08542bc85870cb6280c22284c1034a06ac0c184bd2b62250c94287db13aa13c4332862d041a3ef483c8f6b21da21bc17d80fd150e166428991d689e301441af80ed15462b8c54781ed1aae0eba25eca5308c6293a223c13d062510b6a208028866320043de87f312f90bf63a9962c85ef085410892ed140d0986198842c840b08147d9420d94f2282a102d4ab215103ae94486988053263c075802914a628fc22f8fdf149d03ae01489db01d6081486289b0840b267c1028d01135d081638892590d9608149d98984840b266433f87df0ec601441af8183280a271c45584d5125e51a44d240eb88c2431455e87df01d6496454c40eba18a2af4028835f2ede22ac49793b3275e34044e2852715722a9c55686cb132100a6028835f01da0984075898f018e0814a578028840b07bca14402984c200a44c7820d01d64d94ad3820501da49dc0f784ef0a1a13c4a4182f72362247cb2942f783de03b406387eb0a7a19941ce9483088e20b441085d7097a4924426894f05860bf42f14205931e0984014820d26ca03ac0f780ed018e1fac332820510fe252c93982c329661a342dc85d70b260bdca7e833f11aa234456692790552245440585551392148c26e85e085ef03b4332887f24e64d943f5894b29661a342c982f7067f36e444194fc85ef060c222420d80a203b455e8a99070a0e1c1bd8a0d138a35d453e420583de03b40638e9a8053263c13080eb0fd603b40f7820500520834076851d24ed083631680ed0cca031c3f5820d05ee4e4c07680c703de20a407680c70cca0bdc43f82c324e6189c31587eb0a7a0e7410393652b4e0f1c048833f04ae520c93b88210a1e1d9c42688110dee1bd42f1433f81da21fc939936501220f1c0638665058616e42eb86270c561fac29e839d040e294428c850f0ece253ca7e8811124e2344376893485ef07bc74d420d80a2271454c838314190816076833f04c103ae076826100a20d7c4c780c7040a16ec10280ed131e031c13080eb00a20d7c9d9820c840b0814075826105ee01440768af313a60e0c1bc8945142d0bde075934b13710816076898f04c203ac028835f05ee0e1c1c2837b13a626dc4df80cb139e14a410242f7931e098417b80ed018e01441af85bba95e2a8217bc0ed131e031c13080eb00a20d7c29a820da95e270a075c98f04c2083417b81e701da031c075882124920f3c93942f780a20bdc1c282611476150e076833f818e01441af94ae85ef098417b833f27c6293a19fc0ed018e19fc8ee89e504cb3444108974d1bf65d2c192826485ef08340c1838f00a10836130820d05ee03b4063805106be52bc530805106f628ea17bc18300a2008c00a89b106fe030a106c98f0ec6060c07682610cca031c97d8a0300a20ddc1068a3e84c3150c130833f131e0bdc52780510b7616f43348377146d19a654c8a7b132e08322dec05106be4dac28e85110a362a0426a899715d116ee028835f137e274426a837713ba270c2de936a8757282426a8a12867f263c17b826114a60eac2dd8989067e26e22ddc3ab0cd228ea1d5c543149d0cfea008a6085ef008c19f826184c2150c4c78a4f00a20de41c18a3701da084c17b939914190bde07682f710fe0eaca0b42f7904e520a130c54300a20d7c0768261133626a44cc945726d622c446c9421081e16ec17b89b08b7701440768381071214bc4ca898b26ae2692130c05101da16ec130866915e62ac41c083891516285c13e974f282e103c43c852f1132518456f466981da01441af87ef27a50986028835f01da2a645528381071229ec505827d2e9e505c20788790a5e22641308a9e8b7701441af80ed0b762a843f193d28b7703b4028835f0fc24f4c0f78a990b7629ec26a8a9f290e247c8d894828b770ce43b1940d00a1150e7ef8a52841b03b433485431372079c530805106be0e741ca838f14760a9419c84d50fc6501452588b1115222ac3a3851727d2229c46c9249109a24bc3bb859b27564d54a0b85bb0d4608324edc9df13b525164a28a8a94f301441af80ed13322a7c0658a7a94ef27840ad4a758b521b9a539c5a70cb529c603195c294df17e42f6858e94db145cbac4a6b8fd64e02534c0a50c420a7a533c0db0055) (q (ReplayFast.packedGroup 6 0xaaca8081d7079e10dc74a43cf855654040eb839b893a3b420ebc33d0c82196415587950f96075c24a849108620e6c0108dbf021a0d6415084371cfa3a346f58e6d1c3a1ab41e7439b886e125424880232326371a155c7c30f96142c19e879b08620aaa19ec023067a14f4aae433d8a8a151c2a8833d0a1a144c5ea433d8a8e15142a88bcf0a322f2a155c02302da0aac19e839b070f0e1c28a842c867b3b04249833c885b15142a3854b176a146c6a2439b887e0e6c24984891dcd0cf675a950906790e6e216849f07360cf2216ced92ac63aba1c3c5450a8e152c5db850d17690aae1558ec52a123b3419ec4ad1b7d0aae2498ecc82db008c2a28547199a332c2888b8c804715142a580b7004605b427782ab199a32ec595845f1d650aae0b684ef098210b40c1955b0862564c215858325460aac19e838701fe38941548ed4867b142c0b687c30f9610c43cd84ef016e37cc19e9564870f00dc2d292872a7d0aae7508e951d3a37ac3b58d4c82db008c260950102da12542558eb508563a520b6c2ab004602dc2a2816d08621e54759833d199905b61559501004602dc05e842d0a9614f4ab285230a3a150c0b6958f2b263b3c765838716860d0e22f8d0e82db148c2a582a902da3b3c69095930f5638820b6c35f07020e1c67f8b431a1e1d340b683432cd2520a28ed5651be615346fc44ef9cf21302011c5450a8e155401185190889008e2608555016e0aac2a2851d004633ac2a283871965008e2a2802316620d7c3ea854509de03246fe93d10fd233ac2dd8ce689df15142a58cc0804715142a5857f198215142a38cdf088210fc25084950faa15142a4853b09de33ac66b80230ec216ee3268c8b03f115fe2a28b308a3b155405b85470a1a2cbc28685470a9632fc155835f0192117c28e850d0556151c67283871961155629e80b7055615142a58ccd0a8632b41c38cd28a870d7c3f78cbb26e22caa29ec545199a151c294c50f1995148e1af85470a9634cc5a98d650192117c1c38d190a3b1fbc9e844c1898236fa27dc0351e5913c608d84d580f600aa260c1a5055511162898cde885b11141558545085a0e24621442d885a130428984450a8a33aa260c4c1088b10b415585470a3214346728389188110b62a38ccb085a111466944cd89b635c2222c2ab071230f2216c5450a1e333216dc7350dc50aae16d82ab085a1464286854719c910b616d82ab085a143c669442d8a8e332a155c2db055610b42a284c10a263332155c2ab0a16073c0eb81ad2a123b12155c2db0a16073c0eb81ad2a12030405b8545067a111474084c105563332260c5450a8e337a155c5450a96144c6a88c6d16d211846c382ab1d6a10fc75284bd086e3a5424e82fa897b142c3ea87c313461a52155d55b086238941558ed4888b02dc16d833d0a8a15242a3854b088a3514ac38d3e888b0b6c05b833d015a559419e842d0a8a151c2898489092612445b184611b0212f4222843f098210dc74c44c18a161f543e1869508760fec75444bd8a161f542a3854b086210946458e9f1d05111673f8e8d0ee210dc75f442d8a8a15242a38d7f1b0611bc6b5433d8a960cf4286850f1a76117c5ad433d8a8e152c19e845f2b290cf65a9851916c90b6e28581cf03ae06b4a8480b703061f2c3e187630f4210c43268437067a0b6c74c4417887e5e5216dc50b039e075c0d687cb0f861e8421b8183016e54243b184310c9a0cf431282db082e0e6c24882fb0a8e152caaf8d32882f151c2a58eb31d223b1427584911a663584a018b5285b7075c28581cf0f961f0c3d08437086206b4a8485450a8e0b6c7598e911d8a13ac2488d5e85b7060c0eb850b016e073c0d695090ec61f2c3e187a10862193421b833d07363a6424882da879f0a9c434439baa123b4219ec50b067a153416d8489093a3a5216dc7c30a8a152c6b382db08c234d219eceb31d223b146f985a500721274275891307b50cc692a8e4c85f73ae42758ed085f31a9c3548e952a9a39b216dcb5526f62c1a15fc4dd25cd0a1e19687031e0a1d042e48483048a057c8ce925085071fcc63c426593ee28e20dbc971114e25bc47d81b684c718f4324858e84c319043298a24841b02840ab94e0840f117c2308d6682d7514c78288d682cb169401c91e08287105c6e04131899a050c26741018b521cd4abf4029917a22e4496880b236d008e2309638802b005410982110b0e008c2bc80ed02ca0834530802914060404519822720063e4c1e782a909aa4074525865b0872030c9f590190a1e293a080c029041a0594125821504224aec43092ed027a13ea014c101005221845194029820247744c78051020205940768227018e092c01482111382402c13283b504c50406152820d14c20594076898f018e092c014805106be084451d81ed0fc65dbc454924904c20e3c51b818302020bcc6139229066e0b6c5294101912e083453080ed131e08541088a3322b6291c2a0810102620afca5886eb088d04c61068a610e920594028835f04263e741a1824d049e05ac8228f0d1326055482d857f1ea9040610882151466456c5238541249229844c180ed018e0e742c58579040e084c80190090d560a1c19e8667103e04c408089ab03f21b8480f86a91a8e1b24423426189aa26345258fed137108360b2820d05f226e2106c029131e) (ReplayFast.packedGroup 6 0x290420b8675050d25be0fd80d103c5259614a817b27de467a4a7c34524d5138624e84e083bb147c0ee477b8d96147c3bd42d590da0b524a5c06100ba078a4a2c1190d7e374202bc05700ee01542a349438b4a4b5a49ac4af27bd247e3e889138322078a471c4d32f06502246cc8d911c63e242548f7491c712442498f7c91b35c147c8479f8eaa0dec3cf48d58142078a466c74906d6238a464cfbf21e6097479448998e1a0524b189765005627fc0bd81e2912f32cc1bd8ca290cb2fc40fc831917e900260048864910b002453845cf8012173a106c0090419220e00497b690ff0024a194879801259ca309c0090c251216004848490df0024a33400d80120032434c0091b5521860048d4a836b00240da4847801231f2416c0092e0d20a600497ae82e300240b848258012588a410c0092d851ade00486b690230024bd147e1801246523ecc009181d1f5600497bc8fa30024aea47cb8012478a3e1c0092b791dde00495d28e8700243a146c980125072300c00913f1178e004946a8bc300244f845b5801233422b5c0092621152e004922c8a9300249134547801247ba2a2c00912c914ee00492b88a47002492d4417801227aa20ac00923a50fae00491de877f002490d433d80124722198c0090fb1078e00481e285bb51e47ed41e18bc630720eec7dd2ced024e0b38749012505b618e84dd2af1008e38d83be80130024198950903ba394c2458e4c8013002472f802303ba105c70683e307a6100a004c00902da0ffc71f40098046077401c9477116e22044048777066254240048eb503c238442778eb883c354243bb8eb502da00ec3ea821100b220f417c82f31ae639c4086853a8013008c0ee803928ee22dc4048e492b0a381c72481dd004600e4a3b88b71186202421f800911020cc40b687d503c20be48cf816d107a0bcc02c82110076026401580f7021a0b747164331866236fa011c1dd067a16740118e590872380219ec777066239240ee833d1cbe36fc2da95091be20f5445b880907d6383421f83e70bc237e21f5c1dd067a397c19883d51172202c2da8dbf02da37e4a3781551bcd0cf60b683ff0eee00ec1988e4903ba1f541f5883d05f20bcc6f68df11b6a0cf41ea843f116e22044618d731f0a378c6ec810d013228ba1f5c16d07fe375c6f687771c9207746f883d523f25612198c1dd006e0cc407f84992aa50cc619894c11cd100262b6856b00110cc6291833107d638b2198c5490a8e0cc21f5d4e903b9002620a800907d5148e0ee85a12e79105e81f81dc85f30164136939e83bb18040ee42ab88c6304a0eece9903ba1b2475082f902da01a401187c30a8a15243e8854b0556397c39c85950e2e1b546b48d3912a2022440591a10a46032452842ab9d2205b41ff81dd1d121b2492e843f0eee3a320eec16d2a02180474a87771d1a07741ff8e89082e3a420eec60103ba39dc72f8d1704aa3a640b687c30fa21d0404682aa83bb54043008e9502da05546f58e991b8e03fc76e80352b4220cc42a81dd0c0205b474c81551b8e3b746f595011d2a03fcad0882f11d20ffc2d487351d1256b4a298e6c83bb397cab98d16839f12dc66441658d4e05920b6c16d062a07740e781608eef008c2178e5882db05b43bb86011d311dde6d68df907a610141f18e15049e3d220b6cd971c6205b40fc87770a8a15243d5c4dd09b2335a3bbc5450a921d9e66684db19911d8620285c70c0d0e1e2ba8606867b37d4a848db482db1c440b68735070e1804364803106791b2676e86c91d42375424595091db11b2676e84a3091a55dc6e34601804610d472c43878046396470183870c0236d4a848df5091a3be421a8dea8c0307740e7876082db1c440ee87c3039e1f4472f87390b6a35040b686c90c021d8608e815a8d9300c4a86433d8a92151c73486c90d521a9c19e46f789b607e237ac0311d611bb618e8ba28dd7160c21246e18c7a1a6a36bc57d0dc91b2671d83bf1cd119a646684ee8ccf0164313462b8062012c12780708c4f09ac95b460180463964a808e5f1b7e345c6fa8df9086a37ac24581551b1e05b4a4842ab8a8a152415587130bc7309461545e19bea12dc70c45bd81fa04922ddc03104b222122bfc2a91b7115562e383f88a8712dc27788c9298d14f6199838e8a77574401545238b6a3af228ec33b13f9143e01b916089df12dc1f644c1896e3bb225ec5a327b910b66208c430a1e31221e7c5a32e610e1e35386a9070e37d21cdc6d70ada46f21c3d54d1bc50cf61988e2c85f717c42c74207840e34d2155c5450a921c4c60e41d7977e2eec26d8bc282db0894acd82571b1d008e0b682ab00460e1c19e849509120e6c0eb83fb080207740e785470a9637347548c010042058439a8ec7271a10fc2c184251d71075e155839b067a12240eb80232a0215142a38e5f2a823b8c2158ec705f61a145e68d8087370cf42489596867b0aaca80833d07363a5219ec2ab2a020cf41e787c31b963b443ea85450fa2152c762842d080202240aa8e5f29921d045a68e7a885b0aaca808023070e0f3c0eb8dcb0b6201140978ed11d8a153400d80211daa07742a28549039e151c2a58da902c210b47528e132a4e12f41fd83f91cbe15f434282570dca0cd4614442daa023b142a3854b07c610fc2058eb50e6a10942c1938c879f0aaca808e6e83af))) (q (ReplayFast.packedGroup 6 0x3c5c5ce89af1e4237042a288b911be11ac2a68b191e4516fe2248fb3054a4c14a6995990c1216fc0708f1d2026093c0259605215116fe04c8213007603cc07883ff00ee3ecc8549013216e4ffc01582091b82167c1e185bf068a03bc45b856f20de1ab486640919f2626940488fb08c1f183c048c091087e54f4ac24d05887e5e946e04bb18552400c6bc8ba58096093cb024b9d9df63c9c1568f1491bb2784015833d02b90a7630f829c918734145d28b9d06d22ec2003c43f08d2237447388c3103a001c0364a4f887e293a6bfc61f066135ee050802a956f0c1c55b486590ca07e418e922a9af35c3c859406f9f56427c78a825d00dd35de7d5909f04ba3c526bace1b1cc20aa46ee4d678b8a1c3a6adc0a105420a7c0bb8671145d355ebd9829c974b0d841b78ba49a0b0db41b983671a09354e3f9879c9a97180cae7808b1a93180c206406f9f56427c78a90930b3200c40374d479f56403478a96292121351630182789427439c1568fb689f716e427d49d1942627426a0cfab1e92424269fce1b054e377269acfb3054e413a692cfa91e9241f2691c0371e7534662cf929c9a2f20847054d1195460c3a685caa3278d34260ec81cb02b920961d2808302ae21b441241b58b8a17240da83e524d933fe0ec863505a533e615097b90b925eca676c4772b9133461a282eb0b06538a662c297068a33065518312994f12bcaa24c7f8c46163a63ecb7704e131e60f082de93ff163c9e589fe984f1f9c0f58eda984b575c23d94a6983b1d743ac8a6e982f28a4bc54c138eee48ca607c07727993006020815e80eb01d44ff9326979b16842d2970d20012ac61ae875915612ed69af85511abd2dde2e487e096cb2adc1c64b63ab321122163c2c704e12d569e5802a969b1f3c3e0873c81df03bc11585e29697171cbdd4ab787420cc41dfc3bf156d2c5e3e981db09a52bf63ac835c95eb1f1c57a4af9944a1ce257bc6130cb50d3630f834c95eb188c551475f8ebe58aa579c7c70c452bc63f9869695df21cc30b966d0419161e3298641154515e62c385790cb50d361a6829c84030e4c1009665015202cc9de89ad27da03d41ae96b3019e085401549ad8f7a26b2576c2e113fd2bae01080de95d3204437285710e1d078638981e095cb252c1204ae386060cc2570c53b0fc12a9e21792e092071bcc48147878f0e2a9a56fd65508fd2b7631d87f30c8e1e1456dcaa306612b663e38349061d2b5e1d282cf233e01745634ad580ba091a1a5c23f057603b41d28345052a0d2c0a0800894a3006452840b18162294a140c03705012b3e3f887d4959b0a941ca4acb8ce20aec07683a50ff228941984ac78a76091a4eec5a513b92b0e198853b1546091a560c307066104c68f28130957f12ac46c4abd91b212bc8b24ab9823600aa55bc7590b1d29460078a508e133a4c384858e94cb160c15047af83de29943d794dc956b4e549634ab3a7960d74558c75d0b1d2abe9e5835d0ebe11fa556cb4b08ba2d52555d1171ee52aa62f192ac954f1e441984aa58356472a551c70b0e0e163a550c2bb01da0e9414a834b13c2078a54fc521153b212c2834a998fe20aec076872d036a290230ec61d06612a5e5209738952b1cb43998330940f0aec07682c5052a281a549c70f06612a46a1182ce951f185c2c74a8d86620d74364870e95171e143c78330951307340ef80f49507027406f471995061c648a5871b227d1c6638c871d22852a1e8c8913d09563dc2542d5a3126d2a0e88491050e2e4402119c7190b2a08ca540c0992cc529fe04b80c294fb01443f98a1b0f3929ee3de835894f31744a264a71844a364c36483090c26163a536c7c70f9e188a530c7f10f39294e1238a2d0282078a528c01b145d293e2ce97a51291292e0e981cb0359291e3e387bd0e75290e0d1819903c528fe23c85388b6b014406885b5148928de51b836f06da2f122dac67126da4ef42da927c947703dc0904a379a420dcc5d44a3384d64b92030c09900c2338a2f9c5f3199d284e33895d1007628bc1d2805124fa21fc0bb8141022220f41ac87bd0d39179604c862124e2179421242ff85fe11a2030c0990a8e066c0308600941b07cc7e34a0babe21c5c44488b894130b9c2c749f3816610dc4f991a7080d281e4f0886e94071e2440840298e2e128c01495f093ab01444ea49fd84d2120a4fccfcb087e3f224f8c157029e20824f5c157029e078a4f2c3012a0d277e02585b91b49277625593dc93a300ec02c89d093b710fc89a49d1ab3202642bd89d1053527564fa835a849314ec12449d39042030c516941293a30144015824902ee0b8441d49cf945a078a4e4c10d0055271e3b587712145271626b897727ea5bda4e1c5b11d5527063f889e30f3526fe4f091f09377212c28249b98526188a4d8c5210a0126be3df87cf0d3526ae51a858e93531f3428349a5a09642fa4cfcfb920aa0aa4876499b8b4657ba04fc0a3013e1f2a18dc6f306351b8633586e093331b2417649978d420bb24cac61d0849264e290850686a70d4c15143c78c160f1c2cd86a723ee47ca2b4c3a10ad20cc24c7c4210a0526360bd81770055262e39e86fd05d9222640585628637089c18d888893130d84b7e4985874e26844c1c38f20f525f60e593d492e30e8c09e81e2850f0cb438187f12f0e1cf42f685f90c0a) (q (ReplayFast.packedGroup 6 0x101a045c08b0c06001a059cc49113230e2045c08b04ea001a045c08b000f02cc0038bd88167092c04485e7016617248b680f08167022405981f51b7a1584003972904020bcc17b81fb1e7e3424b498c0f104201044e4830a8167179c044824b0166172431a80f1844a364c0fd93bd01e10af63f987a081670eac0fd8fdf181e02cc15e453b87461a4c31e826315461b2418942bd84964c142b0808903f6001cb9382bd0a7601da4e5cfab139640321d5c3ab011215840fd80071fbe5a4c4d780b702b65c9c76b84d100ed26de359811a87574c1404485e728b24c9c2d386250ac2001c7ef85e916f650dc1af864d016618f405b8393067227fc1d58a21143a285c61389b696f7158412583368bcf02249948b7b0496206404484068ac302241258b87174a179c8b68561254d2e96044856105b92e763388bea8ac3092c5c3832d0ac12e1e2ff8b7b81123c925aaca2527b52be65128af90efe0cc258cc34905d52b364a58244949f3cec1288f4a945f17d42c74407ab9e101a507cfb71c5242b2446c227186915863fc82111b6e4db4338979b2f0222348d4856119f127ce2ff834a93bf0dac62949d590224e324e8c31d03f126a61b18c5691330dc45be48238fe6532432687ad8f921e8237bcf010f5a40ec1278ff28b6b553c1d7453b87462262129c823072907d66c981f504a609346c54201989a316c18b8c5083eb364c6cc824f1bc9041e516810681e7089412180919b2614ea03bcc430dee30fa037d15b10323672003c0070c9a001c0378077277a1a4c2d38201286e17a42da945913aa07d4003820100de169c03b86930bd216d4a2c8d4b0cfe0384823909701223c547d583fb1032351c054c24f201901de03780f326da0be4003803b040250dc02880770bd20ffc218896f016e02a41318b55118525be8239097201a424c307909480df022410080071a960a944d693bd00de185ca2c94e301324c144f9835880df02249de89ad040250dc6a5867f01c24db4b90835b00de07d605b88c280df3eac78a806f0b3200c440c81f5201903ce0798201000e0a94a2c89d1260902462189093012242521fac3f507ee2a7a281c84b0a05251e0ea89a891cf51ec5b9489397120dbc5cc488b86ce2e221c8c36106da2e1a1abc35b02ee26641ab434b8ff252243a042018696001c15280890c9a0e449f6923f2d160802347c51b0a322dea16ec2dd28e1080605b82008bcb20a4bdd858e8bc724a495f45bfa0fa42048449069210a007c7d44569942a00ac2f18a0e8ac328942b445579f6642a48678f612c1e11f67d99013049a420a1a5c0b7000e0d2c1c88089264e033c6a5923f273e516415284310b4e03841c98437016610e431e8561271e17a44ff8557215e3c8c7dc8893203111ae1d081e2872302dc1c8416382c63c5a234d0452106402c840860f20fd0e46566834b8c9a001e003869885ff03f4a6642578a1a2f3a031c063027e0fe2101d3bb1f2507d612b89de820f26341c840b18146212c21240078bfe001a03acc011431001e0038fbd00ea352c05882ff103102c6070800700ea0fec1ff90b31e4e224c80e4091887e11a40838f8480eb001c85f8fbd21aa19fc070807508023c9c018804d0856432421f84692e66239a03ac007216601d417f8d4b0bd207ec4454075800e4354070867f054a3ef46e088b911be11a421f90c90b4a4c145348bb0800f02446a580071032482c3f983ff277a517c0fa936d247e469c2fa85e9054a01d493892cb05c65a8a03ac0911a96001c40c920b0fe60ffc0fa86712ba21a3c03283fb042217a49bc83f919fa02cc21d8a3f0055001e0488d4b00ea080c20080b10cfe03847d98faf1df610ac02680071f61080e152820314d20bfe0688f3e840702c47d9867f01c22e740448efa816302446a580b100eb4db49cf800f0032006c1088074816302442f480b1080208946c98d4b277a5a4c0fd80f192de222a058c2a501220264b5e95e70bea17a40588a690bca556496580b308fa28bc20240b181c219fc15680b1012202240788203054a02dc04c96bd0d361fcc4a383948407424c84a8a4f212103c678d8f191a0a3c5a058c0910b3e17a407080b121523c7485b804d231902c615280992d7a251c1128d930422352c01d80f301e20be441e8a5128be1a6c9ff834b01621fcc1c840918b7e11ac1fd820305fe3e74306842b012116fe23583fb0406112417fd305054a19fc0708a691f623ecc7c982ff1f5d080e154846b07f619fc07082030892400c4d282ff08564132101c46b0802352c1fd9693135e134c54482ad04064c14152867f01c25664b458a690a8a251c2df96072126425417f900c8b7f48ec0f090ce88d716fc2358b1901c23e4c6bc804b0b3a46322dfcb191af22c642df859d174a2ec633f80e105be10bc4cf849d0a9a525a5d2c46b163216fc7d08f9d2e560ffc048446b963235e458c80e117620aa458c846b07fe3c32235cb190552400c2df867f1b82038445c88df08d6269482982ff0a9a4134217899e96332c640448efb1f5a16740708f93009646325cecfad1f5e293c7d842ffab0a10fc17f4b198b7e2e7415682a5260a5a2c4a3959929da19fc07089af0a8a2c645d2960721212c662cf80e1202e403c80689491172237c235854d163240625cec5bf054a4c14b45894729da0224acc867f01c2) (ReplayFast.packedGroup 6 0x3a5e01091929d2b07cc05680749d273ecca4090a89d230734a9a4e8d935e3f622a3c21300820264a7689e10a8d3a2e0e591b29d13274461c4e8586621ddc33e47678ece07e237cc6f912c93a0e22c80db273d3a067d98f1d04b2420a73fc7770b1d39f62d592e489c717247c643d787ae138a73dc00b157901b6019806c9cf316a43034e7794de39c630d861f082939be5b6840a956b206420243f587ea4b0236cd63709a51b4e55a88188acf1b642b386d2972f2e5c9634e6d8856114a734d0871e4209647db4e638bf2395a730c94b273d397e07b869e9cb31e5c4e14e578e621cac20b881114e93876358878114e9361633293309a5f1c241774d299422114a681d703076234a46c242578aa2146412b4baf975e340c1b58d2e99b706346564ae7a3222b9c2508cda9aa33ddc7c184911f152a1e543911a98c7523470e4c15892a455a5cfc58318292da65b48b9f1d0a34825b4cb9f06e20d8c6834b4f9e8a3d021a1cb430686346a50eca1d169e2da42308d50969f11742318b4e98b331644b68c629ca71c5c27d4695a70e1a525bfca3718ce31641b88b7e9ca31fac3ef8d6a975f2e8c5d74e4d8f121dfc56d4e498cf65b62723c16909ed13261f884c89b5b10d42af4d55854a35524e6c9cd1b5a38a46914e418f82156271fc84b0a1138f67aa8f3b05523daa101c20320392ace0bb8ab29c7714842824d878d0a43b26aac5f31bcd31ae0d0819703c52db6635881895eb1f3c57a4a1d96da361c22f8d548e13044438448d98fa61f143a0408b811623642568a1c9c731fec3fa86e29c6b1d543bb473b8fa61f1439d4e318b5a184c3bf865a9c5b216c98a4e25adae1ad4235c115022211ac1754e21896a4ab26d0cda107a93876ae6838e9b9b16b46e64e199f5652ac8484e158e6a384e1c3938c9c2312947ad4e0dad2e204230ec6190c39382e5e08b0708c62efa703cea70849380e91987f70efe1dda700cb0f17fe118c5fe4dff8c1a3e726fdcc191836118c5894df985ca0c4a6fbc9952b921f526fac459165137ce66695791959330e79b85f29653330cbe08b2908ba2cc26f8c6c70b323a2a6f6cbfd17ee11745ff4deb9976333422e8cce9bcf42a47d990d72c7e3d826f2cf630be5378e128901e9bb31e0c6d44dd78f0236a21b9c37306da32e26eac45508a64c7c0e581d92db936f630f861b152931966de8f5e963b319458e4dcd9d9e196a58fcb1f2f822c6a6e5cf2b0be5371e3c9951e9b5b3bdc6d645e5a70617926dfc7b104312b6e1d18ada9b2341f47d48d911c5136f624790aa9b735f6498f42f1869e54c4178423f851e08fa6dac4f524e21e926d6c9cd1c520f6c7df95291f4d36ae7b084ad21ad363e02880a51b1e49c26d4c7c70f7a1ce26d2d7431f793196631846318c9368e3e787c90d8228426d0d1f92acd0e1e2be83869b3b12448bf4d999e96403c24c90149b2f3eb47da84991e753636bbd8d8d215a12a48714d91a69e423a6c7cbcf00552be63f88af89b1b128c24f90ae9b171b7c79d4d839e96123c80a4b9f973e2f141b28ba89b0338e42c484a721dd150e80990b720de150c8664d4b9c3638f43078e4098bf406487582511f7130562ba865a9773317c8584b11a2be540c7f8485b90b65bfc8458717211d2c2e5dc8b0b08be2f42526d1552a063faa155cb11182a2c4452682aa9a8f284422c4d1193ee0b4a682cfb32a0642a267cc23d140133467d59503212131fe51e9503214a429c80790a90c1e412262fd00f04a23eb211fc23f0b1d316e83e95031f51315e8a18f71095a44f2629c8190ba61602628cc63163a117c62f4061aa0a0182626c031237d0a1e1d1828680af006402b4a45827a5ad20dbc513036d12ce0e584b28723309c522417183e605c2186c39106192a961598aa496330acc668457f8b3e15fa51cd4a9147128d62b98a34944f28a451349ed984e27b2364c6c91c5d263e35e8b1892cb07ac940417d82fa263a45ac0d512c91e7e3fb879e857f1f9c15f4263987e098a3abc757116930fe0038014984f59fc00a4091844a0242600c49b1cad2aee0b98aba979f05dcbcb468b8fd61a2a5d8c5152d0d2e96b5893f089ff045c27f47d98c221f62148c21505212e5e22b8818804700e40114b87a172414c86790c30c1e405a509ca1321352dee7db950321592dc604c82b32a322afe015835b82ee0d6a55ec0372aa528f67d78fb11f263ecc3078f9c9447407485f84ef21bd101e0038015080d28864009300841b02741064a0f9e56283a4e6d0b520da3eb44e68f5e936f1ad44db430f99d632cc1b88b9282830c3cb46814086173444108830a943b125455f915c942f27bc3ea4a098fba2e5a4ffd68d1445226647f838e8ad31adc268435b80a215a41ad4709822a078a364cd93049a37720bdc02102f656422fbc7f90e7517ae09f93c30fa617922f3ccb32b72328a2b4c29314120d622a7c54f193915863eb856888f72764268440793de31fa17bc7f3147a1a5c3358a412cbd085e3788eee819f3c8c80c824f1f71029e013847a8117459455e92ff11b1021e4d08b70800f02e40458007010e5a7417b85f70bd607ec99393bd1512033406780d112fa029c020919304e2085c08687e10c7a26bc9e343ab8e025e1a17bc08b2b66001a0fac5ff0d3103c638483308117022c003826904d60ca499380d12a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afe382929293033c8c7dc88f92175172e86b90d109264332239d0532136430c839847321b102a605480890152172c13781550b4e0ffc152801513020e7cb2c83330fb2496499782311c9b1d9c5074981802a172c2d380a904de3b2c39a8981066e34f4726932e95472a8c19b4c65833a064c2b549299d7e24a47f285951fc1285600a802b041a3dc22e5c5cb0805261e18183490661195e53384588c8b42c4a558fba840b08147b090cd093242a2308c3a105d1172e0548089002a261c2e586110fae1f243e087cf0c8a4a4c32b807d2d023192322c0a90106261c0ab814f002a172c3eb805b0cb20a94b6c845103c628b43228a1518ca3b1c19982b5056e3556947854f19a131960548155130e0a94b2f8f2b1f0e283a50ac0af14292d1e4258508930f02a404480a90cb20a940aa8f891aaa05543998c6505b220444c38f8f168d319616c97ab130e31946c582512ec13e3e72d82511bb935566808f2b1aa93e360158a672fa53e2632c86e3015205541528f2b1bce3b2c92c85f29d9702a415281551e56379c32c86250be64ebc9d985270a163b2a7c3cf8103f21c5c85a8e291f7d3e068588f6921e653a483b4b4785b23dd4408445d88ba2d1a7bfc48d1fb93df6046833696eb0ed440248e796ea239a7bcc1fb10c2056a649c6f319253d5e4f693cb1ee13196b808d8b29023192054c0a90aa710e49d74165a1ae42a40b290cc846308c49e140a9818210340548333065e154a054c2b70cb210341528f570e6a0cd41968439080a469c0548d8d19b53d5e206855308720a9432c82b704963a4cb808edf1eae0c3e2a6830e9bab1d9cb934b45aa26375222ec45d1689386604e805f01bd02a67d58f15015238627bbcd8d1dcd2afe0289513014a2afa609c77f0f12304a7bace37295637727b9cb9315fe118c5ca468f8d1e239a7b8c86d05992bae92887d115d604ba7b7d24f05a53d5e84894811f55386684890a31c32128c84d4f4795ce5d7c86c849121590cae13a832b2a0d3d167d690b104ba3c5a7a0cfbf2a0642d279ed0ad29563eda79cc0ab01763c62796c5d300ca160278cc1f313f629da2c0cc530b0259f2780ce0d0dc93be613a83292a0d2a8e55184469ddf115422980db1e69268698e89a09ddb5c0476f849d1dd312248554ee78be62f525ebc2cf13da0b343e787c910da04345eb4ee39f66434c12e8f1c9dc321b48cf4edf9f7252048574edd9f7243ac12e8f229bf34a4c3e980f09683403478a9491212126864f682cd03b237e443644e1aa86138222ec45d08c62d022a7c9a10a9e535a76dc24110ee4802689c4611a2519f633e833094cf035c533418b8f82062a543cae7150d2c1622e8b04888f111c19b46d1a306122c2519039049e3fba0cfc4a30da106560cf819503c519f6048867c9db3154c2064ed78eee4c2a5eacb2b195a31cc66781ed17a93b5626e81f88d7b4fcc37486bd28c91aee3a986ba9d7f24a42d1859922d1154e98585c70809110e2a984429b3b3f4ca81911c8a5314a466945538aa636742548ebe9b3b154c6ce91629da31434ab748e791ce30625efd33323b20cda078c13f09a21efc0784bd58cca2f7a5e5cbd50a262f2a22dcc1908b6302a078c7c70f9e03c2766c6e905da04e40ad4ecb995a2e346698ccb03d206349f44ec78cb21b8a5dbcfcb1f0a3e7a59dd1c516752c265858b0908c22eda762c7c70f9e1f4c078446b88d60bb2760cbf90bb6333a526c76714993afe24991569ad7173c2c744cd9aba13346b54ebd907a469c2014e899d122f6275cc9fb25693ade0d1819910f12d765ae86329d6b15c42bd857d2ad6342a759cbf316de0d8c5fa4d2597ea5bf45fe40a7814e194474a45098a421422053cd2504ee029a692c5ff1a493ac600c95829d5f3f644324d259a4a295e52b8e949d571834305905c9abf3fb46af4ea983f232b418c8c90905304fc4144ea7910a078c04e802a9d4b2a8c7ec4d25944234947ec87070b8a098c4d74d2584e20f2c4328d249d1b38dc7a48ddc9697278495a46ed8dda2d2a46ac09d11a935fe0099608817b02f405689e09a9f2084671457786de15da6a1c2a518b52e9e5d3869a9a6328ac8ff4ced93de1a6a2dac7e30b692f6e85190a10ed642725d3d1d12b912e8eb6f8b2696d3001c00a8ced13dd2d9ea768d7f29c52d768f483d89697117c5d34b038b3a569493240a78d323f7c05345699696163c1188568847f1adc23f40a7814e17248b6816103e63a2c0af8e9524a24e7c12385f526820a3411f80410ef128365b4907a930746845ed8b5d09b22d9a11fc007002a08fc9a040a78bfe029c5108983210d029e1e58a0d014e0fec4d793c303c1283651089839d1a2192053c3cb0bea260c748815f1d2a26bc14184050a8a2c0c0f080a72325260e4d783cb28be28840f08fd91d223a2c9458e95141a4a4c8f2898306b20acc1ae4983810e260a57ecafd05660d625b4cb69174213745d148a197fa300c5b788a117e51b669f886d88f572f6c22f87ab09ba135c6a14bdb89ba135c5b047ab9a9e117c26d8d308ecf07e43d58766975f117c66646318c62087a5d1cba3175d08061008bda9d47167c37a45e581222b32265c4cb155101f609f80f10bca1f3c03e8c069d4301143e84e9d8cde001cbea8ce29d3704fc9f897bb048d3a56745932702be005474a8e9999c6) (ReplayFast.packedGroup 6 0x230442c8c0d1bb9102603180150b8a16b4399872d10fe1dfc44f840902aa100c11588fe8813018c2e2887f113e1dfc39687330b5a1c4400a840911fe364c71b95331cb63cc46ee48ff8c2635aa43fc0630b8a1ccc2d680a9081a100c02d86e72f562e7c34e9333270d174e5878bf708be2ff22e2c063065a4cec680840d1d7a597c7ed8f2b025217ca271cc392af2310a1ebcb272af22cc21a3ccbb175e2caa078d34115aa0b3a031c0a907ae0d1c03187890efe03c476b8e0307460cda078c34707ae1e243bf879501e216b400a93fb00f6100c320833707462b6c03e8c071c921ad440c8aa287af018c1a380a92a3d0d1e03180f1068e0f5c1ff80150b4e34f42e1930b0b8a174c1c385d709c5174e3c7878514e22a2a271c1551e5600549fd84e3086234a2271c31518590f5e03180f1068e100c862876302aa020c03d80a91e560f5c27183ef040e435c85490cf21a63d8438b8fd489c743140aa85810906392427145819e5617cc7ed44e382aa053ca5b85811ce629e45cb8a8b1b1d0f5e79584030ba60fc41038fda868f03c40318155010601ec0a7815701525d9c6e18403068e1f0443184e3096a0fbc7958b2921ae42a47d990cf21a63d8438b803507ad138e3eb8403002a33cc22881e3145a29fa1a3c0f100c602a46e184032ece05541a383ef09c63f6c5949259275e0cdc5ef85272dca456a271c1551e5601ec7398f811d8207e21a3c0f100c602a46e184032ece0554041807b002a33cc7c683471fb63cac2f993b31afd0d1e0a78157296e120c43f858081e33b64031c64d00c603c4041807b029e055c4e980a9002a19241ca838d066e21bc1a384e3135a23fc29dc0ad0055138e32485e90d22138c29d4347955a0b1455740f193a6018c054839f0766053c03d8083064a3af4b0e84310c7a03c4bdc88790cde5fa41ff93ec81e3192431e832500f620041cf8015141e47941a38345131e03c45468403270e1a72546c5e90d222a32507c649010601ec0a783b310020e7c0aa80a9002a2acc20189ad0d3a173c4228a0e9567192431e808300f6053c400839f015200542f4869104c627d435b8a0f041a356c55c4a0f86ba2accb17802a93a7018c0aa80a9002a510c0ab814f00f6020c19b83a313a51b4e03b8a0e8ad32e2c5c9845f15fd018e0548015081a169c2f486930d221014369856900c604f429d4063815210342f484050da60cdc1cf81fd00c6053468b406383fa4edc0ad8063086213922b4d61b0ad23b1a369c405081a1a442f485a701520054a218337027a14ec34886930bd2169c2b48ab70da5138e34886930b4e138c192830716c9138e3488693048e36dc27180191cd6560a768cf631be53b1e2e991a710321b4c1928395249e21ba2b4c5a7044a586c7638d930ad13b1e1128d930c2e184c18384e29d6b025406f4e03873e380c6e14e6b848e003c00d80d915423b826a5cd931a9639126c8c4a51ec117de2fb8ea49aab434c7d9825b210534462418eb529691a3e3478bfc998b07e4b5b8c7481530adc05442d980f629da054c659086e02a416c8cc5054a526415a80c11aa9342e010835b054533163288ec69507096c7d54a7195b60e7c19b40a98ca202a2325c087213917de5388d0a815310dc2fb82a501523d046c894cb16f517de3288ec7087200542fb82a52efa10dc6c685f31a0918fe1628a828bef192c31f85ff144a17da626c55508092ed612b854d17692f1e26e84d9178d002e40d800b00e114a669c8b5908c235b2222c5291da21114675451d945a046a153c2a70a391e963d28f9a95fb1d6457e42f181420bc2612cc271a212ace0138ab2900b3d444024c0d8b46313206dc0db289d301602e8f8697970dec7354a35984e28d25b8c61b1f95272610a89c8951f084c5474a978afa2a5a5abc7dd2dc12bbe1098b708a7730fc29d45e38d86178a546c3a1151903be01380ee94a708445294ae98f7e2ba241cc575184900261d08008878b0f1441c487f804221fa557c21319892ab6a758aee94e30854538491f8082247a555cc0d18092a4e18a8aaa900b045c5574661973e5d5c4028a9284af53dc12b8bca8cbf197c330856e8a5314a4666420796ae081c5564feb8cf63fa61f98f8c9fcf1f0477043f387e6195a7f2c7c1293d2c2e08c86bf1f5d2c260c5968e960b2c2c584846316162c14584420788c6081a7f0cfb31e9242a27eec61514e505960b28fb29fb7394c8674fd384d609a42064d35a72e59b422a488b9a6a425a1b3cb6f17b20d9c5f9411585da0bac08a92a4861b0c3464e888b18713f3eb278d2e9f970b24b3641bb9946337c66b81bb19293ebe4368f7f93ee467a1c8c86d0721135604184d49d8b1efc76247618ec210325a4c1ef2ce12cfe5cd8bc306322ea2586cfb71efe3efa174c70905d12c065a48b01167e0d8c5864fa587e219dc2294d4d9a9a43327d1c5890be5360689891330e2e44da2c4cd810b1243a425690e29b5736ac868494d83da25327d0c26b04d20ca422b8ef91f353bbe22b88191ddd3e7e508885e9f37114c22a805d2d71390672084529f2f476c8374f95a1ae3c747d990130b461bd2729cf6121ae3ecc8698e5320253e4684f90a30e2e426a7c7cca12b6e32ba7c4cc9d1962323c0dd8cae89373e2c8c2849b22f526064c090ea9f0f0b141204ecba7960e3a763c4370151)) (q (ReplayFast.packedGroup 6 0x572607d2ad088507de13e81f694071fcc2d4877f0c761a445018e7e976b4794a46941e911f2ed444748879f4e221c8044be182d24d125eac26b14f1223e1f78423111e11625dac3ef0f821f3cb234bad975a1fac6174bad98521f946154bab989a1032446cc33111a2f6230ec61d1d091f663ec8a7296ef56b498b8c4e8a07140c1ca47ad8f821eb25b5c969271e0e4a586c6cb2d125972576c3310606220a560c21313c20a8414f886d10dd2ae62c78e3529c52a2602a80de94db41dc788825d1f4d277e0e98a8c938f3cec7b4825d1de125364a58a7892934e5c33d8ac091cf14dc3d148618f7e5e4214dc29f0536187cb00483b8c3e0a7a189caf5062520561ac95188edf10dc21a87a28da310dcb9b45cb81322daa2bccbab17591556bb385af0af255c4558450385663b2a1b3c76f138e43d219fd0ed0eda43ba0fdc9df18b90596275833e81eb166c2c990f281c30bf44ca879a81a331042868c42819b1f043e4879c80e702dc0448a8901124ca404481fb1ab6034405c807307f607ec00380e101ea5a4c9de9617181e10ac0218437086a03349db89c9025e4eb4013810f0a065fc41b38e611a9215540b285cb1bda033c60b8bb48b97172c2a145559a7a56646ea883a86cf07ec07a93b701a2010c097810f086a10dc19a826b2fe24eb4070876702cb3c847db90172e36439a039c0b901a210140fd800701c203d4b4993bd2c2e303c41093b70aaa01048c984b51392009c0878f791d7e476496687bf271a2ddc31c81650ec23b6469e85912b320d9c40a8d7905be5cac8c680731292012c36888b711d2253240acbe12e82058c368972686cf1124682416583f603d49db804101a2303c20296170aaa4ef4b499193004e3de43df8639021e47645bb92cd1d7e4e3441089c90172092c19785fd1d8a059405983951ad60d9c21c844313310d9e8c78cd082cb07ec07a93b72326043c00380e10ec619045e681651bd645ac9928d15161a5c6c807416583f603d49db9193021e0592068c08901a207ec6ad40d1881a10dc02180d106ce0c94199886100a2102c8d3923f24b202e40fd80f52d264ef498d8f25276e20543df8d6b1ef220ea430c40b01a20d9c19291a7247e4964199840d017210ac21b804303f6001c1da80f52d264ef4b0b8c0f1e4a4edc40a9193086a0f7c013810f0a063c0443088692d22239c80c8f231f722ae437a486183f620ec4308a6d1bf120ee63c8bd886cf103421b80430172034420581fb000e2bb407a923d2d264ef4b0b8c0f019a4edc40c843513923c949d68d6b10760d9c8c78be1212d2bb6206804301a2102c05c81fb000e0e2c1ca875501ea48f49de9617181e2bb406693b717aa272454a8b7104a52bb61ca838b0eaa10dc02181fb01ea48f440c84352f162bb2068c40b1e7e034477c4d6bacda596c4344d5bad2605826a4ce1502c1349e08794da9813461c39f4b6594ea1e0420a435380962d9216bc1f11b09028605082d70c3e0d4a107c20f122d262660c8c0b1312302263ecc7d04f12bb619b80d3000e0e541c58bd525c2111c10a8aec9a2b3d240398efa979b2f3492b445baafa116a119d10321ee409c8a482332289344e21896a110bd33ce108806500551b5e2b886d694cb02841a78a651a5d2eb66938bac981b32d49678ce697ab1e34706942a975f0d3c17446cf8f8a1b3a5cbc22719292e4e7ae8fab2122250c835406d8066523c0364b6580da00cca9740b386e602ca406d473211916862d0880c96831f1c3de8e30957334647de85931f750a9e30682a68e1301dc27142f183c61c2417845859b2637747158dbb0b0a396a55bc955106a5682559d0b3155f4f7c7de4a8d83b2046c5334a7f85260ae2538cbf526d62ff2507c2f91569274e50d97549333272c5a0496da152364486746b98d723eb42cc90b0929b4024a63901491ff3eec9ef90b090ff42d49ef8fbe82634fc4098461180c6023430880630cc31814206461180c610342eb8611015219846e3951f1fa610143bf87950b5a092c18a8015065e1b94a2986b310fe3bb47a381531d3223fca758d3f1c6523fe0968191015a221478c487f8b062d0481495f7272e30b2330c5530c22018c33084051fa621fc3cc88ff07de36341038f1d2152404caa48fb291ff018c330887f0f32253420685f11fa61014308824b0c4a0c546c68ef711fe0fe410380471e3a0b44854487f929a1984031840d0be23f4c202861104960c544b683ef10fd25b620286250872062c7b78f76929b0cbc03148ffa72e3b9a449d0a927be3eca43fcb291fc11986308806304960c542068fd30bfa0ca419780a9173e55c44f68015081a281420297670c4a3a3433083ef10fe10e46c6487f840e2f5239bccad12da33321b9c37311251cbe1f78d2888bb117468a84631a251a8664d8a5b19b918466a480628a3b0054015851d018517163088998833f570483640638152102403185ff0e5e1cdc0cf83ff0b8a1cd42eb8625062a0ccc1968155218a3cac7738db9185917162d38a7315ee55c430a8d4a833f018c20487370bda1cbc39a85a70e2200542e287630c82163c350887f1c6e393c7329533033d21fe0318409062a175c39a85ff0e5e1cdc2e28015145221fc31283310cba10e46c68cad16562534667487f8666018a2e2c5ff0b4e02a457b8d931c6e393c7328d952be2) (q (ReplayFast.packedGroup 6 0xdf6872848f21b90da61b484ab094a438a1b4cf65093a3d9a074c0c101d10d861b4836081d30b9c19980ab03e65f6ca7380e920520df404b843517250df61738fc300e60ccc1be80ab03e65f6ca7380e90b0a00541c68dd90a6a227c36e8a95143e27dc6568bf9197632446668ccf244631ca074c2e7066602ac28e80e906be0d8429b809783e601cc00a81ad2522025c0b784d486c332e46248361195103a605582e7066601cc7e1851d062a0df40f997db002a1c44074889f0dba13fca8d8dd90f2e155479d8fb709423ee22aac5810aaa439425090ea8aab1ccc38884fb0aae364c2aa90168b031ccc6dd8f6b152a27dc07996a71e963d54154888c8aaf1ccc38884a109f6395480c8555952a27dc07944ff83e6427c7d58f5d213613ec252848f094240348489099213a469c27f94f481d30e346e68cb9180633bc59b90a1213e3eac12e868501d114763b1838d06d23d7484d84a5091e42444e1909886d31d8c6e9836906de3272173c1f305cd0df60f9837d0e6a0b9a1bec37d1b9d102603985f286fb0df40f997db107a10041ff970b08122d3422c80731652155a204c073002a020c03d8a2d2e1607cc0a781e30fae116479582071c890df60f98fc3030601cc00a81d303be4edc684856b0802020c39a80632e162f3404a802b01ee3cac2f98f610d3e42a2055c1f300e600541d081730d7a5f6c20480ab1076056c437815d107e15ac20085ff0bf230742f6808300c65c2c291837d10da00ac533820d2d2e05ea1bec18306fa3cac28e437d86fa0d6a28ec0f7179a01cc00a8b7127961a545088b1f1bcd02ae20486bd03e61cd40ae80ab02be5f6c41e81d90b5205cc1d08073002a3894a2a8ecf1b662aec3738ab11cae0ffc0ec8073002a17fc04189e11542029469a9696815701cc00a80ab01762782204c1f30d7a0274173c83b02b902760f986bd2fb605cc0398015066a3a140a7886f05ce030428e8da92cbe0d746028649013a1fec7ed8b290106119c06e8fe926ea257c546409d8d7a0cd4742814f10de01cc0f997db1d1a0b9c060851d1b5205cc1ae8c050c921ce437f86fd08120274b2f80152e16587c51292cb052e2a246ad8580881305cc0398555081119263fc87390dfe1bf4a4d8649151d15de04e84ce8a3b1ccc39686c31d0a0cd406082e700e607cc35e814f10de3a340b983a10ad60ccc18a803b012a14749d989c300c615dc26781ab06ba1d7c39b8995089a100a39bc9c308751a566bc869f1c7915de0b981ad06aa0d64540850b0e8a0374bcd8695143a11742bb8b1e8d2b25b439b42e79d0a05cc1d0869505ce01cc0f980830ad600544f8802a8d2b07cc35e97db23ca0bb434a8e8501ee1af40c18711219e434c7b090cd1f6600d4247859902421a7c41890a912020ff494c90b68d2b1a541a4834503e61af4bed82ed00424794199833517be3a140a7886f03e605cc1d0856b0d7a5f6c039801517d21ccc54a87c31b162a2462cc45118b228426c5ce4913da31662d8840297d35c2c35e965f025201cc0d58fa28d2b07cc35e97db1d0a053c437833502e601cc0d686951b52597ca328c051fb65c2c09484351b951a560f986bd02e606b428583351d0a01ccbed82ed00420ccc8f28bdf029e21bc74683a10ad60c5439994f50c223a642998ecf1b66100c75e924f0d2a0a7c8c78be912da31625f4cb1d1b16366462397610d0a09445f44e9983e605cc35e94f51d0a01ccbed82ed0c2200840a7886f05720e841a8828b152a2a2422884029d1b05cc1c0931882771edc09d8073002a3ce2742c6bd1b9f1edc41dc073002a02f235ec173074207cc0398015025604b46e78155029a1af4753840b0742373c0a6886f025a04ac43686bd018202745b8883b0a451af66e7832d034a1af26e7c12d025605cc1d081f31432373c04a87ca9b9f373c8ce86bd06fa3a526e7c1f3074205cc095812d0132286603980150bc2286256dc0731d16027454446bd82e61af41aa498b91ae262a4fac45316e211524afc47f100a160cb36469398e6089c64841c18cca18b40e0453f873214fa2e2c7bf06061712348d43f12bd19563f4831d2c4d18f61cc85150a7f1d3429f86548bef1fb41cb83190de652b446d44c18c06001c26085eb886e1842260c5eb0bd2001c05485ff1cfe1a4c3488e9508020ffc41e8a2104c61adc4328fa920fe41f4843900b210a13046e045eb8d2239fc2f58007002a2b742f480a90d26169cbe8838d13ea18f456d45eb886e17a400380a90bfe1a4c34885a7002a184474a8dcf07fe3f7c31e85eb0bee21943b390869cff17fc30183a3073e0cdc1cf83a310ca38ba73dc4a103120012735c5a3006209641104e35849a57ba718c073025635fa036ce7b00d9385603980a896bb16745ae4e03834a054c0a68d4e9b8f2dbc1b88bf49b8749ac8ad4db78f7e20042234d9192965ea26c7c59d0d0a54826c2d44b0dca27a4359847a81d303a446d40b5816a3ada6b5c9f72d992bc60668af09ab7114c42f83fd276d354e09595f49a93517c6a94d159de62d3c1278f4e9a0b012c127959e98f31b6c5184c5d800e0054523c1b92ea918c62cf86308e9f1e6c52387510e9e17ea626c4f5187a032e5958c731996333c0658c9e985f52ec960874f0f35291e523879a899f50e45b88330890b134c26787bf0f8e141c2424c2b807a) (ReplayFast.packedGroup 6 0x321c6418c81111e0dc4a0293e9190a22a43408340809f013c7f68d1e809f05a40f3804f1152040ea028cac809f199406387472492241c40f884d24e61aac9d484f90de21bcc7c2804f0206234c09b435585160d540e98690873f434c2db90b685ff167c2cc90f085eb00c41278df084ab168c005422b89b253420e6c2551c5e0e8c1cf822b0e223df46ee822b039a396c2cc8d930dea36520e6c711039a095471783a3073e0cdc1378e1e84570954717822b1cca0bd439a81f885eb07346dd8ddd006a364c7988e5a8457393c6ee81cd1b76168c25382f51cb608ac4cd87fb1c9653c417f8e2a845708ac200897285eb37740e68dbb006a364c128891710aa1fec4968e4b11da53c4715425584aa396c18a822b08023a4212ac3a10746095471594e70bae0c5439d42559b260bd412a85d7062a08941d1827317e11cee732873b2a4508ae0e6822a92bf01ccb71495b8c1a2d724a6ca6708a9251ea258aa2923f4fec4924913935e111a46fc4a525bd1dd601b84af0b41177e88f8435228d070e0e185de8a4b153429245578aae1dd4256849522fd0e6e3b6859b0735236662b84a7094245222aac5930aa916862d095dc918b13043b04897860a2b92324c6491e8600bc77f488d8cca0b0a442d2e127b520e62c789e30c261e82153c59f054d002e01a899b299a002c42b482981fa1aa4aa34813891a3c1a3fdc857006a4f62367c7cf0d9d174e2c185d28aef073448f41df83be15da3f3c1cd1c051f5e1098d6a8fa714545f043f38fa6253200ec01d07e50e660e483988a8f01cc2a34057839a015a300c1cd0c0117163e785c48f9b04e46a947c586f6372231fc05d0c7d1f0e123857d042215c47bf82408f770104061819b039a244a3d7c1f100e62d223ced2211a051ce6577959881df0084077432b865609e239bc2131d4d0d5e1d083568d9f1f4c57445d38b1620e22a0c21516150fce00783f289b7309c7d744cb839a353a25fc1cd1a2d108e3378b6887330764265431b95ce3542131c66f2606226c1f78cb708462c5c20d88291d8a098c2fa949a853f2cecab3427d8a625d6a0dac58f083e101a078c8d5053d018e031869900c620040fe839f000e00542e980f1027e208405f86e10d3626bc33685f51072163a078d7d128862004a528a2123ba09f42e9837710260acc07885d700c60d7c18a8fdf03f2001c36793b903f2324c1cc8541063503c633881b501e10e666508b8f19ae0e643a48167097d0c6e0fc87dd0e6e2fcc6468ca318de136c18d473783f21f7464983990e9252c43dd895b10fa1c9c0f08983198a136c5cb86aa8d9f33ac6018c9b19ba1f9c26d831b241631ea2e9c73700c652948ee88012fa2001c7ef873910ee1b3c1fd84010d3626bc8e893c30cd62d8c6ea85d28d9f001c7ef80631002474439b8a2128861ce434d866b16c609f48ee839f0dc61b3a39cc06324a51cde13e91dd03f2510c1af8a21062a001c6248b1b1fbe310c3d78c3c84fb596413e80071636018ca5288012fa23f7c62191d10d36482c61d8b9d111a377a13ed4432cb20dec90b8063294a2004be883a70e6e3f7c3cb80070d36482c8e8866b173a5a9c5b1899f068e174c2b4851b112e31d464a827d13691cde4008007002a286c3688063000e3f7c51094432cb220041cf869b241647443358b630d9f0d1c7018f2a8d9352745d546c7808a46d2031d4a51442001c21b806285f717f417d46bd9b8e300a0e0c7df03811a5683d8a83213d192601880351de900b601680c28c7306242f6c54d0d0a2f422eec439149516167848e92811f05d420c808f132516062d680a90cb5155e3ba849a8aab1a1421f91f507ce24fa27fcfc525523f0212fc25f0e3a4aaa1f3c5b7118a202c46f83e70bba136c23244d184b2567a25ec5231d2912a613980912d9d124619f8bec86cf00ac44289d92b8a121219fcbdb06ce0cfa22ec45d143a0dbc58f43a5a13a41d419d905485a30b4477490ac850b403478a804b05090b46248849d21b10a1678a90a12122167416841a7834e1e8a116c43521d9076e9998d8483ab2bcc26841cd83aa1f140e6863883ab393c1d281d51bba12a4142822d1c6e076c6ba8e6509fe128ca5541d58952349c0d381db0f9a1f140ea842f08721e74b1d44a9874a38dc0ed84ff1bba399472a84a9097913fe4b981550d910e9603984ff074a076c2158e6507a61f343eb81df0f8a1b4421a953b1c8a217c72a876b1439147628392c089ff1f140e68dac874b1f5c3e28e7f0d39076e6c981db09fe14742aa8ddd1cb638bc6ca83a50e221b1c954862a8aab14740aa8e2e8a3b13fc0ed83a3073e0c5446c886489ff01cc27f87351d2213fc39a81db07fe1f5c0ef86c91a0211642ff82ab1c8913fe0ed84ff07fe2c5c1d286c91c9e1f140e6863903c113fe0ed8e91074b0e8c46b8d93044a1f4c1cf844683b713fc0ed94ed0746235c6c983a1074a38bc70d8e2b1c660cec17a8d3f189513fe28e81db0746235c39a83a51c62536c03984ff0dc514766c98225011a09d227fc5eb0d9d0e96a7681d5073e069412941db89fe10d421580c1299e251ca5d87d703be217c0ed83a10fa60e9492884d1066a1b5ca2583f92a32352a27fc24b054a364c71b8ddd1eea1694727849d091602346828da71a4e36ba18cc1f919360c6465c44ab83124f3a098c1311ea1)))) (q (q (ReplayFast.packedGroup 6 0x1ccba589f100763fe40a78155002a31ac0cb81ab00aa317c0158f092762153427387110e2e176c09889b701d6339a0bbc1cd0a2e3c94ba58ff900e6083404e8131094e00ec0bb8717045e33ec1598aa52892317c0c1800510622404273854d1e1108be04e813102ee16547928ff90e2e00ec28b84a700e608bc5dc8fd50a1e1db40c18da5056a472a117c09d02623fe40bb87170a2e129c21b8da50eda159c4aa88351cf6062621a8c5e82ef5d2c03981891f3205dc2f590f0831302740988f2500765d2c7fc8517094e01cc0aa8aa518be4ebc666854d1fb505de28b8fbb006a3fe404e8131094e0ab4904885510a624b44a0839a82633efc6f190f2814310bc7d8409d8a2e028401a809c814307340c484cf1e4a5d2c1068fbb014205dc439813082ef0734792974b03123eec05084cf041a3854098cf2500763eec28b8ff900e6005403d802b01ee04c446f8bb882633c9403d803b1b4a3e6428b974b1ff2055c0aa8073002a10d41e38c5f1e12156c34c8638814301cc2c981771f7902760e6809d0312133c7cc8f2500e65d2c10682510262028417f817781522ab2098c2a5055a21cc87840a1813a09442678f990a2e3c947fc8223109e215c4048835117e39ec62f80a107fa109c85e90c72b0a3c22050c5171ff22ee42528c4e813b073404e8189099e3e6479280732e96083428b8ff91f26406c01a859902ee088c42b88351cf6028462f80f701fa03fc80490150d6a0bbc2e286e306a20d3c098878b066227ac2288e1882ef0a9415688732039028628b8f93006a3fe473d812518be129421a900e813b07340c484cf1f323c94039974b041a145c7fc814f02ae3c141998dbd01e20a8c1528339013a02840e98a8904ca4acc0bb8f932036402401a8599044603f41178857202a20d44e18125094a2ee2132c1cd002a1ad41a88c59152905de9598103044e0ef2050c1cd2e963c94039820d031236f4151809d1e0a1cb43998711099e3e6428b8ff9029e055c0aa801513d60bc4050817702fe099436e889f14aa301c1ba86930dbe09441be43759b060dd2132d74b066609921decb8118e10dd68089009020a4052132c5171e4a5d2c7fc815519b6459c36f837d04a2360a0c4c1cd099e3e64792974b02ae05541328f05066636f40c487c90ce20b2454c89eb175e03a41704189839a5d2c1328733272e133c54a82d310220622170c54f06aa02ca0c4d74b0e66145c7fc81891bae3dec7028bb92eaa12941704189818a5d2c79283331f32145c7fc81552e9a01cc0348c5f2efa292c0c484a1177e2ea4583854d0ef90b860398f0910c6081a132c4cf1f32145c125974b1ff20ef45dc86b9094a14a42d6826503f2110422387c70f9e526c16981d325be143c1ac80fd03065b4c2ed907684cb14a42ba824b1e4a5d2c7fc8517099e09941de8bb9094a1ae47cc891f029e055c19b83030c260b4c32a878b06ea0b84041886c86eb55542a780f706e919560e683310f021b8a309c1cd05923f3a294c1cd04ca133cba5824b00e6005429486b52afe27dc9fd878b0f022b8c19b4529899e5d2c1258073002a251c220c91f2e950ef603980150b62512c371945327f62a8a132d397099e3e6428b8f2504965d2c0ab815500e6005462f818900760ef42d8843704ca006c1e38f090ab61a6458243bd899e3c94ba58ff90a2e317c2508f9903122ee435c8e5f007601ec2204265947209943e787c10d6a0ef422344cf8566133ca2584cf0dc6073479280732e96083415083812891133e0e68f252e960834399872d039a01cc01d82b32c3a133c4f545179e4a5d2c0aa8a4f1ed1141e5ac8d6d08c635a227cc11b0a0e5da225dc4c91f3d11060e6807314290f4600a807b1d1e00aa1e3ca2d29e90dd60c1869e8513018c19b40038676167c3b8860d06ea228c452886710aa0a240018222874707342d387310e5617bc3098a4115ed0e8624593de873b4c7c53489f4843319bc98f8e82838b01442c782a30eb2342a09ac2a91d8503c60e680f082072e146478371193501ae1458f56809f3f7c92c8135009e340486293b302062f0c5e08ba9178a1f7423081ed17664ebc43197892b62142c3df8bbb177a1bc403583b1063a2cfc11a8b7280d72f143a38ba9072e01ac454884d0d02336c10c4103826a013c86293b3020634846b787ed08c234ec9d795b108ae037433d850b1aca103c0b483d118ce071445888a7277e4f2468341c5838a3482081c103026a013c1ce83a108c20e8cad88cca87470d0469943a1868235821cec8ab125e22c4453884311523404039806b02d21d1c28b93a91a1a5e8420784570a521f741ce8ac91a3a34dc1cb837113221104a18884d0dde0f1a1cec4611fda343a09ad0c5276601cc09a43418a4e4eba027d0c5276601cc0278135960e2d6c92c93af1686149c7f68b52809f340486293b300d649649d788630a16149c3ed8137009e2f0c5e08ba917062f145de846103da19943a38bb30bee223c5cd8bbb1e9a1bc45b9884d063a3b22027c13710c61f6c680806b009e34846b78c891ae235942308135038b336c9bf41359a76223c6ae86f102d20f4433280c703ce22c445488a7038a4924426813524e61d3467b886b1e9a391c60f84bb0bb61952027cccb026e013c7f68d1c826f0e5c1ce8c80809f11843a381e710c61f6c680806b009e) (q (ReplayFast.packedGroup 6 0x540408079045d1dde0398c73040e1ddc6dc484d827e07cc1178c2b24851406215850088f300ac23c89ba908f463c61e48438a6e501a41cc5230aa120c670987f30d2120569e180768bab0d143be4557a84e175440a44938926155c7858f6c89371fd4b5592948927155c24d8f6d09263e0a416cb2b199e32b46fe8cba9043304460d8c0b1bfa2c4a40fc66f083246ea0e6c1cd112d20560e68838902307344f54367839a0d9a3fdc1cd14311fb60e689f0813f073404f47e1839a319205ac1cd01691f760e688d4890b073424247d9839a1f623e8c1cd14051f2e0e68d908c3b073430e4787839a2ae23bec1cd15d91dde0e689488eb30734780474d839a299239dc1cd1d411cde0e68b648de7073463e42e9839a0ba2377c1cd130d1b7e0e68acc8d73073456e46b7839a3b5a34ac1cd182519f60e6867c832b07340ca4693839a2baa11fc1cd047d1a460e689d48cab0734521464b839a1cda1ccc1cd073117960e685e48c730734730407d839a01f2309c1cd1cc518060e68d2e8bf707345a045ef839a2aa22f6c1cd18d517860e68e0c8b9f073454545c5839a2be22b5c1cd0f0d159e0e68ae08aa307345634545839a2a52294c1cd15c9148e0e6894a8a2f073452944f1839a173a267c1cd110512f60e68878888307344344427839a211a20bc1cd105910560e6882087d7073435b43d1839a20421e3c1cd0fc10efe0e687d0877b07347e3433d839a1f2a198c1cd0eed0bc60e685e085bb07342b542c9839a1512163c1cd0a450ad60e684168523073420a41e3839a0faa0e2c1cd0679063e0e6833082f707340f14123839a2b0a00bc6e305e2048c020817b0566026400b9675039a084c73887310b5217ec2f78811025e042c0e282c705921f2a00bc1cd05e2048c0208e0f002e16a473892bb013201cc0bd82b304f6084c6d9812f24a229d47318247021607143588afd0cf60b2456586010f9607fc1e582ab1141005e0bd8123002e0acc1489297031d0a4609182f124a1063e0208099042600ac0858ecf1029005e178812302f60acc15a828b002e555c95d818f013a0b74602805902a218020c7c11d293201cc0438291085e115c680919905562de4614818f18610a46bbe868f2139048e0af8099042600ec4f092d30426026401d89e102460a4453a815d0d66071c278429182f60acc0918ecf1b660a4437143a59eba427484889dd1f550a4695d8213013200ec4f08fc302ba4a5c7fe92bd038e072c1ac8eba824700ec04c82f10dc605ec159949904261ad47e1807b005604641ba929702460e6c1458291176a090412b909d2e961af21bac1cd042639da091c0990076084c03d802b02322784371815d038e3f0c35a82f102f60acca4c8375051e36cc091439b8a7210bc71f41238b1e153c2d8812286eb084ca8c95130af615cc28482450a72095cba5864a85e303040bd425784ae4d7c2a8958b1ac905ee03980990dc63b3ca7180ab19d251240af4177a7b601cc00a86dd0db605dc4fb968b2f0e01cc10781770f921b6c17880ab02f60c841ba979f0fce512494843759afe5b5a190c11525b10bc6bc38073066a083c3f881770f921b7436d801513ee03cc09885eb066601cc19a829d07161f9c074429da31e2f620bbc1cd2f0e0cd436d820f152a1dfc3a987551bb2375ca73977d05e20a748c7817702622f8c5f38be517ba14341d24177aefa083c3888241234e52d400d897b255a05da178c1cd2f0e2a546eb977d1bb21d443aa877f00e60cd436d86dd0fe2083c38882f1234e25ec35d8b67233e463c06a817702aa292ca24417782ee2602178d7ad184909260e682eb2dae1d5400d833113ee0922107c073002a0a1c95d83750d6a29d41ba92bb05e20c8446383612aae3d7419682f30e2241ec84f8fab0d2a083a1bac32d0e7e0c8446382f106c24aec935832d0e2241ec84d90a31f5642642d1848d0d4e1b544aa8957117e21647358f150802424401c95dc85e30c84782807301560dd4178839b05f222d4a24439b865a1cfa178c375065a1cfc95d82e300e600545378375065a1d745a682f086eb4aec17186e70642231c05580b325760cb42d885a906ea42447d586952136583c7ae837d807a383a1bac32d1d290ce60398015050d0c868ee8073002a0c84055828707290c860398015050e0e32107c321006a083a0fdc8c303f5048e84c8f5d21221a540918faa83f72df44d481fa85e3073425e42b78f8e0efa132c1cd11aa2372117c1cd03e6273a106c3e32ded062609e800c82ef30f4621851b0a1a2df48d58c40826305dc02a81311f765c4428b8ff9031231845dc418980aa3c941fe90bd02ee415c80d8f090c1e10ac863413182ee015482b901b1e4a04c485883fd217a3c243078429218d04c6ba5807307a6184202ac5171ff2015425284a103122ee202ac1cd1e4a5d2c02a81311772145c35c807313e200ec1e84131886e073479280732e9627c40bb815505725124075c435012d01560e68f2500e65d2c4f8803b0a2e055c00a805517721ae496f973d0a1e03dc07e8183005651242b582a51c523ed47d386bf2c4901560e68f2500e65d2c4f88ff902ae01540c196c1056e10d4784855b1b4a1a64ac68c5e80ab073479280732e9627c428b8ff902ae0014418890100aa5b0415b84351e12156c6d286990bda317a02ac1cd1e4a) (ReplayFast.packedGroup 6 0x7cc3ee8ac081970a44348408b84ea053c0aa8a4b10ce09d202ad75d0a6e022c0658cf100a9022e0d38173033a064c04580cb00aa02dc00a80e10f9e02b44fd87e1029308ec37940e181c202dc0a4417381c202dc0c58149802a04ac0968fe881c3022c0709459285903860458323016e485c07080cb00aa092c00a8535034205cc138827308023634103814883431894594814921ae4344445849f188a30cc62182d7187105ce320878f032606743c2867d0b0e159a0a4c4371125022e06080e102e614dc0658055016e00540a4940701160c14167408b80aa032c29b817302921e8c938852f034a022c0468416811702dc02a80cb002a14dc0b981490f46068493881a529c60a640fb8b1903c6485c045823483c70054021808d169505ce0f98537016e00540b9942d07020a540f181ad232e27ea0a4d27d069a14dc0c581a50a6e062c1af927d09ea02dc90b843702910d360658055016e00545488305a33e08dc0ec80d5011a3ae211acea90b7d07de0f985370196015405b8015027a296411a8b350e0e1c2c3ee92e103c6190cac141e38eaa385a0d0c7f10e9d032e0d0838103c606ac07080cb016e14d43b1818324d6124c2f988d283c723540d081ab01c2032c02a824b016e14d40c18fa31f6641bc7b08dab1a3257020d0c8d511cd038632687f300aa02dc00a80e11a6228acab040e18fe62bc4b228696819723540d3405580aa031407080cb018202dc90b85350c9a30e458d8c43062e31143f7846310e5015602a80c103220cf474a8055033706440cd814d02f503860f181a10196030402a80b7002a14d40c880e10082025432681f72b06222c594812b1fd107de0209455285a0434436945881c3038402a80c1067a3a520d0c1a103c7069402a41df8a9217920d0c5370315038605b85eb0197069c02ac2e703e6032c2ee80b7002a485c0d581970bd601544b88c17066d015602a80c1019617741c080e129a602dc2f581f3032e18e410181ab03b202540b68bcd1e6e35e40d0843d1512056a0d0c1d902b60ffc6d089a481c317740d580b70bd6501c0f980cb00aa0e04060853519fe17b406e85eb280e33fc970816d280e57440ad83ff278610ec93880e105be1fc43b3416d8802056a0a4cf371059032e02a85dd06be02dc90b853502da1efc3f987f10f1e1e440d081970292032c0d7833712e2077c06e882d165236aa0efc0b702da1fc490b85dd00aa1efc3c78149019606bc0d08447032e073436f8cb70afa077c9d2847e83bf17740b680c107021e440a487f306be02dc8d58493189906be0d78ad08197485c2ee838100aa05b43c881490fe60d7c05b926b2356124c06584f5105905262ee81970342485c060838102da1efc3f887910fe614d493894d329c614bc8cb857b0b06052493582eb0c02124c0ec82c501ba04c418883152526078422d414982920c540d7d3c710c9052604c81a103be0b1412381af0bda004c02183050292121c2df41df83f2111c42d41af858a145a0b6c16d00aa17741c080c1016e485c29a81a10356065c0d781df0a463cd4165897083bf02dc2ee816d002a077c2c385ce83bf14d405b85dd0356030490b838103be0d7c3cd86970ea60f94626882c83bf00542498f37086e501c3cd86971b560fac35d8b2908560f7c39741af8262077ca03879b0d2e1d141f282cf17ea2fcc5ff81af17dd077e098835f002a18945fa8bfd161e2fcc0f181f115221ae45f78e0127ae2ffa0b6c5dd06be02dc90b853502da1f240ef86250342065c41c813103c719745fa8bfd161e515c45888af104e24c4a41868b17ee19bc5ff41df908605b602a85dd0702030405b92170a6a1a740b681e30ea61d440fb813103be0b3c5fa8bfd17e62fec9ab8bee83bf1f1c1a681df05a507de06085dd0702015405b85350342065ca71852909ea2ca422441e38a6a02dc06085dd0702015434e816d0a6e1e6a0b6c6250f0a173c0b6813115222ff45878bff17e607dc5f7416d81e617441238eb115ad01562ee835f018202dc90b853518722c6c5ec8c4328ae22c4490805503f230f429a8c430fde05b426e850d2d3631049d28c3a80ab03042ee9217187202dc58d853518860e0400a81e3041e01520f1c7f1018217741af9217187202dc58d85370a6a310ca2b88b1124207c400a879b0ea6291c6208c4508c65f0c2868c3c80ab1fc41af9457115e24c43f78bd90c4a1e140f18c4508c652cc4d38689186630ec2eb80551b6a01942a841e38fe218ec3238acb144a03cc0f181308bbb030490b85dd11b20c5e61c8bd91d120c5c1078c3491b3177406088e7016e485c29a8c391636310c0f89221116224843268c4508c65f0c28580968bbb239c05b80150a6a193405e85dd1a2621bc594927d1115235605b85ea91a73ecc7b08d4d21ad14ee05b80150a75069e0d281a6882f07cc95a897d027e105a461c14d02a615da45ac34b0ff21b74003801518f10d2e260834b000e17aa452c48b213107360e6852309791cc62d483d10b1d165e2d687890c8213c42c741a38e6229d470e8331148106662cb83da816b068c0cc82dd0169228e041807b13f626fa1e7c76b093e0f3a450c5a90b861b8c33f8e74906320c4371489791b23d72441d3690f6d0b66007801905b121e646d969f2b4d047e01a811f044521ce0f691d490d304c414e486780e6))) (q (ReplayFast.packedGroup 6 0x2e9c03a80b7017a05243be83090e1601e47a38e792e9615646fd40bd80061ad41778d7f054a0acc3cb843b0f1a47340108ba7016e085400d926b2aae1d8cae4844b142219dc27a844f0b52180405e824b1e8e05cc32280ed1f5a42cc6d890a481db363c068d4811f7902f612281311e8e07fc6fd40b78d6a0bbc00d80210f2e473410a80b7017a5724508867709ea16a41228584817b1ad4175926b2aae1e343c181490efa0c2423e8204816f49acaab824b040901e69c6827280eb1e343c187d5143e37da02fc007002a27ba02ac2bb01da27da001c23703e601d402f80c100aa02dc90b853500061ad405e942d2aaa539c93586010042006c0b78139041e031429b86e5271a292c2d8878d0f063d1c06887cf00f2077c06f8fd924da04c415d83150eee2c4c6058bad10e5034611b80b700aa000c05e942d2aaa14dc35a81f30c02292c3c1878d0042004c00a877d137d02f611b81f30182015404c80bd28963a34a7140bd80aa1ad406087f10dba083c05587d7099d000e0608055016e0054a2a81590006538c2bd85730c360ad4a2540038006515403a805f0182015490b8535017a1fcc08f918f245e30dc621831701a208ec54d411f82b202f416487f3046e07cc03a805f00aa02dc00a921703061e0c0cb81490ce219b42f28a41088e3f640d78865211a41a47d48f5b0b3e03f408f40bd82b2000ca2a823703e601d402f80c100aa02dc00a92170a6a09c43c687830356065c14c804301d202f40568295137d0a6614c83691af10a6658d8c43188a118cb9a4271a31e0c5c61b8b1b1872310c6228a9b0f6608ee1388ed482b301d473387bf00ea01543e387cf01961a5ca2a823701820564a7180e9289505663e787c700ea015405b801502b208ec2d8842b0c4627a211dc1ab00aa1abc001823703e63d1c1cc815c82b3065c0d580550d5e1f3c001823703e6017c06080b7242e09c41f983370dca0b3c8ad813d12e216c420a8f472ed254e400d93a501bd000ea2a81f300ea017c0608055016e485c29a80030d6608ec0ac8271066e4e3409e88470f1a1e0c0cb82950e1a0c1ca4d813117c637ec0f08988852b077c22342718e5a1cd445a81768477015435980c1016e005493894e30a5e15ec2b9861b289611fc38082b482b301d402f80c1242e0564a5e8ad11879056611b81f3281d000e060921728aa40a411b81f300ea017c02a91ab0f9a000c11d94bd041e4f1c0ac92ed0e16512c3e7803b0906538c770423ba0f642140d58c3d1996422456884eb24e24202001c0750182015405b801500061cb439a823a80071f34060921728aa40a411b81f300ea017c02a80b70a6a0cdca25813d29c6000c06281d304e20fcc3df87c70f9e032c34b81311bf62c4c6058bad27a109c60e986d7088e25fc36f8043059605245c94003830619542f6800284770bdc0bb42378a6e030411a8075034a509c11b4235829a08d211bc191034a04b409581f300ea017c0608055016e005490b84150aee27ec178886d0a4608dca1680ab2896038211bd4d32aaa0a741e581310e6a111a03ac0b70bd607cc02a87950f2601d4961815c80eb07cc06080b7032204ac03a823582963a5203ac015082a0bc403a41718efe1e243e886b681ff274c15e408b9e763dac1568f5c8007463c04580ff1f6a426486f90710006414207fd18f046a03fc79d8fab1f3a05c47d342359ed6428483c905902e3125419d8c5481ff167c07f8f591eba000c7aa40ff81fe047a045cfb921b643b482a909d054e41d202fc08b00aa017c2d687950efe1e243c980c1016e00540b886db0696083c19a83a3052a12a4095812d09b505c602a805f0f2a1e4c0f9808b0b5a1e2406080b7002a05c4194813d14b20a5420a812b025a1eec3268a670eb105c602a805f0f2a1e4c045942d018202dc00a823b04e208d411b8171052b4b149618a4b10cd05c605e817084e308ec0f9805500be1e543c9808d258a0644379423b91aa017a11cc14d02e108d6b0a96a503b205c4525408b80aa017c2d687950f121e4c06080b7002a516493e861728aa1ad454787870472022c13941f7913a17da0f1c89d25f9069e44e8b56834322748e1419d913a20aa0c9c89d1255062e44e892682931e343c1818e81a3138c0688c3c822306948c74081834a284a03cc0c10cf65a2ca1682ef022214dc3d696350bd9017e0c9818b0f9e017c1c0805502920ca4a738197034a1e0c3c681f3016e00540ce808100f2023413a80bd0a910206194867b0d0e09d40408a8d1021067602a86b300be069404687b7100604e4956407986521a1c13a8079029e12f20c9c0b700be06940f98015017a20fa0c5c1f300be065c02a81490f1a0f443c1818f031605ec0d2808d276d062e19a8329029e04fc6b3870f0ba209d20b9c1731a463eb20b9c039006a3d7a0a4c05f034a0524046897c8293017c05b8015017a17b202fc0c10a6e07cc05b80150f5a509c0b9819100be05242a38971067a467c3794149832204b409581f3012a21b44fd82f10291017e02a8537284e05cc3d68e5d031616a4096812b018207cc05b80150a6a0cd40a688c310ba514ca25841501c2299c8d589fb231e109402f881508e5062e0c8812d0256015406081f302ee1b5c0c583291186022c43683c683171fec13c814b082905ce29b81f314964b0c433815a81c3) (q (ReplayFast.packedGroup 6 0x435c3b590cf093e1b1c0018cd288b73c7401890d121aa1dac867849f2152313c46088bd11762164496894124120f3c2bf909720de253c827426786fa099a1a2c0030d8d099e13384011c2a3a52133c4c10b4e050c8688fb3219e42a424e845b0b924f7c1258e811d7a099c507803d02964aec1a2820f051e150222dcfb308fa4f7a0a1c4390286043c21a8fb3215200e49be90d521ae313c46088592412481484b444fa7be38a41258e8108fa0a94224803d0b9225fc2a341439f66217421a90a909fa4304a5d84e90286413c2958016882f16c43944411989e42a21f9c611035d0fae6aa8fe087cf3c7485483e704d24934a74906e87cf42a401b85d7202604c42dc84110e2e433a1e5c0b70201047618a811d02bd0c2e2f587952f921e54320830b0ca6190400a8a110b1e484c1a6430b8152000c1ce86530d6a4a3c218845503b20c2c3d2830d12dd0d363bf834c878f096478a43a3827a57f21d0caff166e2c94bd888cc873301ec041898c87030554205437d80e617aa153c1311c0102f600a89f7017909b60a486e2844318d42e4916d049609b41538f131f52421c84780310b46088442b881b117e57c483e83fb2a4a41fa153c6350b9245b4136815f0b9245b43028635049604fca8e82a703b2072437180030e750a9e7d49087210a0e8483e42a18b92084430988308533106444d428d8fd21f8c6c4421b806a086c038405380a619a452441899b0e43aa08bc1172cf505864fc8bb6820f1b2c8c240efa63e2d12009c7a3092100263388a51020e0a64083860300c600349228007002a17d42f480090cce05844d540098982180c003945f020e19c4141920b001a055c2f480ef00c629440aa8cff248a00546db8013022e0024060838e8027004c08d87cd131a0e3a077c1070c06018c00681570ce2294420084c1248a001c00a803b140217d42f4920b05060ae4147858f02c21b8c077416185ca0cda077c86115460b14077410780c619c45288401001a05542609245000e00540b0920b1fbe1fcc04181890da6041c14688251af63b82146c15501060c54010828d0a161c22146c0970185041e04180630ce229440aa8cff000e00540838825136e37820c4c007098219c4528800d010610040aa8173002a062487390ad1eca284c16f92652ba2030c55288c10056060c1b488371475062692281611fbe1d9a0b0c00d0ce233fc26089af297100360b08e950802001c26086710cfe003483e8fa9211a16946e088bb128204d48228e95002a0564ae888a2801b19c430181611d2a29441c087f310021efc2608007002a0df42e4916d001a0e540c48159231d062630181610702200418b4161870220043df86030ce205841be85c9051a08f40c493c6851b180c1c0880102c24914432416182c20e043f988010ffe180c9228671051a0a84745928b239e4f243e581f3071e2832150c38102c21ffc3df924507fe4f0c3b3428d87021efc338823d278e3f642e4818983120a846849341051a0a3c0418671047a001c00a8779145d0a8601e82a0831319c41c087bf278e057c086804119f1058684383810fe620043df84c10c0619c4003801502c229441be883d054e06241ca8a13062d0df69228eae854f19c40b08a5107021efc0038015107a4f1c0c482a706fa3422153c67102c229440038015107a06241c087bf278e0a9430184010fe620049e482a70a9e49ac1c78f5d22723f4488d84991c5105861c087f31002180c3388e951d16473c9a093c90b9245b40b081f31d2a0acc734808721350e06260920a86f70f9c468434d8f12063a1a2d68106150cf639f94d48677130434e432389ba2c32182c72d02921b6c36e89f685ef01040e28cf285e3117c65542ef8cde2972176cfbf1e52341480f425d83fa04f4ad4400b8b2a097400542eb87c601a420542d7a58e019423c42c9808a1ad470785371ef50af66f085a90fe61f4467642bb9b720902153c03d0f821efc7ec93c700b23444150c10d14010a763e181308533020c500429583f63342139c3691ebe12848564095812a230a138cd570541099600380151f1908ee0a88264846f43d4154905a840b00c4b8a41dfa59214e20d7d0d51f660a9415687e7212d065e1528b6282df107c4d841598132512208fc6dd0db627dc56740edadca298a05eca11151102de3ca807300e9024620d8d2880eb1ad4001807506fe35fc176878d0f06085404880b70dba285a05bc0910d6a59ac3724091800601d41bf8d7f2aa21e5c10a9193012202dc2d480bd27225b947a3811f01da04c45fc40ed81da09d208fc0910f2e000c03a837f1afe0d1405e84f5016e16a42b886b505da554410a8301048a03b413c40bd816e0244001807506fe35fc35a82ed2aa21e5c10a80bd06023a54076c849087502f62d4837f1afe464c35a82ed06f60d143cb878d06be04c405e81490dde1c3413992ad1e8e208205ecd7f23265b2c7b882cd00764eda05bc0910d6a000c03a837f1afe0bb4aa887970f1a1e0c10a86e50e061f5450f89f70876212430e840c8123000c03a837f1afe1ad417685b1041e1b9203cc091048901d600186b505de35fc15982eb0036555c10a80750b6210ac57a814900f25364194967504da057a03cc5b100aa3cd478286e480eb000c35a82ef1afe0acc15280210f2e4734175926b2aae1e343c182150876) (ReplayFast.packedGroup 6 0x9c2d8801f1ec2433c026906f29a2128424790d11cb24332026c6b5016e1b9a011c0270046100478e4023803e3d84011908300d20472011c0270016435c00f8f61219e0c5439a84011f66192402983fb009a39f41108023000e130410c906f21aa03f42cf81050446215c41a95a1022712840cb4105804e0a949ae8449212e18fc02185ed2395013601384011e3a002c86b805307f642dc026801f1ec23ecc809923b1d46086c86a82a509821a543ec4053a19e007c7b0802708023c7400590d71f661cd4125826b0c06404c025821b0c563a8c152881721aa202421885fb28c642dc1f68053096a433435995392a563d4423f8179022613e2013c01f1ec225b485480370286009c082800b21ae16a47d981351066049407e906f219e367c86691e526b64f7c152824b08fa172417c820f0012181a0a1cfb3004e041404480150016435c00f896d21523d8439a826f12864d6c83783cb0202425c0b8935c826b22f46274105803e25b48548f611f6604144a1906e820b007c1f58fb3215225b47b0803721a606644608859004e04140988916820b09a41808ebc804f103400f8f611e3a25b4854800b21ae3eccaa48943202641bc01183c12105008e35a82110b521cd413582bd25c9002e00f8f611f66168c00590a90046009c082923b29d25cf4837894521990416011800b003e3d84034810521a60f9c20141058046002c8548fb30b46007c7b090cf094e313ca74973d25be22dc83790cd01ee202433386bf20260ffc85b8e2107d9009e005801f1ec2433c25388928047002c00f8f61219e129c449801f1ec2420c7d990cf094e1c6c00590a907823c741f5847d107a0bcc62788c1112a216418f8923054a083c4e8400b9f66168c00f8f61006a433c25386c30016008c20090d30e2e300472990cd128a41bc07e8ab711d9008e00586c3080238b2005c01f02be3c743618f95219e007c7b08fb30016434c01a85c904d6008c3888e7d0982009c17983011f2d009e1219253066d008e867801f1ec23ecc2d18035094e3004866894520de03f455b94be8017129c005401f828610dc0a1801f026a008c7d990d30b32433c01390d70e2e041483794bf12ae254442c880b2a1e388c78e83fd216d04167d9801f004e041410a90cf21a6435c38b8143008a04d42cc8e0f00e605540d78f1d11f20bd4acf90b72026011c11c89e4820b433c869833d21ad009e0a1801f1f6616c401380311e3a041483786b511ae514c0b5815506123022082d0d502863ecc013842b2182182c0188f1d07fa42dc21a90d1003e04d401190d3219e068484b9205021e4ebc04697f1219a1c4c08241a18b321dc49ae863723fa0872013c143032e050c2d8802720de085435a88d728a60a1c3734027828616c4022801f026a008c86781a1000643143639251025e4334010802703b608248ee81cf0f061d5494b9097066a3aca104c6e503c21b5c357808d04f209d420581530652152ca8341cf8b62433c388889f0fe2041485b83fd09e229041fc86730976151474541a18a16050c2d88045003e04d48698fb313861b8c3738db30e225df42c586b11e6254342229013073e26c40be841905ad050e01190a91f66007c9ef81359dc605546aa4023a19e008c854849d091604d2011d0cf0046435c24f848d026b434469390cc8047008c86683451385008e8678489032d007e8678143219a007c2458489032e42a200fc143219a3ecc86780232106007c86b86a70b461c6c13386d51e3a255420088bf0821007e7d980232106050c86690cf026a41bc00f90a916ee42dc1e083ff1e39007e00f8197886a434209acfb3003e434401182c9021a55ec22790a880cb0194313402382864334867802307f642dcbf881ce80473ecc8548e2900e60fca00fc143219a3ecc0cb90a9004616a400f873502aa313c9ef8e29026a092c84b88c526b904d645b88e90e6a16a41e485d7219e0f2c83786ad2b5a531c23a90b7097213a427685c7026a55b482790c125965564357844b04d904d645d8941116e42a42d282091c860df486a81350afe197c3b481a0803f3ecc0cb90a92106007c1e08f1c803f022401e81972152050c8668fb32f8a007c9ae84492b56425a00fc431004616a40cb90a9028643347d990c1003e4f7c837824b08fa043435a85c90722283a011cfb3032e42a40a190cd219e435c35382a10046420a150c155032e435c8548fb3219e3c74af888bd125a0a8483783cf06fa4352150cfb321ae050c86690cf032e42a478e95f1117a24b426f9207212d065e21b819684cf168c38d94c31cd5065e2d5804502864334867826721ae10041fd90b707d2065cad6906f2ad2235c8ce8e0e832f3ecc78e803121aa23c4475881d1282065c7409524832f1cd413582a11c26512c338819711410fa6867816b0a85099e7d990d50b3e050c86690cf0ed6099c4aa881284cf050c8668fb321aa1dac2008f1d0b76420c35390cf119623bc1fd90b7009a56b425b84ef20de11c41f49013021a189c27484eb087a374400c86eb2181050e7d9845b04ce43542cf814321a2433c239849d21520fec20090b71e3a3a0401894932a4911ce7d9845b2106099c86a859f08e6425c9ae8e2921520fec20090b71e3a01342684473821e481222dc26702863ecc42e90d708e6055422d44738286099c86890d510ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac09693b303e601cc00a819102f621b453380950026044404080e10c962dc42208a690c7e15ec2b980ab090a181c09881e0802702540e68067025604b411a81f3276606440bd886d000605540528013066e582c8778fbf21ea43a4216859f00ee50bc176881909a5004e095812d00ce08d40f9819102f621b400180a50156083c1c683610a52272c00941cd825604b4033823503e606440bd886d000602943718db31d9e48cc05586df01c2073204ac12b025a019c11a81f3032205ec4368003014a02543718db31d9e02ac107873504e21b7c0e6c38d10d102560398015025604b411a81f3276606440bd886d014a09dc04a811101021f742208a6906ce02ac3b34095825604b4033823503e64ecc0c8817b02aa029403981a5002a299c436800300260cfc04a81cd085631b463383672e4e135c63442779b1a05540528235025604b49d981f300e600540bd8a6700163144088864b0809065600581310555029611a812b025a07cc1be8191082a1fea033c12b025a02940a68277032a21b40aa8067043e102a15ac3610dc60ad213bc0a506fa09dc0338698856b582c216914884ef09dc0d280a5066a04ac09693b300e6005400186e3067e002c50e8a67118509de1be80a4842732d41b28ca4814b029404680670815029604681f324860234033977104ee04ac09692c70426541a033c08d2ee204ac09681f300e6005415a8a6700ce4a2c3fd86f309ea19ec052885e856f0fec20e4067811a05341358066856b180c9d982b180e60a86594800a80cf04ac0968073002a299c033822e851b445c549908684eb4b843a14237846e3efa136cefb1e2e3c8c7138ef084cf1e8c19f8c4884cb023433042618eba26e212dc66f04c90866301821884a31ef415b42499f423bba121c7050ba5081605b957e807300e4102421583a6085200ec01b003908e62f0858e836b30fc0da422b957e29a2110c58b152d023e296808e843f3be413c421d874e1e7210dc737271908560e3874c842726cc7f542099b7e33d2103c399251507a61b682ae83b73a2c7fd41cf9dde04c20d7c0992d810686337833b23a106667089086815b030405689bf03e6064471887fa832f0b4486d90e3091642ba0b8c3af05620a320b5c1e903da2bfa0b0d71f1e79050e30d861f058d04d63e182cc825301cc09480990082338c9bb810d064a0eb456041298082084c06092511c1e263453d931a824b5afc349411d87be100a08ac5e9145d044e6588cb91a1a2e22069c0d308a200541e882b50dcd0416b6a8015129903ae3f88261031d0166533802b00b2217a051c5710afa1bfc604409d81660e5400b408983da014202cc0a302f5015e00482f880a70064007890f00e6587416e40518fc62b142c640278afa15d41228cc0804720645f58458803f114c4a6810d1b45005e21b8027002e027484d801f00b20ff4044840100a210ac02b8053004633a2029d1990b26463c75580eb00a618cc12d871d111224fa075c5931f923f344fc81610d0a0dea013c09d213601641fe840107a63f5c8839125226a177c2cc825b0e3a388c215854d127244b4472843f2332119200bc09d213601641fe8401054a10d421591990572014c38e8a830ac624cc49d8937101221644a080171fae44948968599043e276c8dc40178b2647cc2b280270ec6005c897409d8802427a029d0ff220e441487d855521f9007e21a840107fa016401f805301d616c43718051003e027421487ad1a12116204ecd2908aa1acc35a89de803f100402c80eb00a6044c1fe8f5d003e1b8c86284170006041200fd131003e0272089c8230dc503ae21b840107fa01647ae8711013a10d4bbe803f0e7e4a5c7fe8c8b0856114c17380ea813b44cc7e69123013a00d4b2840eb80a2041403d897b153a5da202cc401022a03ac089832d07fa0224200805100b209a40aa959d04820aec74d8d0102ae3d742b8857b0afa17349228435023a1fb4b6082b9180a17bc0829096823b02a42e2865a81d7055407541159f3210dc8cc86992ee5044e2008113218a1b8c7c881f88227044c2d883fd029e238c3b3909a82270554044840103f23604089869907fa022421484332fd2225c1a341138be610d444b410581122c1489d8206813b44cc7e6825b21fd014e38c9314809b1dac2568cd2804f47cc4eb912a804702b44fd401fa1fe1c74899400b8016435c08286b5042a007c7b08fb3006a008c86980270b62014c1fe839f009a044ca2986e70e221ccc396832d022a5434124809c8227009c02983fd216e007c7b08fb3006a008c86990cf2106355438e965080a7014c011801f1ec2433c771811321a212845fc4113886a009a082c027003e3d84867906f020a044c08e4105803e3d8401390cf0226014c7d981052026002c86b80270b6241bc1fe80591d3642dc044801f1ec203f401190d30b3200d486794d12b423554417883314f2055c47488552b5a088c86682a50d6617bca9c8021017a049409481771385049600590d7082e009a08ecfb30046434c00f8f611dc65342082d06f003e3d8401190d3006a094448b8857103604143158f1c820b007c7b0802321a613ec01a8251122e213c4048027219e0ff485b822b07d9014e125802321a6009c00f8f61219e3ecc01a8053212e245c42b88351cf6065a029cfb30496008c869800b21ae) (q (ReplayFast.packedGroup 6 0xbcc46481311e8a0c041ed8a6d116e2204afc89c6835b1a04b4241a586fe4aca0bdc6810eca064a02ec1ff2939008e6dc824100ba008a0adc37d02b638540fe923510025d9c3fe951f02f633c49858e2c82f707f491a880102b638545cf97670f7a1efc1db8073002a004c1c9820702f656ac1ae417b8dd20e8c0868311243a25c4046808312fd056e3fb930082830da413990ae8257004c56941198006030c3e087f30fea02bc3df8141002a002c0958e6d08a6195c217810d02323d1c2f9412b8fe61fd4150412980260b9a080cd69063a306207ecc11063a34e205dcb5916860c7458940b58dfa1b02033c819043101962608fdf0c06018c19b813d28be17d42f480610572002403280670176004c04b807b07fe02d411597e880cb040403280fc8203180c0318337135e018415c8009000e0054a89842b0252283c22340658c06018c19b89af28be018415c8185001201bc0038015086a283c05f8447025201949358a4500360e6a07ec0fd080210ea07ec06f01fa17d42f480611346101402186e3030a001c00a89af0f525fa4a2f806300164a444c9825702021204249834682030d6c2a7909c81fb002400380fd08560fecbf491932cce230a07ec041135e00243018a0f1c1e018c22340658b060b8c1514009801219c467f80ff000e005403084c105720a3c0c2920b27f217d42f4812b0ce233fc922806f0c06019421584350276010c19b854f047a2a7c12b876722790196003801500c2130415c828f022a061490593f9001217a409580fd0ce201bc20281010a9e25d403241018082090c9278f6f02a60bda032d3b7239e01945c940fd80de4914371406f80c2193c53e85d700dd028639292e912ed018626089af0bfe018408080fd0c06001caa8939f01420fec2158435035e2e1cbe788148143001c08081430982175c050806f1a91050e3f694488143180c07e8007020255449cf84c100c2175c03180e1014233447958b7e8203000c9d984c100c2506c18a80070bae04041968c3903f22c6c6248c4303da0c8c61e41018bfe180ca0d833681ff004c3db40fd8ce25744004800701fe03f49db91ce81fb001c33895d101fe002407e8101028503f600386712ba203fc00480fd02874edc8cf412b8982494a07fc01319c503f62608007002a03fc07e4101858a001c92280992d7a18d430b861f052e01840df89af24a6233c0808e090caa0ad2080c1af052903fe162800701325af42e4863500c20054a7180ff0c4e2f543a18101035e494c03082e119a1040632a919b0e62099a07fc007001e281caa84061800e0a948c780612b32538c3388cff01fe0d3c08082c50c4e05ec0f995508203463c1528061000e005407ec0fd022903fe8c782a500c2538cacc867119fe001ca2f869b06b2466c0e38ce902b2056a030d18f054a180c003857b0ae6050c3358621037e040407f869b1dde200431f8061011604acaa881af048e0914179896703f641ac8488fab1b8222dc4408d732bf24264a7990a28257463c04c82a50c060a6c004888282030a94335918f037e04042bd8603000e1a6c400812b2aa206bc67481591ce6069414b81fb12ea2662095c2a50cd6463c0df80130d361ffc40089af0202050c18a8e092dca0854222812b252610d43b38ed0834b19ac34d87ff1002002c8c780ff054a534c0df81010c4215cc07e8007002a06bc674843b0a722384397837312ea0d1a07fc2a5231e050c04c860301fe598c0e39419122503fe8c789af239e072ca0c81430c06111a07ec007002a180c2be85830aea5664a7191cf248a09440e981cb06b250641718336814319fc1be80fd02e602847d690b31e2e3a8c80740a1aa063ef45ae860b014103f603781010c060df407e8edf01fe49d4a0d868e81ff0e9430180970d7901be003801506fa01bc07f40fd910e272c0b180cf04da491c07e84ab1c4e16747de406f8fe6000c00380150c061cd41be86c30a16002c90591d1057a1ad43598fdf0ad2018c0fc8315066e13cc03787672dda0f5c1788cb283372f1c5e984d71791064684d88a5212103a600980e882fb1afc74d92ac82eb0a3498a413b87c2090c96d412f821a004c097411d8976351a054c11d0c2a02a409d8174823b02a409d84530ce604740baca73080504762298673023a04ec054800b08aa072c3cc8e4103b212fc661413b815200542d7842901b61154229839d1a52072c0ec80d70f8219ccb4783e10866157c015813b294e000c124817502da2e1c5aa81312b12078209dc015027505d6363801e827711540ec81cb02ba12cc00f411d8cee02a400a813b0b1e281408e413b8aea10e4584401180320044425842102fa4d4c4e1412d863a176c03f83b10f6a1c82095c01303e606b2094c2e314fe0452088c2610b1d03860398153029a132a069c24b053902961c582750729025606983f8810301cc00a82d880cf04ec009c0c100ce04ac0968073002a08d4052801300060204055886f10da299c04a80e115b60442070c6e32c160c5c847409586f25262040c1a500ce08d40f9812b025a06440bd886d0882000c00980a529320d8483d8111062d004e09594db000605540528067046a04ac09693b303e6004c1998325124a0204436819a8103000c04081112c1643bc7df90f50b3e10b40ba852905d9020622083790251004e0528067046a) (ReplayFast.packedGroup 6 0xd2c0058437000e0df42a9815b0282342427280a0816b10dc20140b3811a0df46a2409d9832304422f8b12812f01cc86282a0812b02040a8815303e6072c21a977d00e607ec999809507f610ac22a82a0812b49447fe840b01460fe4215885e810302040a5801703f64ccc0aa8013008a10d4bbe80730816025c2d8872d0e660efc928809507e20a8204bc14b066a025c95d8081002e055420591a703f6004c199837d086a5df403980151b52597cbc580b50016027409e839518c6095c78182ab07be13247d28110813b380477e8f03061e1bda040c435013a0204005409d8b5601cc00a814b00e20fec00b81fb012e368c7364081aefa01ae0398b28802f052c1be8097086a5df40398081013a02cc1fe803f029e25ec00b8015030a0ae40158bcf01dd005e039814b01660ff44bd814f007e100404e8081066a0ccc1be8097257610d4bbe80150fda0acc01583df085603040b28017257a29e43e1857d0cf2074c08d880515be083c6d44017807e0b3c0358a3513da088400b416584820a9c00540b3813a01cc00a83e1015e29da04ec00b00e610d4bbe8fa302960ccc19a8073086a5df407480710e5a05dc04e80b3072a35dc700414b886a5df4039814b02be34241fe84011ffa1164150414b8856052c0228129077d052e745840101463a2c1fe84011ffa114c0468097257610d4bbe807315aa065204bc14b012d02f63cd898f0f45025e03997db012e16c435a816506fa0cccb6b8e2529ce3b3401080ab017a15143aa834906a20ae404e4165812e1ad41d1815c812f0594bed843506fa0ccc5da91e5092605ec9db84011b525e2c0c48097015650320c4cccf06fa10d4bbe82570312002a0bdc4352efa01cc6668ccf0fd647949998bb5002a11ac174857d0aea02ac4e087af04ae336c0058e0b08c62d4c5ad8b4316722d449f48051280a0e5c37d88b302f505960b2815e8423494494841d780e6004c0a986928393340415841a58d9651a20cdc10f07ea4ab20b2c4010e7d052e022812e827b004c29e4101aefa5f3c73e40fd80822722077c0ef0541005e1c7801681d70a2c3af40bb8fe203aa05cc01302a201cc058c14b0995028605d80fd017101c603884350e6a009c2d480a10b860b6c038826f0f9e28cc058885d25260ca446b800324a21e5c1978101272e2eaa080c24b06fa0a1408081d3118502c639a80270b5202842e182db00e21e5c197826f049628cc1be929101620a14a29810180064acc1868841057102c616d8735004e16a405085c304de4a440388797276e28cc61286b525661acc03980150cea37e49cb87c110c62eac59496a5054a2932050c7350dc601c439a810080e316a439a8073002a028442e944b1bf201c4009925102aa10145d5837d0876113446140718e6a0284371855d0ec6217403985a9004e384c125801302a60554a298a3306fa0fec39d842b03a6038415281a5054203bc51e8b8700e23c9c7918f1f1e1a3c6c2cf816480e35c5c01880712b3e205c2cf8809144502862d48735004e28cc039837d014202c41fd813d0be21b8c001819b059a0b4c3d682b3035d066e39a8073004e16a437193af0016512c00a837d03361e34b10823883371eb46fa413d8e6a009c70940b18e6a16a4a298027146601cc00a837d0876026c05881c70392055c20285c70dc61b94a2589e30d661abc4db8505084a4e5c2258fe9029202fc5408141108d02c61be843b0136028439a85a9004e28cc0398015010202c41378329293a10143648a770dc61b943679397089602fc35981490b96065c42340b1804e01cc00a87350b520e1c69e8761023a020c058881081431cd401381cb03b220fc709407d8336075a013c735004e0f2c03240278e6a1b8c01380130fe6018c3018735066e04f403980150d22512c9c6925104cd009e2d480630c061cd419b813d00e6005450d87f304220d7c7ef85e9062a1b0c2eb869128964e343378671198201f43598003004e27f404092912e8e07941368cb304e202840fc42718686002a050d2f30af20282136c1f91a5a22b44ae87670e49099e338802684b3160c20d872e84231cd40324119ae5e3cea080c78b0d2103f61a1845f020102e607e8d0e803309647a4400f8cb2003c9cf801b10ee206413380c1017200643f9849723a2126c17e8de9090249440058f63068d006643b821104a20a1c972400fa73e006400788771032099c10885c904a2278c36880b90231099e10885c904a2278c135826d04ce4b943f886d084cf1fcc36842518b560944133826d84d6283a133c0730bea4314133867b0541099e133825104d60e1410885750ae629bc19b83070ad601cc2fa83150b5617242eb82710db24c7c1368c2c84e30ffc15980bf233e33e40e5854b276d09b66078443021e3cda128c2510b56350a128c267070a09442fc85fd0b5615d42e4807322da17d4136926b2ad64b4c6f2800a84db21942d393c70f7e4b8443185f504c301cc13042678bfa169c3d180cd050609f405c8261885e3bbc15042518b56169cb7982f9042215cc2ba82fb156906e6003801503720a42121d26b088d088e8fe8222847b287c0a44235a4b22cac6668ccf08c6002a075cb4d0e7a3ccc07592e0845704fc23342158f4e1ec4346420f82920e3a103c9e9069907ee00986c6802f153c00b41cd9aee35020dfc1731252))) (q (ReplayFast.packedGroup 6 0x1dc046808305f604e404f806301ae08bc06e86992cd60ffc17c81a12fd1035e03b809f00c6015c030c05b0d320e54030409f80ce01f66848ffb07fe02d203bc067276e3fec04f805b133a3f7c02b807700ce4edc272840f02be018c337840d0c0601c479584cd110601f451b91a501ae04747699359275504767568d6281af357c68d4057816a015c033815f04c6016c9e0899d01ae086462982b300c9035e02b811d0b0617d4177805b2782267433780d7017e0c4208ec5f500ce4edc08e405785de016c9e08067133a19bc04180b50bea015c1ff8ffb2fd20c0468481a18836045406bc33705ca0c22053d7d50505027e1fd80b480cf027c02d899d03421ffc3f9880100ce010400987bd0f7e19bc00e825b07be042c087810d0dc621841ac811d0a9e0374371866f00b610d47368501278220641fd8257088e08ca04fc1a10ffe1fcc40080670082004c3de866f003a096c085810f021a0d6474e83450a9e0a9440f82571b39019e0208351034220043f987bd0cde00740e280d709ca016c337801d03421ef43f9880127820d440e280211fce0c0440c8067013e029c0ed80b4838b004c4e4802b02165b12033c1a100b62674337801d029a054c9e0804100b2071408680dd1b6e019c34c41db88020fec0ed41c5838a0162043cba105c61bb404341fd83fa0cbc046924286cf01c4206434d8f5a0d32068c17300ea0284a408dff23d502860b98fad0142412203ac0d12165005600a807480df00540374165802a13520a5c01502c901ce039814a847b005411e411180e6044204ec073013900f600a803c86c3005471d4259802a0962103c015040d08d603982348177005405d4011802a00420a1c073028504ee00a813a815b005405640a980e602a20b5c07302d50d76039845c824b01cc092401f802a007a08ac0150229024600a809080b3005402c41af80e606ba1adc07307410c2e039830a82b301cc0ac435180e656aa182c01506090d3e0398eb482df00540b7411f802a047a0d1c01503450d3600a8556869701cc4164349802a165a1a3c0730a0d08be00a822e823b005408e4345802a0e6a131c01504c50d0e00a8cc0805b01cc016433d80e65b0219dc0730b01023e00a808e866b01cc3f34313802a0c4a191c0151b450c7e00a89c0863b01cc1a34317802a2a72188c0151fd10c3e0398b1c861b01cc7b94309802a2a8a180c0150cad0bee00a8f8c85ef00545a342f580e61a4a179c0151d890bc60398d7e85db005428442e980e62e8a173c0732aa10b8e0398b0085bb01cc50e42db80e6382a16cc0731bf50b5e0398e0085ab005423d42d3802a264a168c015153d0b2600a89be857b005453b42bb80e613ca15ac01509650aae00a8412854f01cc25e42a3802a2902150c01510910a7600a8520853700544254297802a28a214ac015144d0a3600a8a24851700543d44287802a2842142c0732c390a0e039944884fb01cc6714277802a278a13ac073239509ce00a89e0818701cc06140df80e6037a138c073165509be0398b2484db01cc59b426780e62c9a121c073164509060398b2c847701cc598402b802a00aa11cc073162908c60398b0e844701cc58d4221802a163a107c073164108160398b6083ab01cc58341c380e62d6a0cdc07316a506560398b42830301cc59e414580e62d7a09ec073166504ae0398afe824701cc597401580e60052050c2a9044615fa03ac7f9146100de01b8121106622f499b83dd21e101be0ea8df8808f043c0954039891255b2013d50f0d0a214c42889411016070a003c007002a016c4e9400f82460514013800f070a01bc6e24027828a009c01d87f300ea1e04198813d0b521e5c091805b0dc20ae403d8738804f051403a813d004e10d43018ab5014d003e03a85310246125c0a28603054a000c03a87f30ec6016c21784350a5602fc05791d1127a1a6c370800f2d9a02840c0805b135e002c3018007002a17d42ff811515460a241218e0f05ca00ac023834700b62f345a78d15007106060038015151220440ab8181003617d42b040a180b626bc30180a713fe0ffc2ff93c3014100e602d867f290200e4acf8f0f1e5e4544318412380b61fcc001800700ea10d4aa881450c0617d42ff812315f64e7c05391d10dc22eac5d28288824705142ff85f50bd2180c001800700ea005402d89d3085e14c46bf95510fe600ec0ac83ff0286096c2038583032a19c409182d4832b001c00a82310c064e7c75280a18016001c2348063170e02843d58aaa828b5a6403a413d804e003203ac7f300b6482c059805b0fe6001c00a89d30f4247fc0ca8075016a17a42fa85ff135e1a6c37090c5028a017c0cd813d210d066e3598007002a37e43b34195804e02d20c4c6cb0de21364407418588da391a0bdd0f121e61dac87541778d0a158c2c98a8482cb1acc0cd415182622ffa058c08d016205444f9813c82a307cc009940e81633f7c00380150162421c4f98766829733ac663845f166d02c6009807b016104f60318864807b00f411d4049809203e44034111802a2a749c4955081df16c41024029805218b450540b580b61a62059c05b278102c6684884c80b7130402d84370ca2001c206801302a202c202dc0b3016a26b421b864d000e00541be8431087210342a980ef00b600ec8448a9d015a095a077c4390862) (q (ReplayFast.packedGroup 6 0x3a5c031800f05660e3c28181c52232044e08a89ac8223018c00780b30ce257440af8041002604bc8c9925104e609f497181a1021607e408882b3071e49b48cf81c5039626b456c87ca82230d547d5907b078e015a086c007021903f62a28e9e807f00fc83e40ad85e60a2a01fc00b01fa3c4c2159081007e0ff484384012116155483f403f807e035c1528ad1015a056207ec0d7211903ae24f852481b33c9c7de862b2039035620680711ec50176447805c812b3f0c04a866080bb05fc04681ff276601741de812501aa036407e80ea821b035c011978b052e3762079c0cb196a03cc0ae826681e7032c65a82670016118c65993b3195a2e2465580cb001632d413384631966223c65780f303f21bc43f295b11962136428a846f10c6431471c8cb902261d1cbd881b7114e1dcc7728681031503ce0658cb504ce002c2318d011965032e7ef8cb30016099c22f8463196a007465540a38cba0b0a033cc430222088a02fcccd192a337c1e68cd680ab37cc7c495790375008e00380d714c20a5c6d440078fe2043401180d7000e0a5c3d04007804601c4003815f004606e4395823d02921b6c36e80550fe21e0c198923901ae04340da800324a2010404a83170195008e0dc80070dba431402f82770046102a02fc00700ce017c195840a80bf019c08680d70fe21e8486281b900be1cb411e832d01e604c40b7405f800e017c0af4067821a001c06b87f10f421b7408f830504f2019c74a405f837204340da87f12efa0254041805f01461e843a980cb985e065a051c72d060a08f402081d680bf04340dc8095036a1b6c1d592b1032d008e1f882b0800f001c36d86dd00be0a1c04b401582ae0202003c0d7021a1b6c36e87f1014600542a2832d0f06032c1fe90c5069a001c13480230561032e05180150a8a05543c180d7021a06d414a86bb150e2b9c6238d9706360ab458895031829028e3f882970195005608681b50db61b7460483ab01461c0c146808d257a0054098977d02ee065c958814082ef0ff4048816f9bda002a086c18f021a1e5c0da86db0dba0ce40c88177043601c40b7837500aa2fac30c815f07fe25ba0bbc10d0f2e3d743f881b500160ce421a87810f261c443b1909f080613c48d382a30c1205dc2528fab09f640820bbd09f228240940bb4191886a349c0c8418f886a09920aec4610015043636e86db021a0a1c02f8531056104363cb87810a8a04343f883b8821b1b743c087f10a8a1f543cb86db000604340ae8219064205640af415d8a621e043f8818f0e02000c7c782910faa142c0e381b4821b1e043f8818f0e02000c3ea8545021a1e5c0ae83591f1e0a4428581b50a62071e2f384d7038e14ac7c441c7836a000c00581e908c65324b63415d838e07440e9815d084e4a2a0dac1b503e21b6c36e80030fe22e3465681f506be0db41b18c3d193e086406b87a10a16256410342198faa063c1ab82930519081e6668271050e015402f806b18e6333c93d8a6a83eb07c46568003171a09c40da86db0dba1fc48628083199a06e466788910a1614443d08ccb03ea08f41a541f58e0237bc14641b98db61b7402f81b9002906d63c081b52efa33320dac1f1195a000c5c68755193e0d8c3a98ccb04e2144444881b5199d07c6031823483d304ac968826e824b072c092419b80b6066a00ac05b0029077e00982c881bb03745e541db8b5209420e7c5b129e5038600980e0812315cc04841b580b631720d4c05b135d068e02d945e821b04344c5409386d6024a0d0c35f05c1066e14e81b482df068c9c640918b0602420adc4af0a1d04e603880130272056c21a858882b7004c0388f2b02734ecc08ec00b022f0c7400e840880cb019405a40ff907603fa088c4631889037621c879e81af154c04140bb99a6333c5c68ccd10ea09c2054cdeb039e0b62053cf370811027e17685388107385402d800b086e020c6f5815b013e000c5cf835d014e14b40548f2b258206a40c840a980b638540018b9f1c09029e02d8003173e5d9c0cb8d8d0282045c2fd82ab0a39027e005805b010637ac21b8e15086210e417881971b1a05048b385fb00820442041c00b086e385402d837d0106027c21c80d71b1a0d1c42d85a7014e2e7c0548fdd2eae0fbc56f40a786fa3854041809f01ae016c0058437087236341a3885b02b6333c053830f000602ec16d40d780b616b4a8f86b3050e1904103409f8872002c21b8197013d02ee2eb805b199e189415d95eb06da22acb7c88710cca31cc27a827b03d1029e0ca84631a35027e02d84088107056c00584371c2a016c312809f0872065c6678ccd061e118c0ca81f1014e1b0c2d6808306765d9c0e1816f06de16d43a3819a814f016c1be80a6813f10e402d837d013e029e39f80bb01520ffc74a409f80b616b42fd808306761acc30a825915bd020e36d877f06920c2a03eccef172a1be4652407787ee0b5451f802a80cf3ff43a08ad7051e0a3202cc05b03e900769b98263003a02d202bcbf317fa300c5fc84c517e9007603b801d00ae3f7c033805b133a180c02c806300e24edc7fd84e507f62f3444181df08320bc412b848122be3e2cb9e917a80b3019c0af401d80ce01f43378057003a019c04180a70cde053c0ab805901ee016c0c1869921ce3d9420080712e1a42b4795869e80ef016c4ce866f003a) (ReplayFast.packedGroup 6 0xe141be82a52326043c0a9934d17be587c2d58b7b0bf21d9a006c02f06fa0074019831f0b920032019c0090a620982018ceef056100be00482b306fa00bc27a82cf2c260ac2017c37d071202fc00e803305660e141bf82a50062464c09792510212043c0858153054e0c8c0178297058d00be006889f27b610bc37f802e806710d4086403183660cb479580090e220df46678c73139a333401987eb0a1649dc0ea81952e3a060200ec009007a055c00e842b0ec1007600480bf05660e1419b803113420dfc01e81ff015e09cc01c926b06060e2401a837d007e124ca03843b1ab60072020c13103c2058201fc009086a010201ec00906fe0acc1c280af017e09cc018803924d60cdc1818389134200d41be803d007e10d429880418ad6002c7b185c3015100fe0048493269a002c21d816d015100f6004837f05660e1405780bf04e600c401c926b07120cdc4d0803508563d8c9a68409001500e619b837d088e2a9c189403586fa04bc0a983430626106c17a403180120e14159838906be4b9401a88190702002419b8307062a43140188249001610ac21780a6806b002427a809680630024079816b075207e486293c30ece00c403589bd282100ce05e87f1066d00c600480f317fe0b5c5388b6f04622ff46928dfd0a2207845fb829917f500be13b86230441007e0048ca504de118c651401d9bd6002a00dc105021e007a00cc009199d0006873801d2166006479383fd000200bc87693af003500be00e84352165000600e90b303f6000200ec0191e4e000400e848b008e437a00ec009005e423400e90f51f7a006479380310b522abc125824d07fe407417c92e5263e0722018c02f1f7a43c440695f2805f00647938155000100762518fbd000200647938e29054a02e200cc01900d25904000802f00ea0a9400e8e94805f439c000804100323ef417f803100d243c421a842b005e423413c84ff04be05d480e90bf0b62052c737402f80020064005843521da153421590c900823ef4878801d23f6213c42b880911d224146cd90bf005e43d438b849f09cd00be86490ed000216c40a5812f21be00e483c401d80260104152833504ea463a00cc01d216600cc00c85910b520f647de90f511822164735908d1f7a42cc00080e501c1006600590e7003a42cc00c90ed0a9a43b424e93af19990066004801d00d242cc0008fbd1b82230440e80d9005e28cc00c908c805f101421786611a4e2db200ec43521da4ebc004800b07f6000400d806b0b56043c1fd8045020a106420d82b7015a53ea00dd0e70016153485f90df091212dc0048d59028e37aa000c035003a43c47de801b1e4e3dac00090b300e243d449a824f203a58fc1528bcd21ce0a04a74818320f20b9c313401d800242cc7de801b1a563d22000c01b1f7a00f4b2090f11ed63c9c017891710ae20d440d90e714920074000403d845a3dac01a807121ea346400d8f270a1612b412a86f521ce002c125901d0a9a040466640358036057a00ec4a10459006e8738f6b003642cc2528ab3011a006c7b5801d006a04c47de90b321ce12944a19079249a100a01ad0b300e23ef487a8bcd2c7e056c1528183028500767b5801b2166439c252807b011a423440683ff010a41e47de85a5049a2af4b9e901d01ee05f486f401b801210048788f6b011a0ff487390bf1f7a16dc00d908d002a0074a6a90f4803b3dac87890e7217e002c00e841721be5fc424784b7006a002401e82050bb6051201ec009199e118c2ed8d7c806b00245ff823908c6308a00ed0c50dc5006e01a871d2829003ea7d97c72581003600388848013016400480b5001617a42fa8401003602c47ef801d007601a400780b300b601ec02b8063034600341a78061013209d439c827302ca0a9453f803d01ee00fc0438cd080c302cc004801b016a100402b8063001a283c0d48fd900c100fe01f908d1eb60664b8940618166016c8c782b90402316a02bc01b001e00240588063072a006c00480b503521004059800d141e3f6403181a300f60ffc01d8069001e016c33f82a5056602bc0e2817318fe10bc0a08ea9007e42344ad9044803702d400480b30fda003c03280630272059414182b303462264144400980c63f7c0838057016a01cc2f485f5003a002c00780b3080a044c948800901aa33f404e801b06c2095c067401b885e027a004c073080a015c05a85ff0bea0074059800917564b1c7a8801b255a160c1844009820e003c7ef8057016a01cc0048539080a17a42fa84c708ee066c04c8077017e0182004c113276e01cc2028fdf020e015c05a807100b62f342ff85f5003a002c059843b1e6e026c04e8115096a108c08f88192682002415980a4823f058cb9380cf07aa1534270411581362eac9638f510036381c20f8308822701cc202810700ae02d42ff85e9003a02cc14480411186464c0eb924f021e4762083c057027202d2039c0b500ae04e42158fdf008617a42fa800f086a01cc12b82d104220b4a039c43500ae02d403880b30bfe3f7c1fd828927e20074005800f022e07e40398767020d04467de8fab0eda3efa065cdc323b1015e02b85ff14ad015e0af8e95002601040888063001e02cc02d812f2326042c0fc80cb022a0ae44208e87022626144e880568227016c53f835915fa044a08ac0132326042c9288041025e)))) (q (q (ReplayFast.packedGroup 6 0x1a1438f4005a76605aa000c005012e0a9406b8001002200ec029800d002a00ac04c82df0232008420084352e22267c250800b0d0a0062010c097054a035c000801100760014029800d002a00ac04c811915a20b7c0b98d79094a16741ed88c1106e16f40108763005208dc05b807a80531c6c7ea4021854a035c000801100760014029800d002a00ac04c8d790b3a025c0b982df023212941ed88b91016230442c8ad1054234240108029011a00042ce82a500a61f0c1018e35292a3eec1ff8a3c805309741ca4021802200ec152800500a6003429d80158042077c178400d854a0014008803b050a014c04b814f02ae1054061802b000606ac0068141012e001400882a500760a14029814f02ae105401580c30006003401483e5276606ac0c1881101ae00040168fad1ebe42bc2cf8015009a42d200ac0971ebe3eb400282a5108a01c42a280fd008e021c2ea8131033d00360a78015001a073c077811a805b0014152801102ae053c014884507ca00ec0298415005603dc06193b30356000c0c182851022031403480d70002025c1e9859d02e60f6c46088bd106e24b448a81211e7600b42a286e2805b3d947b3831506be3db400c876b079e39440e180eb1eb2039c58c83251a4100a6008803b054a0014029814f02ae105401580f7018606ac0c180d70002025c16f899f023212840148237001a166c34f8d7880530a9406b82df000a004401d814f02ae105406181ab133e025c00081190942014c01580f70006060c03880371af200543714011812e057c0148071081a00b415280d7012e057c01480712e220b7c07f82f1000210d419e8011133e002c8b38685010a122400c4029805a0a9400280ff05ce0bc404b929101ae00a4021842b086a002c4cf93af0b122dac12b940705f60c72014c02d054a035c04b800102be4edc07f82e705be5cac11b8d791e5600a4b88859b02e60f6c45b82f1007a0124a4882030b9209ac12340498002006431483c30b36025c12587c3026a080c9238c7304165524a7482291f4e265c2b7403d854a035c00080971e560064314802d02be4edc00280ff05ce0b7cb9582371af200a4b88859b02e60f6c45b83c305e24a441968329243a25c401e8253072a07946e882cd040604dc639820b2a92012ca488353018e19941148f9d1e7615bc13f86a30d4a1a9c02488071f6a03ecb7281e30fb60bf2014c5d7005206fc069402d800a025c07f82a501ae000404c81af005a01b4b868f2b011601d42eb808100fa1aa400c80950c5a178c7af4075812e00140af80ff054a06bc036807700da025c152800502be022c07f81af1e560f9404c82e725224edc04d83b50766496403c95db2d2201d204dc06d012e0a9400280ff035e3cac1ca90c50239022e07f8b19243a552a03bcf2b11fe3e040df8b1880db03fc15281af012e0d9c0af4005812e0a9406b918f01320014036815f00ee0d9a036c00501ae463c04c82a50506000c02d86e2800b035c8c78099012e0a94002806d00ef010c19e81f3057901b604b8f2b01ae0004b868173000a002c509808b01360ab46ed8fad02223efc77d95df194e143c0368fd50eea230407c818701c61c542b6883700ee1a04581409b812e3cac06b80012e1a00140af808b054a42440e68b931332143c313818305cd001604b80d7231e02640458001054a0a0c0c1800d02e63cac0028833117a0f747d682ad21210036200800c812f0a940098e9704f9025600c862d1051021e16280f080f309ac31a8bd50a9201e203ec07d20d902167da82a920a10206464887e80fb3e9c53693de80f7410c7d34077824e1db42d0819d0d4a1a8c0c94009801201f2033c00900cd0056004801480eb002405d407380120252037c0090101005e004801680d700245ff40658012084a031c00918890186004817080b7002407440598012303202bc0090619011e0048b74808b002410e4041801201aa01fc00905ad00f60048386807300245ca40358012325a019c00918ed00c60048cd8805f00246734027801233ba00ec00919c1006e004813c801b0024005800d085638b41be8435003a006c3b7833f275e0b7200ec009086a00340058e2d062a162400e8ccf1bd600bc92c90c51a4234eca9b81c280370f7c021837d002603841a880af03f605544619251029a102c06f8bd7059601bc796400d8012002c716804306fa0004006843502f60cfc00e868506a20f7c215815509ea006c124821f02a1003621a800b07be10ac018800d0b12045a006cfa50086036c1688457001638b41be800101ea004c00d83fd001a095c7dc8f231dba009c875400d81c20df43d1821f001900c62ad8fe50ab10076716837d000200740bd402f886e1a14000401d801210d400585890d0a333a006c37d0ec60a941598389070a02bc05f800d000e1e5c05b807128960cdc139801d0686456c09885910b6203448c98155021e15740cb8040803b0e24006878d0f06001c36b8385015e02fc1398337060e00c4038879705660df43b182a5000200747f1802e8063464c928810b02a61524122402f82e602848f5860d1f3a3d547139054803b0024017400d80120df4006801d03b616cc017c42b218a00c200ec00d06fa587c00685ab003a0e141bf82a5005e07fc2fc833701963932017c00d0b5600749a6800b1e56045a00ec00d0712) (q (ReplayFast.packedGroup 6 0xba40b582712f62002c00783150312282412087470e92048c02e826e801f07e4079816b0002431413697b100160ba47a6808d12be57a40c48240801703cc00d8001218a09b43ef8003025a08c2004d3b30001001e06485d70e3a242417588788003001c00a800b008200440098001006a006400780390a360afc00489190532226c3ad8907003a103c0c240098062006426e8183057e247447d83cd14b600741f1841911c21ee42958008801f003c005400180160104000806325aa005c0608038802f060c00a801300321374008800b0082020c0188017003a10644708009003e14ac99e401780261bc400c8015057e24644839249123a23ec28d84dd0036002c22f804100021f4c4b5897908de1ec4207886b0986115c0de82c10065004e00881f90026231c079401383f200940fc80110046004c01340118016010400a835f0022005c01081f9021a0064285822b00b2135c0184021802a004407987ef06be006c01088b12edd00860008063002e0e2401c80210029005e008835f002a006c0f78027002e07e401488b11242279c00c402980c203ca00bc027002203cc1af80138016010400a822b28ae00c44588921002600e44b284d70031004e00981f300b6005c795801880230004031801506ee0e141c18009002200a400a402192420082014c4dd003100961d3835f0046009c1b88065015600e2010c2bf0031007e20c8c9905fa14ac901817912c654e200ac02f000f002c001c007000600468ee81f8800f00844588007114e0052003c02111524924008800708c6010400181f908ae31d433286ab044a3c1464a822717fa023403940158022005402b800708c63334020840f0832337c28a801f1c8d0086008801500ae001c23180f3000607e4a02937f19d60d7c0114015800607e4008800708c60054666401f88da11bc3ad8cd6802b016c0f9801300de3caa003c271000607e406b801504da431400387f1021a010411d82fd0a6e1fac0918057003e08ac120401fa18a08ec26b92e7123a23ec1e683390485005600181f9002a048c61080150246000c0fc80410832007c23381d92715007e00a8123008208ec28c84190482135c00f802104de170431788e100ae3d441af837712ca1d7c033891b04f618b443882ae80430054091823b00824d2428c824109ae083c3ef81c10446030402b836b02ce5f2a00fc0f3259e0d7c1b288e104dd005600181f909d2144c0088041047608ac12084d7064e015c09480ab062a0ccc19680548023000c006cd0103f1000e001800d218a09b438882712f624ecc92c812b05d203cc28f816b275e149c0288122801b0034007c0c100290036001827104760034091850d09ba010402b82bf03d6247448c88fb2492241c007840f08ae083c332889b04821bc423789c509860f8c0de84530146183c160400f82d208ec286804112f213dc120846d0eb50036001823b04e2137402080830fca1c4420c800f087614b4295805704da0d6c15f891d12362574497889b048223841af800c801f010420c80db1f4a08ec26e871107a60f841ef829b011e0b4c17b896900ae142c236826d057e5ec448e88f50961000e3f2871108c60044020800308323e9406d8ccd001e0f4c1f083df05360b4c17b89690a1611b40fd8ceb2f62226c6ad8cd70ece0a1c258875711e6041447b820c801f020c0208ccd083210ec285852d0a56015c67581e72f62024c651862f113623847a8875f05660052001c01108c6000c388801f01e63334020978918ea0fbc20e8091027e07f465b97f125aa04ec01f8edb0f9e003c64a8403044e20c47a9401f8022010400183ef0e220e9c09f97f125aa4e1400782b51efa4eda001c011002a118423180110082337c66b800303da1c443b38ccd003e11bc04182a50182015c28a8979268e25ac207886b19d6328c22b837f18ea5144939831513a22ff443d808d11f623d4b7b83e308a61154066802512f9007e23786f10e22242c486891111f621f445984c3079a5bdc02281bd07c6274498f829f111a31d200ac00100cd000e07984630022335c66f80830fca1c443b38ccd08de005436197b119d61fdc0018bcb00ae007c28a853f0cba1a0411f917c802b00442318ccd0e221d9c66b86f119be1f9400a800319d606dcbce862d0182310a00ac01108c63334388876701e6335c3788cdf0fca015c28a801519d60084014896b0a7e242c341952c8053118c0088cd719be333423787110ece03cc0418ca30f8a0374076917c804300442318cdf19ae1c443b38ccd00ae005467586f10fca1a14340871f0c7a258465188fd0776017a00ac5150de21f943888763036e1b8c29c979d1dd606b2008c02127660e5c01495b1002a431423087110dc6013c9d780d70056339466a8b912f621bc426c9405231222b4454895d002100ae86281ed0fca1c440158a5f17323374378846f09b200b4990946d115a22c436286cd11f6257445384c32dee1c9c3e981330bb21d2c1e2402d874e43144e883191e9a300a015c50b03da1c44bd8808906e22e3c23784d928da45fc0d8831529f633c45b74029802a43142308cc7197a4ebc2998527171632fc65d8bb106e2008692c80f2802b4314230888f198e496407993b3171600541a08cbe802b5014455892f06e21d1c0ee8cba80231a1434081a6801b1bc43bd97b109b2) (ReplayFast.packedGroup 3 0x43143718ccb19aa5ec40ee888f22f208540038cbe80171bc43888009000243140058027003200e426c890312a600d44e88f4d00d5002e004800500024314001800b11b622b4458895d001e00445c6818d275e142c91840118de21364391400f800a002c46d88ad12ba23ec00184b50fd200048628cd309b2085c4de85d718063d3435083e32b11002e3888001001e002c016400f93a20e9c0008bf91e9a3aa2005c7110006000486286e32f6213648bc40058002340400093b300020014862826d0256147c13840058002496400d80030002431413680f30016088c316836f000a0822005c0f303f20004862826d0012))) (q (ReplayFast.packedGroup 2 0x331c331953710f201fc2eb83e32b12300a003c00300161fa4004800503da0e9c00090c5000e5ab45c793af025a223c285852716de2e2c5c88f4d0cc61d1c04481f70205001ea0288ab125e22c445383710002218c9d787bf0a4e001c0d28d0d244a3322003c005280a22bc49888ab125e0dc400187110002) (q (ReplayFast.packedGroup 1 0x2001c001001a002400281ed000243143888003004e006401c97b10a3e0dc402883410039000e0058711000a07b400090c50006001c66e802d111e) (ReplayFast.packedGroup 0 0x180f324b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37781 : (runProg 6 (evenMask 217) (s37781,get4 s37781 0) p37781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3299 127),(R Z7292 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4252,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1860 100),(R (R Z5233 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2691,(R Z6228 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u76 Z181 76),Z3553,(R (R Z7504 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1027,(R Z4486 u106 106),Z1027,Z1027⟩,⟨(R Z2131 u106 106),(R Z5457 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2862,Z6512,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z420 1),Z3726,(R Z7638 u108 108),(R u1 Z420 1)⟩,⟨Z1369,Z4756,Z1369,Z1369⟩,⟨Z2342,Z5659,Z2342,Z2342⟩,⟨(R u127 Z3050 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z3907,Z7839,Z669⟩,⟨Z1536,(R (R Z5088 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z5863,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3209,(R Z7147 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3392,Z7343,(R u65 Z28 65)⟩,⟨(R Z888 u26 26),Z4310,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1906 102),Z5298,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3596,(R (R Z7520 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1074,Z4538,Z1074,Z1074⟩,⟨Z2149,(R (R Z5526 u26 26) u90 90),Z2149,Z2149⟩,⟨Z2912,Z6568,Z2912,Z2912⟩⟩,⟨⟨(R Z481 u12 12),Z3762,Z7696,(R Z481 u12 12)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z4799 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2369 u38 38),(R Z5737 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3093,(R (R (R Z6801 u24 24) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u70 Z711 70),(R Z4024 u106 106),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5134,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z5998,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3227,(R Z7194 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3455,Z7393,(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,(R (R Z4392 u26 26) u90 90),Z964,Z964⟩,⟨Z1980,(R (R Z5335 u26 26) u90 90),Z1980,Z1980⟩,⟨(R u102 Z2787 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3641,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1153 u24 24),(R Z4652 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2210,(R (R Z5562 u26 26) u90 90),Z2210,Z2210⟩,⟨Z2961,Z6628,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z3813,(R Z7725 u108 108),(R u79 Z550 79)⟩,⟨Z1470,Z4851,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5825,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3122 u108 108),(R Z7043 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z738 15),Z4144,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1659,(R Z5175 u106 106),Z1659,Z1659⟩,⟨Z2619,Z6118,Z2619,Z2619⟩,⟨(R u127 Z3250 127),(R Z7216 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,Z7442,(R u65 Z128 65)⟩,⟨(R Z991 u24 24),(R (R Z4418 u26 26) u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2040,Z5394,Z2040,Z2040⟩,⟨(R u63 Z2811 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3691,(R (R Z7556 u24 24) u88 88),Z353⟩,⟨Z1273,Z4696,Z1273,Z1273⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5578 u26 26) u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3013 u90 90),(R Z6682 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3863,(R Z7761 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1502,Z4892,Z1502,Z1502⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5844 u106 106),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3175,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),Z4190,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5200,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2671 u36 36),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u63 Z3267 63),(R Z7254 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R (R Z7307 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4266,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5251 u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2700,Z6246,Z2700,Z2700⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3572,(R (R Z7508 u24 24) u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1048,Z4496,Z1048,Z1048⟩,⟨Z2137,(R Z5493 u106 106),Z2137,Z2137⟩,⟨(R Z2882 u24 24),Z6536,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7642,(R u65 Z434 65)⟩,⟨Z1382,Z4764,Z1382,Z1382⟩,⟨Z2347,Z5694,Z2347,Z2347⟩,⟨(R u127 Z3061 127),(R Z6774 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z3984,(R Z7848 u108 108),Z690⟩,⟨Z1546,(R (R Z5104 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z5872,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3214,Z7162,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,Z7350,(R u65 Z32 65)⟩,⟨Z924,Z4340,Z924,Z924⟩,⟨(R u102 Z1956 102),Z5307,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2757,Z6346,Z2757,Z2757⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3614,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1083,(R Z4624 u106 106),Z1083,Z1083⟩,⟨Z2153,(R (R Z5531 u26 26) u90 90),Z2153,Z2153⟩,⟨(R u49 Z2921 49),(R Z6584 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3773,(R Z7707 u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨(R u76 Z1428 76),(R (R Z4818 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2377,Z5747,Z2377,Z2377⟩,⟨Z3097,(R (R Z6805 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z716,Z4034,Z716,Z716⟩,⟨(R Z1627 u24 24),(R Z5141 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),Z6008,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3233 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z7401 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z969,(R (R Z4400 u26 26) u90 90),Z969,Z969⟩,⟨Z2003,(R (R Z5339 u26 26) u90 90),Z2003,Z2003⟩,⟨(R u102 Z2791 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3647,(R (R Z7544 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1171,(R Z4661 u106 106),Z1171,Z1171⟩,⟨Z2230,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2230,Z2230⟩,⟨Z2976,(R Z6640 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3830,Z7729,(R u79 Z557 79)⟩,⟨Z1480,Z4858,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5830,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3128 63),(R Z7052 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4162 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6135,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3254 127),(R Z7239 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R (R Z7489 u24 24) u88 88),Z141⟩,⟨Z1004,Z4440,Z1004,Z1004⟩,⟨(R (R Z2053 u36 36) u38 38),Z5407,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6400 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3697,(R (R (R Z7560 u24 24) u88 88) u108 108),(R (R Z376 u6 6) u24 24)⟩,⟨(R Z1282 u90 90),Z4706,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R (R Z5582 u26 26) u90 90),Z2295,Z2295⟩,⟨(R (R Z3017 u90 90) u106 106),Z6696,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z622 15),Z3873,Z7767,(R u15 Z622 15)⟩,⟨Z1509,Z4900,Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R Z5848 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3191,(R (R Z7092 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z761 15),Z4202,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z5205,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6192 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u63 Z3271 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R (R Z7311 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4290,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R Z5285 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2727 113),Z6264,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3581,(R (R Z7512 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1057,Z4504,Z1057,Z1057⟩,⟨Z2141,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2141,Z2141⟩,⟨Z2886,(R Z6544 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),Z3741,(R Z7673 u108 108),(R u65 Z446 65)⟩,⟨Z1392,Z4776,Z1392,Z1392⟩,⟨Z2352,Z5727,Z2352,Z2352⟩,⟨Z3071,(R (R Z6793 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z3996 u26 26) u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1550,(R (R Z5110 u26 26) u90 90),Z1550,Z1550⟩,⟨Z2541,Z5968,Z2541,Z2541⟩,⟨Z3219,Z7169,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7360,(R u1 Z38 1)⟩,⟨Z935,Z4356,Z935,Z935⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5311,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2775,(R (R Z6356 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u70 Z284 70),Z3618,(R (R Z7528 u24 24) u88 88),(R u70 Z284 70)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4634,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2157,(R (R Z5537 u26 26) u90 90),Z2157,Z2157⟩,⟨(R u113 Z2943 113),(R Z6602 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z3792,(R (R Z7713 u104 104) u108 108),Z512⟩,⟨Z1438,(R (R Z4822 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u102 Z2388 102),(R Z5817 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3108,Z6847,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z727 15),Z4046,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5147,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6022,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R (R Z7405 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z974,(R (R Z4408 u26 26) u90 90),Z974,Z974⟩,⟨Z2022,Z5350,Z2022,Z2022⟩,⟨(R u102 Z2795 102),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3663,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z4676,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2238 u108 108),(R (R (R Z5570 u26 26) u90 90) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2986,(R Z6656 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z602 76),Z3843,Z7746,(R u76 Z602 76)⟩,⟨Z1491,(R Z4883 u106 106),Z1491,Z1491⟩,⟨Z2476,Z5834,Z2476,Z2476⟩,⟨(R u127 Z3152 127),(R Z7063 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4172,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5187,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3258 127),(R (R Z7243 u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3528,(R (R Z7495 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4454,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2104,(R (R Z5420 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6420,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3706,(R (R Z7564 u24 24) u88 88),(R u70 Z380 70)⟩,⟨Z1287,Z4716,Z1287,Z1287⟩,⟨Z2304,(R (R Z5586 u26 26) u90 90),Z2304,Z2304⟩,⟨(R u63 Z3024 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3878,(R Z7790 u108 108),(R u79 Z646 79)⟩,⟨Z1516,Z5062,Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z5852 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3197,(R Z7123 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z768 15),Z4224,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),(R (R Z5222 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2683 100),(R Z6204 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨(R u127 Z3291 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R Z7316 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z877,Z4300,Z877,Z877⟩,⟨(R u102 Z1899 102),(R Z5294 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3591,(R (R Z7516 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1065,Z4522,Z1065,Z1065⟩,⟨Z2145,(R (R Z5519 u26 26) u90 90),Z2145,Z2145⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6552 u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3758,Z7687,(R u65 Z452 65)⟩,⟨Z1401,Z4781,Z1401,Z1401⟩,⟨Z2360,(R Z5733 u106 106),Z2360,Z2360⟩,⟨Z3086,(R (R Z6797 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u70 Z706 70),Z4006,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5114 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z5982,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3223,(R Z7184 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,Z7387,(R u1 Z45 1)⟩,⟨Z950,(R (R Z4376 u26 26) u90 90),Z950,Z950⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R Z5329 u26 26) u90 90),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z2779 u38 38),(R (R Z6363 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3633,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u102 (R u70 Z289 70) 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4642,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2192,(R (R Z5541 u26 26) u90 90),Z2192,Z2192⟩,⟨(R u113 Z2953 113),(R Z6612 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3799,(R Z7718 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z4831 u106 106),Z1447,Z1447⟩,⟨(R Z2397 u106 106),(R Z5821 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3118 u108 108),Z6878,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4134 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),Z5169,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R (R Z7409 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z984,(R (R Z4414 u26 26) u90 90),Z984,Z984⟩,⟨(R Z2028 u104 104),(R Z5366 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2799 102),(R (R Z6388 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3686,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 Z343 79)⟩,⟨Z1248,Z4684,Z1248,Z1248⟩,⟨Z2245,(R (R Z5574 u26 26) u90 90),Z2245,Z2245⟩,⟨(R Z2991 u26 26),Z6672,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z612 76),Z3854,Z7755,(R u76 Z612 76)⟩,⟨Z1496,(R Z4887 u106 106),Z1496,Z1496⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5839 u106 106),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4182,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5194 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2652,(R Z6176 u82 82),Z2652,Z2652⟩,⟨(R u127 Z3263 127),(R Z7247 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3538,(R (R Z7499 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4466,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2122,(R (R Z5429 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6460,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,Z7629,(R u1 Z408 1)⟩,⟨Z1356,Z4726,Z1356,Z1356⟩,⟨Z2318,Z5643,Z2318,Z2318⟩,⟨(R u63 Z3036 63),Z6747,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3882,(R (R Z7826 u104 104) u108 108),(R u79 Z657 79)⟩,⟨Z1529,Z5070,Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z5856,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3201,Z7133,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),Z4240,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1817,Z1817⟩,⟨(R u100 Z2687 100),(R (R Z6216 u82 82) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨(R u127 Z3295 127),(R Z7287 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3300 127),(R (R Z7293 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R (R Z4258 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z5234 u26 26) u90 90),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2692 100),(R Z6232 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3557,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1031,(R Z4488 u106 106),Z1031,Z1031⟩,⟨(R Z2133 u106 106),(R Z5481 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2865,Z6532,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z421 1),Z3729,Z7639,(R u1 Z421 1)⟩,⟨Z1371,Z4757,Z1371,Z1371⟩,⟨Z2343,Z5661,Z2343,Z2343⟩,⟨(R u127 Z3051 127),(R Z6760 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R (R Z3919 u26 26) u90 90),Z7842,Z671⟩,⟨Z1540,(R Z5095 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3210,(R Z7158 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3393,Z7345,(R u65 Z29 65)⟩,⟨(R Z889 u26 26),(R (R Z4314 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,Z5299,Z1911,Z1911⟩,⟨Z2750,Z6326,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3598,(R (R Z7521 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1075,Z4542,Z1075,Z1075⟩,⟨Z2150,(R (R Z5528 u26 26) u90 90),Z2150,Z2150⟩,⟨(R u49 Z2914 49),Z6571,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3763,(R Z7698 u104 104),(R (R Z482 u12 12) u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z4813 u26 26) u90 90),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2373 u38 38),Z5738,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3094,(R (R Z6802 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u70 Z712 70),Z4028,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z5999,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3228,(R (R Z7195 u82 82) u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3456,(R (R Z7398 u24 24) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨Z965,(R (R (R Z4394 u26 26) u90 90) u106 106),Z965,Z965⟩,⟨Z1989,(R (R Z5336 u26 26) u90 90),Z1989,Z1989⟩,⟨Z2788,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u70 Z294 70),Z3642,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u70 Z294 70)⟩,⟨(R Z1154 u24 24),(R Z4656 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,(R (R Z5563 u26 26) u90 90),Z2212,Z2212⟩,⟨Z2965,(R Z6630 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R Z7726 u108 108),(R u79 Z551 79)⟩,⟨Z1471,(R Z4852 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3123 u108 108),(R (R Z7046 u82 82) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z739 15),Z4146,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6119,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3251 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R Z7448 u108 108),(R u65 Z129 65)⟩,⟨(R Z992 u24 24),(R (R Z4420 u26 26) u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2050,(R Z5399 u106 106),Z2050,Z2050⟩,⟨(R u63 Z2814 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z360,Z3692,(R (R (R Z7557 u24 24) u88 88) u108 108),Z360⟩,⟨Z1274,Z4698,Z1274,Z1274⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5579 u26 26) u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6684 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3864,(R Z7762 u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1503,Z4894,Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z5845 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3177,(R (R Z7089 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),Z4196,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5201 u106 106),Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R Z6184 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u63 Z3268 63),(R Z7255 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R (R Z7308 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4270,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5261 u106 106),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3575,(R (R Z7509 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1051,Z4498,Z1051,Z1051⟩,⟨Z2138,Z5499,Z2138,Z2138⟩,⟨(R Z2883 u24 24),Z6538,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3737,Z7646,(R u65 Z437 65)⟩,⟨Z1388,Z4765,Z1388,Z1388⟩,⟨Z2348,Z5704,Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6775,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z3986,Z7852,Z694⟩,⟨(R Z1547 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2538 113),(R Z5962 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3215,(R Z7163 u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3405,Z7351,(R u65 Z34 65)⟩,⟨Z925,(R Z4344 u106 106),Z925,Z925⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5308,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2764,(R (R Z6350 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u70 Z281 70),Z3615,(R (R Z7525 u24 24) u88 88),(R u70 Z281 70)⟩,⟨Z1085,Z4628,Z1085,Z1085⟩,⟨Z2154,(R (R Z5534 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u49 Z2927 49),Z6587,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3774,Z7708,(R u76 Z486 76)⟩,⟨Z1429,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1429,Z1429⟩,⟨(R u102 Z2382 102),Z5748,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,Z6836,Z3099,Z3099⟩⟩,⟨⟨(R u70 Z717 70),Z4036,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1628 u24 24),Z5143,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6011 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R Z7402 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z970,(R (R Z4402 u26 26) u90 90),Z970,Z970⟩,⟨Z2015,Z5340,Z2015,Z2015⟩,⟨Z2792,(R (R Z6378 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z320 15),Z3649,(R (R Z7545 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1174,(R Z4664 u106 106),Z1174,Z1174⟩,⟨Z2231,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2231,Z2231⟩,⟨Z2977,(R Z6648 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z593 76),Z3831,Z7731,(R u76 Z593 76)⟩,⟨Z1481,(R Z4876 u106 106),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5831,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3138 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4164 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3255 127),(R Z7240 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z147,Z3524,(R (R Z7490 u24 24) u88 88),Z147⟩,⟨Z1005,(R Z4442 u106 106),Z1005,Z1005⟩,⟨(R (R Z2056 u36 36) u38 38),Z5412,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3701,(R (R Z7561 u24 24) u88 88),(R (R Z377 u6 6) u24 24)⟩,⟨(R Z1283 u90 90),Z4708,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R (R Z5583 u26 26) u90 90),Z2300,Z2300⟩,⟨Z3018,Z6697,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z630 15),Z3874,Z7768,(R u15 Z630 15)⟩,⟨Z1510,Z4901,Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z5849 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,(R (R Z7093 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),Z4206,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z5206,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2680,(R Z6196 u82 82),Z2680,Z2680⟩,⟨(R u63 Z3272 63),(R (R (R Z7273 u82 82) u104 104) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4294,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5288,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6272,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3582,(R (R Z7513 u24 24) u88 88),(R Z218 u6 6)⟩,⟨Z1058,Z4506,Z1058,Z1058⟩,⟨Z2142,(R (R Z5515 u26 26) u90 90),Z2142,Z2142⟩,⟨Z2896,Z6547,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R Z7678 u108 108),(R u65 Z447 65)⟩,⟨Z1393,(R Z4777 u106 106),Z1393,Z1393⟩,⟨Z2354,Z5728,Z2354,Z2354⟩,⟨Z3080,(R (R Z6794 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z703,Z4000,Z703,Z703⟩,⟨(R Z1551 u90 90),(R (R Z5111 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2542 49),Z5970,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3220,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7361,(R u1 Z39 1)⟩,⟨Z941,(R (R Z4370 u26 26) u90 90),Z941,Z941⟩,⟨(R u102 Z1967 102),(R (R Z5313 u26 26) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2776 u38 38),(R (R Z6358 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3619,(R (R Z7529 u24 24) u88 88),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u70 Z1110 70),Z4636,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2159,(R (R Z5538 u26 26) u90 90),Z2159,Z2159⟩,⟨(R u113 Z2946 113),(R Z6604 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3793,(R Z7715 u104 104),(R u15 Z530 15)⟩,⟨(R u76 Z1439 76),(R (R Z4823 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2389 102),(R Z5818 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3110,(R Z6863 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z728 15),Z4048,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1644,(R Z5165 u106 106),Z1644,Z1644⟩,⟨(R Z2593 u82 82),Z6023,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3239 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u1 Z104 1)⟩,⟨Z978,(R (R Z4410 u26 26) u90 90),Z978,Z978⟩,⟨(R Z2024 u104 104),Z5352,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2796 102),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3665,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z4678,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z5571 u26 26) u90 90) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2988 u26 26),Z6660,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u76 Z603 76),Z3847,(R Z7748 u104 104),(R u76 Z603 76)⟩,⟨Z1493,(R Z4884 u106 106),Z1493,Z1493⟩,⟨Z2477,Z5835,Z2477,Z2477⟩,⟨(R u127 Z3153 127),Z7067,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4174,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6166,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3259 127),(R Z7244 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3531,(R (R (R Z7496 u24 24) u88 88) u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4456,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R Z6430 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3707,(R (R Z7565 u24 24) u88 88),(R u70 Z390 70)⟩,⟨Z1341,Z4718,Z1341,Z1341⟩,⟨Z2312,(R Z5591 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z3879,Z7793,(R u79 Z647 79)⟩,⟨Z1520,(R Z5066 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z5853,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,Z7127,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4228 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1798 100),(R (R Z5223 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2684,(R (R Z6208 u82 82) u104 104),Z2684,Z2684⟩,⟨(R u127 Z3292 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R (R Z7317 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z4302,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1900 102),(R Z5295 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3593,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1070,Z4524,Z1070,Z1070⟩,⟨Z2146,(R (R Z5520 u26 26) u90 90),Z2146,Z2146⟩,⟨(R (R Z2909 u88 88) u104 104),Z6555,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z3759,(R Z7692 u108 108),Z455⟩,⟨Z1403,(R (R Z4785 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2361,(R Z5734 u106 106),Z2361,Z2361⟩,⟨Z3087,(R (R Z6798 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u70 Z708 70),Z4018,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z5990,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3224,(R Z7186 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3451,(R Z7389 u108 108),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R (R Z4378 u26 26) u90 90),Z951,Z951⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5332 u26 26) u90 90),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2781,(R (R Z6364 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u70 Z290 70),Z3635,(R (R Z7535 u24 24) u88 88),(R u70 Z290 70)⟩,⟨Z1129,Z4644,Z1129,Z1129⟩,⟨Z2193,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2193,Z2193⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3800,Z7719,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,Z4838,Z1452,Z1452⟩,⟨Z2401,(R Z5822 u106 106),Z2401,Z2401⟩,⟨Z3119,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4136 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1655,(R Z5172 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2608 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R (R Z7410 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z985,(R (R Z4415 u26 26) u90 90),Z985,Z985⟩,⟨Z2029,Z5371,Z2029,Z2029⟩,⟨Z2801,(R (R Z6390 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z344 79),Z3688,(R (R Z7553 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),Z4688,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2248,(R (R Z5575 u26 26) u90 90),Z2248,Z2248⟩,⟨Z2992,(R Z6675 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3858,Z7757,(R (R u76 Z613 76) u108 108)⟩,⟨Z1497,(R Z4888 u106 106),Z1497,Z1497⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5840 u106 106),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4184,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),Z5195,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2665,Z2665⟩,⟨Z3264,(R Z7251 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3539,(R (R Z7501 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1023,Z4470,Z1023,Z1023⟩,⟨Z2125,(R (R Z5430 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6472,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3719,Z7634,(R u1 Z411 1)⟩,⟨Z1357,Z4728,Z1357,Z1357⟩,⟨Z2319,Z5648,Z2319,Z2319⟩,⟨(R u63 Z3037 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3884,(R Z7833 u108 108),(R u79 Z658 79)⟩,⟨Z1530,Z5072,Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z5857,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3202,Z7135,Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4242,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1847 100),(R (R Z5230 u26 26) u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2688,(R Z6220 u82 82),Z2688,Z2688⟩,⟨(R u127 Z3296 127),(R Z7289 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3316,Z7296,(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R (R Z4260 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5243,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2693 100),(R (R Z6238 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3560,(R (R Z7506 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1032,Z4492,Z1032,Z1032⟩,⟨(R Z2134 u106 106),(R Z5488 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2871,Z6534,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3730,Z7640,(R u1 Z426 1)⟩,⟨Z1375,Z4760,Z1375,Z1375⟩,⟨Z2344,Z5662,Z2344,Z2344⟩,⟨(R u127 Z3056 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z677,Z3978,(R Z7845 u108 108),Z677⟩,⟨Z1541,(R (R Z5102 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u113 Z2535 113),Z5869,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3212,Z7159,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,(R Z7348 u108 108),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4316 u26 26) u90 90),Z917,Z917⟩,⟨Z1923,Z5301,Z1923,Z1923⟩,⟨Z2753,Z6328,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3602,(R (R Z7522 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1076,Z4550,Z1076,Z1076⟩,⟨Z2151,(R (R Z5529 u26 26) u90 90),Z2151,Z2151⟩,⟨(R u49 Z2917 49),Z6580,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3764,Z7703,(R (R Z483 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R (R Z4814 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2374 u38 38),Z5739,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3095,(R (R Z6803 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u70 Z714 70),Z4030,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5137,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6002 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3229,(R (R Z7197 u82 82) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7399 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z966,(R (R (R Z4396 u26 26) u90 90) u106 106),Z966,Z966⟩,⟨Z2001,(R (R Z5337 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u102 Z2789 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z300,Z3644,(R (R Z7542 u24 24) u88 88),Z300⟩,⟨Z1167,(R Z4658 u106 106),Z1167,Z1167⟩,⟨Z2214,(R (R Z5564 u26 26) u90 90),Z2214,Z2214⟩,⟨Z2968,(R Z6632 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z3826,Z7727,(R u79 Z555 79)⟩,⟨Z1478,Z4855,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3124,(R Z7047 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),Z4158,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6123,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3252 127),(R Z7234 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R Z7482 u108 108),(R u65 Z130 65)⟩,⟨(R Z995 u24 24),Z4426,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5400 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3694,(R (R (R Z7558 u24 24) u88 88) u108 108),(R (R Z374 u6 6) u24 24)⟩,⟨Z1277,Z4700,Z1277,Z1277⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5580 u26 26) u90 90),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6685 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z618,Z3866,Z7765,Z618⟩,⟨Z1504,Z4897,Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z5846 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3182,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z758,(R (R Z4198 u26 26) u90 90),Z758,Z758⟩,⟨Z1783,Z5203,Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R Z6186 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u63 Z3269 63),(R Z7256 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R (R Z7309 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4282,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5264,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),Z6256,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3577,(R (R Z7510 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1052,Z4500,Z1052,Z1052⟩,⟨Z2139,(R (R Z5509 u26 26) u90 90),Z2139,Z2139⟩,⟨(R Z2884 u24 24),Z6540,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3738,(R Z7647 u108 108),(R u65 Z440 65)⟩,⟨Z1389,Z4767,Z1389,Z1389⟩,⟨Z2349,Z5707,Z2349,Z2349⟩,⟨(R u127 Z3063 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z695 u6 6),Z3992,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1548 u90 90),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2539 113),(R Z5963 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3216,(R Z7165 u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3408,Z7356,Z35⟩,⟨Z926,Z4348,Z926,Z926⟩,⟨(R u102 Z1958 102),Z5309,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2768,(R (R Z6352 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3616,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1094,Z4630,Z1094,Z1094⟩,⟨Z2155,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3787,Z7710,(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R Z4820 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2383 102),Z5749,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3101,Z6842,Z3101,Z3101⟩⟩,⟨⟨Z720,Z4038,Z720,Z720⟩,⟨Z1629,Z5144,Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z6012 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R Z7403 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z972,(R (R Z4404 u26 26) u90 90),Z972,Z972⟩,⟨Z2016,Z5341,Z2016,Z2016⟩,⟨(R u102 Z2793 102),(R (R Z6380 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3651,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4668 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z5568 u26 26) u90 90) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2979,(R Z6652 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z594 76),Z3832,(R Z7736 u108 108),(R u76 Z594 76)⟩,⟨Z1482,Z4881,Z1482,Z1482⟩,⟨Z2465,Z5832,Z2465,Z2465⟩,⟨(R u63 Z3140 63),Z7058,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4168,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6152 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3256 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3525,(R (R Z7491 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1006,(R Z4444 u106 106),Z1006,Z1006⟩,⟨Z2083,Z5414,Z2083,Z2083⟩,⟨(R u127 Z2837 127),Z6412,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3703,(R (R Z7562 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1285 u90 90),Z4710,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,(R (R Z5584 u26 26) u90 90),Z2301,Z2301⟩,⟨(R u63 Z3019 63),Z6700,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3875,(R Z7782 u108 108),(R u15 Z634 15)⟩,⟨Z1514,Z4902,Z1514,Z1514⟩,⟨(R u49 Z2518 49),(R Z5850 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,(R (R Z7094 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z766 15),Z4210,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z5207,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6200 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u63 Z3273 63),(R (R Z7278 u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R (R Z7314 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4296,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z5289,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),(R Z6276 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3587,(R (R Z7514 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1063,Z4510,Z1063,Z1063⟩,⟨Z2143,(R (R Z5517 u26 26) u90 90),Z2143,Z2143⟩,⟨(R Z2906 u104 104),Z6548,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3746,(R Z7681 u108 108),(R u65 Z449 65)⟩,⟨Z1394,Z4778,Z1394,Z1394⟩,⟨Z2355,Z5729,Z2355,Z2355⟩,⟨Z3083,(R (R Z6795 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z704,Z4002,Z704,Z704⟩,⟨(R Z1552 u90 90),(R (R Z5112 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2543 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3221,(R Z7177 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,Z7375,(R u1 Z43 1)⟩,⟨Z948,(R (R Z4372 u26 26) u90 90),Z948,Z948⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z5327 u26 26) u90 90),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R Z2777 u38 38),(R (R Z6359 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u70 Z287 70),Z3620,(R (R Z7530 u24 24) u88 88),(R u70 Z287 70)⟩,⟨(R u70 Z1112 70),Z4638,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2189,(R (R Z5539 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z6608,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3794,(R Z7716 u104 104),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R (R Z4824 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2390,(R Z5819 u106 106),Z2390,Z2390⟩,⟨Z3112,Z6873,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z730 15),Z4122,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1645,Z5167,Z1645,Z1645⟩,⟨Z2594,(R Z6104 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3241 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R (R Z7407 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z979,(R (R Z4412 u26 26) u90 90),Z979,Z979⟩,⟨(R Z2025 u104 104),(R Z5356 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2797,(R (R Z6386 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z340 79),Z3666,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z340 79)⟩,⟨Z1181,Z4680,Z1181,Z1181⟩,⟨Z2241,(R (R Z5572 u26 26) u90 90),Z2241,Z2241⟩,⟨(R Z2989 u26 26),Z6668,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z605 76),Z3848,(R (R Z7749 u104 104) u108 108),(R u76 Z605 76)⟩,⟨Z1494,(R Z4885 u106 106),Z1494,Z1494⟩,⟨Z2478,Z5836,Z2478,Z2478⟩,⟨(R u127 Z3154 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4176,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5189,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,Z6168,Z2645,Z2645⟩,⟨(R u127 Z3260 127),(R Z7245 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3533,(R (R Z7497 u24 24) u88 88),(R u76 Z172 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4458,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,(R (R Z5427 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6442,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3710,(R (R Z7566 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,Z4720,Z1343,Z1343⟩,⟨Z2316,Z5604,Z2316,Z2316⟩,⟨(R u63 Z3030 63),(R Z6741 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z648 79),Z3880,Z7807,(R u79 Z648 79)⟩,⟨(R Z1525 u26 26),Z5068,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2527 113),Z5854,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3199,Z7131,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z786 79),Z4234,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1799 100),(R (R Z5224 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2685 100),(R Z6212 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨(R u127 Z3293 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R (R Z7318 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R Z886 u26 26),Z4306,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1901 102),(R Z5296 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R (R Z7518 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1071,(R Z4526 u106 106),Z1071,Z1071⟩,⟨Z2147,(R (R Z5521 u26 26) u90 90),Z2147,Z2147⟩,⟨(R (R Z2910 u88 88) u104 104),Z6564,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3760,Z7693,Z459⟩,⟨Z1412,(R Z4792 u106 106),Z1412,Z1412⟩,⟨Z2364,(R Z5735 u106 106),Z2364,Z2364⟩,⟨Z3091,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z709,Z4020,Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5127,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z5994,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3225,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R Z7391 u108 108),(R u65 Z63 65)⟩,⟨Z960,(R (R Z4380 u26 26) u90 90),Z960,Z960⟩,⟨Z1977,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1977,Z1977⟩,⟨(R u102 Z2782 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3637,(R (R Z7536 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1141,Z4646,Z1141,Z1141⟩,⟨Z2198,(R (R Z5560 u26 26) u90 90),Z2198,Z2198⟩,⟨(R u113 Z2956 113),Z6622,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3810,(R Z7723 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1464,(R Z4842 u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5823,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3120 u108 108),(R Z7041 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4138,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z5173 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7436,(R u65 Z126 65)⟩,⟨Z986,(R (R Z4416 u26 26) u90 90),Z986,Z986⟩,⟨Z2038,Z5372,Z2038,Z2038⟩,⟨Z2806,(R (R Z6391 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3689,(R (R Z7554 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z4692,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2254,(R (R Z5576 u26 26) u90 90),Z2254,Z2254⟩,⟨Z3002,(R Z6676 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3860,Z7758,(R (R u76 Z614 76) u108 108)⟩,⟨Z1499,Z4890,Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R Z5842 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4186,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z5196,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2668 u36 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3265 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3540,(R (R Z7502 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1025,Z4482,Z1025,Z1025⟩,⟨Z2128,(R Z5436 u106 106),Z2128,Z2128⟩,⟨Z2855,Z6496,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3722,Z7635,(R u1 Z414 1)⟩,⟨Z1361,Z4732,Z1361,Z1361⟩,⟨Z2326,Z5655,Z2326,Z2326⟩,⟨(R u127 Z3045 127),(R Z6753 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3885,(R Z7835 u108 108),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z5074 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z5858,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3203,Z7136,Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4244,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1848 100),(R (R Z5231 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2689 100),(R Z6223 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨(R u127 Z3297 127),(R Z7290 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z7305,(R u1 Z7 1)⟩,⟨Z811,Z4262,Z811,Z811⟩,⟨(R (R u100 Z1867 100) u104 104),Z5247,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2695,(R (R Z6240 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u76 Z184 76),Z3561,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u76 Z184 76)⟩,⟨Z1038,Z4494,Z1038,Z1038⟩,⟨Z2135,(R Z5492 u106 106),Z2135,Z2135⟩,⟨(R Z2881 u24 24),Z6535,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z429,Z3733,Z7641,Z429⟩,⟨Z1376,(R Z4761 u106 106),Z1376,Z1376⟩,⟨Z2345,(R Z5692 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6768,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,Z3982,(R Z7846 u108 108),Z683⟩,⟨Z1542,(R (R Z5103 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z5870,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3213,Z7161,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,Z7349,(R u65 Z31 65)⟩,⟨Z922,Z4320,Z922,Z922⟩,⟨(R u102 Z1955 102),Z5303,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2755,Z6334,Z2755,Z2755⟩⟩,⟨⟨(R u70 Z275 70),Z3613,(R (R Z7523 u24 24) u88 88),(R u70 Z275 70)⟩,⟨Z1081,(R Z4622 u106 106),Z1081,Z1081⟩,⟨Z2152,(R (R Z5530 u26 26) u90 90),Z2152,Z2152⟩,⟨(R u49 Z2920 49),(R Z6583 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3765,(R Z7705 u104 104),(R Z484 u26 26)⟩,⟨Z1427,(R (R Z4815 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u102 Z2376 102),Z5743,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3096,(R (R Z6804 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u70 Z715 70),Z4032,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1606,Z5140,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6006,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3232 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z7400 u24 24) u88 88),Z88⟩,⟨Z967,(R (R Z4398 u26 26) u90 90),Z967,Z967⟩,⟨Z2002,(R (R Z5338 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2790,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3645,(R (R Z7543 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1168,(R Z4660 u106 106),Z1168,Z1168⟩,⟨Z2229,(R (R Z5565 u26 26) u90 90),Z2229,Z2229⟩,⟨Z2971,(R (R Z6636 u104 104) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z556 79),Z3829,Z7728,(R u79 Z556 79)⟩,⟨Z1479,Z4856,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5829,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3127 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4160,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5179,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6132,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3253 127),(R Z7237 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z7485,Z139⟩,⟨(R Z996 u24 24),Z4438,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5402 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z375 u6 6),Z3696,(R (R (R Z7559 u24 24) u88 88) u108 108),(R Z375 u6 6)⟩,⟨Z1280,Z4704,Z1280,Z1280⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5581 u26 26) u90 90),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6688 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z621 15),Z3868,Z7766,(R u15 Z621 15)⟩,⟨Z1508,Z4899,Z1508,Z1508⟩,⟨(R u49 Z2511 49),(R Z5847 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3185,(R (R Z7091 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4200 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z5204,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6188 u82 82),Z2678,Z2678⟩,⟨(R u63 Z3270 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R (R Z7310 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4288 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3579,(R (R Z7511 u24 24) u88 88),Z194⟩,⟨Z1053,Z4502,Z1053,Z1053⟩,⟨Z2140,(R (R Z5510 u26 26) u90 90),Z2140,Z2140⟩,⟨(R Z2885 u24 24),(R Z6542 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3739,(R Z7662 u108 108),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z4770 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2351,(R Z5725 u106 106),Z2351,Z2351⟩,⟨Z3068,Z6783,Z3068,Z3068⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z3994 u26 26) u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1549 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2540 113),(R Z5964 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3218,(R Z7166 u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z7357 u108 108),(R u1 Z37 1)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5310,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R Z2774 u38 38),(R (R Z6354 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3617,(R (R Z7527 u24 24) u88 88),(R u102 (R u70 Z283 70) 102)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4632,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2156,(R (R Z5536 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3791,Z7711,(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1437 76),(R (R Z4821 u26 26) u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2384,Z5752,Z2384,Z2384⟩,⟨Z3106,Z6846,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z726 15),Z4042,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5146,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),Z6014,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z973,(R (R Z4406 u26 26) u90 90),Z973,Z973⟩,⟨Z2019,(R Z5345 u106 106),Z2019,Z2019⟩,⟨Z2794,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z331 79),Z3661,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4672 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u108 108),(R (R (R Z5569 u26 26) u90 90) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2982,(R Z6655 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z599 76),Z3842,(R Z7743 u108 108),(R u76 Z599 76)⟩,⟨Z1490,Z4882,Z1490,Z1490⟩,⟨Z2475,Z5833,Z2475,Z2475⟩,⟨(R u127 Z3151 127),Z7062,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4170,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6159,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3257 127),(R Z7242 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3527,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z164 u36 36)⟩,⟨Z1016,Z4450,Z1016,Z1016⟩,⟨Z2084,(R (R Z5419 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3704,(R (R Z7563 u24 24) u88 88),(R (R Z379 u6 6) u24 24)⟩,⟨(R Z1286 u90 90),Z4712,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,(R (R Z5585 u26 26) u90 90),Z2303,Z2303⟩,⟨(R u63 Z3023 63),Z6712,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3876,Z7786,(R u79 Z645 79)⟩,⟨Z1515,(R (R Z5059 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2524 49),(R Z5851 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3196,Z7118,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z767 15),Z4222,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1796 100),(R (R Z5208 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2682,(R Z6203 u82 82),Z2682,Z2682⟩,⟨(R u63 Z3274 63),(R Z7282 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z876,Z4298,Z876,Z876⟩,⟨(R Z1896 u38 38),(R Z5292 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z6280,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3589,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1064,Z4512,Z1064,Z1064⟩,⟨Z2144,(R (R Z5518 u26 26) u90 90),Z2144,Z2144⟩,⟨(R Z2907 u88 88),(R Z6551 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,Z7685,(R u65 Z450 65)⟩,⟨Z1399,Z4780,Z1399,Z1399⟩,⟨Z2358,Z5731,Z2358,Z2358⟩,⟨Z3085,(R (R Z6796 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u70 Z705 70),Z4004,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5113 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3222,(R (R Z7183 u82 82) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,(R Z7382 u104 104),(R u1 Z44 1)⟩,⟨Z949,(R (R Z4374 u26 26) u90 90),Z949,Z949⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5328 u26 26) u90 90),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R Z2778 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3632,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u70 Z1122 70),Z4640,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2191,(R (R Z5540 u26 26) u90 90),Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R Z6611 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3795,(R Z7717 u104 104),(R Z536 u12 12)⟩,⟨(R Z1442 u90 90),(R (R Z4825 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u102 Z2394 102),(R Z5820 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3115,(R Z6875 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z731 15),Z4126,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z5168,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2597 49),Z6107,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3242 63),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R (R Z7408 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z980,(R (R Z4413 u26 26) u90 90),Z980,Z980⟩,⟨(R Z2027 u104 104),Z5362,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2798 102),(R (R Z6387 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3668,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1235,Z4682,Z1235,Z1235⟩,⟨Z2243,(R (R Z5573 u26 26) u90 90),Z2243,Z2243⟩,⟨(R Z2990 u26 26),Z6670,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z608 76),Z3849,(R Z7754 u108 108),(R u76 Z608 76)⟩,⟨Z1495,(R Z4886 u106 106),Z1495,Z1495⟩,⟨Z2479,(R Z5838 u106 106),Z2479,Z2479⟩,⟨(R u127 Z3162 127),Z7072,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5192,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2647,(R Z6172 u82 82),Z2647,Z2647⟩,⟨(R u127 Z3261 127),(R Z7246 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3536,(R (R Z7498 u24 24) u88 88),(R u100 Z174 100)⟩,⟨(R Z1021 u88 88),Z4460,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,(R (R Z5428 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6456,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3716,Z7584,Z406⟩,⟨Z1355,Z4724,Z1355,Z1355⟩,⟨Z2317,(R Z5637 u106 106),Z2317,Z2317⟩,⟨(R u63 Z3031 63),Z6742,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z656 79),Z3881,(R Z7811 u108 108),(R u79 Z656 79)⟩,⟨Z1528,Z5069,Z1528,Z1528⟩,⟨(R u113 Z2528 113),Z5855,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3200,(R Z7132 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z787 79),Z4238,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1800 100),(R (R Z5227 u26 26) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2686,(R (R Z6215 u82 82) u108 108),Z2686,Z2686⟩,⟨(R u127 Z3294 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3365,(R (R Z7319 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z887,Z4308,Z887,Z887⟩,⟨(R u102 Z1905 102),(R Z5297 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z6319,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R (R Z7519 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1072,Z4534,Z1072,Z1072⟩,⟨Z2148,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2148,Z2148⟩,⟨(R (R Z2911 u88 88) u104 104),Z6566,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3761,Z7695,(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1417 u12 12) u26 26),Z4796,(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2367,(R Z5736 u106 106),Z2367,Z2367⟩,⟨Z3092,(R (R Z6800 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z710,(R Z4022 u106 106),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5131 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z5996,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3226,(R Z7191 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z7392,(R u65 Z65 65)⟩,⟨Z961,(R (R Z4390 u26 26) u90 90),Z961,Z961⟩,⟨Z1978,(R (R Z5334 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2783,(R (R Z6368 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3639,(R (R Z7537 u24 24) u88 88),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1142,Z4648,Z1142,Z1142⟩,⟨Z2209,(R (R Z5561 u26 26) u90 90),Z2209,Z2209⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3811,(R Z7724 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,Z4848,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5824,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3121 u108 108),(R Z7042 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4142,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),(R Z5174 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z7440,(R u65 Z127 65)⟩,⟨Z990,(R (R Z4417 u26 26) u90 90),Z990,Z990⟩,⟨Z2039,(R Z5390 u106 106),Z2039,Z2039⟩,⟨(R u63 Z2808 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z3690,(R (R Z7555 u24 24) u88 88),Z349⟩,⟨(R Z1260 u26 26),Z4694,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2263 u36 36),(R (R Z5577 u26 26) u90 90),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3012 u106 106),(R Z6679 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3861,(R Z7759 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,Z4891,Z1500,Z1500⟩,⟨(R Z2504 u104 104),(R Z5843 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3166 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4188,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5197,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2670 u36 36),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u63 Z3266 63),(R Z7253 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3542,(R (R Z7503 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1026,Z4484,Z1026,Z1026⟩,⟨(R Z2130 u106 106),(R Z5447 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2859,Z6504,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3725,(R Z7636 u104 104),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z4754 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2328,(R Z5656 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3049 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3886,(R Z7836 u108 108),(R u79 Z660 79)⟩,⟨Z1535,(R Z5081 u106 106),Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z5859,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,Z7144,Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4250,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1854 100),(R (R Z5232 u26 26) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2690 100),(R Z6227 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨(R u127 Z3298 127),(R Z7291 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37781 ok37781)
