import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s26176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8707755013380910923826) (lf 155653)) (node (lf 10805813401) (lf 7084369463003828371480) (lf 10805813401) (lf 10805813401)) (node (lf 1736836) (lf 981901273039798348) (lf 1736836) (lf 1736836)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235))) (node (node (lf 756688309946753156) (lf 3252619) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101166412513416) (lf 864776895462899740) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 1062924286098661384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 76972793659404) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 1080966176089964602) (lf 5570207763) (lf 5570207763)) (node (lf 32439284424723) (lf 981877083783921704) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443416725) (lf 105014367158308) (lf 16443416725) (lf 16443416725)) (node (lf 16846250203) (lf 7674593222366639472676) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 9297978747454954586128) (lf 10537361555) (lf 10537361555)) (node (lf 101717107875993) (lf 9150666020136072118318) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135028616763703452) (lf 111057654505546) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018097) (lf 8707800042780114944038) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 990907372917112892) (lf 1409359877)) (node (lf 6778331173) (lf 9298023787849274884120) (lf 6778331173) (lf 6778331173)) (node (lf 1035945575865442438) (lf 954876377143345230) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110016824881924623630630988) (lf 74773770502152) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5167521805) (lf 3441023) (lf 5167521805) (lf 5167521805)) (node (lf 7315267627) (lf 8043708243428550230044) (lf 7315267627) (lf 7315267627)) (node (lf 53331750395921) (lf 909832137485139980) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 9002920912068589207564) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981044251920580612) (lf 116559172075604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 1134999473396383784) (lf 16443138197) (lf 16443138197)) (node (lf 16644751512) (lf 105014769811498) (lf 16644751512) (lf 16644751512)) (node (lf 139105067245805) (lf 1062939679261065252) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 927820693310636048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 1080963973644025910) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 122610311299164) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 1062942977796046890) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 1062958370959196230) (lf 2617319431)) (node (lf 100617059360903) (lf 9150566928849641881624) (lf 100617059360903) (lf 100617059360903)) (node (lf 128657491869899) (lf 1135024762163822678) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 7315365901) (lf 783718699239850024) (lf 7315365901) (lf 7315365901)) (node (lf 102158438002440724053245970) (lf 1004396185324437524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 738671706776043540) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 6420169578360718196752) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 864786791067549742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 129749620613168) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 7748542328248197529636) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 1134986279256850448) (lf 270351) (lf 270351)) (node (lf 35738222026781) (lf 963875879145537600) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 7305541231908302716936) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 1062950674377408560) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 1098992666073170000) (lf 22541666230281)) (node (lf 31339370061861) (lf 9297915703657241051164) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 860277697908342792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 7674584201973245181964) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 864786796906020910) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288719401) (lf 9150404808059149271080) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045589) (lf 1004423673115541524) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 1098959680723877908) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598996) (lf 9297915697060171284496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023607) (lf 7822347324439237607470) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 134155384815676) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 9003001990056021557284) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 6862945483724127797272) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 981890278326222912) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 6272631650169745866760) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 945870276460675120) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707854095871248138296) (lf 1138821)) (node (lf 12953329817) (lf 9297978751853001097240) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 117654187327564) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 74770817613832) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3506553) (lf 5033517067) (lf 5033517067)) (node (lf 3959775243) (lf 864776896805077020) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434573) (lf 1004384090159480844) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 8707691942095406694412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 963875879145463872) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1134999473396219944) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 1062939679261450276) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 765702099828031524) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 8855274904083629555728) (lf 12550627475) (lf 12550627475)) (node (lf 12953526425) (lf 8855274924974350483510) (lf 12953526425) (lf 12953526425)) (node (lf 778331) (lf 945870277333106768) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 828755793683021866) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 120953259130940) (lf 2483200005)) (node (lf 1026913085091496068) (lf 981868287690899480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094281) (lf 1080977167783559246) (lf 7047094281) (lf 7047094281)) (node (lf 131957302051044) (lf 8707773004689676255240) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720901) (lf 95668450910254) (lf 86321394720901) (lf 86321394720901)) (node (lf 4093992973) (lf 8043744272225569259548) (lf 4093992973) (lf 4093992973)) (node (lf 62128917192721) (lf 1004417075508805644) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205973) (lf 8707800028486463782924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312403) (lf 138549404860512) (lf 10537312403) (lf 10537312403)) (node (lf 16443023509) (lf 6863008546213539004462) (lf 16443023509) (lf 16443023509)) (node (lf 67626072629275) (lf 122607894986800) (lf 67626072629275) (lf 67626072629275)) (node (lf 141304224653533) (lf 8707691955289546227748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 1116971880478769168) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 864793388137316410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 129755190755432) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 7674755355251759988778) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 8117513259410799607882) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 1134990677303361560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212746) (lf 9298239996915272777818) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040714415) (lf 7674512144379207122956) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 1080953530968047640) (lf 13892706443) (lf 13892706443)) (node (lf 26941189316623) (lf 783718700582027304) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361361107) (lf 1004400583371014164) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 7748371182666264117268) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 7600761199080276983824) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 8043645202929371578414) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 134155384815664) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 9002920925262728740900) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 6198808653873847435288) (lf 778263) (lf 778263)) (node (lf 68723570860061) (lf 1135012667535753280) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 8117197971152999383048) (lf 1941733) (lf 1941733)) (node (lf 3227941) (lf 120952453562416) (lf 3227941) (lf 3227941)))) (node (node (node (lf 84122371432583) (lf 3178861) (lf 9003074072938827055186) (lf 84122371432583)) (node (lf 57728185999397) (lf 783712102170083356) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 74773166424072) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 8707601870102859120652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 114908697059465) (lf 963865988708352046) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416622121) (lf 8855274917277769089064) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416787) (lf 1062972117538930708) (lf 16443416787) (lf 16443416787)) (node (lf 8389615723) (lf 8707773011286746021908) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393367) (lf 783705505100316688) (lf 12416393367) (lf 12416393367)) (node (lf 35737953443865) (lf 9298086850338686091310) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718491165) (lf 990900782491205702) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 765703200144965670) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 8855193843688383250456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288176160) (lf 1080969471202164800) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121032807) (lf 7305649318299359805448) (lf 8121032807) (lf 8121032807)) (node (lf 3359031) (lf 1098992666072973360) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1062958370958917692) (lf 1204359)) (node (lf 352291) (lf 9150422813661565763608) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 1117012562409111628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 74773770403848) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 927827290380402716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465169) (lf 765688908842614796) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 1062926485121630220) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 1116998271643877440) (lf 12013756563) (lf 12013756563)) (node (lf 16308986035) (lf 954855486422417448) (lf 16308986035) (lf 16308986035)) (node (lf 16711868629) (lf 105014500917286) (lf 16711868629) (lf 16711868629)) (node (lf 68727329366109) (lf 8707628904894762926116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 7600923328666862616592) (lf 14698373275) (lf 14698373275)) (node (lf 16711622809) (lf 864791190456238134) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 1062972121565462608) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 990885382684278826) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3424597) (lf 134148204068924) (lf 1122437)) (node (lf 30239724199943) (lf 1134990677303197720) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979623499) (lf 981901273442500692) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 8707800026287440527368) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798154) (lf 756683906732064784) (lf 85771571798154) (lf 85771571798154)) (node (lf 3288637453) (lf 1080949679992864796) (lf 3288637453) (lf 3288637453)) (node (lf 14027440272) (lf 1004423672578670604) (lf 14027440272) (lf 14027440272)) (node (lf 16980549861) (lf 8707809035685718540300) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876933) (lf 6420151563962208682000) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476094877844) (lf 7084387489496965791790) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439179) (lf 115461539381296) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 990882084149493796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572181645) (lf 8855364976076177129488) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 9298023806540972556346) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 134155384815720) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 8707854088174666743850) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9003074068540780544074) (lf 13355835527)) (node (lf 31338833174565) (lf 6420223628153316507676) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 1135043453861691488) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695729) (lf 9002677717688710758412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7600842263877932630150) (lf 981870486713819164) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 6863008542915004121128) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380739747986) (lf 1004411578487455764) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528440393785) (lf 9002749779680795328532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 6420223621556246741008) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 9298023799943902789678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 122607895380024) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 8707800041680603316260) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 7600761203478323494936) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 9298086860234290741312) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 6051198663690790535176) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 936857579513495600) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128457) (lf 9150368772665060474908) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 945860934235734024) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 765688906493804556) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817673) (lf 1116988376039227438) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288670225) (lf 7600923341861002149928) (lf 3288670225) (lf 3288670225)) (node (lf 16443482325) (lf 122606552842276) (lf 16443482325) (lf 16443482325)) (node (lf 8255266875) (lf 8707800032884510294036) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416458905) (lf 783705506442493968) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 8043744282121173909550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 105181121517887267174711324) (lf 122608834904134) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658034785) (lf 91266444820518) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 7084333434206809341976) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 9298239982621621616704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 8117306057544056471560) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 1098993765584617520) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 990906273405468732) (lf 1335443)) (node (lf 1400995) (lf 8043645190834743672856) (lf 1400995) (lf 1400995)) (node (lf 126458200178887) (lf 138546787385420) (lf 126458200178887) (lf 126458200178887)) (node (lf 68727060930637) (lf 891787497708158984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 85768350040092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223437) (lf 1004403881369075724) (lf 6510223437) (lf 6510223437)) (node (lf 13724936103172250566740) (lf 8707754992490189996044) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46730922074131) (lf 10939531340) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416606357) (lf 981877084186689576) (lf 12416606357) (lf 12416606357)) (node (lf 16644751572) (lf 1062954526560845862) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658419772) (lf 936838887815643172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 864770299735310352) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614182553) (lf 1080963973643862070) (lf 136901614182553) (lf 136901614182553)) (node (lf 12987084341976450695200) (lf 122609640210514) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 7674674290458467172394) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 8707800060372300988486) (lf 11074183301)) (node (lf 96218610196615) (lf 9298113859841822457880) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233316286277107722) (lf 1080980466318442580) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 990866691792273416) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 837748700024881168) (lf 3154255887) (lf 3154255887)) (node (lf 7315267597) (lf 9298275991627431346204) (lf 7315267597) (lf 7315267597)) (node (lf 16107839632) (lf 1099000914021089292) (lf 16107839632) (lf 16107839632)) (node (lf 8121147447) (lf 1062926485121990668) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 8855121781696298680336) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 837765194645454894) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 12818645040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 7674737337554715590692) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 981863890047156240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 1080966172667281466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 101159096746032) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 990906274210873424) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140365) (lf 860264503768612872) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991999184976) (lf 6789140486433576091660) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 26939175837705) (lf 1080956280485314600) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 7896026211044618059816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1004417076045676564) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 945837291111579668) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1253401) (lf 7600815242275805528080) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 95663954690094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 120952453587004) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 8707809048879858073636) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 8043744292016778559552) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 7674512142180183867400) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 990902974870536240) (lf 3391789) (lf 3391789)))) (node (node (node (lf 684626317392527492) (lf 3178869) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101716168335497) (lf 8855256896282189807644) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297862) (lf 105012488110088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 909804095509233676) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233932) (lf 1080963977066709046) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7583703057) (lf 864783493874843688) (lf 7583703057) (lf 7583703057)) (node (lf 16443416725) (lf 909817291058266148) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 9003074038853966594068) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 6863008529720864587792) (lf 1946378259) (lf 1946378259)) (node (lf 16711622839) (lf 9150566940944269787182) (lf 16711622839) (lf 16711622839)) (node (lf 139103053717661) (lf 936859779543466058) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657838145) (lf 828753597881057318) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 783709904489005080) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 113256140750924) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 747672308155727880) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 129749620686896) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 1062950674377441336) (lf 155659)) (node (lf 10805813393) (lf 819738701508034584) (lf 10805813393) (lf 10805813393)) (node (lf 1867908) (lf 116554675683404) (lf 1867908) (lf 1867908)) (node (lf 16846266603) (lf 765686706665242632) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 101166412497032) (lf 7600923335263932383260) (lf 101166412497032) (lf 101166412497032)) (node (lf 1712209) (lf 1062972116733624328) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 1062926485121531916) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 105564055633984) (lf 5570224147) (lf 5570224147)) (node (lf 63225878470707) (lf 92365419806760) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 90166933577764) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8117315080136474017828) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 7084387473004291375120) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 9298239972726016966702) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297895580) (lf 122609103339594) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249018049) (lf 990883184466690086) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 115455700910140) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 927825091357147160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047094343) (lf 963883576398102606) (lf 7047094343) (lf 7047094343)) (node (lf 139104396091627) (lf 1062924286098374664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5167620109) (lf 3473791) (lf 5167620109) (lf 5167620109)) (node (lf 4093992997) (lf 9298086840443081441308) (lf 4093992997) (lf 4093992997)) (node (lf 7584096337) (lf 909804096918732812) (lf 7584096337) (lf 7584096337)) (node (lf 16443662549) (lf 7748569336651822268428) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046450943836164) (lf 1080981569252753494) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416491669) (lf 9150666016837537234984) (lf 12416491669) (lf 12416491669)) (node (lf 16644735128) (lf 122606955855914) (lf 16644735128) (lf 16644735128)) (node (lf 139105067245789) (lf 1098968476816900132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 963849490866470928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 1135007169977778230) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1098971775351881770) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 9003074066341757288518) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 9298140881439586730008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119860593516682) (lf 1080983764853325914) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040943791) (lf 666609713886167052) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 11068532865974057385996) (lf 7600842277067709333544) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 102158438020455122562727954) (lf 105013292957716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 7305649324896429572116) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 6715317483540607893520) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 7600923345159537033262) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 129757338239024) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 8117477209723059650596) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 9150666003643397701648) (lf 778273) (lf 778273)) (node (lf 68723839311931) (lf 105559559340096) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 7453115184498247565320) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 108856349261872) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677860873) (lf 3309923) (lf 9003074071839315427408) (lf 1677860873)) (node (lf 26940786647049) (lf 6715398554930970476572) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601153036) (lf 738665112055087112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107217) (lf 7748371178268217606156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849072136) (lf 95668450983982) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4362477615) (lf 9297978760649094119464) (lf 4362477615) (lf 4362477615)) (node (lf 1531287651155091538) (lf 81370840555540) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712114361) (lf 945837291111677972) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598984) (lf 6715398548333900709904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772715033) (lf 8043708253324154880046) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556749) (lf 909835982755938374) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 1062939679261524004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 7084306412609045069848) (lf 1826967) (lf 1826967)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 738665108900970504) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 990906273405468720) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062950674377801784) (lf 1204357)) (node (lf 12953329809) (lf 7084387477402337886232) (lf 12953329809) (lf 12953329809)) (node (lf 5839118407) (lf 1080981565829988428) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 936823494652854280) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 7181131819) (lf 8855301932278463594524) (lf 7181131819) (lf 7181131819)) (node (lf 44535523155985) (lf 860277698176778252) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 891789696731414540) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 981890282822516800) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 7822347321140702724136) (lf 12282388627) (lf 12282388627)) (node (lf 16577650887) (lf 1062972118612672548) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084797) (lf 765702100633337892) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698111123) (lf 9150422809263519252496) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 864791189114060854) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 990906273606893648) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 93462515286058) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 1062970465587003452) (lf 9463472261)) (node (lf 1368103) (lf 83569326784536) (lf 1368103) (lf 1368103)) (node (lf 1477237857751449608) (lf 1117005965339394126) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 138554573168874) (lf 7748569334452799012872) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 702640716170477700) (lf 734172510832263184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365931) (lf 963856088607408156) (lf 7315365931) (lf 7315365931)) (node (lf 101553901350691461298487312) (lf 945832893937762316) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712114405) (lf 9002947933666353479692) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408787) (lf 1117024659922944112) (lf 14295408787) (lf 14295408787)) (node (lf 101167016476820) (lf 7084369475098456277038) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357961242) (lf 12818284592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 891802890870947876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 1134986279256686608) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550600218) (lf 864793389479493690) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 129749620686943) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8707773023381373927466) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8707809069770579001418) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 9150666008041444212760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 9298276025712291807322) (lf 51132727140427) (lf 51132727140427)) (node (lf 8855513644349823500462) (lf 8117234002149041668108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 91276186993368266130636814) (lf 8855220874082240544808) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 133605361377491) (lf 122605479100436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 8117306064141126238228) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 702640713149677584) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669479) (lf 864786792409727022) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 1004423675128807474) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105583) (lf 7748569349845961801764) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 6420169582758764707864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575901) (lf 927847082797678656) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 630578721601978376) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 6979813424) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454791) (lf 3244397) (lf 1062970465587101788) (lf 92918464454791)) (node (lf 57727112224777) (lf 7600842270470639566876) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 74773166522376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990160) (lf 9002749775282748817420) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 88520417976457) (lf 981880387217866798) (lf 88520417976457) (lf 88520417976457)) (node (lf 62126769446959) (lf 9150422822457658785832) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832804051) (lf 1099000914557960212) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 7748569341049868779540) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876937) (lf 7600842263873569800208) (lf 10268876937) (lf 10268876937)) (node (lf 66524816023593) (lf 954858784957300782) (lf 66524816023593) (lf 66524816023593)) (node (lf 105181121531399715726983244) (lf 990900776048754758) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067553) (lf 828753594659766310) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 9150341748868272947224) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 1116998268757999680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500754985) (lf 7453223270889304653832) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408183) (lf 990907372917112880) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 945866977925742652) (lf 1335431)) (node (lf 417827) (lf 864774696439644184) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 1135026961187029068) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 1062924286098276360) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 954848888547278876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 105012756086796) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681428) (lf 1098955282677465100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161240211) (lf 1135012670153392192) (lf 14161240211) (lf 14161240211)) (node (lf 16308920467) (lf 8855392010868080934952) (lf 16308920467) (lf 16308920467)) (node (lf 14430150809) (lf 105014501015590) (lf 14430150809) (lf 14430150809)) (node (lf 68727329366077) (lf 828752495148138532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 7822284257551779889168) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 8855301946572114755638) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 990907373118521426) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 93465468076074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 1099008059235991612) (lf 10000375941)) (node (lf 56628540203047) (lf 927825092565123096) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918146) (lf 8855419056655101018196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 9002947931467330224136) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771370446980) (lf 783715955024183312) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315267621) (lf 1116978477548699676) (lf 7315267621) (lf 7315267621)) (node (lf 131955422773392) (lf 105012756545548) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549845) (lf 990868890815528972) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295441557) (lf 6715299469142098378768) (lf 14295441557) (lf 14295441557)) (node (lf 134152365310100) (lf 837765193303277614) (lf 134152365310100) (lf 134152365310100)) (node (lf 120410684874907) (lf 115455096930352) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 90166933291044) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 720662262378037388) (lf 9298086833846011674640) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260044443) (lf 1116994970222952506) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 1099008059235991647) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1062942977796407338) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8117513262709334491216) (lf 11208417415)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 9298276037806919712880) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722499121) (lf 6125057699778824273932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 783718705078321192) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 7084369471799921393704) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 909808494965243924) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926621122665) (lf 81367887380500) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 6715371526736136437776) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 927837185985052718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398229021) (lf 1062972119954849848) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 9002947946860493013028) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 954868680561950784) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 6272559592575707807752) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 990900775847247920) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 945830694914506760) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 8707628891700623392780) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 1135002774548742190) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7583703081) (lf 7822284270745919422504) (lf 7583703081) (lf 7583703081)) (node (lf 14832803989) (lf 891817740586237988) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 8707809040083765051412) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393353) (lf 8855220860888101011472) (lf 12416393353) (lf 12416393353)) (node (lf 12953526455) (lf 963865984212058158) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766869) (lf 1062958376529264710) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 1062940778772693030) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 783709903146827800) (lf 6509830173) (lf 6509830173)) (node (lf 140750441922720) (lf 9298276011418640646208) (lf 140750441922720) (lf 140750441922720)) (node (lf 7584161833) (lf 738665112659066888) (lf 7584161833) (lf 7584161833)) (node (lf 3326265) (lf 120953259130928) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 729663413244969092) (lf 3490125) (lf 114356189265980) (lf 729663413244969092)) (node (lf 1466531) (lf 864774697781821464) (lf 1466531) (lf 1466531)) (node (lf 117661570228358) (lf 1117024657037197388) (lf 117661570228358) (lf 117661570228358)) (node (lf 8389533805) (lf 936823494652952584) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 3288686629) (lf 1080949679992700956) (lf 3288686629) (lf 3288686629)) (node (lf 7583965261) (lf 122604942229516) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 7748542315054057996300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 138546787221539) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187379) (lf 9298140890235679752232) (lf 16443187379) (lf 16443187379)) (node (lf 14363033752) (lf 105014769352746) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672658288700) (lf 945846087204601892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 8855301925681393827856) (lf 51131384569869) (lf 51131384569869)) (node (lf 9150449853405433495704) (lf 8855364996966898057270) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 106390194929471084095471648) (lf 1062964968028889170) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 8707691958588081111082) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3490135) (lf 945864780378947654) (lf 1220741)) (node (lf 127005338443943) (lf 8855401009271242670104) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 1135023662652194900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 8707854069482969071624) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 5301739535) (lf 5301739535)) (node (lf 4093943821) (lf 6715398561528040243240) (lf 4093943821) (lf 4093943821)) (node (lf 1728595) (lf 738671709124853780) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1098955282677825548) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822122132367603810436) (lf 9150269686876188377104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 8855274920576303972398) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 6980100144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 891802893152731172) (lf 1056879) (lf 1056879))) (node (node (lf 990878240020267148) (lf 9298140877041540218896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998013082) (lf 1116994970223116346) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315726437) (lf 6124949611188743929864) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 891813885987192880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8707854109065387671632) (lf 1122313)) (node (lf 57727649128487) (lf 756690505747988508) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 630578720997998600) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225344864161882050265136) (lf 738667308729532428) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44531361882121) (lf 1116985074618228776) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 8043600163634562908200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 945837291984273428) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710125199416) (lf 990873288056373268) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13745439023113) (lf 756683908678221840) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1080959575597350958) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 122610311200828) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 9002956954059747770404) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 9297861658262689251352) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 8855401031261475225664) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 8117233999950018412552) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 111057654333488) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756683911430455428) (lf 3277173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168319113) (lf 7084387479601361141788) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 74773770788872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 936825693676109836) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233928) (lf 864793393975787578) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 62126769446929) (lf 8855301938875533361192) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443482325) (lf 945846088077295652) (lf 16443482325) (lf 16443482325)) (node (lf 16980598971) (lf 747687701318516772) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 7084369458605781860368) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719529) (lf 1080959575597514798) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944788) (lf 1004417079669555274) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050873) (lf 91266444918822) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 8855220865286147522584) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 1080977167783411788) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 747672308961034248) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 134148204068912) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 936849884542795832) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 8855256894083166552088) (lf 12953329821) (lf 12953329821)) (node (lf 15302557828) (lf 1135023662652096588) (lf 15302557828) (lf 15302557828)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 1098953083654496264) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 1098955282677366796) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 927847087293972544) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 1080956277062467624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248672278) (lf 122606553202724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 747687705076613156) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 7600896307069098344464) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 9298276001523035996206) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1062972121162809418) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 8707854085975643488294) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1062964968028782652) (lf 1409392645)) (node (lf 11342749829) (lf 954846689524023320) (lf 11342749829) (lf 11342749829)) (node (lf 5436399625) (lf 8855401038958056620110) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091621) (lf 1098953083654209544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2885984269) (lf 954848889352650780) (lf 2885984269) (lf 2885984269)) (node (lf 6510223377) (lf 1004413776973873164) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 8117504218126684389388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046451145187332) (lf 119857706958938) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443187365) (lf 9298239969427482083368) (lf 16443187365) (lf 16443187365)) (node (lf 1794139) (lf 105015306240048) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 828752495416639524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 79171280273424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 9150666024534118629430) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1099000919389798492) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7674737340853250474026) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3195229) (lf 8117504252211544850506) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1080947480969609240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128656686538890) (lf 1117012562409160794) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040911055) (lf 666609714691473420) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 783715955561054232) (lf 13892722831) (lf 13892722831)) (node (lf 11068532865973654683660) (lf 7822203205952626606120) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 120410953392339) (lf 81370236190740) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 7453223277486374420500) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 7084252365015470014480) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 7822284274044454305838) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 134153237332016) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457138689183988937637950) (lf 909817291662245924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 9298239956233342550032) (lf 221207) (lf 221207)) (node (lf 4094124061) (lf 1080969471202000960) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 7674476113383164837896) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 114354578489392) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751602697) (lf 3342691) (lf 8707854110164899299410) (lf 2751602697)) (node (lf 57727649128485) (lf 6862972507520915324956) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504204) (lf 860280996443275272) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 141303419347153) (lf 8117306059743079727116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79724190736521) (lf 927837191689322542) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719377) (lf 7084387486198430908456) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 122605479460884) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 1062930883168141332) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345582600) (lf 6862972500923845558288) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136297) (lf 927837187193028654) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995575837) (lf 945864786217418822) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 1098968476817358884) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 756688305382555672) (lf 1564815) (lf 1564815)) (node (lf 35738222010417) (lf 9150566950839874437184) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 114356189265968) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 936857579513495612) (lf 1335429)) (node (lf 303139) (lf 8043618169236979400728) (lf 303139) (lf 303139)) (node (lf 6912925767) (lf 119853210615884) (lf 6912925767) (lf 6912925767)) (node (lf 16846250187) (lf 945830694041813000) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 738667311078342668) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867109) (lf 945832893065166860) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 105564055797824) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 927833888658145320) (lf 16308953267) (lf 16308953267)) (node (lf 14430036119) (lf 1098968476817285156) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 7674611236765148987428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 9297996761853464100880) (lf 12550627467) (lf 12550627467)) (node (lf 12416524441) (lf 7822284278442500816950) (lf 12416524441) (lf 12416524441)) (node (lf 778319) (lf 122609505992784) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 936842186350526506) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 1098999263142838332) (lf 10000343173)) (node (lf 30239321546759) (lf 1080947480969445400) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 1135020364117311566) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 8117504215927661133832) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 756683904920084496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315218445) (lf 981870487116922908) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595473) (lf 1004418175020449804) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114389) (lf 8117513225325939146764) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537345173) (lf 5756068777307456864272) (lf 10537345173) (lf 10537345173)) (node (lf 134152768077988) (lf 819750796135940142) (lf 134152768077988) (lf 134152768077988)) (node (lf 104576584825608357357895706) (lf 14965768240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 909817289648865316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 7896134284241535614992) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 8855301948771138011194) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 129757338239080) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 936842187961401386) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 8707854105766852788298) (lf 13355786375)) (node (lf 1384489) (lf 9298239960631389061144) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 1117024657037197408) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 666609717644263436) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 13892706439) (lf 13892706439)) (node (lf 91277957943850287122169870) (lf 9150368779262130241576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 891817739512496148) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 738671709728833556) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 8855139796094808195088) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 8855301942174068244526) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1004413779926663224) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 8117504231320823922724) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 7084252369413516525592) (lf 1319067) (lf 1319067)) (node (lf 8389140541) (lf 8855365002464456196160) (lf 8389140541) (lf 8389140541)) (node (lf 2007269) (lf 8707493781512778776584) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 129749620326448) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 9003074078436385194076) (lf 92919001325703)) (node (lf 31339370061833) (lf 783712103512260636) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 891787499385962504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 747674510937079820) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114908697043081) (lf 95668451147822) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695688721) (lf 9297996775047603634216) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916693) (lf 105014366699556) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 8117504222524730900500) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393365) (lf 7822203192758487072784) (lf 12416393365) (lf 12416393365)) (node (lf 66524816023577) (lf 8855392014166615818286) (lf 66524816023577) (lf 66524816023577)) (node (lf 105180088500219139439820828) (lf 1004423676470984774) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067521) (lf 91263492030502) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 9297915701458217795608) (lf 2214830105) (lf 2214830105)) (node (lf 106115624272032) (lf 1135012667535917120) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121032805) (lf 7674584199774221926408) (lf 8121032805) (lf 8121032805)) (node (lf 3424567) (lf 115455700910128) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 990902974870536252) (lf 1204363)) (node (lf 1351843) (lf 7600923333064909127704) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 131948912312396) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1098953083654111240) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981793255562) (lf 963856087936237596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412305) (lf 76972189679628) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 7674737324360576057356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161436819) (lf 116553870311459) (lf 14161436819) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 9298113868637915480104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868569) (lf 945847187588923430) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 90163980402724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 7896071233846752313360) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184553) (lf 9150449851752004452406) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450695248) (lf 115461539561554) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326211) (lf 1062942977795948586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 8117504250012521594950) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 8855364980474223640600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 9150566961834990714964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798148) (lf 837748699420712976) (lf 85771571798148) (lf 85771571798148)) (node (lf 4094042125) (lf 1134992876326617116) (lf 4094042125) (lf 4094042125)) (node (lf 131955422773392) (lf 76972794044428) (lf 131955422773392) (lf 131955422773392)) (node (lf 9298276040563618513108) (lf 8707854071681992327180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312389) (lf 7084234350616960499728) (lf 10537312389) (lf 10537312389)) (node (lf 134152767963284) (lf 7600896323561772761134) (lf 134152767963284) (lf 134152767963284)) (node (lf 138003407790235) (lf 120959097602096) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054703836) (lf 1062939679261163556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8117288054694580748428) (lf 9298113855443775946768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 9150512904345811009594) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 97860561813552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 945870277937086544) (lf 13355901063)) (node (lf 57727112241189) (lf 7084306414808068325404) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 115461539487826) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084153393) (lf 6272631652368769122316) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175854093) (lf 864783498371137576) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 819747496258879528) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970819895442) (lf 1004413777510744084) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528306077753) (lf 909808493555744788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 6862945479326081286160) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 954858784151928878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 122609103093820) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 8117513238520078680100) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 702645111196188696) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 8855392024062220468288) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 666607514862911496) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1062958370958917680) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 7084369465202851627036) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858267791) (lf 990896930509520904) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 828739301008605196) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 864791194952532022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362477585) (lf 7896071247040891846696) (lf 4362477585) (lf 4362477585)) (node (lf 2007253) (lf 891802892548751396) (lf 2007253) (lf 2007253)) (node (lf 16980599027) (lf 8707854076080038838292) (lf 16980599027) (lf 16980599027))) (node (node (lf 6789122479188201341064) (lf 9150368766067990708240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 981880382721572910) (lf 12416639145) (lf 12416639145)) (node (lf 121510733455517) (lf 1062958370959122502) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 828753594928267302) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 7600842268271616311320) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 963883575726948428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032745) (lf 8707601867903835865096) (lf 8121032745) (lf 8121032745)) (node (lf 3359035) (lf 1062970465587003440) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1089541) (lf 3359055) (lf 1062963868517138492) (lf 1089541)) (node (lf 1351717) (lf 8855301930079440338968) (lf 1351717) (lf 1351717)) (node (lf 126457663250566) (lf 1135039055815114828) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584194637) (lf 945830694041911304) (lf 7584194637) (lf 7584194637))) (node (node (lf 1946296333) (lf 3383707) (lf 1946296333) (lf 1946296333)) (node (lf 4094042155) (lf 1116978477548535836) (lf 4094042155) (lf 4094042155)) (node (lf 5436448785) (lf 891817738975625228) (lf 5436448785) (lf 5436448785)) (node (lf 16712114419) (lf 8117477196528920117260) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 113260637192270) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 1080956277062631464) (lf 12013838485) (lf 12013838485)) (node (lf 136353804877976) (lf 891817740988891178) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672121417788) (lf 990882084149395492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 9150449830861283524624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 981884780768084022) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 120959097700444) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326221) (lf 936842186350624810) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3359067) (lf 8707809067571555745862) (lf 1351813)) (node (lf 100616656707719) (lf 981868288093667352) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 981902372954128470) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1062924286098735112) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 927831143100301328) (lf 5301985295) (lf 5301985295)) (node (lf 7315365925) (lf 6862972514117985091624) (lf 7315365925) (lf 7315365925)) (node (lf 50033618231379) (lf 1004392886789505044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 9003074034455920082956) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 9297843639466133225488) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 9150422825756193669166) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 14966128688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 8707755005684329529380) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489035404) (lf 1080943082923098128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9224227823600260169882) (lf 9150666026733141884986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 936849882931986480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924423) (lf 3195235) (lf 9003002014245277368400) (lf 1140924423)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468941) (lf 860268901815189512) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991998988336) (lf 7305649320498383061004) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44533509398537) (lf 819750800632234030) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 819747497601056808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 1004418175557320724) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 81370840170516) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759285257) (lf 8855193839290336739344) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 1116988373153185838) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057741) (lf 14966128700) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 990882084955062308) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 6420223625954293252120) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 9150548936441364922432) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 8707529810309797806088) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 1062960569982206000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 756688309476966532) (lf 3309941) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101166412513444) (lf 837755297698627612) (lf 101166412513444) (lf 101166412513444)) (node (lf 8781650092566125297806) (lf 122604674154504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 945832893065068556) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155217544) (lf 927843788759089210) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 91882494649641645491159056) (lf 9150449844055423057960) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832803989) (lf 990882084351082532) (lf 14832803989) (lf 14832803989)) (node (lf 16846315739) (lf 6789149506826970382372) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 819734303461523472) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719513) (lf 1116988373153349678) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510666338460) (lf 945866978798223434) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249050865) (lf 1062940778772791334) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 9150368770466037219352) (lf 6509830161) (lf 6509830161)) (node (lf 15369674885) (lf 1117005965339246668) (lf 15369674885) (lf 15369674885)) (node (lf 7315742763) (lf 8117315064743311228936) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1099008059235991600) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 8707800052675719594040) (lf 1106053)) (node (lf 10805780625) (lf 9150404799263056248856) (lf 10805780625) (lf 10805780625)) (node (lf 15302557828) (lf 981902372551442508) (lf 15302557828) (lf 15302557828)) (node (lf 15906726059) (lf 828737101985349640) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 3959808043) (lf 8043645193033766928412) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 860268902083624972) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 7674674273965792755724) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 954868679756505152) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 1116985074618302504) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248573974) (lf 1062939679261188132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 8707610890496253411364) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 837748701971038224) (lf 14698127515) (lf 14698127515)) (node (lf 12953526441) (lf 7084387493895012302902) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 1099000918181838922) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 1062940778773151782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 1098993765584617532) (lf 2483134469)) (node (lf 15369314469) (lf 963853888912982040) (lf 15369314469) (lf 15369314469)) (node (lf 7047012361) (lf 981897974907617358) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 8707754990291166740488) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315218469) (lf 9298113862040845713436) (lf 7315218469) (lf 7315218469)) (node (lf 7583965201) (lf 936825694683004940) (lf 7583965201) (lf 7583965201)) (node (lf 16980582645) (lf 936825695286984716) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 131952334995552) (lf 10268876947) (lf 10268876947)) (node (lf 16443187349) (lf 9298275998224501112872) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278219) (lf 105015708942384) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 828752498369429540) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736230924) (lf 1080943082922934288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 9298239977124063477814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 129749620686911) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8707755008982864412714) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 8707800062571324244042) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1116976278525444120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128657491845258) (lf 1135026961187078234) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040911023) (lf 7453151215494289850380) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 7895990182247599030312) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 122605479002132) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 7674584206371291693076) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 702640711807500304) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 7896071250339426730030) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 134148203995184) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 8707773020082839044132) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 9298275985030361579536) (lf 188431) (lf 188431)) (node (lf 8389107771) (lf 1116998268757835840) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 7748263089678137262088) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 115454224334896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751668233) (lf 3211625) (lf 1062964968028962898) (lf 2751668233)) (node (lf 31338833158153) (lf 7084333436405832597532) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 105012487651336) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 738667311682322444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059469) (lf 954858789453594670) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703087) (lf 837761896110571560) (lf 7583703087) (lf 7583703087)) (node (lf 1745107) (lf 1062930883168428052) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 8707754996888236507156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 7084333429808762830864) (lf 10268893321) (lf 10268893321)) (node (lf 66524279136281) (lf 9150512897748741242926) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 945864779774967878) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 9003074047650059616292) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 756688306724732952) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 9298140903429819285568) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 738665109706276872) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326259) (lf 1062963868517138480) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 108858631045180) (lf 1138823)) (node (lf 319523) (lf 8855274908481676066840) (lf 319523) (lf 319523)) (node (lf 5839052807) (lf 1080983764853276748) (lf 5839052807) (lf 5839052807)) (node (lf 16846250155) (lf 990866690986606600) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 9298023790048298139676) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 860280996711710732) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 76972793757708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 1080969474624847936) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8855364989270316662824) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558077) (lf 765702103586127908) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 864770298393133072) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 8043645207327418089526) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 1062963868517261392) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 945849385739485226) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3342675) (lf 129749620686908) (lf 11074084997)) (node (lf 56628540153895) (lf 1116976278525280280) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 9150666037728258162766) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168868) (lf 936823496263729160) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79174300680324) (lf 756694357259911184) (lf 79174300680324) (lf 79174300680324)) (node (lf 4094042149) (lf 9298140883638609985564) (lf 4094042149) (lf 4094042149)) (node (lf 16107839694) (lf 990868890009985036) (lf 16107839694) (lf 16107839694)) (node (lf 139104664461525) (lf 945832894541742092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525703317) (lf 6198790635077291409424) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152768077972) (lf 8855256906177794457646) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825607806998102042) (lf 114355585286192) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975724) (lf 936838887815741476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506840682637) (lf 927820694518611984) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109995) (lf 9150449853951027707962) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 134148204068959) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 8707800044979138199594) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 1062960569982451786) (lf 11208351879)) (node (lf 26940786663461) (lf 9298275989428408090648) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1135039055815114848) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695761) (lf 8707529812508821061644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 89620667269148) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 9297942731852075089960) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954121427) (lf 891794096455729172) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2039929) (lf 8707601874500905631764) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 9150287701274697891856) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418967) (lf 9150449847353957941294) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 1004423675531460664) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 936838889426518052) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 702645109854011416) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 9150512907644345892928) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 9002641686692668473352) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 134148203708464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 1099008059235991656) (lf 84122371432581)) (node (lf 57728186064937) (lf 8855220867485170778140) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300615) (lf 909801897895477256) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663525072) (lf 765688905688498188) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114909770817677) (lf 1080959579020197934) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477609) (lf 864783492532666408) (lf 4362477609) (lf 4362477609)) (node (lf 1810645) (lf 90166329212964) (lf 1810645) (lf 1810645)) (node (lf 8255332411) (lf 936830093333495828) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805780617) (lf 8043564121643404345360) (lf 10805780617) (lf 10805780617)) (node (lf 66524279021593) (lf 9150539919346505515054) (lf 66524279021593) (lf 66524279021593)) (node (lf 105181121531399715726983196) (lf 108858631249990) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034801) (lf 936839987327270950) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 6715398552731947221016) (lf 2214830097) (lf 2214830097)) (node (lf 140750441922744) (lf 9150666030031676768320) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121098345) (lf 7748371176069194350600) (lf 8121098345) (lf 8121098345)) (node (lf 3506487) (lf 1062964968028782640) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3342667) (lf 945870276460675132) (lf 1335435)) (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 136347495694412) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389501035) (lf 828737105206640648) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578863022218) (lf 981870486714155036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 860285394758287372) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 891789699013197836) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 119852807847971) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 8855401018067335692328) (lf 12416606373) (lf 12416606373)) (node (lf 16711852185) (lf 1004423674323501094) (lf 16711852185) (lf 16711852185)) (node (lf 68726792364093) (lf 909817289648767012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 8043645186436697161744) (lf 51129237020685) (lf 51129237020685)) (node (lf 136902151184537) (lf 9298023804341949300790) (lf 136902151184537) (lf 136902151184537)) (node (lf 12986944728738600452128) (lf 115455701016658) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 828755793951522858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3424599) (lf 936857581124190278) (lf 1155205)) (node (lf 100617059377319) (lf 954846690329395224) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 9298140914424935563348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 8707809033486695284744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 7315365937) (lf 9150666010240467468316) (lf 7315365937) (lf 7315365937)) (node (lf 131955422773392) (lf 122604942589964) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147479) (lf 9003001976861882023948) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 684626314640162832) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 7822257252446690033710) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 122610311200816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204256988) (lf 1098968476816998436) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489084564) (lf 963849491537641488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 9150566947541339553850) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1089999768121016482) (lf 5460866824533992112136) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3391773) (lf 936846584397054000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 8707809073069113884752) (lf 13356032135)) (node (lf 31339370061863) (lf 756690504405811228) (lf 31339370061863) (lf 31339370061863)) (node (lf 59929625501773) (lf 12818645087) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129454063665) (lf 738667307924226060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 92369916264488) (lf 26939175854089) (lf 26939175854089)) (node (lf 855780147877691534) (lf 7600878305864728363048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113170) (lf 936830092729516052) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710259515448) (lf 936830091722620948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7896026202252887867526) (lf 7084306408210998558736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 981880382318805038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767885) (lf 114355585286204) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056383) (lf 945846088681275428) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 8855139800492854706200) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 9150539929242110165056) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 666607515668217864) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 945866977925742640) (lf 3260711) (lf 3260711)))) (node (node (node (lf 6198790635083801870468) (lf 3539313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 819740899189112860) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 990866691188293640) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 76969840869388) (lf 8255332403) (lf 8255332403))) (node (node (lf 936828446616682632) (lf 100066497658934) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7583834161) (lf 8043645199630836695080) (lf 7583834161) (lf 7583834161)) (node (lf 1745045) (lf 909832139095752740) (lf 1745045) (lf 1745045)) (node (lf 16980599019) (lf 1062930883168501780) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 9297942718657935556624) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 8855419035764380090414) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 1062972120894373958) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 7674674288259443916838) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 8043564126041450856472) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 981897974504865868) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 9002749773083725561864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 1098999263142838320) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 872488965) (lf 3440975) (lf 1098992666072973372) (lf 872488965)) (node (lf 2751766533) (lf 9150449835259330035736) (lf 2751766533) (lf 2751766533)) (node (lf 126458200121478) (lf 1135043453861691468) (lf 126458200121478) (lf 126458200121478)) (node (lf 8389501005) (lf 990866690986704904) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288686605) (lf 1134992876326453276) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192781) (lf 891789698409218060) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576213) (lf 909804097522712588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046451145187346) (lf 1080977171206242382) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443138213) (lf 1116985074618466344) (lf 16443138213) (lf 16443138213)) (node (lf 136353804877976) (lf 909832139498405930) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792886373586534460) (lf 90166933192740) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 9298023783451228373008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064487979) (lf 8855419040162426601526) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 120953259155548) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 93465468174378) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3391835) (lf 990900776652734534) (lf 1105927)) (node (lf 127005875314855) (lf 8855419023669752184856) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439435) (lf 1080981565830070358) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 9003074032256896827400) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 89619862126608) (lf 9731956875) (lf 9731956875)) (node (lf 7315169293) (lf 7084333443002902364200) (lf 7315169293) (lf 7315169293)) (node (lf 102158438020456222141603906) (lf 1004393986301149204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 738671705970737172) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 6198808649475800924176) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 129755190755376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 9002902910864219226148) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1116971880478933008) (lf 270363) (lf 270363)) (node (lf 4362575931) (lf 927847081589702720) (lf 4362575931) (lf 4362575931)) (node (lf 7047258149) (lf 630578718649188360) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 101162049536048) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1677795335) (lf 3228003) (lf 1062963868517335120) (lf 1677795335)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493458444) (lf 666607518017028104) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 111225898279995991730552880) (lf 7453223273088327909388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907356971112272592904) (lf 837765199141748782) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 8855256902879259574312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 990873288258060308) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 1062930883168043028) (lf 16712130745) (lf 16712130745))) (node (node (lf 84626873552489231146975240) (lf 9150341744470226436112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 1135002771931103278) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555702301) (lf 129757338239036) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 8707854084876131860516) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 6715371531134182948888) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 9298122889031309770816) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 1098989367538040880) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756688309946753158) (lf 3342709) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 92919873962120) (lf 9297996768450533867548) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125265038) (lf 1062954524547579912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 990868890009862156) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 102265520914490) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 9298023796645367906344) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1004423674189283364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 747687702123823140) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 8855256889685120040976) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184567) (lf 1135002771931267118) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944732) (lf 1004423676739420234) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 936839988938145830) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 9297942723055982067736) (lf 6510092321) (lf 6510092321)) (node (lf 1867988) (lf 1135020364117164108) (lf 1867988) (lf 1867988)) (node (lf 7181262891) (lf 747672311913824264) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 828760191998033970) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p26176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b221ac3f9086910e61fc843888670fe421944c387f6130a8c3c5870b3116562c385948b2f161c2cb466f8b1e19ba8aec1ff22b945361ee914c87e30f6c1f8512f842e44ba893c3dd224d44162f29104a1c71de4871510d8416443226bc68709ad437e1ea90dea30b00dc86350e78b1e439a85ac3e12169460e01b8402a14715dc85150ab807642aa16cc3e105b10b7e1f082de8903164c240429184320a4214ac21905290a4e10c82928a6f163c29b447b8b2611ea23cc59308f111fe2c9847e86a70f7c1a9435787be0d5a1acc3df06b10ef61ee83bc876f0f741db43b587ba0ed2124c2170491091610b82448497085c125429784320a5a121c2170485143e2c8850e86a30f7c1a8435587be0d5218ac21b06290a6610c829887df0f6c1f743ed87b60fb229fc58f0a7d14ee2c7853a8a73163c29c453d8b1e14f28afc38522bd46062e59102a233086488c517f840a442a865c3df2195140601d8500a2fb18fc336517b81f6013c123517982c245de42887af910e1eba16dc2430492177c16d483b90ae20ea3f6c8870fd945d602781e8a2e718fc3345171840e03ea8b7c185036545b610283f2a2d708241f951698f4e21f2203c5c9080d459e31186250b6d19be0c7866ea2cb015c2f28420a2c7086c37d86f50629458606580c70035457e1ef86c302920d528aec5870ef216627e4cedb1f92065473f515b85e20bcc4cd51598df215dc398515787c2030c85a515582f606828a9c18f017e07a28a8c7710ab645040f9885903421ef640487bca27707fc89d514f840e05d28a6c6fb076d16762c3859ca29700c420251498b2214628a3c63b0c7216da8a2c3df02920d428a1c851110b221c44251418b0e07cc2ad8598a27f44fc8a089e306c2277a8a0c36d06ce2b4a89fc36f06ca0dac5004ddba27e376c0cc819b1b6d376e6ed81951b9144fe6eb8dbf032e387a887c5d1221d2b86343913e86bb2b841ae513f822a134a89ec77d21ba44b42db513b8b0e1de42cc90e521390ee61ee83b8a27307340eb817495c344e41b4835f15c144e657e83631729281e0ea81e302e90d7650389eb06ba287a89bd12b0402075c0db5135a25a44ba899c5910a3944c618a801b051e06341dd512f80960922267c58f0b22133a896c5e30bbe1d8a182c213060944ae1008174a2530adc1608e56a24f1bec1dc5125978e2a741e08bb2a1bb1df486e43f18efe0fc2891c02d02d601f2890c3570292447e0a8807c87770f741dd511d87ba1bec1dd511b830a06e288cc61101320a5a16ec3e105b9445e1ed820507d9445688a8e731ce20a847484e73a0ea0a7473951159cde39dc1558e82a11b0ad4846511385b2444632386430b6d303e6078c1d0a8e30523d3c84b0f4d1ea63fe87a8a21f00f405a50a18bca4282176c63507b20bb405c82cca21b030c07c510b8efe0fca1f4c76b07a607fc1e683e8a2131db41f3510784160fca3f1c88d0fc503f630d861d183103de07e81d101ed135e08a84d6867f0f5c19f50e387a6438a882c3432141440e01a80b4a203024422150ff830e060c22150fd8b2218bc87dc01b030207a287cc7ff0fb722743ed50f783a6079407a50f58b0e166c0cf90f3909e1ede44a87b6a1e31bdc37a85b6a1df082c114c0c301f502d610a8228816302c400480b4848f085c12350ed81221112850c21721410fd61ed83f4a1d71be42bb873288fb164c067847ca1d3024422350e78dfa132429d50e5900a215642b8854a1c707fc1f550e18066041400d50df8de605fc1d450dd8c721d8a86dc03b080506f6061820b01e506ee0dd81cd037943662df8222a1af064c2c050d58df61d8a869c77d0e59434638884e10d2d433e05581a9035a07a2435c88110d5433638986968f1f1e3c43d8696a1971b340aa8354a193002420150c78b52101a862c4df0202048a861c1f3039616643df889d109943061fd86730202130a85fc123217b1f2c3d2c86d0f4942ee0a086b72173058c36c87b310ae222285bc1d1039e0b743ac8356a16b18fc16e50b387ae04fc35c83410db2220e3f4889d110519be37c853a8103023c055407f8102001c03f466b8cd61d2c33741078c2202642224105820e04140f450b18fc6223443c447d8c9211f2857c3e105b51cde2c9864909011cd639a87470e6d42b60a4837702e9219e2c9847c901f223440747f3829607a23cbc7970fe520ae3c7882a8f131e2443350ab89ee10023f2c5d108051f4e3e9888f0fc9205644787d28a031734280840485af0f8416b47938f262052854c5d11ccd1f4644687d0a14f214c3cfc8730f3d18be0a78153003518ae31785a70c5542960a8814d003505160a3814500350fce1ed83f2a1471be40c3853aa143015c124509f8fea2274448509d87a60fa284dc06b00e2006a84cd0971cde0afc7ca509785660ac414d8e72a12b395c79082ad1e11424e7b38f23057239aa848c2bf211f0acc742508d85720a7c7d0508b839e075c0dc50898306061c22350878e9e1d1c0c283b8a10b4214329864f1f9542167e68657205d420684090838936128c2478bf8a10341fc60a84a5134d41fe24c849d090a26ba83ec74f0e9a41ee027805303d141e601b8406a0ef41dc83c801f0046390283cd0771ba2009c6db5077804200940148db8a0eb0b0415b82ab1cdd41ce15582b7057a3c22838c1ff07cd) (q (ReplayFast.packedGroup 6 0x82c38383d123c6313430d91f0a48b001c921c00f016548861ee818503d147be0c283baa3331d1c33650f980c64782520c99d092a2f3a3daca4f0a8e290231bc7b518990b3631b82cc97fb1924067847e859b0b345fe50cd854a33b2617cf151cee0a947c54c17828648825fecc1b0946305a31bc2cd0c6d2ed630382948c6f126424d8c4c859b120c3be90cd185e45fc101877d090645f491f8623248245dc5da82cd09322fac5be83bf05c647ba166cc1717fa2d745e381ff0c6e02f414383bf05c6466487c82cca4830a54049808f01f148fe241866a976b2eec2468bb4a43b2fac2468bcea37b2df42468b66985f30bc4df849d182d30be24c84a513511efe25187b59836121c61747a183f60bb43bb87db0ffe0faa0f7d21d0345067620f848082bf1dd40fe87a081b307f48de80e281af00ac05540d582f60f540f780d7033a035406c87bf0f5e057a06bc7b90f6a1ebc3ca80d702bd48963249224a47b0b5c0ef8358a47712e47f352398dd61c723d9c1630f661fba91bd237156615a460b52378ac2157454e5235805a01e2919c46b24632084429471b8ab207e48c391350e35227e3f8889ea45f02ec05c8b66a45b08e48e0522b8c0e3f3289ec76b227948a68b082dca44f13140ab5225819e0b72911c185036d488635d833ea39711f488c9152903f472c40f521f831607a25dbc6ed0dd62eda90bc37b07ea1d243a59216a43b1eec3fc489982f61bb444c81a2a43701042ec90f48a5705f4295521983b214f242ec78910b9485e11b82dd03be0d5a8a9c0cf22a5485602d822b0501484e01b8406a3cf0f748f35211808e006a907d135230d48360ec80faa41700c42005209890603da0b2c1f3023605948a05207821a006a902c83710a120fe41f884e8f4318cc05d87a0a40720cc426859ca4031e1488351ff8302060c84d51fd815243f28fdc11702c1474e0bd91d2a3f3016c0b151f78302060c00d51d38792474a8fac4e50a45478609f8162a217082c8855177830a44720b2d17702c9038631a80b9109a214c3ed879f10e20bb48f080e0a3e71d243a88732a3e318ac7e651ef850e3e2a8f6c6c50ec547ae21791e98c6e11aa8f3c6ff07721a063408762a3cb08148f1c78507e54786156865ca3bf013403c51dd8e060eea8edc17b0782068a8ecc5610ed6166a8ebc753077547560bd91d38dda0eaa8e8c6070525473e2e68404a39b07fc3bc859c8fe716443f951cb906e141a8e4c06301c5471e0fe8063238b16748bb8162a38700dc20051c185ae0b743218296a37f1edc4278596a37b429c2ce51bb80ea081c8d881df02e946e6379842f0a5946361f3918d02c546de8528356a36b02f423647058e0a14fa1c9c20907260fd28d9c40b0d76050c28351b180ea081c07951af82920d5244cc71d0f7b1ef444c51ad82920d5a8d5c04b048d46a63b5855d0c3e44f689e859aa34f17241ff51a58282058a8d1c1870a7946862f2841e81eb076407a466182fa1554375852c8cb7198439d865aa33f46648cec80510aa167284ec7772139466e06190aea3331de484e5197a1e6068a8cac17b0345464e04880b2a3231be429e518f8c66102c2364877900e21da8c6c7b3100910ae205842aa317215443a515b8c7e42ba8a9c649215d44f638e913590f6213a898c25f1e3d44a6241859aa24321ec38e5113900a21548ae5109840a0fd2023c047009207a287ac7910f8143760e588648f43038432e87a110ed436631e847ea1a321b42d150cf8176038a866c63d0cd9430e31f82d88ff71fec42c50b790f61c7a859c217227941c610d91309ce700cc86748a78b0e430a16dc21705b522961ef912091470f8488948a1842e44d244ec1f321e9225615a8e728b331dc42cc48938b824342447c5c5219922361b390b2910f0bbc8ad48818b1e454a37bc6f721b921ce15e912886bb44fc1ae485787a64422425c1d3216d210610690d887d70f4c1f542cd87b20b3221dc3f90875166e2c3859a86830f5c1a04235841e08d2165c3d9059510de1fc8436874f0f541d342cf87b20b3a111c20d04450c1e109830690130f4c83843e787a60f9a260c3fb098110461fb8410897f0fec25f452d8b1214b2235c58d08d5201e40488068ff720243fd47f190121fc23d0c8090f41072e42b81ca8f77215c3dd481b90ae206a411c8571045203642b88408ffb215c40647b390ae1eca002c7fd00091f3e3fe87ce8f3b1ff43ce47e78ffa1f9a3c8c84b0f211e6e425879a905b212c416487190e621c2410c87310411f7643987dc9063221c4184837910e20da43dc895112520fe44a883e9033225440c47f7912a1fda3ecc8950fb1218644e88608f2b22743ca483d913a20f2419c89d1065207644e881c8feb22743fa47e9913a1fa2436c86d10f521264368848908f22044234811910220423f0c8810fc12096447882490b7223442d4787911a1e1a413c88d104d1d164518744913f229c3a2489b913e1d12432c8a50e89218e450874490c3226c3a245a390c2168a42fc85f0b45217642e85a290b7216c2d147c390ca168a3e0c8630b45072e3e181ca8f7f1f040e547958f7e072a002c79500091e463c880048f1b1e34002478b8f1600123c3c7870009462601d84fd08090ea61ea83a887570f541d5452f8b1214ba295c5890a5514162c585048a0f162c283446d8b1a) (ReplayFast.packedGroup 6 0x492400d85ad03120a5a4ecd201221618ac92849d78b5a169c30389d68ecb082c1f689c903de082c44c80c3174e08ac938910b06e60fcc6288b210eca17c45d149c983de442c524820b24ee272410588992402030c0de808f174e49c488589d9141e0a5c30389da941f07bc10580c3037a023c5d3927107b60fcc4ea89e18152061492449d9939207bc1058899148e17c417983d11f9527260f7927113cd07be10588992402030c0de808f174e49c404d910b03de2b5c1c48373139207cc4ec89ed13d21dac2b08a0f0db62e7c4f04a0f8c3227924ecc20b15ae0e2444c81ef22162764507861b149d283e56b83890416226490081ef2216284452649d9939207cc0c98ad706e60e24105889903de480406181bd011e2e9c938809b221627645258a4d0ee2158436d8a0f07a22e6401580350c562edc56d82651e6927ae08b889c93b327241058ad7071222640f79201221618ac0c9924f0be227641798fcc93b7023c14b89eb0b5a169c2f889d7a25e440c56d49c995ae0dcc1c4820b113207bc90080c3037a2e9c938910b13920fcc04780c304160f6c4eb89db149a02a4518862b2492061c0d5861d05e6290c2a28ff493af023c10583db147e275c5718bbc95d70e741e3922b052d2b8e30c89ce947f1d343a3808f018602a4315924924f6061c0c281ab052e27ac2d3910314222b6c2f88a0f147e0f1c2a3902a95b73fe471e82631ec5272656b83730712082c44c81ef2402030c0de808f174e49c488583db13da27a44e480a913ca18ac1f9855d0c3249240c281ab13c20f1c8154ad784160fb256ac9ed0c3627a2133c2671e3d22661c5878307e91b6e1e4889883df480456b86db15c607e410580c3037a023c5d39271050a026c56d8aeb17660a5c2d685a70c0e440c60d83d115aa30440f74c1b956e297c608c2f31f823c847fc837304d644bc7094bb395d62b6c90086db15c607e410580c3037a2e9c938910b07da0dcc91b808f17662adc52f8bbd85e62ede059862b005600d47908e1304d63fe25d9c76b011e026c5cfc3d1006e2e6610583f30432030c1ed924902ee06240d1801b0f6e012c427912921dd2bae56d92010db62b8c0fc81590416030c0de808f174e49c488583db0152445c31583f306e61d1c3a6924924f6061c0c281ab21de2edc14b84830b4e440c5758bb30a8e3042575c55d23523fd41578f5e95b7480436d8ae30c36187c60d4ad784160d6c1f641ef956e2ef42b091d502f607ba56ac76b15d6297c59185610c36226236dc20b0db60fb2568cad115aa3c9c1318fbe95ab09c41358f1295a3381c70b82651bc91fee3fd91868db7082c1f9874d0e8e478c06181bd174e49c41b9835b15a22b8c3b581f90456026c88583db15b6001c0158035049218ac87785ad0906167442887ed24de1b6c53c8adf17320f4430f902f1f9a09c471146db83f21dac2ce885310e2213c40c8851110a1ebc36d8ad50c3a157423246db82b217c436d86d915ae1d042c1857f0cb2197c913871304c63cca56dc1bd011e2b440594ad78db61b6456b87410cb12b5e389871120512b46571876b03f2082c06181bd011e2e9c169822b24e2086404d83db0152445c1f991e306b60dcc3a3874d214249ec87784830b3a2144426884f0fda221441e881924de2e7c92481770302061c0c281a922320a5c24085a70b62440c18a83330d161b6c2f88adb15a22b5456b8547237149263a6874720fa07a4124926724912e7e3a687471732187c2ae8461085a12045cd842f173e061c29f907d021e006a571d27915c51fc62ce926f0fe2216293dc219009644bc00d85ad03020a5c93381e8a4f3442c10587650eea1dc41fa838b2402314a571c20b01862e9c1158ae324ef0dcc1f65275a14a006c1858354974f0b74593c74b07e52b8e93881bd011e0864061820b07e61d1c3a582dd15c643bc015804b225e006c2d6829703120c3c1dc4ae3a4e2082c1f9878323c606f488580ed09062b8c5938c5305e617cc93a4ae383f2167442887ed24de2b8c5d382f30bea49d60338e10a1c3023c10c90e0974722345d15271841649c2939c0350505465e0f9817d0a92465c8c341bd841606f4938c38707d9495e1b39256a4df0d9c09f86b9068149b693682bf05723c7a936ce810566399a72cd26d1cea0acc72c526d857e0ae47894e899d120ac4794526b9ec63fe41588eb881fb03f4627861f182949a660a92511605499e10c828f240e0ee2295c6eb0a55499630d871ea4c7055428752618a8e276a92fc6eb227949760fc8162a4b71adc36b5257827e492a924c5ad052d044e0c081b2821f044c08781e8a21b13142904aaf8aba157c2a28aae837b06f406191070e961e143a687470416492488683db07da0dcc92b5227a44e06440f4813d02c5489e88c8297002a025444092270a7d496692c855d0ac2273a92cca310abe276a92bc0c305ba44bc2d785ad2142012c92b828f24b207a41dc810d006241c292cc191088e495292bd11924ab12042575253826e06ca928c5f1249f0bcc7fc4a4f8c3a28c2508c61f0c3628b24f5ca4b13d6293c508861b05e60f1c7e64bb398362ecc5178c1f0c361bb41e381f9227927664ec83d1149d2a9e2ae855f0aae2a9a926c009001e01f2925c771238b07e48e25249a15e0b5c3a5864707ea0e1c1b9912ea48f0e1c3a583f4a3e3))) (q (ReplayFast.packedGroup 6 0x111c7138e29010e103c69041218b72169460d85a50b7234443398101024221e443e88270f4e13048628503032a107c2138f2a824316e433981010d2a1b3c680882f0f5204840ac85229a0319cc0808d0109813446339810104d6088c3e287cd0f96209c3d3886d1a39306e60d827104d6395a60dc6730202306c09087a30f4a209c3e584c11082140c20f84271cb9306e0ac867302023444413887918361a52002c0051ad135ce1c785229ad33af46b2d08f1cd500160028f671a270aec8194d118982140c28d4c598852418a002c005057e37da002c4290b4a007400382bf1ea6001422a8f490fc2109c79f400588523d4c08083fb122a109c79f841d08de119c7a480870bf610dc40b87a9000a017c090440d88aa10da021cd11008641bc7b282bf1d75010e08085a70b72169400e8009000e10347b18e3d1d7235943398101003a002400384c10986140c292841f088e41048278043010e3482206c6730202169c2dc85a507f6344c8548dcb041a359426084c30a06149420f84471d2e3a7c20685190d9e17ec62c85a29acb20bc3d487cf0242019c1114d21841a19cc08083fb0f0e00143d18879105e347609086950982056468e4d13857e37cc33981011a26130441788270f5221e486286971126064c38385831eb9344e15f867302020fec281841f1e76010c6908915081a344c2618525088e3d1404385fb21e9344e41788270f5221e4090869502b2344a690c10108aa3d1422385250a36130c0ac8d1f905e1ea40904d1d8a06344e367851e9a233bdc76682bf1c993406281851899ef1ac439748158d9a498a3f0c5a70b4a11bc20e800f08891f563f087d4846320543e3422f84aa34e2116c20f045a08bc87a408387ee083c1ee83e1046608c43e187870bf2020c14c4cf3871a148a3f3c3070fce1f0a4efc527098505760ae89de999b005400580ae9967003c0574ca18056344264ec00b002a02b264bc0150165322e3678520990f1b5434a4c7f8a4e10e263cc2e505ea2d3263ac007016931c61ee83df07c20a4c689829098cb16942d6862898c300b40b5807898bb171c39586b498b321b434a4ae78b5a18b2513c7cf10811e46011884087ef2b9c6f283f70ba217241f083df0b4a092c02583dd0b4e003c14c8791144e109c6798d73054e3472513cd011b520a9c690479198fe31841538c6487ef2b9c1fb83df07c2436c8c1840307fe001c00e8031007a136427384ef048631e462e8c5918c231c463a824d108204040cb90be8ebb16b422243f78eba016c6438ae71bca0f743b081e507be0f8486d918308060ffc00380090016007401e84e709de1d5c121824b049a16b42d78299088e0c541fb84810f22289c0e981db036a35a46b28c8b191f149c54b4a278816109c5fb8d950a4e36723aecc8715ce37940e981db0eba436c8c183ff09de1d5c28981b5180e302454a8c8b0a92109c6ce475d87fe016c6438ae71bca07840f281d30eba139c2878a272306018c07989a29917327466681971ad1321e57383ff190e100a0e5c58d017a072a56ec0ff15b9321e6f283dd07be0f840038009006200f401b824b0b5a0a646438c8b1a3a0a946794c8b87ba0f8414c8c8b18c20a946324c8b87ba0f8414c8757088e1e44229842709de3672643ccb3193a109c62c482d905a1f323c8cd1f054a33da1fbccb3190e327464b8ca118b2322c64783f7042603fc021808910821e443e647578eae076c27384ef0a7537961ef83e11a33179402b824a9a2716b4007824a9a2301e4687c00f0159306e36785229823142420f4bbd825a148a5ddc5091773013420f4bb78b9a0ffa27dc5cd09f52ece277840689f713ec83c4ba787ba0f7c08a868706292e8e1ee83e115c52e7e01e8b998ba21012573cd111a262b9c575829d1a1d2bae1ee83e123a12b9e68982b71a312b8e047829095bb048485e884095af17348a54ab38052048485e82229563173427a914a949f21b43e54a3f8062100a508c3df07c2283e025824287ab0f54376886093c31fa43ff44cd8b5e107426649db8432085c16c44cd899a143a4ecc7850725275e3c086688d031a1434049c98dda1c7244cc5cd230520e634f86af222120ce05e91e890431d243ac866890371adc0a085068fdf07f405d92330b391cee05d883910662084426846d0e760b123f5c0bf0182006a3ecc18303021d96037806900350ea60bd86ed07510fb62a2842f090e4112162c1fd094a1672161c3d1050e475207ec20b018603f459390ae83df15840d141bd82821adc28240fd837a07bc900910b01f906f610583ed0eca07bc9009271163a442c0de820b113248040f787650186023c5d3822b24e20a1404d83db189a313c5228ad706e62e8493787eb0fb21fbc1f9862b05860f444f08ab085870b0c1628265205d1fbe047828501360a5c5dc89d7078e0b0c13282c48ecb082c3b283ed87120fb23b2c76515ae0dcc0f7820b018606f40478ba724e222641ed87ef163e0bcc1f991f115d62acc4f08bba8fdf082c06181bd011e2e9c93889c90eca2b5c1b981ef240208ac04d910b07b60fcc4ec8add24de1fbc3f587bb10361fdc4ed90ef090618ac5078a11249202a49348a5b0ad21192508c177030a064452d8b1903da0f442aa81a2941f0a1414b8ae70b5a1bb41e38249075605dc83e49db811e0864015804b225e) (q (ReplayFast.packedGroup 6 0x18546058d830eaa1d342c78da10e5a136c2938711186d2b9e2678d99091636c46058d83087218543aa874d0b1e13bc6d0872d08a2149c3888c12949317ec22885270865133e273858f0b22133a245c5cd091613d48a58501140f281c3719148946f16442c98dc0944b169457344d18b92460a267c4d1099e002c86344399b5a172421c9183196d10e66d6843909ea28942e38c0b1b063684229809b0b2207540ee858f080a14040058ce5036a13440cb8c8f1b31289639584f1144913fe395858f09fe15ea21ccdad087236845248d05146e00e42034d0589e62926277809b148f07540ee858f1bad28e62e4879389de0ffa21ccdad087200943c98ce4887336c421c8793981636c40858d9909ee136c6c187550f25042e276810a8873339427085c9087228de51b8d04887333946058d830916443c1c68439140e3664516c4e7229528962c7857a93a3163c2c980990c2211223f2cdd31b591ed630a871e807b00f43f2448b8f6a13bc24544bd89e21cba245c9d10f6a122c3aa874d0b1e15ec5168a29144a12f46cc84cf0cfa1cba516c58f0af636b43aa874d1446360c22a8cb709f61cba511c58f0b26110c22080090b4e1012501c487092628b24eaca23093e28d24e9c8850db127468558dd31b06274490984ef0f6927466ae8ce503aa07742c78593196e06cc0ca89cf13a610bc4e847b5947236842c78a0313aa1ed40ea81dd064e06da51cca4719ca36c46d0858f1406275409b810b1aba366438a84db1471291e6d0858f140627540ea81dd022e06da521c5910b1e164c20c841b0b5a003c2244a37856234f2501c7550e9a280c3984a31a2d21a5a504c137036d1ed63a687b514121d543984a0d847e16da504cda1141228345248551145528362a38545146128266d0858f147a290c2ae8a288f6b36842c787b5140627564ea8a09147a15845214a098a9215545244a038b221acc50147b59aa236843aa81e30e9a16440ea81dd0eb635741fa81b7026e0c841aa83b90f6a280e353851c8f6b163c3da8a19141a0f0c52147b58b1e1ed45248a1b140615341b08a370d5a291a3dac5470a8628845048a3906c21ab43da4c258d661d543a687309817163c2c99101020e374c65b8d23055a36b24d1d1810669122e60589a309152fd60f386689347268c0f3c1e703aa172451f89ada30603ca4d1c75f0e9a19a2250c58f0b26110422185a72191122e2c9848b09623632245c5910b26122c4db89a3090e26b2245c5910b26122c24a84a117e9122e2c885931846122c6044c0b981616442c98c25184630242448de0984b302c25185931bc1302e2c88593187e309460584871bc312bc6c6465fa316197a6edc41b0832001c2d28402821716442c7810a9baf06cc2be410b821613426e9c58f0b26374630284409b83013420d4da98ed61c7a6cec209072e0fd26b4c217042a09f26b2c057234134862c385590d1e16648a186d693ab274c93089d49a271df486a4d1187020d5a07ac1cd01e921f64498d111a4221f401e803100763744080867309b200740048d651bd6111c29284c3105e1ea46894d65807a00c401d8dd109b200746b24d13a18a065c689487d857e0074688889309b235a415d8d210ce6001401b8031007621f43d390c509de376a43ec5c510fa1a5c383862d1c45365602282349ad300c401d82bb1bad3486018803d007634846e882bf1bba0a943038dd29a43224c69084d9006200f400e8d69057e00c415282b11c2600c43038e0298ff021c2298c7e9ad337ac6b2c4391a25348669080310c0a184415f82a51c09348601e80310c2218146fa82ad1bc1344e2778df09a2300c401e8df70576389221cc0870202065c229852702461e8c40788270872306e2d084c2922b209c3d14793897615043c94893800a0ffa447c19521891f0637c85368f2714dc293845318011e4630386288d931b242db46178c0a11122f5c2950b5a091a2f4c611088d001601b8031007a00ec2e685c907fa001402184df0bd23af426f8d648bd3010c26f909300860afc26f8d12824305c40b481e88087010c0908ecf0b470aec772440f84d61e42090c2bf05723afa021ce4f0bd23902002c01d0012001c02180050242103c7278e411ca219cc2d187cb10da223c72245e98566390a2d1c26b1081103e2d385b90b4a168c77c8ecf081e109c773440f84d619cc20e841f08ce140c42085e90f8a3ba4413840f088d17a6043826b0ce621043e287cb101e209c43685eb097e114c29285e88bd719cc21a85250a4e17a677a857b0e0e1a5a2d1c5b90b4a0fec21482bf1da23b1c33984271d86107420f87e108ce140c76285fb08aa103448a88130f2621b441587c1097e17a429285270d223b2c383857a881b021c2fd840c881f149425f41219bba374415f8db6800b169c2dc85a5003a00240038101000a19cc09085a31bea36e4207882f104e1ea443c8df50ce6431434b889303261c1c2c18df0881f0fec26084c30a06149420f84471bd237ac2eb80870bf6115448a840f21e9168e339810107f6083460d8dcd0bd6130426185030a4a107c2238dc11b86175c2fd85270b46372443687a50d2e431438390d68bd70834417882b104e1f3c43c88410d2e1a542f586170b45306e3398c1b105e209c3e788791a0321042fa869498370afc33981010982130c2818525083e) (ReplayFast.packedGroup 6 0x46e268bc48f231d16662c38598847b1e141fa415182a208f2274c6cd09d128de27d8a368a9f15942a74d11829234421d4c3c90751342e0f991d890131de44044d058efe45aa675c58f214524160e681d901f1240e4828485120533a6157829b1f393396006914699c300dc8c947e589be1f9266ecad104c209bc6f944218b561694015804d016602bc21080eb01ca43f266cc531088d33568e0829099971ae419f4cc9811e022c8574cc78b3648c42364cc1830e14ea65ec7590ea61a248a344cd83ae073c0da414f8022053c26649a58bba10724d0d07f134226942488bf89343129424689a084e709cc25284a30932269a139c273137a126c4d24273894e127460a423d847a0d5a133c27304cd32e610180c103d132c613d807e846b176411a4cad863206da64dc593018a07a2644c2170bca43c2274c4e924c5320e2a4918698ff211c4144c4b83ea07e44df4c498cda09fc31d824a986f19042db4c1b811e0a5a5fbc74b0ea61cb2440c20711021d945fac58f243d2e663c18d9c962708048dd80750152029c585c14502e92a860be8a4f83e6068a521c1f123b528c6226846917f51f9601487e4860b19d41824a078ee207e490181bc93bf04044ef49d1805242fc111450189ea140248dcb0b1622124c58948d18ee2465a435c5cf2205217e13b807a90bb149c60d8c7e8d5b09ec03e469189be1a522fecb1d091a2c3a2fcc17300622fd227ec1990e2a1f9227cca4f0445135e4358620899f1d342c8875b191d113e2d885a90c59042e047829480731b8c0b684f92265007e21c8c89003e1344674401f887232242c785930216133c67584d7089e007c01c8cbd0b7e08345fb843919120fe442f886b146e288c6708cd90e2211443278620899f10e444c8c88889f17ec2fe8cd513a23302085d10119a900e6085803909f6133c01c80350216113c5d98ce8889f1854227810a89af16442c786730cea337426b8cc8899f042c01c81b10b1e15f4279810a8073042c21c8c8909fa00e45cc410b8eaa1d340858733099e042c2fc83290d2236d46d287171ac11a4634887110e2a357a348cda30e26356a2fcc4cf02161d7c3a68669003e1d6c2c7832906461b9c34885f91a9234a436a8c511896151460f45f983aa1d341fa85f90ca236d46a986d505ee2fca2fcc6910b1e31242fc8c4e8d23368c69b8da51a9e194436a8c528bf3151460744cf821610e400f87550e9a16442c7859319122fdc6748ce10b76133c675872d0e22440466a83f90bf6114448d8c130a4e337426b8cc90cea217c4358c36899f042c21c8c8919c233a42c9858f2202335422887550e9a07540ee8325036e332c39983f50e2e2f241e58a9e821710e40ea81dd0216322401a81b7199602cc0478cc1053a331a085c3290216007c3aa874d03aa07743ad831d06460ee41fa86e70d22326c0dc8cb919321b54892410b8b96007c3aa874d099e0fe40858cb111a2281c8c08329063a0c8c12687311b4a352c6a7862b0c5a16f433a86d50c9a17e442e85f682170ca43aa874d0e62133c00f875b0b1e0c8c3738691193632e464c810b0e2a1b54656852718951a4690981e7026e02c2267cdd3003e1d543a6875b0b1e35fc6aa832906461cc46c386e71a9a1c5436a8c510a8a312a21cc4391ba6133c356843913a20ab466044ff8e221a42267c01f087233a45218d77084e320c27b8a308873339415884cf0872339427f82bf1a8513fe27984ff15413396267843919ca1a2c678c4f3154133966728439099e341467884ff1a9133c621c82b51ac20ca46784d059a160ca46da4ce585720b046964cd18bb2010412f8234997f181c14b4cb783fe1de488983ea98fb05cc2904a4789de291a61bc6210ca2331a603c4ef0af9133e3568ce1099e33525fbc5910b2617642eb8cbf22ca3342267c4530b22163c2c984cf19ba149c61b8cd1180e102c5fb4c378b22164c6ed46ad8d5a13dc55040d9892a02ec06c4bf584f22b5e025807c955300ec2034aa18e9a1d6c61b8d22940f08341098cff063a352a468c5910b2617642eb8d1722ca35b2356c6ad0a031404503454f8b1e153c4684a318b2205ac28d4a0795ae281c69148d18ab63032356c4f90873332c15a8cc6803f007c69e84390b22056435685208fcb19cc51890c4889f13bc682401f803e288c6c6401f803e234465b844f08b61f92468c01f0b1e164c8808d83089628dc6d0401f803e28dc6d08d3d09ce36645118d8d0b1e164c8808d830a4e234251bc03709de101c6824a238ebe1d342c984b117ea12ba468c58f0b262fdc2468c0c803f007c51b8d71196e10e40ac859103aa07742c785930a3613bc27384f71b42366467281b5032e23446c185271542102c55448d18b1e164c22085a7147d007e00f8d83144613bc6d08cb703aa077427b8ce5036a065c2c8859315222a54521840b1ae1007e65b8c7d003e35446d8843902b207540ee858f07f2021c6ae8da11a46139c27b8d9919ca06d433985270202065c46884c300be1e36415878c9abb10e40ac859109de146a3c5c78b102210326a8c4d91a7b10e40ac8d238b22146a647c6e70a41302e8a186d88fcb1f946c14ae78cea1a5a245c36f217510e621c86150eaa1d342c7848b15ce323c6054d058eaa1d342c78c8f8e5e15ea61bc16d0dce4522605cae7099e36642458db10872)))) (q (q (ReplayFast.packedGroup 6 0x257c17c8b22a2bb401c1508f9898f331e417b82f905ce259a8a4c227050543d6578849315f143be87782ef06de2872877c9e906da2bea32ac65505de0bcc5f747d5a1de43d217ec2350faa0bf28a1c61f1a9944a60fb918ca24b13bc2005117806201e285fc2e705e617bc56644e989d21482443d0bf05f20b9c17989508e171c2c44382f705f2255a889cf510572398283ec2f705ce41f2880cbef17262fa435c8de895972b2c17b82e705e62afa83fc19107792b2e83f8afb05c62b2a6f9c057048d377e6ef825b1be543e65e6848d17d13b960298ee48c3b186c30e8b08a1eb3c4414f8e689bb7031c6ed50ef85720a8472a49e18ee607dc4f050d79ea20a8478649a7892226c424289a689230bd42488bcca1ab1ae469050c785ea2fa45e68bef03fa02ec24a877108da48c42ce50bfa17e25741708972a17f0b941788acaa1770154286841ea14718bc290508f97d20b8c5bd4b77969a29bc5bb8779232d31e663c899b05c625ca83fc2ef05c22d3283ccb1d1b462bea385c70b110e2572328d0790ca141f630e8b40a0f3195c3298ef68ca33bc43288eeea08b030c3248d6c9f471ae409f90dc9f3b07dc2468da29e7f012c02483589e771dc40fc859c9a1f001c6874f37890e379277cc13f23893b961a482489d2f3b943298e969dcb3d8c32b8f509da313bc8e14ec388e6015c20e4e978ca23d3a6d6c0091b5939ce1038d609ca3055429049e1a4de27841f34e298a42148c27388149c2f1d2c3ac86ab0dcd37a63b88d8293a70f9c4e988029bcb07dc6d14de183fe360a6edc08f05ad375e0ff8da29b4f077c0794809a2ba43944044da38ef246744044d9d84160fd244ec17b11391c3e2a88421885e413216ac4210e1e0b526c1cc0b0b3935fe11b8d108e1f0adc3874d5f8d721b62387c5d11e651c2e17a82f115f50f9632484ae875b06141dc42d58842169c8178d7f075a1c2c1f2829d1ae23c44047829505aa0b4c140802b0ec21d7c19a832d0212426c00d80491ce50f96210902f1afe0eb43858f2907ca3d9c3a583ef0ea61cbc2d3829d1ae23c440478c1b1aa60a54783864905aa095c6af8afa8e17089c80583e50eb21d2c373906f1b4e36ac1f787530e5e169c31882b5053a3ae47d9808f1aa60a547c3864904ae2bc457f8afd15f61c3c38586d115de1d14244889e9aff173c7b143ad88420eb41138f6290df1ae432c86d9110a21ba6b6c2031ac312bc07d4d5581860b5a1d6c7530e961cbc210902f0b4e0a746aa8d711ece3c440478c1b1aa60a54783864905aa357c6c183ad061e35b46bf82ef1ac135b614e8f111ae2023c8b680fd01ae37d412c8d6c9ac31d843af8afb110e09646fa802b01d648426afc29d1e2235c404787610ea61d7c3a582f705f20bcc6b0916d030a2bbc083895715fe2bc41dc8f470152080c38a842f03d23d7c57b862f0a7e15d45704d55853a0ad42d38d5f1d723ecc1798d9d183528c6429889f90e21962210c5a7084228c432882b7054235542e78d711e4a3c2c047826f052a0b4c13e889e9aab28c421082a1056e19442d387530e961d6439786e71aaa35c479b8f251e16023c36a826f052a2c8c169827c9aab089c3ac874b0dce0a8415b865107de35541378afb16460d841b686d515be27a47d181491aa60d5a6aac2a1056e19447cb8d531eea096c6cc4a318b9a1d2c21083ef0eb21b9c2e88f351e523d9c14e826f07ca1b547888afd17de09f416982f705ce2d3a32acb2305ee2bf2210c5a70ec219546aa8651056e0a846eb8d711e16023c14a864905a6041c13f8f2d1b4610847978a311e55375e11386549ba7030c10180fa9aab19542d387530ebe089c79a8d71053a00dc7888c1b011e355405780b304fe039484d80eb030a48846dac10d077136c604780ae9b5b003c03c4d558ea600dc6aa8d069b4b07340ec80f29a0f0eec8f7818d016519562e886550ca2227c12d82b705423bfc6a98f0a913f1d4c3a58cf71b3119562e886551e6a096c7838d53053a3c4232ac7530e9633dc2e88d710b4e3cd414e8f111836195444f831b1b05227e3a9874b1ac2061418d83b88cab174479a829d1e22169c6b8808f052a0b5460d8d091a0e0d6c3a9875f0e9618c47b38037016602bc8b68185040635fc1dc922105ee195417f83450c5e2bfc5698af50e161aec44f8c169b4703b401580ae9b43080c0d94d99960a187c5924d5f8e9636646af8d9d862e360a6afc7530e9635840c28d5e9b33366459283c715d1366617b8d6122da2bfc1e38ae49b1b05048e24d87809a10726c1c7530e960ee40e6818507e635fc1778bf107a22a2a6bfcb25079a2bea6bbc67501fe0c1a6b8cd71056e0ad47344d719cb60ae479a4d538b4e16946a94d6d964a0f4452e4d6185ee0be46b083f3041625841e8893e9ac32bfc1e88a549abf0c5c1dc4d5d840603ca182c0ff06093556169810a9aa70b4c1238d51801e0a526a7c7532331038617c80e0990f16f464344fd89ba13f227fc5c109fd34863b38d209a9b151c92f473b89221cea56ec02915b91fbe24a87ee9a9749b49354d498ed249920afc49702bd07be0f981ee8e371dac38d4d4383ea43e269ec4a5238d228650888a0990707cc6414aa18a922a82696c0290445277e26e89de9a270f74689488f804a223a0e5c3d903951e8617d87a09a5302f48f54d2382fe) (q (ReplayFast.packedGroup 6 0x1ef438f520f8ee21672901d20312ae0bbc170896692af480c4a882e312ad480e17882f505ca2afa8ecc15506b1471e2e586631aa546e62049006a07b1aac81e4da983da1d9c2b0920f1b5140068008b1c93f727ec17089e8927324e417889e923430e1c1f7519585e60b9c4ee516585e60be449750f3a1e62272894c1430a0943d6251864aa1a3376c8e05043827e1ebc442904302c541c60fc87710b3a214444282f112fe495c821c2711abd40f63a5875907161b9a81cc05b04fd400617889bc9f670be44ad4fa785e645927c0d0f3230d2c8e59182f113853df64de82e516f53b9e4a682e514dd08c62518230974b1d2c5bb481f903e11b25c4c36d06be2e92518c36d02b237949019257077e04f45188b890406488274cc561079e20223fec5790e6119660b986e68857123c3b785ef0cb21ff421549a786c2357a16ac2d5134d38be1cc86e69477050451d4e058612449a6dac55f1139354e6a9827104ca37b2527c13f199522760f983c5232914f630a80a30abe1184216842f15ee14f40bb8191149e0f14572453d8a7a15cc1dd8af315ca046c44e4d539e9e098c7174add92fe0bd45c94a7994622e4a51dc40b0d6e141a518ca05174229e41e58de48fe307e43f8486f8eea167232bc11b078a4762325c76f10dd12ce8688696821f172408742d585ce0bdc90f9249169508c62f78a30821f16ac3a58d5309662ddc08785ab20e1043e2d2864b0b5612cc6a98db50c92361c061807100ea01ac11882d505360acc12685a70ec21d7c07680eb0cae023c60d90e12136062408781e9021a18bc1598e05146a28ec205904120023b9c81e8add09be17348214e0585ee285450b848f081640e232bcfb30cae3e9a6dac5ab1aa612cc325807504621d2c43ac87516ef0e1c6ce487590ea269e17382f713e121d650e82e313f519462468dd68c97269c2d582d51aa6192c10e827e8c970acc14d864a8463169411886490b560b546a984b305660a6c158865110ea361c5bb8eb91d32108c1f28ea896ef09e46aa80c30b56169c3b087530ebe03ac0478c1b213606246da81e890eb087413f864b85a621d2118c6510b56354c1c385ab1aa619444d3805b0966169c2d2864b018a0d6c11882d505360acc15787610ebe381484b8293052a06345bb848301e207a4847813d249644a41c78bee96ef16ac16a8d5309660abc159829b0b4e169432589a71c0a425c14a809905620a4c0c6806b018a1d4c07c8ea908f6080c20f908f0932142429f8b7705c62f12702c5a702163e824d3c5ab05aa0ac414d82b3043a12cc6a985a70b4a09fc43a810b01ee3b0c8d048758b4a38147d9842723723e9c7618fae8ca316ac25982d505360acc10e8d530b4a194432482831b0e09f416990971f663e9c076865788463eba328c5ab09660b5415882b3055e08746a9828304fa3a4407680eb238d08c691385ab1aa60e1c927922705ce16ac16a82b105660abc6a9824d043a12cc2dc85a5134e09fc03592330c92030c6aa8d871d2203ac32882310052195c1118f8710ea4102118c5b901da03ac3288f81207200a411849a785ee0b9c2d582d505360acc6a9821d0b4a08ac13c8b4b134e0b4c87a8ec31ef949462478bcaa49f489c2d58d53071e489c2d582d51aa60e1c0fc877506b60bdc159821d094649242ce921f10a21ebc927827f00b6497409f83750bde2e52927c64905360acc10e8279095e269a924c1f90c62128c51852279c2e16ac16a829b056608742598d53244e0a0c13e924905a6425c7d980ed0cae3eba924c74b1b3a48ce17b82e7169548ae35c83670db1489e3a58d9d05360acc10e863103f2128c518828304fa487c169909701da3eba90fc2f705ce17bc5a74a318eea28c42ce52118ac61c7a901c7792389471e072807100d616ac2d385a50ec21d7c3ac864b0496471c84d90a506aa47c608881e8a38f03148e350b7a16e2002328c7610ebe03b48708650a3d71dd425191c4a38f02340488c9b217611ea894c779225144368868522961716ac58545db8bb610426cac4ef207d037606e816289670b5425991c6846336541188222a3d305541ab51db89ce100243ac2311b291ff63fe88749c6338c482f84272071468675c8dcd084e3a62259d1a1096546e62148fb2a1eb38141698e00934f09fc1698faf0cae3eca437c5ef10dd12ce63c864909660b5487a8c79055e0acc32489a7203943d663c864905aa0acc15782f705f2264424784b32039429e0fe859d214e037a6cac5db1b29354e6a99071a38e0b52822c4af01ed354e6a991e323713df67d384271f65354e16a91b9208a2b2c061864905360acc1578fa11aa6023c7be824f20e202cc0158d60a0e303bc80e85fd05ee43d2822d1b91596030c16a829b05660abc10180a70152476c0548203018616a42d387530ebe3e8460d9221030a0ee40869071009241128f1c74b220d06960d281bf034d476e3b0875f214a48840f491c10302090400d4cf78ea61d2c67b51b985aa46e48e351d982f645428eac1c50341471e15782b305623a426a4c5611a1644d46a451bb8ac2342c87981a6a3731c2c8d0c74b22da02c2065c41d01960b5a8ccc4a31785401e291852109ca143a743ce870572401a8cbc2f705f226728c9c1892135463e57d836115bd463613782571e09462e3b99128a2d32e0417289c2a2cb) (ReplayFast.packedGroup 6 0x1b4431f82e105de4a0423285f516821dc42d2855d0c3e16544288885049a20c412b826d1f0e46ac71e48319abe402c1bb8b2a8da3093433191c689c711943689295021e18fc23284e305c64a043ac8b7310621dc40ff859d109e21ec1e68c490aba187c1ad836113922aec55e8309235d1b4627181ff05c60bd43b8858725021194087863d0c7e1694318875912ae0e34113914904fa01b412591af0b3a0bfc184884d109e259443d83bf1bae1b4492f89768da31fd437683d5074e1b44150871889c711948539295021e18fc853846525024a5c2718831a4d24a2a271c63d15e21dc43188759251a1654428884d106220748da840908162bd40a5850f0a2612ec579868f09c54a5e94a8abea14f1dc49408465021e18f431f85ab0b4a18c43ac8957214e0b944c8838d044e452405e827d00da01cc115824b24ea46bc1848983050e0b3c3ef88550b3a16540f581f30a8225140968183036d429e3b889671686452405d805b214e02845a0529580ea45261c69148a49349243355293a5224a3c3355291891a2bc2947c0750c7e1d2c2e586630e1e0e04141528d8aba2bba93bc10b052a024c8d84e1790aa208c2ca91411066150c4a2842d2346265a5cbc48d09322d4a550c74b22d528ee2ae859493db27b417882e112e927b656682e512bd11963a9874b0b9211945cb89ec8b2f07cc2cb49ed821e28ec31f92811c2e40f2232c10f246628ec232863f0e9627fc17182e114422ddc4f645978b2e213c05187b71541385e70b8522a4cf024c14a4bdfa41e48c46944a3b821e28ec31287530e962f7c352872e97bf043c51d86250ea61d2c2918b978d5e1cba51dd28108ca043c31f928b1c2e043c31f846525024a2c113863125021194087863d0c7e4a2c2e4866b0906499c1718bd117da07e45f9920f109a20748da8409179234a45f38851106e28ec5ef85a50a462e5c262805b102a49c413f5267821e18fc945866b0906385c5bf8b512516169c5c28bc1056e0abc14e822724cd2e5e0fc8485241e495c428884d172e20dc40e8a3b1a522f7c93b8be6a5174a2c17182e115fd4a2e5a882ef159d2ffe24c848d17fd3ebe1598faea513213c05187b71139207e0a1881e8f7b121457741a18f7a0682943cb43090a2dca941cb4f0d1e2d1285bc767079a07dc85b8da29f5f3ebc14d8f509d872b0c2428ac09c5338a41718a15090e284a714c9f5090e27ca624c3cd1bad1c3e07b8c490e1e001c007820301651f9e3f382e125051f9e5a582ef1591119623287e7021d368e1e6836d10ad2dce5a082ef15811f9e2e4866a8e1f03ec0608c4888cb043c31f87e7250211944fc8e170e1d27e64fc82e314351c3e2329281021e120c31e87530c621dac38782e3142a284c2ae8595109a20746948833236a2864216840b250e285a387c46525021f9c08784830c7a18fc2d289f113fa0f340ff8da3044e0d847618e2913dd11963f38e172502043c31f84650e1e2fac1718b7c8e1f119494087e7021e198c31e85a70b4a1d4c3ac8b7305c62f0c5e5861f044e3b0c290852309ce13bc28781d70a7611043878be096e71d9c23292810fce043c31e863f0b4a2d2c5ac8b65079a07dc1b6861f07ce200c400883710f628ec9088b7316d6089c7618e2909ce49c4596827f027e016c8c552878a464a162628b8b89de14da232c10f09061dac0fc8b8b0aba166c42788190c3e1f9c33182270a4613bc23282b11ebd37961e68bc186da37925c5c1f90ed64a043f3810f090618f431f85a50c6244fc1718bc7177e167405e8851109a20dc40e8a3b08da2f0420482270a4638a42738b8b24e249fe81c9256a27f2d045ae8b53079a3e761b68f9c9f5710bc7d547e7821e18fc3f39281207b40f417782e113e140f64ee82e313c51f9e0878663090618f431f874b0eb244fc81e927f05de0b840338b4b0d561b9c1ad83790fce04fc595527fa4fe2b24941c2e315f149fe3a586310eb21dac0fc859d109e206435586e706b60de494182e315e22bbc56980bd0c3e157409f8cc70fce109c2e884650136352a40fc40b0d76207a925c4e50a7d44fe0878663090618f431f9281227e46e68dc82ef05c22d3a8dccacd05c62bf289fc6310eb21d9c89f836f0bea0bbc170806716962d0c5a0924b03f2187c2ae81c7027a331c8dc906aa27f1d9c942913f06da49fc55f5285a50a4a0c171852315f22bbc30f855d09de4022942c76706b60e6c94182e324ff2bc457c8aef017a07e42ae9187198e2134204881d1a522bdc205927f15e94a0e55f8ac315920f347ce5281a4664804087527fa4ee148a8e3c66b0b9618fc2d28f012356471a93ec10b052a024c0794dff84ca093c6ff47e78ed64712374c6e904661f9a93dc10113a13b0e7618d8704fd49e6273850ea4e31d64761824b00a6143a780cf0124e149de2628814a4e33d3c1278f7ea2f746ac8bd4fa382f63e8a780c26504b63c02782c17b027e229a12cc27104b2098c782526b9c2e25d2913ce17133948463b3868f2421425e05183d10236489a3ead0970fa949a63128cf6a467043c31e85c92465499e6b8810b1e2134860fc8d210d1e1cfc38d52659322121c4c7526393320b8c4b8526192620b8c49a41a58236069270bc38f1c2d497e3129232a34715dc8d1524f8e964682924c63d096148ce258866aa44f187c2b4871f834a))) (q (q (ReplayFast.packedGroup 6 0x8e44d2873f039e358239fca410a1d0e8631f86490f7e1dd417e8b95027e030c3a98759238a016c6b68a8d0e7e24f45f942fd8c7e19243df86430c8e1d646a183a1134e0d6c02d8d8d17b9059602f924f010318fc59180fd0ca9017e31f8649021e0204717895d02ca093417e805f0bdb123424c8bfa80bf18fc183895701861924163875f0c62017c3389110860f0d9c1b68b9280bf034c02f42fd82ca043c04083751a85059646c895d1c5e020406181f90c7e19243af90ef046a39640b28306846b17f424682ef17990596087808112ae18fc4ae91111c5e43bc46c80c303f21d6472c830d02ca3cfc101807d005603e202fc05f172629e49198a3080bf07e49078851110a1dc42c386b924ae1fc46af86d700be08d42f682fd0fae379408c878e860f016c5189257172505963b8830702ca0bbc6a48bc082cb2bec5ed8a8b00ce131c0b28bd49c5f07e431884a311b24af26a1c9570eb238ba4e2c69f0a4525768f1808091b318fc1f2408183f2043c31f86490eb2420425b920f10a21ebc46c870b256e02047d78add06ce350c4e2899a810318c417b82f90bde08c430a861b05660ae41508523133e3a5c7538fad252a00d404048d98e96468495f863f021e25741ad836f06ce236456f925f2221257631f81f90c92420490792bf10a21ebc960907112ba350c56f52c1821e0dcc92f92b30a414afe324863f096e42040fc8631257b17bc11882b7203548b63509286862716d41898311245a006a8bcc54121cd44f61508f0aa0f31a843974e89a11a445272cc10f01f603dc10191031aa62bec83c8d49879629725ebce591d1120c68d48bc68e7f186c09f81f90eea0f446858d490ac22dcc6a688510d1644f45eb8be50fda1cfc2648831067d227e30d877507a2342c6a488530daa227a8a8cb73038a45421d6c31107592e3e2ba9178971b1d4c3ac8b8d171e2e1c95dc4c9140f0c44344430783f2483c42888850ea61d64503830724b5454608d9150a4bf1d2c3ac925e938b18fc62489c5127b1a848ea492d927a45fc4964c0ba41e1adc60552b78c7e043c3a592b722214ae63a583eea56f086410b82d703a248f495ac38707e948f691e88c105ea243a91ec2f705f222ea7d3c219042e086c91e4b239f4e2c8a959c75902aa444410b821b06b14ac68c180f6a35f02f4246881e863b05241c091af02ea0c7414152af826202ca953c72b0c59437e1bb8c16962707f424a859c90af0e340968b1282c307b40b083e68f2b18e43a98311254d1ba608d81f7079e159c42b8161900620143d787bb02c105e635c813f07b21d9c0f687e90f2a21849378ccb02f21ba2297c42f02fe1bcc86f852f09760bfc65e52ad8a461ff635987fc99d7132c6755297830a4a5a955c62d0cd54aa60c2929ca54f4a741db92a5831a0a52951c1df01f5410e2b0904310a2461a950c1df01f10c1e25d8306972f15e45cb4cf78ee233da94fc74b253a07341f9529d8ea60ee410d8311228d4a6e1258280a533052c28c52978ea647bc93581b2a52b1d4c3a585790d3e1cb2949c5ef0db14a3e3008626a51b061418483b8a517085c10d8352a4d7182c08551d58ea61d2c9354161a3aa0582943c7530e961cba941c1770a7d4a063f581e8a4d71cbc934c6010c51497e1fa81cf104530de3228c36a467016c6b6522783fe1de41b0859d0a0a214290bc311077148563b3868f0dad471e88891b58eb23eba8bcc4c9198138be11b8e2f06a543ee0a290faa29319243ac9111029e426a86bc185224d3ebe1ba8fae8a0b2214282868b24b5402e324900aa14f0c943974faf846e3eba263c7530eb2131c3518688934f08dc1d081551b0e0d6442588148fa7132434443d3871a0a021d0c23706ea0a02183c68b0d11046635c813f06da07dc1e98851109a21643d787ed110a2184403816102c60d0419f89a707ce046402083a1046a1f4c183500b840e01d46b04faf861a0d4a717c30d2221212e10d86870b6d0dee1bd9217046e212a67bc7f1242a495a411c30d06a9070635b87751b061b640e088891046345a66ec377235d331e015807c8a0b1aec0a187530eb220dc3f68504982f0c348d74b978d3e1cc25b9c1f9023645e48a04a41898e148a51dc0bb103d255e10c82171aa914162828c17097620c617f86888f7b14dc0c7844489c71024663426d99ba09b45684465a5062d421c8d28705c21ef4578410f821e48cc232928107224a5427146a99f5e435a271c63f0fcd0e6693182e516950e46087863d0c7e0e6441883990906138c9408465021e18f43a58759072219ac2e3928f1c5e29021c8c10f08ca4a04271863f07210e66271928108ca043c31f8399049a0e461c891b8873311943549295021e18fc232839905c6138c1c88acc8d530e6417182f509c64a04087863f24d6255a1ccc46507324a54232928109c60e4457e439989c64a04232810f0c7a18fc4ab839905ca489a1ccc74b0c621d645a78b4312ce0e640fe80bb0dce1a94354851516a22d145a3876b14750e463a587590d560e443734a3b8ab2102c66345958ed628ea271c10f0c7a18fc271859510630b8c5cb459589c64a04087863d0c7e165417086d1891a2d0a2cac10f0c7a119494084e3090618fc2ca82e5252649922cacb43252e12544b344e3a502043c31f84e305de0b84368859519ee2d422cac10f09c6) (ReplayFast.packedGroup 6 0x8cc63c863d021e25ac4b388b3228e0db4931879512ca0efc79b896887db017c0e5823305ca0b8c1f689988ddf003c20e43ed821e0b8c17288bb18f2451c31e89910eb21d843af86f70e961a843ca8983038a0a1c1f68945250e4564331898f24ca265c22084b3885e3ea21f6c1f90c7a263c932855f014643cc90743a18cc60fb2119c23312ea0bd45a7423385ca0b8c4ce41cb80be1d2c04091a113d9020633b910b01ba0b94170874b010246844ad4081810219dc06e917f05ca0b843a583ef03960e1c49f41cb8e960fbc1ad83a10ee207e42c3863d0e0e0b94170810f0c62070494f838712b222b4458895312aa0a1c0bd813f0395020633b805f221602020e5c6b907b202f40e587df111221941678d5f0dae1bbc37882330b7a12ca33bc0dd0cee1f4c90087f08ff7187c7d547f18c7a0b9417083d9021e1d2c3188759138222fc4d7895b0ece451c2c6916d070e4a7c4a583f5130e073c16186ed10461fdc4be86b911351f4e33b80dd05c2059402f874b1efa2ddc58e467781ba0b94170816500be043c3a586770fa6480431e874b22da1d64455893f1292451c1c383f5039e208c4a1848d19ed1f4e8b68ee716ee297233bc0dd00be1d2c88386768f7f132465e46778ee207e4172810f0e96020494f867706b60d9c1fa81cf0f7e26044bc85610ff60b0a3dfc75910464a2c8a34677821e4a7c31e877105ca0b841ec874b0c6207041d0867712c226d446189b3131a26041c39147017a05ec09f83f50f7e229c0e69179137519de3b881f90b0e0f642b0918710a221343f688850fea0b0c45a88b912f2261435c8a4f017a218436b86770d1a05e23dfc54902fa229a3c7c7610ebe0a5404780bf03d203cc09e91f885ab15843b888d1057248e206ec05f021e1d2c06e917f22160fbc1f9835b070e07ac0e6888705aa4a743f8878f0ea61d2c3b881c10f7e1acc39885410fa64a248c347f1957a0bc44b247bf92da0bc456247bd96aa1efc31e86390ea62d5c87384c90f791f5e22285368fa725a41788ac08f7f238c8a340dd8e96441c06e452ba28e32f426384bb099206f42958b7081bb03741ad92b881bb059402f874b074203743df87d323ca29b23e9c63d23ca250453182d514d60e1c3e947bfa2da29ba06ec3a1021e1d2c31881ed01ba18f494f87bf12e22dfc5b28b2d16721d9c376858d01760f5c7d147bfa3421efa0f7c5611f0207ba3e9c49519ed1efe3b881ed0f7e25444bb904312c51efe1788acf15862aec55e856101760f5c78240dd83da2dec5c1888712e62cbc3b88561027e461c1c3885119ee1ebc06e478f92e20bc456443a18e960dcc1f7431383fa435216ac94105e229420e0c771033d059602f816520fa0b520b2c1c100be442c0b241c58c160a4a0e0c05f05ce0bdc0e08b510c360b520e0d1e302c9067e0fc855b22a2046c8a08b73056a213c0e287b7033d05963268c790103493c443405f8c7e017c0b28a4502ca020402f82f7143505861e5811b0aca05820b2c16512ae0c4c0e0416582ca020402f863f067f2fa417a89bc83830594040805f0c7e190c3238649021e1d646268927189e2fa43b39111079a0bbc1b681f7163a0f9c401888503821fb43b3863f0eb23ebc5d086b9027e0cfc28282ff098e30fa0e0c76718721a3c90a925b0d7230fc4d38ba082cb05944ab81c1062718fc0878523107247520e0c2f70102017c08781c102ca255c31f928f0c8619243a98bcb17da444430d8523178612245c78be1085e1104257904685fb0f1c1d6898283830bdc179808100be043c0b28957038219243a9875917d62a2457c8bcb17da1dbc1e891110b1a186c3518faf17220d9c09f82fd0dda1bac5d592bb17c10bf635c83d70ea618c43ac886110c622443f6871d1996155417f87d317c1070617b808100be2fac5448bed17a61dbc34790971785059617c82f70102017c4cc408181fa020402f863f148a020402f82f9126d020631f805f0102313407e82f90102017c4df40818102017c07e863f0e964684800408181fa017c04082f905e618fc324895b12fa420425b83670bde0e1c802408185e60dec7d9405f8c7e017c040816514960bdc50f41658102017c087863f0c921dc40b28a35143a123417781ff13d2167442888850382281435c836118921b5c526868b23a9070631f88c9238d0596040805f021e18fc32487610ea61d7c3a5863105e60bdc17c84a313c6231c49a91110186059450081c105fa0e844e682031ada0eb403580710f1e0c4c00d91c1020a09dc195478f85ee0be449a83a1139a080c0c182f705f224d41d089cd014e494c29143a183e6227c1188a210c2a41e217ec6b90bde1dc431890f51b06185430d81f30a46288494a89cc83832804318835b21ea185430d922d144105962f78649142a190c32387591a86269c1ad81c1142d020607e805f0c7e020452582f91275020631f805f0e9624e43b886490c7e420402f874b0c620be48b2837b0bde24cc35c83ef06b643d46c1861b03e624b202fc10f0c7e192402f87bf010224ac888816517de19548da8b891892314c4e291d4810318fc324805f0f7e07e408786470eb20bdc3ba808102ca24448cb8bcf2222030c2ce8851106e0bf45ca91b317ba0e841ad878f1b0e452439f81cf11b203e46ed808f24d209dc354478f8c921d64061863f0502)) (q (ReplayFast.packedGroup 6 0x5845f6890d17861d9c2b491470146187c36d8bab02f213240c8853f020e0eea0bccbc3179615fc5f0844108410586291810f00be0374171867701be07b431e816112262f445e49147090e028c2af8597241e2f9c42784c90f6e1a8c65e889d06222ec20b0c7710a46043c02f80dd05c619dc06f81ed039615848c38851109e20dc43d82d502c21d4c0cf914703da1dc42b0918710a220dc426858709b21a8c0bc8b8d061a32f4263821282c30d9c1ad8753033e13648a386a302c22e340aa830d197a084e25d84c9037a2f620cfc2190436242c83f88fa82f319c444287ed0c621ae46af8a4f24de141436b85bd04260bfc1648179098e24220b0c4d90eb21a8c4118b8c81bf18e431d83c507a2244c5d887950b6d03760b280a100be043c06f8b8101ba29bc9348b5b02c245fc84787530e96067c5b685790e65067e8bf8b4d06da07dc10185570b32202442883bf0f5e2cec8bb81850c161e3a0b0c05f01be05945ad80dd14de2e043a58b8322da2d340fb8da3100a215484781198ece15748c340dd82ca017c06f8b81014203745c18b5b22162d341e5908f06da157c40440dd82ca017c06f8b8101ba2dec5a6836d1d31037e050920100be043c06f8119169e2df45ae816114e2067c1df82f0833f07dc31e8b67090e1de42ce884d107a1fd447891470e964aa43508b3d22b214bc5bc41618c7a2d9c243877903ee23c48a3855f0146166c42787b714861e5459e411981be028402f810f02c2067c08c83a1077e0b0c9548b38858714ac16143a196b20db40fb8773021e0f9c40287ff101a1fd453688ed228e16d431e8b650e961e5459c86a122b214bc5ba4119833e058431c810f02320e841f683bf0de20b0c33782030af245dc085911a8de31d4c3a58b970a550fb61b6863d0ea6202479b854511ca29ac5b18b8f228d0e8608787530e96238c5348b97228d04660cf82ef02c218f408783a107da0a741df811905864aa4337c8df228d04661b686310ce214ac337811925522cda08cc58703ee1dcc2ab8119230d19be31e92a90d4207145948b35157a4a1c1ba84870cc63e62295c79514c90fb61b688091e6e155c5b043a1833e058431e810f14d20e841df92a916650e867ce8b52833f05845338b4b021e23848a38b410c7a2d0c31c8753033e2d142bc8b8f252a11041d08b48833f07e431e8b43090e483c426883d021e155c47091470c7a2d0c3a592a90d422cc48ac8d231691058608781ed07da1dcc1b683cb07ce20143dd819f02c223b48a386390c7a1d4c5ac80a30a56290c3ca8b388a572d642a0855316ea132433787d682c30db43b98b5902c22daa0cfc77306da07b41e583e7100a2154087819f1012320c2a0855f0f790fb60878b411696028c47091470c7a2d0c0f684870abe483c42787b70f2a227459842c39196451a06fc63d00be043c06f8b85058629c45ae91bd16fa2d3c1e681f723521bb4178d2a916790b0e5c28b4f079a07dc3b68b5d0c3e028c2b486db167a2df447891470c7a2d9c2438d4d23762de408d831116de13243518cbc83df073c95040df80be043c06f81ef14e62dfc5a8836d0c7a2da45af8f37077e4aa459f41ef821e037c02f876703de2d2c0fb83cd1b46200443d82c30ea62d6453688ed0c3e451c5c78b750aa248e2161c3cd00be2d645b5861f242107be06f863d00be043c0f782c306da0f34404855d227d0b0e0fc863d021e1d4c4708b431682299c8a384870aba187c5c7920f1692213c2178d4d10320ad423041ef83de0db41e68d21101215745aa41ef8ea623842328b4514ce451c0bb83ad166105de37683c70e35037e02f80df03da043c5a588ed16fe1dcc6d191471006201441b880d02ee2dac5ac861f014615a436d90b716721a2c188852a82ef0db437440df80be18f406f8b5f16d22d441b683cb1e6d037e3b881ed0c7a043c3a983d10ac2461c4278859103221ec40382d51b462d244708b431682451c243861f0146118437881ef085a132494140a180be1d2c05080df02ee0b9417091a1125d072e2b082c307da1fe415c87bb113905de02f80a11262037c178924f13b9037e93082e505ea27c2050c10f0396017c0bb808101420b940b2916901be271a1f6c3d10586427c4e440df81be47944a740df9352187c4df855d0ed6312c05186db253e262a050c05f02ca072c0bb808122d225d402f8b7d00be2e143b5863d16ce12540fa922f16ba1574050859b10a61e7c03180de82ef08cc1f682e505c6266408782e505c622ec63c91470c7218f43a981f9133e26444c7862d24ca187c907884d109e207443d8d291066265c2168177128a2e3c17e9211132505de4c7861f0aba1d9c0c983d1014607bc058921102ee3ad4925899287db31e4119810f0ea60fb44b388b312ee451c1e6897106da3a646908809128225b42a38b8f12dd0fb617a83ed16951bc65a88465168a046c2b3871e87db08cc3188c790c7a0bd45a18b510ece2c4c427887b0f6e1fbc0fa842d18f218f417a8b4316a21d9c31c810f0ea62d04316855d0c3e02842178b4907da299c9548b31078e27221f6cb410c3e064c1e881a3016248440bb8eb524962d120e5c05f021e1d4c31881cb18f218f411983ed0de20bd45a188e1228e0e643b88b130fde213c3db879516622d0421680a1085e2d248d18db514cd1bc61f6805f0396) (ReplayFast.packedGroup 6 0x143a05ec6390c7618fc3a58393021e0b941719263117625ec2db879513061ae431e8991017a18ec31c88bb0b6e1dc42c383d90ea618c43ac848d235e26540a585131326385c43286f3132e33ac26589450a1e07cc2ad84e282cb020402f40df92ce2d0c59581bd0da22d2a06ec2b31f41028e31c863b00be043c3ac838d0146305c94585b681471d2c02f83930c7e0204119863d02f212c4087863f25521d2c1c9838d01ba046c31c863d0c62028c058862d0a2626840df8e86814718fc087816502322d445338b4501be028a0bcc05f010218f425886310e96017c1c9863f021e0204119838d01ba046c0bc81c50c7218f43168513134245740dfc11912ce2d0c59581bd94762d1a0bcc7710b0e059408c896716a22cac5988b4503fa1ae41ea8559109a16620b2c17905ea07fc0b2417992ce2d445958313168905de100812d071a44dc0db807300da06040c1801b042a086c195416592ee258c86a896c823725c417a839882330bd41b0896281bb18e431d863f0c7a043c3a986310eb20f6417282e30732267c45d89910b6e161c3b880bd182e25ec35c8119128a072c06e89830906342c428884d106e2074430846b0dd610b44cb81910a7e12ec26591291329046635c863d132202f43b885870c7618e445d85b707b21d4c31882fd2552260c14386ed0e8a226c3ee87f7059e0e9c1d58339037e05fc86a8997171e264a06ec2e505c618f43b8863b021e18e445d85b7133e18fc2b080df0396260c18880a313261a8c65e9265131e13242cb8996814715843b8868f2282213c335887b0f6902063ac820700ea0c7403a8207071a18ec31f808105060a04112824b001e051c0ba80a3018246c2051c7610ebe039c0f480a1835202ca040c07522e2030412583d280bf017c04080a3014246544fd40a180be0204051874b10ea0282051c05f0102028c05092012079028e29181650cc6028c040805f13f2043c31e8e2902320374954817702361acc943417781ba15d4164411b82360b8c0ff89ff13e627dc1e69142823728845098a19141615742ca883f1a4503760b286630ea61d2c0b080a30102017c4fc80dd023614820b2c05f021e02843a58179147e0e8208dc771021e046c46289ff139627c48a38e99098e0d8418689ee8237043c17188c7144227348a381cb098e0c44505411993ea0b8c50a40dd93fa0b8c50f40a3974a0282040c0a100be1d2c04080a3220e2b2a051c08101ba0b8c0b280a1021e1d4c3a58b7717de243c051811923aa1a849348bc5186e43ac3998bcd17c615042178be921f220cc3b881f92462461a08cc0a10146080c04080dd05c605943a58b7717de017c5f88767023604dc94b8bad078e2fa40fc8bc50aba187c08c91351391046e3a58b7717de2fc43b382030ea62f543478be903f215640bb9187175a21440c291ef251a1ebc30583070f1d028e04080dd05c605943a580a116ee2fbc087875915162fa408d8bd501462fc435991d4834f073490640a385c61d645f4811b17aa1dc40f6890f021e1d4c1e885610396461c5d68851109e20dc40c887b05aa2f8c0c881a70a7e10b45e280a30c3e36a4230868b21f2281c61b41a7897613140de8bda823707041ad830702362fc40d386571759069e1849127027b075c1aa411b8ee2450442787b70ab6046c0f683d10d1e36a415c81a6810304f404086390c7a0374171805f021e1d2c8f292a9179e24445d781c5228e0a1c1f382cd0d4245649438bc708822f9433184b287cf2fcc1e386ed17d648740fc8830827b0204050805f027a020431e80dd05c6028402f810f0e962ddc546891103da451c3ca921d17d62f1c5d780a30abe46fc44e4213a48a092a09ed201237102063a9874b01024ab404085230ea61d2c09e866302c31acc397413d8102058431e80dd05c60b8402f810f0ea604f452a8af10fce07b43b89291241e19ac4278aef0f6e20641f3853c827b04f40bcc10f044a100a09ec10f01420204291816101ba0b8c02f852107ce0fb43a583a10d66026c08783e70c7618f43b087530ebe1d2c02d80eb01ca01ac01580b3002e02348a381e9098e1e5409e815505fe092c13e835b04261cc40bc854103da058c3d587ad0fd21edc5278b87113a2e421f6c2e30142043c07b8071042618f4481863b0c7a03dc6c38759228e053c39f87eb039e03e21f3c63905260a5404a929c87430a0c1ba870e85e3005409d421399d23cbc14e8f0c82f32a04541848715110586050910b010318f406e82e3021e1d4c0b08523010205e44898bd1151e451c5c78bed17ce2f240fc8bff17bd05e6040852302c2037417183d9021e084c0bc82c9826e043c8c181ba858718f43b0875f0eb2451c317814f250105e602f810f01ba0f6417082e302c2148c04082132552071431c863d0aea18b422082c315ca0a1c0bc42c381ba0b8c04080a10a46043c1ec81610426017c95482c30c7218b40e282030ec21d7c846911501da02a407381ab014e07a4164821521450b2631d805f050609fc272852106ea49c2161c639021e4aaa109c7670c7a2a0c4669147151207e410982c3109a123490742c3919a451c351863d1506163431883d510c229ec37583110f7e2a1a109c6b70d722a1453a830d098d067e0ec83bc82f32bc457b87fb15dd05860f681930c7218f406e82e3021e1d4c33b862d0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a581610a4514ae8398f9505463c82294cf8b055a3f32282c2a920ea3e52271cf8b1f9a0a9c78a44cb8ea61d2c39944198832126c8cc44c98a923002112c215044a006a263d29902e912ee29192790a4112ce1e28ba88923003400b80b2891b21bc2f7865e88db17140cb87e488571ddc1f542358eee1972040c601010218fc220408188c2020411a842b0842148a215c7530e961ff211ac461046a189451f423588c2108431286630c7a10ac13680f7042a0894059800f134a08d2235d19d21c5118630084418b9218a2215c27f050603dc1ba9245023110863a58759071e0f4a20ccbc509322fa21f6c8370f710f9e0ff83d98ef2467a1eac74b0eb20f4e35386e687770dd4945815523d2208c50643aba29a4a9489343a782ea037c95741a183421c7215cc31506650a663b0875f0c160a6415c809303d10e86279852287330d0c14143918d420cca1b2c283069209fa0a3c14902ce051a19fc08d07750b96172801a865f1d843af82cd22ea092a189c7711815045608a84d4862304b4895413d861204f41dc42fd8d720d841674045808a176a17cc02b00f10bd63b98de085e7105402c42e78af2148a172c7610ebe04348f842e3831a464a13bc27b04ee0d5a15cc09505710b86062847a85ab1dc43b98be8859f1dcc4e942cd80a60462164cbe913c22e82161c15124e90ae63058298850f073c6d34235846a1482136c1cf254508d63ac873f228d08ce87c92510926127c5df42318ad21554606414f8d5e2fda0a3c14702d2053a08cc7610ea61d7c3a58118838318242224179818a12ba0a7c0bd2535037e3b0875f0147023404581e880bf017c05180df029e18fc550870a82cb014420e414f8146017c06f874b22d6480a06fc0a300be043c10380df07c60bbc17b816500de01a405a81790c9218fc0618957134a195488881c101f2053c58b863f05de0bdc3248b0f08161d6458e85fd244e3ce456f829b02e63e9416988a4829f081c3b087590fe6053c04687648383043c1f1863f05ee0bbc03780b501da49a431f87590faa0b4c0b9816717ae0d5c8c741798146043c02f816500de01a406f82e305de0f8c1038acb0c7a26940bc9183159618e4920863d1586043c469890501f202fc1618ac708163b0c7d2829f1d2905e6565810f00de02d40e0416580be059431f811a82cb017c05180df07c62b2c103863924fa05e40b240df821e028c06f864d05e6017c103823300de02d411a86490186255c593865515e22be42f782310c2a0acc93680ed1d2d08c602d82070ec218c4118842b03e62bd452a87d90fe508ce08780a301be193402f874b0466046c11ac0a30c9a0bcc173805f0e9618c485f8acb159a2b242518d9d06fa0d6c55d864b05420acc936926b1e1d06f6305829481bf017c10380a3021e037c0de806f016a08d44ab8b2722221d6402f80a30caa2bec3a9875f0e9617d486f8b93114205cc1b28f79049e3c9a11ac0a300be1d2c56581731b3906f608780a301be017c3a58233037a2b2c57d865517d2192406185f504da08d46b6835b06ee2a2c0f991008467081c88181bd039703cc0618aca81bf028c02f810f0e9606f406f80b5005e05e20dec3891b3905e6103863f0c7249f4087910301ee198c7444165821e4ac4331817881bf18ec31f863d040e18c43ac87e70722059406f81bd235607047808abf15e205cc0b391af06ae2b4a0e0c6390c7e081c3b0875f0cc603b407487d502ce0a540dfc09503d106f631c863f021e4ac4331927d02f3460c3ea41658a26043c1ff40df95ea0b845a340a3821e028c3a5805f0726037c91e8c7922221d646bf86490ea6059417a82f7138625fc4d8833f06c219441e583bf129a0eb44c441658e96017c1c980df02ca0be44cc80a318f219244c88493232e043c32384b70bde05e44ca8419081640da0bcc38d0a26452c1418225080905963a5805f0726037c051899b18f219245e680bb09222fbc3ac8d7f15ba1ae41eb8be90b0e1dc41c6810f247a444432186470ea618c4162881f218e1fbc426817917b61024430814b0a1e212c33e84cb17c6150c3798529175a0eb4545832f013a27aa08cd12d0495037e02f80a302ca037c17b805f00ea081c051874b07261d64847831d05ee0b8c0518b81165e0d84477805f00ea0e3442b80bd050229bc12583cb0182375c241917081bf037c02f80a30e960e4c08c81651695046602f807501be046406191710c92028c257411980be028c3a58393169a2d3c470885714ce07cc02f81190e960e4c318921f04620a8415b8f9e82f32f542898bda8237030c08d41658186402a08dc3e522e1037e02f8075040e1d6418e80de8233182c93b40df85ce028c3a5805f07262e4c163890f00ea0e3405e885701be03148d882810506092c112924281bf1d2c02f839301460b9c163908f121e037c1c68075040e052c0ba8131024e1fac73940df85ce1d2c1c98bcd0c6246bc5ed40bd8bbe0a02051c63f0e96017c1c9810f0ec21d4c3af87590146059411980bd1a220e0460b90b2817b18e431d863f0c7a1d2c1c9810f017a046c06f82f5023225ac45985b70f2a25941df865081bf1d2c1c9863f017a18e431d810f11c216dc3ca8b310c7e2cac35c83d70236259c31e8b43092a02ec3b885870c621d6416280df109a052c40e886108da1bcc2048b490996) (q (ReplayFast.packedGroup 6 0xa41268a26800b0ff42d484331b2e001441991251b3d10ce27384012416002c63d84d3084a14246b743fd8ba216e4211842908ee12ac2d2883d09b20ff42738d7d089a10cc892881310ae364a28fc4330ff6202223bc429084617442d284770a3e20e441e84e70ca5215e4248808908b139c639483d8802482c0038c6d182231ca41ccc6319ea2eec67d451f8ba216e4255c005080212ac41c44778852108c2e885b9006e470c41c84770957449441e44778b4e470c27384d921da00dc89285a518e6364c6b38457009a2ee423b90bb1012147c255483d89b219cc418882f104e1f3c43c8833107a210e27b8cde907b00a46804839a24a139c67e8cfb1067115c40f48018b1a162440048098b12161c40448318b12162c33984be904b2454862482381d6326a40fc5890b1619cc26d881f18fe12fa40fc5890b0e1c4426d856a903b024400d48098e2215aa329c2bf195512ae62a85ab0b12161c0158091003612ac03c851302de2fd461844ab8b1a161c06984ab0ca634ca219c58d0b1217ec219426984d234b2400c08708691fde3fb80310cf636cc20185d11a1a0acc6a347ff89b210023fec1970ad91fee40788428ff313dc55447f7990a10a46d747f38efe0fba3f8c86f240a141a3f7c02f0096217a3f6c3df0d861d8a245c1f500c2122a2f4c0990bd11f9e25680c3216a1f7602b87dc8d831b0437347e5801a005c05747dfa0f6092a3eec5e508391a0e7fa8fd908aa39fa33fc6830cfe1d8a33dc5c9080519e633d86790ec509e60b9827900fd1f5e094813522c11f563bc81ff07d6200c44286b7252511ae3bb81ff094611aa35ec6bf0d7a16da3e9c783071644223dfc78122ce1af434d86e68f7b0e148d647b98d8635fa3dac2fb08551e563c18d9c8f1f019c8f547658eea1d923b5c77b0e591d960fe84a90b391d161b690e28e7f12b431e877d0cd9147e412884484a3147c128826904ba3bea2f0c5e10ec51cce4ed801b22c2012c16e4261849e09847bc42df842e0b7a38fc14902e904760148223217a047238dc5af02c9147e7df851f1e251ac62bc87348caf1d4c3a38668891b1dbc251848c824b1dcc08fc1ff08d500060928001023d0bae5288a5d05d629521e1c3c314a519560cb819b1da5182652a8aff07922b92137c7750ed62fc212bc25704de3dfa2f6c5c50fc91186331846085ab1dbc16a45b586ce293a1eac6c721bd0eb637f83ac82c31be48d141158bca37ca040c5b5022a1d4c3a5808100de0582128cf7104a23c7a0b0cab1224a1cb2040c08107aa05842dac60b0229147e12a8f6a88e7195428f8473178d147e1b5836f142511ce1b48a2e8103147c08a80810c7e182490087590b6a1ac423945b58ea61d2c2da872e88e71a843538ce502e611cc88f839a8b6b147c3128a3f0229147e08a81730bda045435986a70cae020428f910b0d4e1a84358839b02aa4acc30485b48e1f00c489245ed8ea61d2c32b872e84cf3c041334485890a420c2f646f1801a004c03e46d7809a269233bc77915f9195e32b86b124d119c6017848e890b420c2428c148cbf126c58e4657822a1d4c3a5873100622eca242d08309321214614460b8b9228fa304c04b0c1117f62a9855f1861172e0cb812300060292247c5cb0169108624785fc84cf3c647f282551edd045608a842104ce071426582870c1642ac8a7460b87aa13bc29141c58cc603da08ac2670c7e10843388663038a04542efc7d50dae182a2dac3790ea61d2c3ac84730e5d094e33b865704d6094c7c144738de20e6a1f2c5df0489096612c85b4874f139c202431d874e2bea133c2670102443a133c3e5063a0f541f2805f04cd0c761f283d508420f942308d4b08e621cc02f865f08c202042658541063a17bc57e913b163d0f9623086710e1e0f9408a470f88c21c3c21087d50dad1c3e3a9874b08c211cc353872e88e719c4230842100be384c7fc842708e63f52378c31b06b11b6e10380f3018649f236bd095054e4262305ce831e420a947ca41c58ea61d2c85341158ea61d2c30581c5022a0eaa368ce1304d63c82328c6511f0e3d8c1298e3c8ca319446fa82551c01194613586508d5f2be41e58a5a846b08d484e468783fe07cc52a448f891e128c586447388e6411211ac877046919de6fe8df104aa38e2338c42101ed19be73382531cd9197e10583f08cbb36ec12a8dca84bf399c12f8e528caf3d7412f8f0284b309646ff8dde8c87190c1cd465593ca2c1c1b68aee8ca33c1c12f8f628c970cd4321c343066518262ef82468b6b182470885b51bc5182630491311df5182613582531ee1099e56882671c2209a46f145db8016325a2dac26b04aa37e22ccc6730d2d165e2cb8e211bce09546fd45978b2e3ccc12f8efe8b2f094c1358f7a8a7b384c6f182a71c050cbe359832e884310843a9874b1132470c277872c88431184331862525610e9e57483c114b90cbe35385228297148c28c814b0a1d0c7658e913b15f50b9632090e905c106f616981bc828f086c172411b855a39d208ac31b0e5d02f634381148103046c210863f017a020208dc53d00ea046c29e80bd80ea0e3405e82070eb20a040a3831d06220e9c6d2832e8b2b444c1598ea90562444a295cf19057e39ea271c52b09c5155e78f8f93054e3fe229ec421010114be7f38f8d054e3c62040c08102c3) (ReplayFast.packedGroup 6 0xa2c14483030602088410f822c80331acc1028d050031027604e80ab839a237c1e383c511e645fc465407780ee01846f3409d813a232c345821b042a1f4c4788333026e239c347917f11e50276345821b042a027447980ab118a0cb4199835b070e0dcc08b88dd027e442c46988c5039a237c009800d116601dc0308c6b01aa38220a0c8d311e2085447785f11e6502ae04e8d0511e502760c981cd11be086c0098215002e085c0068141055a23140f683f1022e0e2c45388dd02f622e43dd8897034223bc47d865511a622cc055807706c602740308dbc87e31a2c1c5821b042a0cc2156cb99028106863b483f08267086c10a813306610506345821b042a23c434788e7028223140998389066105060a0817b8ad2238a0a0c1ed11e21d9c0e688df0dda05ec10d82150282234c1c38331022e068430f88e2828307b44788767039a237c10d8215042e0dbc156871d11ba20741b988e9066205048fd471d839a237c478876703da0ab41b7806723c10ab6376817b0f561eb43fa87b710f6474c0d182ad0e39073610d8219076a073444f83b6922b086c10c914c92270034009807892171dc46af46dd8dba1b843b149098cc6199433c44ab89563f22481cb1114b22bcc74c8b1491f70e5413e411f8ef2047a46cc6c10a350f4e3bd83d291a31b0c1ab48cd8ea21cc2461c0810cd103860fe80e091730f248aa48b58df61cc2458c0c5090122b614a85de915707743b148a78d860d4a296c30906a60d443a8852c914b0ca40dd425b8ea21cba128c25b04a11e0e2bc86b30e690fbe3c183ee8cdf0d2c124425f84be09ac33743f18c362722102c20507e1227e3a383f289171dbc2f8848a8e770c24196440b88161cec8d9489d83ae073c0db44798c7a11e239bc0cf0e6d226e843916c912b080409681b686ab0c241aa45af8b4a16bc27c4893830204a40db4887910e2c0a3c2c20124410fd6018807a86fb08243c2837d07e922266b292251b81221e52b8e991611220e184835890ef0df48a242618f0a45aa12dc261231a096a43ac6010c061d8a439d1110b6e181c85742d98c02181c8cd41c1a44a070408382d88d4b19f426a469b8d361a942db486f852a0a4430783b8907f181c41f48618a06130212dc2611dfa096c793426184ca098242fc25b1eed215e66480b2907f32fc149809305b920e606182dc9067224c20040bb8176345c91887648a0b445444a8504905b20b41578d70905b21cc79082bb1d05207636691d88fc3173c05a475d8fc211bc201800700121d7420e47f7905e13023e0c53109a91ef611b82dc8e871b0c3de47058b2247b2380c77d22f91bfe34083148dfb002433d459b840606da244c59b148a28ac2448a328b37280c4ea452d83ae0ee2217c545085e166c41f852c8d1b1e141f746898dfe485a32ac7851b3906fe1488093037d03863ba876509520382329c0bd102916d630284468b0b16cc2d5862c85bf086416f43558d860d5229fc30b06a1143e8fb81b289f3451c33444ab8caa390c0cc8e7684232a4c60285611805021610880850f0d126e24d803d19fd12762e284f90b31126e6ad82af1a6d11de08084df0ce6130a21ec76521ca1ed221dc1cf07e9063e8a3866c8317063c0c543fd80562072002c3fd09ea001220bc00d0b56100a209c1b709f606ca1fecbb700090eee2e384aa8317062c00d4225947e03da0c8c7510e8e1b9a09dc47908f61d4c90c401d83221c12002c653027616342c58587003a08940028c23184230b426285730f81001642f8225027600142c383fd0a2614441dd43fd89062484209863d08790eee24180050276089400e85870a4644341dd886703b214e4209857312510eee112910d0a4604ec3a98b8a844b04ec1fe858d0b12162c2c38483187a309c61885130a2228f462283bb10ce017c69d401d82760ff4002858d0b12161c241885f003a309c61885130a2228f4622874316320eec23d850904490eee2c385890b1a309c0e880c51372129c0318c4308ee0d6c1b6823d17c108962c38589124a1634613873d08f6219c28587530c8230dc1dd8689173a0bfc91588830b690076002813b10be0ff43fb858d0b0e126c48e8c210a2614442628a3318561d0c3468b0d09de14e429b81d7031e062c3a8843b0a1e105c00d82251b2e340c00e8831105a088a24dc483000a04ec42f85870936219c0628413117e127448c449b8276217c3a992850c7a161c21ecc390936300a209c47910ce142420981d90a7e10ee37e87010b6d04ee1fe800510ae10ec1fe8d9f000a1fdc2c384590276365c2738839180504ee2c6858708760ff46cf845917f21624606843d1232315c42f80050fee1614419813a90bf161c2c58c0908760ff40028d9f08b2215e8c18cb48e87019c3a1483d818a11fa41cc4e119c61fee01d84048e870dbc23b46ad812e111a23bc7430386072439e90b8827711dc6d54019801a006409d42f180120bc2329c00509b20ffa056c037012202b22b6c801032e204c424856c8bff103c67e44ab8c0a16da21dc0050f2502262c68589011217fc21d44778c5218b431e877d0df21d8c36286c887fb001421483fc886705cc01786ac87fb100c8c18a3f07fe316c43e8844800b1fdc2d285d10b9200146d58d09084610a46ba8c81177600c40268bb91b36482c26c84f70a2620c4673807d105e))) (q (q (ReplayFast.packedGroup 6 0x6fa250c01f0dfd028e00f80a28937007c33f4497803e19e2249c01f0fbd124600f87ec8897007c65c443d803e344a21dc01f0d0110e600f9220885f007c87043d9803e479a023c01f008d0e8e00f86f683d3007c89641e3803e2282082c01f0209075600f87628283007c0f44117955e0e8a01cc36d0fa9007e280801f0282126c3a685910eb613bc28c86590a35007e00f835b0282126c0f1874d0b2207543ad8501007213cc0ba8c8e8073164428d801f06b6050424d81e30b1e0c442be401f885e050424d8117003e00e4678411787b2045c0a08a47093510be0ea81e3085e045c0ba81410936164428d84f1099d10be0a0849b087228dc64c440b8cea0ce418290b1190d0fc634485b687b3050451b849a87af005414b43b5901e209c42e41e78b8a2b9a0eec5ef0be6297a0a0c14107ae15040ea81dd03ce0ed40db41e78a8207540ee8a0903cd0f5e2a081dd112a05021decb090a8e2c021d4c02b015e0e96007807a82830e940a085411849079e0f3858f0752303460c854d18050ed62a087550e9a04dc39886a722650ea61d485590a86304a1d4cc050a8e30021d2c1e70b1e0e8c60c8c0d0aaa2a621d1c39f153e151c54b439f8a921584609414183ce163c0a0839f0ab613221cfca970a862a4a1c5c5b10b5218a20f3c38b09420e7c0f38593095e114c22584d119510e2e2508a2307150e7e0f38593095e0e2c6bd84d108b232920f3c75f0e9a19a43af874d03ce19b21cec0071965079e2c981e709610e4e2d3918287170e2c22b84511af50e2e6c2844b1b2105062c78141154a2a642a58aac8283163c2a781411805057e06e813f045640e40af43638d561a742db435586b619541ae4353871a01e21a8d1f70369026604c861105290cf60c2859a8677080489c81b2865b033400d4307830e15dc44a4303814e02a40a243018202130a17bc0330143023405042e5a1da007216fc7590e961b9a164c5dd0bc10aae1559092855b0f8466490fb01ad0aae15882b31d790a2e10d821706f2229a144c1db115509be0ff843c84d30de41aa42678c7e1ef212fc5bf04d1093e27a8bb683f707ec3da414d829a14fa11ac77904dd00160028cd6845b00146974221800a362a10fc005194d08160028d8e839b00146bc41a1800a36220cfc2c7002645820bfc307059105ee01285ca82c30b9441e415f86da462a0a0c5650bf903761af89e081ab031443340b79cde0a8c72b4019800a355a009c013042e08646aa80b7002600640bd84b4816f004c05b80d512ae05040af849502f6230206ac0b702c2004c06a821b042e08644ab89db21860b5c45786310e961d4c46081d903a20ef495a88b7042a086445d81ff05ee0efc7c68f19054e08d206ac0d502c2004c10b821913b60b5c3a581d101ba0fcc46a40dd802603544ed87591f4e085c3a580d3042a037447a8393122609fa06ec013016e035406e8d69042a085c1c6838f118e49fc48840dd93b6086410b82d703a2491a06ac0b703fa004c06a80dd05f60f6400980b701aa037417d821b04323edc1cf8f8c81bb0e741f1815f02f603744ed87591f4e23e46eb835f06c2232449585150816248a06ac013016e035410d82170432276c86182d70ea6067c480415f8032085c10c90c3123d03560fe82fb07b2006406a88fd042a08640bf815f05560af4786417f842a086415482bb1e1902de0098019123a058446b817b124e18cc2c6821b042e08644ab89db05ae22fc0a087590e961d4c05b81d903a23e9c1de88f711fe05fc95a890c82ff0f5c10d821704320bec3bb81fb1f6e3e347b783a3074a0cec19e90dc82f7085c10c90c282c3004c10b82192186004c00c895702c205ec0a088c1092a247a0bdc215042e099a0b0c01312ae085410b892704ce0506009801902c2050445f41618026006425484971239050624988bc81bb243c1df890081ab086c10c83b5076e07643a982de819f097c32e8db88033033c32482de802f129409240138026085410c8019002e138c06a829b01b9035610a8219015744f479a4019842a086400c8077013b396c14f8f0a80ef0a6c1588e708033085410c8c2e802f16ac2d980170c51004e00988e1077e0f3446f891511e5005e00988e10436005c2d980191196238c2c287e507561cfc46f88ed11ca11143bc81ff090e0584475817f0de610ba00cc1930921004e0bd88dd013a231403b88f106ce004c46980ab043608542d585b304320e1c196832b0d1a3c947cb8019054e189c8014077842a085c00988fb11a5004e04e88c502f6237405581cd11be22a41b180d50716093404e88c50156004c10a800d034205049008077116506860558217043206847b4824f1f15068610f82211152073446f80ab02f623741458289053606841028303060208b2102c21b1f69068605582171ed9035610d8215042e08647928fff1f2e03547ba417b86e6086c10b835306a21d2421d409d8436085c04e887711b902765cc8389040a232c0e688df1a0a23cc37688f1041208f4477876f0156027410a85ab0b66085c313861b0e3222443fa83a902f63c1c19c8f2882f702ac4788209071208f4477876f013a073446f8d0511e61bb430d871911221fd42d585b30c4e08140d0817a840b086c10a812d065506860e688df042e232c1d491d306720a6c7b9417b84323e6c14d8fc081ab) (ReplayFast.packedGroup 6 0x502249d2670b5a124a08ec5bf02390b760e8854721590b1e22481d4821f003c087401d8b0615fc272801c84931b0c1bc83d280270b1c00983e103aa0b7422485e3049117960f48248821f001c08745e18e0a1b22299c8d90a45133e1c68d72892f1c0c2db44698a361dec36044498d961b1c2db43f1828a05021a6c3630c06133a177c6070b6d0b9604a8cbe85a7466c6d29127197d0b260e981e501f50ade10081b285631d3c3b08668855f0abc71082b11c350abe157900f084a406a157c2af0563108c2148e1880ef00f403b42af884e4032156c1290fd50a766d28da0813b02743a883d28537025c30b422785be275a0a3c5e30cdd02ae11583f708760d3426485b6813b1a9c3bd872e80f3105c11383f080ef01e415880ab053a01e403b80c3059201e404e807701860ac4055808f05360f8415680ed1bce03bc20b8f33084e3cac01b8146855b01e404e807701860ac4055808f05360f8420b82b701da37d40778f63084e00dc79e81478166359402b91fc813b01e415880ab011e0b94015809d015d043e0088732813b01dc156922505ca0bbc14d80c305ba1b5c04e86ed1e65027614d82b1055a01dc06182dd021e455c32380790156023c86882e5028e3a5c9128753013a1b5c17782b7055e3cf42348f46855b01e4172802b056202ac0478077082e0b44169804b08920ab406b444980f20b9407582e500960ac4055807705a201e401582ef011e0a6c1f08417092e0adc799842308923caa24bc04b00560f847b184231e7a112644487dd21fa106e670847c85df0ac414d8f2f056e3d42172c2b105360b8c15b868f1e650b8e6fa8f5108523d8a15ac1d9056707440db42b189a201e20d5c1af0356050204ec6110892027429986112232027442583b881570a6c35480aa814303bc05042af961e0bbc07e8bcc813b023c308911905ca112203cc29b00ee01e4157809d0fce1a2c1598e5d0562109c6dc42b385360abc6b8809d0d1601dc03c87e7056a0aca04ec29b1ae218cc04e42af853601e415780f68543125c21d833280f30a6c6b8809d0c0e01e42e4867b0dfa093c1ff8629001213bc33288b5197d01e614d82a1056a399c6b880771cc2108c2148e5d1b721724018914b009a01e444442a180ee0a84912829b1ae2027430383e11e660b8c1588de7084e3cac2e484610dfa0b7441f86fb0c520594332801e85c70a6c7998077054248946b88f2f0d1e108c79585c90062452c026807908350a8614d8d711e660a84159cf2b084e182c6f342a185363ccc150809d00ee0b4c1688d710c0e0f8420b85e51aca172437e854321e218a4332870485630a6c157c60b1ae10a8614d8d711e5e1a3c211804b1e561724018914b1aca01e62898078828f1d4c20b802b01d601ac171814707710a6e15982af05420ac474880770536178406182c985ba043c8c1429b855e0a84159902f05363e841588e91011e01dc1f082d105a6178401b82c901da03bc8c18e23016616942d384271836404485d8438859300dc20b901d084610a48088e2300ae17945dc87dd01d643f46708866814300cc16480a100a50ab617c82010559178615982af05360a847d082b1053a3a42150c4d10541126e2e392a687eb171c2f0862c85430fd403b8679244a455c258867900ee0a8430387010df90fd633c82a10c0e0ac415780771d1e0fd424d87e71d161bf43128427147e36fa24dc679044a0fd615782b11d1e099403b86790c7e0a8430383e1082e1c5c383877d0c4a1c042f08e9307ea08ec8b390f109361cc47468a3f231241dc37b8e4487eb19e4312877d00ee18fc15882af07c2105c1fa8dbf084e3a2c6b285e519121c148b345e18c4a1df427987210bc11c5e15086ff8c0e1bf21fac04b07e91bf62e4862c8def137c24e4679854218ce303844085430abc319429f806e02ba14ec0371b6101de03b829f1ae20a8414e82b70cf23c42379c4291ea10a8603b829f1ae23cd415086791e151bb62118f2a830b092c249818524891b7613f8b048d530a7415b8f108cb3008427e409d813a0a7415a8e54853f134403b829f053a0ad432c8e54853f01dc72d829f0cb23c2a347cf2f0852379a345cf33056a399a03bc07705660a6c15784d10cf23e8203bc2af05620acc748865900ed1a261ba8d188d03091c2f1843d144919fe10580f88cf30e4c085465d840e03e232cc6fd176919566d6863b82ce05bc0a0463389a201da318c1e90495183605180ae8bfb1e0437d86250d7a075431d87be8bc307a42db45dd8efa19a22e5d1f702810426084801a8b6716cc73485bb1ccd16ce2df85c31d7116561ee830f0146006a2c9cf2321223ff20c6cff51fba3a0c0c68fee8a5716542958fe68b233c6473d82bb1f89163e38b871520c5161678e8f91054e3fd22bec5c51a5914be354852e831b04040cb8025076a1e8c0914189831a062400d444b88964912112c66b09a21724112454f894647322a6c4a5023d152e79d90e50e8915269058e388a8f049c098819e86230ddc188428f851e06348eb90ae8a871724439405380a6013c0a0453f83b243fc844864108fd140601281972189111601787e0888702540a042c386ea0b0a217c4450886183429d42c981de10ba00fc01f059113ce00f8908899f007c36e42ad803e0ab2264c01f10e912d600f87848243007c09041bf803e)) (q (ReplayFast.packedGroup 6 0x492433440cd82a603341794433974610cc60d45318c7e14c22d7c007083d167e0d880b08ad3004c258455ba3ba16da2acc10d0629126634c859f0d2510ae0fb842a88fb01dc30d865a88e7030c933443d8c3a36621c8d1630e610c3621e8a2a85d70c341c841cf8bd211f20c6c1d7039d01fe24c865e809301fc0c680eb198e0124072802b15ae4934059843919aa134401e83928223194c28e410d821a044216dc2eb05b5078e66c85b10f81070658284a31605063603b860b0062078c51f920b249a00f456b85a709b242ac89284e7031a0704456418d8d0606341b1c45d08a239e20c6c18d1dbd0bae2fa85af17dd0b6e2d78afa83c7078c887868a83c719c4175807f0de2493416d855b04921dec1e981e30d7e0d8c05b42db85d619c403f855b06f21dec0f1924d0ad1078e03f81e305b50d8e3038bb506c60b7c41c41dd83ba2adc2fa8a5c85d70bac03f910b0ab50f3e7408f1f05763f2a175c6710ab211cc35442e985d60f3c5c182e9164916be2f985ef15f90bae17582e914dd164e54d8bc5182a3a6460e4585953617c454e45598ab201fc926855b0ad3020441c8561976a02da2acc39b0696012c1ef85590ab6448c32585c70e4a189a2adc5590c550b6e508804b141e030c16d4559802601fa0e7c1cf0365150e20b854285570aac2c9455780ee1612287c4170a1d124e03b855685a30b44249439f8abe0e7a298c9db24510a3e20b88a2818f031c147431182920c421d8c6850761005629884eb0b4e111c00a85a909a90fa603b83e8837308ac0dc4505a51649d2243c4870ac62ad2274c2b1090e2a92068c0d102810e9600483a489232fb45e1856317a50f0e5e4856115010f0694591b6822304440a042fda00a217c7de42cf87820f0a0f8c1f105fa0b3c35b8ad8878318241e783c115d90f0e53083c314a9121e2b285691875112659089e716222be43748a5a887b306454c86e918050e8e0fc8a1285632a9c10885590ab62a7a131c2631eb9089e2ae855f151d06f66b481bd1ad21df415888210b5e089c1d1869a81e303c4074814087eb17840ea43b9890e047a122c2450a0a090a1d9c67d06650d5605380a9003508ee0a9861083c749340f186fb197d04c609481350035049e09881270035089627b84f50c9501f61ee807c83d3148436684ba838b11242f341bd8f7e1afc1e941b987ee07a20c8c81d022a2052087c4e7197902563a387530ccd004e0de910f0026134411d4013847602dc04a86250026432465f4013847602543128013016e181c36d81c52402105c0de843d0df61af42248354812b08ec37f80b68027043c11d86250efa02dc303866f037a06e433180e90322012c04a86fb00261a0204ac095197d064605b823b0cde043c3be81b901d2181c0de915707e9043e11d80b70c0e19bc20b81bd044a199433180f101d218b451285c7077202548ab810f052e44bc03e84e900de148424883b303223b940a043b9a4ce0fd20dcc23b0c0e06f48be83b9176901f603e81890c7500b620b81b9037600b48fb465d831614e231ccf311c3e09ac81443bf877e0f2c53e43b18762044418a45839cb63cbc22c8f308a17062c3564425884a3fca271c30919b9109670784271fa50d561cd877d037a0d5411d80771c0e3efc6938521084e3eec28581d50cc610a47de4423910e2bba128c17304a108ee11d866a87eb025414a43c79c620f1c82084291c4d0f1e21184251c79025604a863b24990f161e283f514f60f1c54744338c1e07521dcd2670cba493211dc1bd221e0ee411d878100ee45cc334926b09c50ee63458583062e10ec219823b0f0206f46d2865722e60ee414845838d16085411d87810b5e208433486e70c720d8a219c23b0f0206f422291730cd20b7c31c84331aa210ea2c0c5cd080514f600782428a5301dc6498d3f057e33b2282c5a518e90a4614982910b4e002405a44e987be055436681410766075211dc1bd221e08ec1c944ad80ee14f21c9c07709c508ee900868b0476023c07380ef095a0e4c21c852887270e4c60d44ad811e086401b814484770ac42c1865710421a2c25681bd0a0a394427487e70fba220c11d44e9811e13a49468529806e02ca274c08f01ce306c66a85a70b62028432584e90d69141603b835d07363c4c7e082bd1f710a9e03b8d1b1a7e0a9c676443b8a0a01dc294911487eb0efc1e68a7e878b0f2c1e883c5176108ee14982910b5a1bba0dec03d037a134411d41bd8d8a09fc11d841700ee19ac27180e701de023c0de8669230600dc2d380b30216306c11c8439240e421a11dc6c501ee1a2c13f8417016e181c2c083f50cca198c2e490db0dfa19ec199800908762ed411d91668d833f2c7e184271c110a8e03b8f1905463e322c8c0770b2102de03b86c1016e0aec1548f08816f01dc05b46c58d1e0892337caeb0cdd1b0603b8c2e8d5301dc7dc8e7505763c4a347c0ed0c161a2a163c6230c4a43c4163468b80ee20b478a8e77057e3f3233cc77d0c4a063a337c0771a36433464946478fd6357208dcf8902363f02314c76f0db1189e264862887e30394075802b0fb2029c1f8401f8efa007c0ea46178992189a308c0a723f906d605180b2803f007c20f86c522cd05c60b8816d0369160e3be88c28b03074c0f280f28aff139c5cf454789de1602249cc7103a2124a272c0ef01ce) (ReplayFast.packedGroup 6 0x82c08683f300fa1d1c4d680370b4e16a4059810b067e0c52082c01d00d20e6c00983330c960c2412c8077059e10f47e640f39e3a081c7fa405383aa0d2c318401d803a105c02980f3025204d432340f381e60074191831900a601a4009862b020a0bc4163808105a5041600980f30c560074191831900a60b1c095841702721fac0098c650716150a079c01d0646014c34540a18e261272029c053003a105c0798203014103ce00e803306ea03cc009862b01020c8c0098c6504fe215c10940f3803a014c19184170066028410180b3011e0e4a050c03304da03ec15681b480a7007407380ef020a0c8c1ba84170066004c13f82f701421394029801b012212bc0659153059a120206ec7411bd1031e54d84a31531007606380f7007a031c00e84d10e6a133c2b9837500d209fc13680f30fba04540e780ca803b031c01e801d002618ac1ba827f01ee069c13683fd049616b4221401d870e0e3c1ba835b00d2004c13f80f71ba608ac315841b01ba156c00e8233079a0f2c03b8a9f07722a8a00ec55b00ee0e4c1e281571fc6041c00e40dd802618ac10d90850b2601a40098233091218dc06e807702fe0ee45cd421b80ee3f120abc22724b2152c186405580aa055a0c2ce0b084e3f42063c03d06660dd406380130b92110430180130f2231941c5827f05b2092c0038011062a0ae46838da4818f085407780e7007a0ccc086837504fe00dc8c182170b52061418a8239018e006a0c2c5a50b52061418a4215807a1a2a079c38f099e1cd40799006840f0afc73f41f1819a47da0e5c0130909070603490a3035503360348013019a12ba0cec0690a4104ce034852281bf1a2c17280b680ff01fc0e0409785fa095c7f2825d1edd01d6238809702660a22037c0c503e101a606f8075221e037c0ce80e5018601bc0348214833b072c103819d01f1085620384050bbe169c93341cb81be01d488781ca83e3004c25741cb8d1e037e03491c301bd067603491c282e341642fa8e2c82db347c860414f923612ca099c535088d03ce3a48751097a47ca074c1171fc5037e103807d802603cc07b4069840e037c03e8069042a04cc0b6830301d104ce034812f8ba228fa034c07d00d2029c054812f01be081c26891830b562c2c1f88ba3054d01a610380df00fa03a40378069025e13d4277813306a103a6097816d09de133203ec03d09ee053c0b380e901ca01d4037806901be13d41038133066201f451f81b50bb616a41ef831481d3004c0a78207147e182c01e85a701d203e405f80c3018a0a54242852e81d3053c01e860b0bbe03a451f85ab0b4a01d40378069040e004c289816700fa05c45dc84af0bd20b5c29f417182ce1d5c440414f82e2081c06f816d04da338427781d709ce14e426880132306169485d8349029e01dc08b842482e3081c06f828702db13dc0ba40df82e6037c097820702da05c410d830309de460c2d4818103b232b20c0c4b5036e06041bb831482e3037c01e812f09ea0cca0b6c0df09de36940b840df82da037a0bcc1691ec617047b241698b7e16f42dd8f6681e705e407940df86ee0e241c6817302d2145c289835b09ea081c887833301be081c88780f701f608a4164803709a203042ca81bf0725037e88780130906037c0e5819d01e6096406080c30485072e00981ca833b07c43578687023e2bd457e82db0625037e67080370026460c07385a5016612bc92280df033907c61ac81f105aa19da1acc1f10d0e375c16d835915f907c658f8a5b15f22c742f781f0857318ac1c5879105710d662ce831310a22b64442890a81a3105c85280d106b10b1e1d580b6835f02c40d7860c838b189431181c5058d121e8e5908088973acc6e4826b1cc90c3691b844b183d08c60dc824a822f08c408b8a99156a154455642b19fe63c747fb8feb1db616f493d421184220ac424884870619112e91b8ab90abe3142163c3df058d0ff6225839c873f343c1fe4231873e08c2177c66f0a510b460ec82d08213086c084421984320bba050cc71014106161ee8184858f1df4163459584361652055c21b015517f633c866a87af0f741eb42a980ee3f1473d82a91f190eae30383ab23a113a666680b122ee0c521d7c3af03a90a8e1518fc4878713a410842b9a23a0c52118c231078500ee005803b057117d62139034868f0f7c1a384c888f7219c23d8645083d17b62f68fe087cb428439b83e48be73fac76d84df1fed154e7058fd1084e3f9229fc299090111fe0b9838f00910ff620b8c9d07f90a3e0b98048819b033429040cb9a32454c14787dd0b4a032a1e1cc190aa6311a1a4c0e724a90ace23f853f056509c613882651be10b5e8a985e90e6d04563448114844f089c1e140d180a60d24068428fa2a61f74147871b05ad06ce0ec81d10365179e11583f68bc3354c78c8fe504d6382a2d8cf1d1fe609ac70743e5822a090c1f2832d809e1202064c0c90659159e23f80c90b6915963a488cc8ac7065475944e989d2159c2b28b0889d329842b18a5689ab061c29c421189d20842259cb11023e2bca250cf311d82065c72d43b3817a0ecc26a43b78612138c3a883b687af188c2fe43af8c1e0ebc1eb84a0877f0efc2598a808ab7156c5f683d11511156e1e683cb1569135e30f86968887042c1c940938126110a1ecc3d90ab50bce26b87c882a7)))) (q (q (ReplayFast.packedGroup 6 0x57e4d584a51831057603b8ed281ff105c361852d0e7604f411f86ab0d3a125a049c083012500060cb87a90f3a1f3c0bd800100c215f2060c67309be040468e4099807a03fc23985ad0186026403b80c101ca039c05f81d103b205740af8f191e423c5c78f864f089a21bc0b2823907320b420b2c0e500261b720afc0ff08e616b407280c501ce05941e382bd055d057612685eb04b103fe07280e70a5e12b4214849281fb0fe4043878a810701dc01e83f719da08bc0418d45156203fc69c86cf215603f469380831a8a0fdc11583dd0ec21d3c0e981db07be0f6c13f839b00d234ac209825b0bde0c7207fc3f71a72176467685bf2156330c07e8d270106351418d8d25005221043e387890bee1f143e880ff0b9a08ac0f281d307b62ac444c86e318ce09fc4d68c930082334446d8afd12be02143d0408399da42ac661802907ee171469c825510821f2c436815d1a622e9c692867501061a542708d351da20bba041c3f719da34e412a90ab198603f4693822b0ec21d3c1ed808309c2057c034817304fe17bc12d808082bf42ac661808309c234d4367815d23ea34c2041c6cf2156330c1fb8ced1a72095401488410f8a1f8c0ae8d31174e34941828d770cea03fc27387cb10da1f3c2ec85c501fa349c10783df07c20f6c0f389d115661c1c1e481590736057c48384650f86020c1468d1a82bb0fdc6768d3904aa42ac661802910821f343d387c5104e19cc26f849d0602431438385250aaa064c2a38d3481fb34e41ad83f7045607841ee81d303b60f6c12e815d1a4a42ac169831f04fa34ac20982cf0d4e03f4558817485a7057469290ab19862e9c6988d450b7a1b5410d887f0f9e097c01e8cec82bb42ac1fb833905fe0d6c661815d1562351420584d9173e0cc20aeccc307ee09741ad822b03c2074c1ef828118ce05d40ae42cd89a206ea165c71108ae3072164c2c90332065c74742c98ac640a20b6c10102d90ae60cc81951d6d0ace38a8ef480f7013403d42ad848a3b1c0108dec854f0de4468429da1d2482c27380ed015a330432b84b8843b28b42d28bba802b087422d845d053a0ab415382b30eba416482a801507fd0ace81f81e320750ab622d845d053a20cc153c2a70eba3652153c4ef20b1087610e803d1ccd078e00a84eb080a002400581e28543170c4138879054d087610e926c853b1854150821d053a352a153c61f0b310a76768829d08a201dc7f942a1853a1144150803d1eb902f62bc857701790a8614e84551da242a43c9429d80ee3f6a145c5c10ce6137c23b882710f2135a11cc23922f509d61458274852b00c48ef42919b620a260098632850f0f8c17442798406184213ac6c30585096e336803b0cd1024e049829484af004c4d0413580d204d2122c023005237620c7c18f0eee1db460e418f978a1da45e44127866a049c91a411980ee3b82087c03d0c4a28fc0098283007600f451f827f0506100c003877d082e19b40c787010d3e04641a1810e848701dc7f1424183621cd20cfc069016103c60cf80f081e701dc079419f8bce067a11dc4f7241508e6061812a846708cc5908551160508ce2a283bc845300d419a4227803a0a0a10dc6730d21086639584f10936113c5128601069a3172109c5671ba1081e01081ff84d612720fbc02b00f507c63bf877d0e15077694385dc83ab04dc29141cf856643b20e2c74904b507061ff84010b4a16ba0cfc27d0091067620b823b211505fe51284f882af08ac912414d876e14b4142822b0595051e1c0823704ce053416e8073033d04e687b801c826b012407b412b80d2012407d410580d2012207ec3db07be0d72077c0ef178607dc51540ef83fe0e8a03dc04900d201ea065c569095d00ee268803b007a0bba01dc03b019603ba008c00b002201ea077c03b096205cc6d68279244a2ed465880b6819700ac1ce83530751014e1c883328077014c44c803a80a700ec1928053071a0dd4267832f0d4609fc25c86650195014e01d86e30b8e0c9c192841701de0cbc359872b0e4a1c841c4851900a6198c31183f481df00ec25c84f30b8e0c9407740cb8cc6171c20b8a250c5a12c410c83bb0c06454c065832d0c6103be5128219016d014e0dd870b095607741e7403b89a242ac09584b90cca198c01d837504ea105c2e4867b0962001c00582a1066603bc8a981050762014a01dc417215604ac25c86630cca172433d803d000e051c26481d50dfa322437d86f501fa00ea095c67b007a12c400492250ac1045616b853d088d042e71a887d1b91041e0cb8e7c820b0ccc150831507b2447451240fd8666198c332864b068e071437e40ef8432178c1d7408195f632dc58e405581020a7420b80810406007405480e7014e015485284e5087247dc05981bf221e0e4a059c24121a1015604080a701ce02a420b8203003a01a4009839b22da03f43a3874b016647bc44d8439061e02643178055069102ce040801d00d20e6c07e80a701ce02a420b8ae3072609140e080a9082e07c42cd4081803a02cc082808101de3694702811506660a4421d40ef820a0204077831706122b8c1c940ef81de04141998035036a05540ce4081820a02cc04081070216045618b868a821700748878332820f20e442b80350c950416059801d00d2442c1cd40b3803a443c08280fd06e60ccc00984af018a) (q (ReplayFast.packedGroup 6 0x1c6101806900fa0124038806b0a1d011e04f89051b42080c04f80f9017e030c09a80f700e2241402381ef0112042486b81bf0551027e44c91c309a21ac2044c2030112072c062812b01f601ac06280a70152080c20b90ab23fe05fc2cd847b0aee43a40b085ad1771022607c80c5039501160cb8ed8807f19cc15084c0803303b400580ed082e0064015814501ae071c0654019809a0be2006c0af0017022c0468226800b093c005800d003207d400281e11da2470c01e84e70112027c0228d971b36364c01f8254808b0784418882f0f9e02b402285ff1b3d02b60028d09081e36aa022c04503c1027e04481f51da242ac00281e119ce338c66f803f084e334c3ae8cce811307d48e184e71da242ac00281e10b12161c0448c5f19ce336c66f80ed10621c4401f8829015a334a044c1f523863b4404480ed013e470c273803d1da200140f085890b0e33ec6848cfd10621c4401f882919f202b642380ad032615ba04fc1f501da470c2738ed1000a07840788d9b013e364a078c0290b12087c0b6819302b2328204fc1f52386139c8c185a71da200140f0803f008a0a746be40458b120112044c00503c216244228c8118ee0116145881e807f114428f401989b2470a005c00b000a0814160801880170734116803d007e002c12c822104ae0732005c54103c613ac1ff920b080236042d48c6f0016134c213850902d500fe11681cd007e00f415f8cf8807f08b411081cd03c216242c585870eba02240e181c9019610fc01f8c0908ba01146c9828b108501162c585870aea15cc04f403f839200f401f88311052211c0d084ef04b100fe2898d671b2e011468a82170b1a162c2eb8427082231cc01f80310bf2062c88b862f01e1072690588331b2e094463941c38b12162c2c38c3d0eba070a044c03d101620ac424883103420afc04441c3902a00f42c48587181a30c45ce845d0a2231142898a3d0392070c405882b057e20c467d41c989de35aa0e1c3670386072439e8045111a49bc21387b2813f31045558619013e30fc00989b684af11742c38257180508b611081e1045a073212bc5890b16161c60484c5181908b622a858d081a204c4248809105620c42c3822d1b260afc2bf8cfc845b13bc60140458b1a162c022422189b22e7c11081cd045a095c12cc2bf19f9095e5cf8793224a1c3c2d4800b09a6142415f8d0319ea109c631422d839a078426c8b9f215608b426f82bf19f509566be875d04a3109c6b3422d9066336a110c4d903c213840e68b9f21560afc65d421f904a20c20e6c00500ee35020d0c45d101105ae6b181e31ad5022667c8cfd03c633ea00fc16b0092133c299400d80ee3252002c00500ee34ea002c7f9045a07842688255000a469c26c867b001a0024003803d0b9228fc23085890b0e28e400f81cd011233e40d08cfc839b16242c38c6f18ee0686229856c8113162420787c5104e11dc12885890f8a209c23b880f1002114c2738d92803f328c6468c5b081e1f1440784270112327c64886070f220a5c31686fb003d00162e4821f039a001451c8220800b16242c384531002204c41588490342001427087fc83431fec27684d91062068212ac1e100ee1724302862d1a761c1c3058c690ff200f48d384e7198a33bc26c82071a6509462738d7c845b01dc66241f580ee08b20f0c0771a8d026603480490406026204ac09521a5060601581e080e706040b2406d882e01cc03680b4838f105c23a804d0169058e03181f510a2214c3d7879f02c6071c093409981ee004c315809901f508c640288550a9d06e60dc82310b6e4444309422b8be608ac76c84db0231092673581971ec108be7aa81971d9108ae2f984dd09c23fc2041c0830ab1089e04186548433020c11341f9810608620cec08303390076041801c80ab020c02a41af810606ba068c08301a106ae04181aa821b020c08641f7810609e20dac0830369079e04184e4803f020c00f41e581061792090c083024106fe04181be83b7020c41140a38106028a0cfc0831935011e041804682ff020c87e4141810605020a8c2fb09520f9a093c1f5239102ae5cc86c322be0e14093878101560c7c37340ab8e86054432586ab0d4e049c3c083d5082e05fc8af81270e8605443258781082e0f543559147015613e20a8c6c3070a049c3c0915f06421b9a093c0830d860e141e98743033e012c0a88069082e07dc1d287ef024e1aac37086170d15067e0f287430d86138c1c283110a2a35941e983c50d81054603486c3070a05448af81e7063e0a0c039827502920c840ed819f04e612e42c841db8106080405181da83cf457c361838502a209340f287430a2e138c0a483370d9e092428a8d6515c2079c1e2812d062209dc19a41e780d205647dc8fcf1f963f0c7e383710b7a1e5c43f842704363824630815c83cb01a438587b918f105d603b8f1f057a3fe20b7c2570909059e0fc81ed1531037624685ef0946037205ac0830402172a04bc615247d024e70487251c261acc15e8b9f1bc50046126817500920044128407b806201ea008c17503a6024c9128175005e09340248069002214c404b4093810609340ba804902de00bc05a85a702ce024c24780690c1a10ea04bc24d02ea012403484b72102025a0f0c0830c19076e100850e83a709341474175807a09620b2c03d0665) (ReplayFast.packedGroup 6 0x2a6c54c807700ca29dc1af8231085501e61f78a9c80cb01e454e809300c201e4041806480f32a7436180a3139e2a6403b8a810152047c1f38369077e295c296813d04d203fc11f870303ae01e2054c061018d028e54e80ab14ee2a640308a9b00d2251c25481fd153a145454a81430d7612e405d87f1152210245fe80e114d101963f98a9e80c301943468065153a0dfc53b8397139e04fc0098947072a295c030835b153207f403b925d0f561ec43d787e90f3e214425282c5024e433c39c80b915220d040ab8a6880cb2a64009894700ee2a04032835b0a9901960518065152218f44eb8a9c81472a6454087790026251c1628859100e01dc25283e7077e2a7446783d701510196051835b00ca004c4a38a99092a2a043bc81fd153a167442c8807037a02a61f48a9e8147004c4a38a99092a2a0403b811e80cb004c4a38a991502295c3bc807700ca036204fc2611501027654e89d900dd024e3ca894681130d6c1cb837f072a273c53b8a5700c23be2041ca9b153212a403b861b0e0e18ac069923a80fb01dc54c816701b901c654d8077153201b44e7816706de0d9c2468a5714ee18d41bd8a6880df01bc0368a9880df2a6c034894700ee2a640fe80dc80db08241ad823d1536341454f877100d2251c162885310e212942f7847c80a701a44a3807707c6145454e8361153229dc25286cd09c60efc1f3405180923842027c55d1631012e2e1857d0e220bca019d019203e405c797801f8052007a010cedf1fde008401940359cd2393c75e9077003e3ac2019c54104563b7c7fe801f1e4100b67a3801f1dd100ae03b8e7c803f15f43e687a70f8a209c24e84770aaa4312006c02b0019002e005803280370af40ae400b809e006c35986a70d4200d400f8201025a002c1958051009600b42748db10056131a025c12d040247cc44e82b5244644dc051808300561414025835680a304b40058201009e006c00f872b113a060489b400b809e006c359921300360c6c86b837706b60c1c096820102b2013c35986a7006a002c00f917f032601443be872703e2227415a889301460ecc1c99119183633542d683e5225e024c029806d1d7e3c7478b8f1f09ba149c0a78c350be230ca036c06f057a05d476f86d100d901be7e5815d04d601b6080811c80a73c6c7e382bd1fdd014600d831b21ae013c01a8051099647cc219839280a3013c27d801a809f00d40198201025a0adc8b780de806b002c00d841722fe1114194832510d61f8435386b3063e0cec45281b3000e002428e90d703f21c9c39190cb03ca0d7403b8cd50235002e0058033865e006a005c01b00161cac0bb4005800a218a017c00510c9002e00d86b300361a9c2918177025a002c0c681b300da0e3419d400b871a002c01592728017007c2cf8201005a006c1ce87230e4e105c6d880af012200bc2e786a10372002c140402f803e02bc0058282803700bc00d8579006604b401a872911b200bc2bc8bbd0065011e01e83348067006c19a802f0af22e7a017c02f059a1cd2017c735026e2aa200dc01b005e06ec2bc80328037011c017816500360dd400f803700a2013c3c14051806e36c48c284e8806700cc679801a808f077400d810f242500ce1c7801a805f006c09b84ce805b1c7c0a4802b035d006e019802d082e011c0968201056e06ec0b2833b066a044c0c18579017a00bc338801b038a0274026814a808f011c09b803308d2148a023c033221e0cd201ac09d0a4500ce01a8033003e00ec18c803d005a16440238701058d011e01e80350066007c01d802d0632435c24382c6806b00f4016868b006a00b401e801f0076188c20b85fd0e020eb414980b6806b059401681bb017a00f400f917f0e0e064c019803b0e1609cc01a4033842a00b601b80470af200b490981dc805b00cc0b2803d005a007c0278db10725011e0198165007a00b400f8735008e013e148838b09d1011e3be8ccd00a500d678c8ed70bda3fa2019c13724260902016c01f082e00b40ec81d103be00cc01a8047035e06da023c08b036204c42b2804f078100d6019802d011607440ec801f082e00d40d8812906321f5c2b280c901a100d61bc8377006600b404581d103b2105c0b281b7061615dc2bc801b00a20442019c02d03be07440ec802b006600d4188864b036e0a9c173402d808e00b40198228805b105c016804723ee01bc038815500fa06c42bc81650a3a0d3c1e9407d82aa227409b851a80e306ac0a08735035a268a037c1490169011e1bc837703aa00f400f816505d6192c1a2830921a201dc0d58ae30e6a00ec00f84170bfa09cc151402d873a007e0098203008e007c05480a701ce01bc20b802d067a01c403e873502ca159419a838b01060b0c8c0407d8d66473a038c06f005a007c1018893008e03b4038807d003a1acc099407d80de080c449802d00e2166c0c3833d003e105c1aa804701ce01a48bf839b016601f4359831b0d4a064428e407d803e45fc023806f005a105c101889306aa01a4038803d01da190c0664071807a1dec353837900a500b600f80470352079c101806f01ce067409b802c80df011c00f85790152105c05380e7035618bc016c0690a35007e101807d00e200b42bc8069009201bc394872b003d01be03483a1071e0272016c02d1aba01bc023402d840601a4024806b0059))) (q (q (ReplayFast.packedGroup 6 0x12c15e90268097012c15e8e1c8097012c15e9022809709ac011871104461f2c43686970932168415e8ee3202611442f7804a805f00f40178eeb1c56415413582bd006500be8c185b901361024017805d02324184719810104d627440cc901e80bb102401e809b230616e401782450e2201746ec81ff1ddd01762f0801e805f091482c8e2d20ba3bb41358223040e19cc08089d10f8a1f2c3898ab303da209c43684770982086c0be881b07da068a00ac4ef09ee1364003803d049e01e400a802f1e9a0afc752402f805e3a9c7308dc51d563924135801e805f01dc7f48f190e2201dc2368ed6802b01e400a803d09ee41dc27784e709b2001c127875d0196119c017807d012a0464080819700a2135405180870a4e0ed448b82bf0f3203f46fb805d0149028e03b8fde812b01dc26c84090b821c4404f8f1708da3b5203ec615007a10242d9807d1cbe027c735407d80ee00f474286150b66102404f8e9f00fa025204fc7110ce617ec2938a491026203c436882b109221a427f84c3097e15ac2b886210d6e040c0f987f0805f0fec83b86150812027c2d98dc91d66392c75b8caf0896399474e840f040e0404339820d0bf61f143e7870d0e122acc3e1882702b6174c2ea84c10a0e20ec017409f87f6185415f81791eba3b2c6f88f611e86040433985fb010e1034409882b0982140c6b28f03012f083c90d407989de139c01e80791d5a0afc7aa4079807a139c003809700f2027c3ae82bf1e8101e600384e7007a025c03c809f857e3d2a03cc24f09ce13dc00a803d09de01e404b80870bf618540b49077057e3d6c11787110196119c21b8817101e1e7443480a501a612e43268620812f00f473182bd1d19005627784e7000e0054029c05308a2117474d875d1d45014e756905308aa1d748244015849e00f427b84d9000e014c204801508a2117404a809700fa397c3ae8e6080fb01f400f40979d561d7475040959c921d74723407d819e09ac3ee8dc508de370a029c24f007a102400a84f709de1364003805308aa0afc7a6875d1e85014e6e48e4b1d6e399430f8206800f001c04b8272807f0a542898092800f05bc029807d000e13bc27b84d9007a093c04a8503082a482451f803100f616ac04f845b08ae39947258eb7020200fa04fc09d049a004c01c80770c2a010e02182ab01e6065c00f8e56813b080c1a8409580a6120c07b8093947e16945dc40538906001c30a866b00a6460c2d290bb0b56169c01b84ef007a093c0b78273012a0864026809303b603ac0c486490532155a04ac03d00f601fc044c0770b61014e8c185b900fa001c27b84d9007a093c03b80531e3e3b747fd801f02021c443398599002221e46b2882710c1014e22b8077230616ac2d385a5006e01f400384ef09ee136430a824f0c9e025404e8089183a002c2148bf7012638546ea801f049a004442b8052812742ec2418092813b193c22b80772306169485d85ab006e185412787070e2248fc2148e15009a361c1398c0f0316076a04ac077230616942d585a7006e001c277803d049e3c8c327845700ee42ec24186150e220224165842917ee378c049c04d1b0e09cc0ed850b01a902262418013012a057a03ec00709ce120c30a807d010601dc7f684291c19020e8c185a5217616ac2d3803709de139c127804d1772361c2898511052a03940ed81f70316142c06a8bf700be045c7f5407d800e139c015803d000e139c03b82bf1e3501e603e8f56800f00f4419920b0802001c1ff85a5083e142404191c300f1020e6f784291ead01e603c807d857e3aba03cc429057e371a038c24f20c6416c03884d909ce13dc82b801f1de101c61ff8401106616940038c1120ad01be71b8ddd1c7e007c71d406d8042384a033cf35003e4092032c15d0e260aca030c11507c9014e92291830b4a091a028c05300cd00e603086cf0072295c2c28a9b00a6005c54a86b70c52222c4038065150201444a3848b00de273a028c0610d9e00e452b858500d2273c03b805080cb014c03b81fb0856019201cc053002e2a54030807700da2a0454c8071153609bc01c806580ca251a038c06d1502014c54c8077002615344a3406d80c21b3c04e806c80a701840298a8100e2014c540826100db005c645806080a70d6c030836106da0dac53b89cf14ae2a64034894707c6014c54d81510eca0efc426852d076e1f6c11b828505da29a2029c06100d2251c3b9814714d202e41f18077094a0b141f3884d077e1f6c0a6401780c2005c540806706da014c4e7406780c22a6400b8a8100ee04942a680c70026251a00bc061002e251c0098069153601c403e89ce80a3019c02840179532018403c807106b6005c53b80770ee201b40fe84a5058a08f44e7885303a2018c1b7879f01c6295c05c826714d101e600b8a7700c201dc54c877103fa129416280dd02c62a6c1be89ce802f01e44e78083013e01e44e78069128e018403b8361002e2a62041c079139e01a44a380610d722a6c03785ef094e2a041b082f5153101e60308367027e2a6403087711a7a01f44a380131535018603c894700c2019603489ce80c301941ad8a9900ee018454d808308d62a02041c06115362a640328a9d06fe29dc09f835b072a1e3c52b407980ca0d6c54c806115361dd454e84a904de0224540406580f22a0405189cf00c2) (ReplayFast.packedGroup 6 0x42ac01e80370b020004058889d000a000c41081530f0212ea001c1930e6a12e41398007055a17840014005856a227410080728007000c01980050466163c58d4007998213543a981ce800b3d34776927b20a5000e77881191d8e05740508eea800300048c185a5217616ac8e1803700060134049803f01d603940fb81b48007000c00084d1000a00f4171800715b609943684007849e00f4002800109a2000c171866b1da201c4139821900fd000e0018001230616ac2dc91c309b2134476880372156001c002803d049e1d7400c8021002a41b408c90330332005a00ac015003600940118ecf03323d7a012cddd033238ea011c01500361cd4011802507a21272012c65104d6015c835865d022d00860c980170036005679a902f1c4609ac00a401b80363bdc7678ddd00ca008c0ff401b80363d7c32c8df48037040401489d109fa41ac1358e3a802f38fc7b3906f023209ac93d4015a056019c0ae4003800e001400084d1000500060028007000213bc41991a7000701dc7f740018006000401e90ab0c1641dc8d384d9000e00141278015002e006c01085c50e2a13f424e82bb1b6e09ac726402182320ae408081230f4a1f2c01082bb1b9e09ac75d402190820aec75d401b849e00f485580010c16000c0028007002a005c8d384d902ba040400d8e93206238940cb85bf04d6274200dc4d9007a007c1268597044a428200bc1bb0036005c72d84a100a2114c2c1875d1e59006e08c82491cd6014422c84531ea61d747a44017a0ee005c7668e410b7a066c028845908a6012c3ae8ec4802f13f40cc85bd00a2399c22c84531e9e1d747a2401583760fec2e48403001200f483b91a709b2042c00a8e651e623b2c7b08f5d111e065408086730b7a1e8c028882708ee130429285030b6a35947a18f03010e10c404b4015a0ee102400a815d0c7240b481481010afa127433985c50f8a1f2c559882710da11dc260821b0dd6206c36991211069005600a82bb1d6d005683b8017002a0aec3d28eb30f96103a00bc2bb1c95005686282c907a2081a001c007000601dc7f540038006001c0154003800e000c22c8453002a01dc7f04015800e1d7403b8fd68007001c8558077000601140284003800601dc000800700161bfc1528f8e800701dc003803d1e3500068558007000a00f4127801500023ac48348f591de6138483380031c6e01ec126857d0f9a1e9c3cd8017241600fc069817a802f116422990570eba412a001c03d1eb209ac01e8f590b8a3ac40138ef309c2065c2be89d10f9a000c3cd801720ae1d7482584530376014200bc0db08b20292000c015000e001401e824f1066136427b80011aca024c3289077006a005c7b18ecf1bea3d9c7838673041e010400d8f470eba1bca00dc10107f6021c3c689de802f20cc27b803d09b2001412780150002024c0038d650ca201bc03b8020800320cc27b84d9002a001c002803d049e140c00b802f00023ae46e6826b00690006127803d000a001c00a883309b213dc2818017005e41dc2898025007200b404384530a4e000408c801b0202065c26a83b514521e6403180a48003149c22980870ce6000425f8829102210d4233816f01963bc2016d04f20a209ac0164039849e001400a883309b213dc2818017007a00bc012875d0072116482f826b00e100966ee80251c7d00e63ae883309b200e462c906e807301dc76f80018ce6040400087f6805f39a47678f67004b040433984c1105e1ea42804017906613dc26c8015000a00f41278a3f0062013403d803f0b56093404e801b002e39a47678197004a014422c84531ea21d74016401b9d7a04640cb805108b2114c831875d20a1005e126801f0b46393a00ac007000a00f41278eb51ebe41b483288330ce6136427b8ef520d6040400a8503098220bc3e7840f04be15f471d81d32011005608083fb007a3d7c013820d1aca024c7c282531c7601042be87c5104e02143c384771f62021c29285e92099001e28484e70381001603b8005241600fc00d875d049e1854003870f012628fc2d385ab0b4a013420e850d0a22005c00a83630d0500560028a3f0b5601ec905803f01261434387804d006208ec1278615000e169c2d2841d0a22005c04e80150026093426c803d008600e200dc0050e1e482c01f804d147e16ac1278615000e024c2d385a5083a14342888017007a18542954017818a0134018801903b607dc285818b01aa2fdc02f80e8802b001451f85ab241600fc049821d0e1e08ec0038615002a00640414015809a00c404e8053002e01dc7f581071db1001630a803d000a470c3454005807a093c002801500ee3c8a00ac03d09de001400a80771e3900562738015000a00bc8c185b909ee001c01e801b0eba012a00dc4e7002a001401791830b7213dc26c8007007a102402580cb08ce006c6f58ec50cb23cb2025c2ad1d8e13f4797402f807a01dc78d401b88a2027a002c24f09ee006c00281648037093c27b8046800b093c00384d909ce13dc2778015230600bc3ae85b9007a012c002805d003600a427e801f049a44142cb405d80ee0af47e7400589b2102400282bd205900161fd820d0ce60af40ae8e1f202a18e48148d590202103c2fd82070f8a1f2c42d870d0e12209c43685d30baa130400288371566206c10d404b89b2012c15e90208097)) (q (ReplayFast.packedGroup 5 0x4004803a800b172400283fe8013134401e8289016d001e127803d21560cd2002c483000900060008fe5030a00c43ff803123b6001c0e9823b1dae05cc024827b1e322ac47f4857d0f9621b43e687a70f8a209c7f285bf00523f8400680c109de3f8a003cab11fd204bc78c85c504763b5c7de80311fca097c36a87cb10da086c8ed8fe0800b05bc00384ef09ce00040028007000211e431e82130cd5001e139800302de031433f816f000220f43ac80690006001c005800309ce13bc000816f05c220f43a986450c822ff401e84f505be11fc07a81390a7601fc2238009001e100c12385c90ca2115c129400b8006139c277800102de0b8441e874b0ea610b403b84f709ea002c28882df06b603dc3058031147e0a3c39685ab00d602740c7805100d203bc20c859307d6128c4018805183228ac60487af101a4694330805b181a03d429d400b8eb201a40018001000f07bc25d40058cd6353c29b853b03b2436414d400380060014076920b000200dc38784e72306169c2d5800700160b842c0823b025e0414126816f0486136403b800d9fc23fa478c801f1dad002e1cf90e9020a03b400b806b0315001e00191830b5604bc11d80370b02001408280eb01ca029c84d810d0662000c00291830b56041407580e5014e00dc035817f08fe31f2002c00d0007000c85580370b02011a001ced1000a000c01b85810022002c37c84d10ed6001c0d38ce12321004600280150022470c06584e70026000c07381d7000200dc8c185ab000a062c02c85a70b02007400386df0dca0de403a83e48027338429c4011802a001401b85810006007401e806906b6026c000826d034e005c27383a70b4a004c0088239041608442d8827104c61522009c01307860064210817080330f0c034801302762ff40cf842d03d6082c2118449120608d48c3884f0f6e206422f8463093e2b5452e808115f60a1c0d240178a7614e43a98091107a10ba00ac0370b02000c00e8099000600dc2c084d1003a01dc0028187032600f400990ab2306470c0f385a509b2139c7728011087a01b41584005806e1604001801d0002005400b91830cf6001c06585a706f243a403088b100222fdc00280770849005e00a80370b02000c00e803d0002058400b82030032045c2688734802f058413680170032026408b4019802605c40448420802f00dc00581b4802b13bc603800b0af5001e00180370b0242ac33d8054800700f40018001053e02340458121000e0d941c181e8800f022c047800f04fe00048c185a50496456c25c827300ee154a002c2331602013c58d4003a30616a42d385b92386139c26c84d11da2) (ReplayFast.packedGroup 0 0x3d0006001c345800500ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26176 : (runProg 6 (evenMask 217) (s26176,get4 s26176 0) p26176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h86 h88 h90 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7603,(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z4980,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5797 u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3854,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5139 u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2029,Z6023,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4502,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1247,(R Z5280 u102 102),Z1247,Z1247⟩,⟨(R u98 Z2182 98),(R Z6222 u116 116),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3164 127),Z7181,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4837,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1428,Z5506,Z1428,Z1428⟩,⟨(R Z2399 u102 102),(R Z6619 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3295 127),Z7381,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R Z7719 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z877 22),Z5011,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1817 u97 97),(R Z5819 u112 112),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2774,(R (R Z6836 u94 94) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u22 Z263 22),Z3883,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1080 22),Z5167,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2045,Z6070,Z2045,Z2045⟩,⟨(R u90 Z2998 90),Z7015,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4658 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1324 90),(R Z5309 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6338 u116 116),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3208,(R Z7213 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4868 u102 102),Z694,Z694⟩,⟨Z1454,(R Z5647 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2518 49),(R Z6692 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7442 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7794 u116 116),(R u1 Z91 1)⟩,⟨Z960,Z5049,Z960,Z960⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5859 u112 112),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2846 127),Z6884,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1096 22),(R Z5213 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2107,Z6112,Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z7042 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4753,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,(R Z5455 u102 102),Z1366,Z1366⟩,⟨Z2348,(R Z6395 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7266,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4900 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1503,(R Z5719 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6722,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7510 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3771,(R Z7831 u116 116),Z158⟩,⟨Z981,Z5072,Z981,Z981⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨Z2885,Z6910,Z2885,Z2885⟩⟩,⟨⟨Z377,Z4326,Z377,Z377⟩,⟨(R u22 Z1183 22),Z5245,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2155,Z6156,Z2155,Z2155⟩,⟨(R u108 Z3109 108),(R Z7094 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4783,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1401,Z5481,Z1401,Z1401⟩,⟨Z2364,(R Z6532 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7289,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4925,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5743 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6749,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7546 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7683,(R u65 Z20 65)⟩,⟨(R u79 Z790 79),Z4990,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,(R (R Z5803 u102 102) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1031 22),(R Z5144 u112 112),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2033,Z6032,Z2033,Z2033⟩,⟨Z2961,Z6980,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z4531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),(R Z5284 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2217 108),Z6227,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3182,(R Z7188 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),Z4846,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1432 90),Z5595,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7399 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R (R Z7727 u94 94) u116 116),(R u1 Z43 1)⟩,⟨(R Z913 u86 86),(R Z5024 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1837 36),(R Z5832 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6861,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3915,Z284,Z284⟩,⟨(R u22 Z1084 22),Z5178,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2050,Z6076,Z2050,Z2050⟩,⟨Z3005,Z7020,Z3005,Z3005⟩⟩,⟨⟨(R u90 Z491 90),(R Z4718 u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1334 90),Z5431,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2315,(R Z6356 u88 88),Z2315,Z2315⟩,⟨Z3217,Z7236,Z3217,Z3217⟩⟩,⟨⟨Z702,(R Z4874 u102 102),Z702,Z702⟩,⟨Z1470,(R Z5654 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6702 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z7461,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,Z7804,(R u65 Z116 65)⟩,⟨Z967,(R Z5053 u112 112),Z967,Z967⟩,⟨(R Z1923 u97 97),Z5867,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2852 127),Z6894,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4110,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1135,(R Z5218 u112 112),Z1135,Z1135⟩,⟨Z2115,Z6120,Z2115,Z2115⟩,⟨(R u127 Z3061 127),Z7047,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4760,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨Z2352,(R Z6400 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7271,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4904,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1510,(R Z5724 u102 102),Z1510,Z1510⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6727,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3491,(R (R Z7518 u88 88) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z172,Z3810,Z7842,Z172⟩,⟨Z985,(R Z5093 u102 102),Z985,Z985⟩,⟨Z1978,(R Z5975 u88 88),Z1978,Z1978⟩,⟨(R (R Z2907 u88 88) u116 116),Z6915,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z386,Z4346,Z386,Z386⟩,⟨Z1187,Z5255,Z1187,Z1187⟩,⟨(R u108 Z2165 108),Z6164,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3126 63),Z7150,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4804 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1411,Z5487,Z1411,Z1411⟩,⟨Z2368,Z6586,Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R Z7296 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4934,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1630,(R Z5747 u112 112),Z1630,Z1630⟩,⟨(R u36 Z2655 36),Z6755,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3572,(R Z7551 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7703 u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5000,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,(R Z5809 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5157 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2037 36),Z6043,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2986,(R Z6990 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4546,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),(R Z5294 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2271 108),(R Z6238 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3194,Z7200,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4851,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1436 90),(R Z5604 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6648,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z7407 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3710,(R (R Z7731 u94 94) u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨Z934,(R Z5028 u102 102),Z934,Z934⟩,⟨Z1879,(R Z5843 u112 112),Z1879,Z1879⟩,⟨Z2806,Z6867,Z2806,Z2806⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3983,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1088 22),(R Z5187 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6088,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3009 90),Z7025,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4736,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1338 90),Z5443,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2326,(R Z6378 u88 88),Z2326,Z2326⟩,⟨(R Z3226 u94 94),(R Z7244 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z715,Z4880,Z715,Z715⟩,⟨Z1492,Z5662,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z6708 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3436,Z7484,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7817,(R u65 Z127 65)⟩,⟨Z972,Z5058,Z972,Z972⟩,⟨Z1932,(R Z5871 u112 112),Z1932,Z1932⟩,⟨Z2872,Z6900,Z2872,Z2872⟩⟩,⟨⟨Z349,Z4169,Z349,Z349⟩,⟨Z1167,Z5235,Z1167,Z1167⟩,⟨(R Z2131 u97 97),Z6136,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3075,Z7052,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z555 79),Z4769,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨Z2356,(R Z6484 u116 116),Z2356,Z2356⟩,⟨(R u127 Z3253 127),Z7276,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4913,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1520 22),Z5731,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6731,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3498,(R Z7532 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨Z989,Z5100,Z989,Z989⟩,⟨Z2006,Z6006,Z2006,Z2006⟩,⟨Z2912,(R Z6935 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z397,Z4362,Z397,Z397⟩,⟨(R u22 Z1194 22),Z5260,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u108 Z2174 108),(R Z6192 u94 94),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3139 63),Z7156,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4809 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1418 u26 26),Z5494,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2373,(R Z6592 u116 116),Z2373,Z2373⟩,⟨(R u63 Z3270 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4955,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1655 u94 94),Z5751,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z6760,Z2665,Z2665⟩,⟨Z3579,(R Z7556 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7714 u94 94),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5007,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5813 u102 102) u112 112),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2767,(R Z6830 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,(R (R Z5161 u102 102) u112 112),Z1075,Z1075⟩,⟨(R u36 Z2041 36),Z6056,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2991 u26 26),Z7007,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z463,(R (R Z4606 u102 102) u112 112),Z463,Z463⟩,⟨(R u90 Z1317 90),(R Z5303 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6286,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3199,(R Z7208 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z4855 u112 112),Z690,Z690⟩,⟨Z1440,(R Z5622 u102 102),Z1440,Z1440⟩,⟨(R Z2477 u44 44),(R Z6664 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3372,Z7427,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,Z7780,(R u65 Z69 65)⟩,⟨Z949,Z5041,Z949,Z949⟩,⟨Z1896,(R Z5847 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R Z6878 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4003,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1092 22),Z5192,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6100,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3025 63),(R Z7034 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4748,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1343,(R Z5450 u112 112),Z1343,Z1343⟩,⟨Z2343,(R (R Z6390 u88 88) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3233 63),Z7258,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4894 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),(R Z5702 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2541,Z6714,Z2541,Z2541⟩,⟨Z3454,(R (R Z7501 u88 88) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7827 u116 116),Z139⟩,⟨Z976,Z5066,Z976,Z976⟩,⟨Z1939,Z5954,Z1939,Z1939⟩,⟨Z2880,Z6905,Z2880,Z2880⟩⟩,⟨⟨Z365,Z4242,Z365,Z365⟩,⟨(R Z1177 u88 88),Z5241,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,Z6144,Z2136,Z2136⟩,⟨(R Z3096 u44 44),(R Z7089 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨Z1393,(R (R Z5477 u102 102) u112 112),Z1393,Z1393⟩,⟨Z2360,(R Z6517 u94 94),Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7281,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5738,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6741,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,(R Z7542 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3842,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1004,Z5124,Z1004,Z1004⟩,⟨Z2024,(R Z6018 u116 116),Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R Z6951 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4458,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u22 Z1198 22),(R Z5264 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u108 Z2178 108),Z6203,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),Z7172,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4826,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1424 90),Z5501,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2393,Z6603,Z2393,Z2393⟩,⟨(R u63 Z3274 63),(R Z7340 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4962 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5792 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6765 u88 88),Z2700,Z2700⟩,⟨Z3595,(R (R Z7564 u88 88) u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7641 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4987 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z5798 u102 102) u112 112),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R Z6779 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R (R Z1022 u88 88) u116 116),Z5140,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2030,Z6024,Z2030,Z2030⟩,⟨(R u113 Z2955 113),(R Z6957 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4518 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1248,(R (R Z5281 u102 102) u112 112),Z1248,Z1248⟩,⟨Z2189,(R Z6223 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7184,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4838,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,Z5507,Z1429,Z1429⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6620 u116 116),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7392 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R (R Z7720 u94 94) u116 116),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R Z5021 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1824 36),(R Z5824 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2781,(R Z6837 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u22 Z267 22),Z3884,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1081 22),Z5171,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u36 Z2047 36),Z6071,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u90 Z3001 90),Z7016,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4682,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1328 90),Z5310,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6340 u116 116),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3209,(R Z7214 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4870 u102 102),Z695,Z695⟩,⟨Z1464,(R Z5649 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7443 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,Z7796,(R u1 Z92 1)⟩,⟨Z964,Z5050,Z964,Z964⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5863 u112 112),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6887 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1100 22),Z5214,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2108,(R Z6114 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7044,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4755,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z5456,Z1369,Z1369⟩,⟨Z2349,(R Z6396 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z7268,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4901,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1504,(R (R Z5721 u102 102) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6723,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R (R Z7513 u88 88) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,Z7832,(R u36 Z159 36)⟩,⟨Z982,Z5089,Z982,Z982⟩,⟨(R Z1949 u34 34),Z5963,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2888,Z6911,Z2888,Z2888⟩⟩,⟨⟨Z378,(R Z4334 u102 102),Z378,Z378⟩,⟨(R u22 Z1184 22),Z5246,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z6159 u116 116),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u108 Z3113 108),(R Z7122 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4800,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1402,Z5483,Z1402,Z1402⟩,⟨Z2365,Z6571,Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R Z7290 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4926,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1606,Z5744,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6750 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z7548 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7685 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4991,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),(R Z5804 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),(R Z6799 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1032 22),Z5145,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2034,Z6034,Z2034,Z2034⟩,⟨Z2965,(R Z6983 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4534,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),Z5285,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2223 108),Z6228,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3184,(R Z7191 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z657 79),Z4847,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1433 90),(R Z5599 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6639,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R (R Z7400 u88 88) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z7728 u94 94),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5025 u102 102) u112 112),Z917,Z917⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5833 u112 112),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6863,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3978,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1085 22),(R Z5179 u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2054,Z6079,Z2054,Z2054⟩,⟨(R u90 Z3006 90),Z7021,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4722,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5432,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2318,(R (R Z6358 u88 88) u94 94),Z2318,Z2318⟩,⟨Z3220,(R Z7239 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z706,(R Z4875 u102 102),Z706,Z706⟩,⟨Z1471,(R Z5659 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6703 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7466,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7806,(R u65 Z117 65)⟩,⟨Z969,Z5054,Z969,Z969⟩,⟨Z1926,Z5868,Z1926,Z1926⟩,⟨Z2855,Z6897,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1150,Z5219,Z1150,Z1150⟩,⟨Z2121,(R Z6128 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7049,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4764 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1376,(R Z5460 u112 112),Z1376,Z1376⟩,⟨Z2353,Z6436,Z2353,Z2353⟩,⟨(R u127 Z3250 127),Z7272,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4906,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1514 22),(R Z5728 u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2574 113),(R Z6728 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z173,Z3813,(R Z7849 u116 116),Z173⟩,⟨Z986,Z5094,Z986,Z986⟩,⟨Z2001,(R Z5987 u94 94),Z2001,Z2001⟩,⟨(R (R Z2908 u88 88) u116 116),Z6916,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z390,Z4350,Z390,Z390⟩,⟨Z1191,Z5256,Z1191,Z1191⟩,⟨(R u98 Z2167 98),Z6168,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u63 Z3127 63),Z7152,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4805,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1412,(R Z5490 u112 112),Z1412,Z1412⟩,⟨Z2369,Z6587,Z2369,Z2369⟩,⟨(R u63 Z3267 63),(R Z7308 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1631,(R Z5748 u112 112),Z1631,Z1631⟩,⟨Z2656,Z6756,Z2656,Z2656⟩,⟨Z3574,(R Z7553 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7706 u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5003 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R Z5810 u102 102),Z1808,Z1808⟩,⟨Z2750,(R Z6804 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z5158 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2038,(R Z6046 u88 88),Z2038,Z2038⟩,⟨(R Z2988 u26 26),(R Z6991 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4550,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1271 90),Z5295,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2272 108),(R Z6250 u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3195,(R Z7203 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4852,Z671,Z671⟩,⟨Z1437,Z5605,Z1437,Z1437⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6659,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R (R Z7408 u88 88) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7732 u94 94),(R u65 Z66 65)⟩,⟨Z935,(R Z5032 u112 112),Z935,Z935⟩,⟨Z1892,Z5844,Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6868,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3990,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1089 22),(R Z5188 u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6090 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3010 90),(R Z7031 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4738,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5445 u102 102),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2339,(R Z6379 u88 88),Z2339,Z2339⟩,⟨(R Z3227 u94 94),(R (R Z7245 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z4882,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1493,(R Z5678 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z6711,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z7486 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7819,(R u65 Z128 65)⟩,⟨Z973,Z5061,Z973,Z973⟩,⟨Z1933,Z5872,Z1933,Z1933⟩,⟨Z2875,Z6901,Z2875,Z2875⟩⟩,⟨⟨Z353,Z4194,Z353,Z353⟩,⟨Z1168,Z5236,Z1168,Z1168⟩,⟨(R Z2133 u97 97),Z6139,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3082,(R (R Z7084 u88 88) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),Z4771,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R Z5473 u102 102),Z1389,Z1389⟩,⟨Z2357,Z6488,Z2357,Z2357⟩,⟨(R u127 Z3254 127),Z7277,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5734 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6733,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,(R Z7535 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,⟨Z990,Z5101,Z990,Z990⟩,⟨Z2009,Z6007,Z2009,Z2009⟩,⟨(R u49 Z2920 49),Z6944,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4366,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u22 Z1195 22),Z5261,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u108 Z2175 108),Z6198,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),Z7161,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4810,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u90 Z1421 90),(R Z5495 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2380,Z6594,Z2380,Z2380⟩,⟨(R u63 Z3271 63),(R Z7318 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4957 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5752,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u36 Z2666 36),(R Z6761 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3587,(R (R Z7561 u88 88) u116 116),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3677,(R (R Z7715 u94 94) u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5008 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5814 u102 102),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u22 Z2768 22),(R Z6832 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u22 Z1077 22),(R Z5162 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u36 Z2042 36),(R Z6060 u94 94),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2992,Z7010,Z2992,Z2992⟩⟩,⟨⟨Z472,(R Z4617 u102 102),Z472,Z472⟩,⟨(R u90 Z1318 90),Z5306,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6294 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3200,(R Z7209 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4856,Z691,Z691⟩,⟨Z1445,Z5629,Z1445,Z1445⟩,⟨Z2478,Z6667,Z2478,Z2478⟩,⟨Z3378,Z7432,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3722,(R Z7784 u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨Z950,Z5044,Z950,Z950⟩,⟨Z1897,(R Z5849 u112 112),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6879,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1093 22),Z5209,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2083,Z6103,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7035 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z507,Z4749,Z507,Z507⟩,⟨Z1355,Z5451,Z1355,Z1355⟩,⟨Z2344,(R (R Z6391 u88 88) u116 116),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z7262 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4897,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1497 u94 94),(R Z5703 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2542 49),Z6715,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7503 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7828,Z141⟩,⟨Z977,(R Z5069 u112 112),Z977,Z977⟩,⟨Z1940,Z5955,Z1940,Z1940⟩,⟨Z2882,(R Z6906 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z366,Z4247,Z366,Z366⟩,⟨(R Z1179 u88 88),Z5242,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z6147,Z2142,Z2142⟩,⟨(R Z3097 u44 44),(R Z7091 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z567,(R Z4780 u112 112),Z567,Z567⟩,⟨Z1394,(R Z5478 u102 102),Z1394,Z1394⟩,⟨Z2361,(R Z6520 u94 94),Z2361,Z2361⟩,⟨(R u127 Z3258 127),Z7282,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4920,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5740,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6744,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R (R Z7543 u88 88) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3847,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1010,Z5127,Z1010,Z1010⟩,⟨Z2025,(R Z6019 u116 116),Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R Z6952 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4470,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1202,Z5265,Z1202,Z1202⟩,⟨(R u98 Z2179 98),Z6211,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u127 Z3154 127),(R Z7174 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4827,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1425,(R Z5503 u112 112),Z1425,Z1425⟩,⟨(R (R Z2395 u102 102) u112 112),Z6604,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4963,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5793 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6768 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R (R Z7565 u88 88) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7670 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4988,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5801 u102 102),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2732 113),Z6791,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z5142,Z1023,Z1023⟩,⟨(R u36 Z2031 36),Z6027,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2956 113),(R Z6958 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4522,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5282 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2212 u44 44),(R Z6224 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7185 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4841,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,Z5508,Z1430,Z1430⟩,⟨Z2401,Z6624,Z2401,Z2401⟩,⟨(R u127 Z3299 127),Z7393,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7721 u94 94),(R u1 Z40 1)⟩,⟨(R u90 Z904 90),(R Z5022 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1825 36),Z5825,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2790,(R Z6838 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨(R u22 Z1082 22),(R Z5174 u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u36 Z2048 36),Z6072,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3002,Z7018,Z3002,Z3002⟩⟩,⟨⟨(R Z485 u26 26),(R Z4694 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1329 90),Z5311,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2295,(R Z6350 u88 88),Z2295,Z2295⟩,⟨Z3214,(R Z7227 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z696,(R (R Z4872 u102 102) u112 112),Z696,Z696⟩,⟨Z1465,Z5650,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7454,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3743,Z7799,(R u1 Z104 1)⟩,⟨Z965,(R Z5051 u112 112),Z965,Z965⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5864 u112 112),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),(R Z6890 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4062,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1101 22),Z5215,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2110,(R Z6115 u88 88),Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z7045,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4757,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2350,(R Z6398 u88 88),Z2350,Z2350⟩,⟨(R u63 Z3247 63),(R Z7269 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4902,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1508 22),(R Z5722 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2550 49),Z6724,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R (R Z7515 u88 88) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3774,Z7838,(R u36 Z160 36)⟩,⟨Z983,Z5090,Z983,Z983⟩,⟨(R Z1950 u34 34),Z5970,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2899,Z6913,Z2899,Z2899⟩⟩,⟨⟨Z380,Z4338,Z380,Z380⟩,⟨(R u22 Z1185 22),Z5247,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u108 Z2163 108),(R Z6160 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),(R Z7126 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4801,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1403,(R Z5484 u112 112),Z1403,Z1403⟩,⟨Z2366,Z6578,Z2366,Z2366⟩,⟨Z3264,(R Z7291 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R Z4928 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1617,Z5745,Z1617,Z1617⟩,⟨(R u113 Z2636 113),Z6752,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R (R Z7549 u88 88) u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R Z7698 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4997,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1773 36),(R (R Z5807 u102 102) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2743 113),(R Z6800 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1038,Z5146,Z1038,Z1038⟩,⟨(R u36 Z2035 36),Z6035,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2976,(R Z6986 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),(R Z4538 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),(R Z5288 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2224 108),Z6231,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,Z7195,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),Z4848,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1434 90),Z5601,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6644 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7404 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,(R Z7729 u94 94),(R u65 Z63 65)⟩,⟨Z925,(R Z5026 u102 102),Z925,Z925⟩,⟨Z1871,(R Z5834 u112 112),Z1871,Z1871⟩,⟨(R (R Z2804 u86 86) u102 102),Z6865,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3981,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1086 22),(R Z5183 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2066,Z6080,Z2066,Z2066⟩,⟨(R u90 Z3007 90),Z7023,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4733,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5439 u112 112),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2319,(R (R Z6360 u88 88) u94 94),Z2319,Z2319⟩,⟨Z3224,(R Z7240 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z708,Z4877,Z708,Z708⟩,⟨Z1490,Z5660,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6704 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7471 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7813,(R u65 Z118 65)⟩,⟨Z970,Z5055,Z970,Z970⟩,⟨Z1927,(R Z5869 u112 112),Z1927,Z1927⟩,⟨Z2859,(R Z6898 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1153,Z5220,Z1153,Z1153⟩,⟨Z2125,Z6134,Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z7050 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨Z2354,Z6464,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z7274,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4910,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1515 22),Z5729,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6729,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3495,(R (R Z7520 u88 88) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z7851,Z175⟩,⟨Z987,(R Z5098 u112 112),Z987,Z987⟩,⟨Z2002,Z5995,Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6929 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z392,(R Z4354 u112 112),Z392,Z392⟩,⟨Z1192,Z5257,Z1192,Z1192⟩,⟨(R u98 Z2171 98),(R Z6178 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u63 Z3128 63),Z7154,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4806,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1413,Z5491,Z1413,Z1413⟩,⟨Z2370,Z6588,Z2370,Z2370⟩,⟨(R u63 Z3268 63),(R (R Z7309 u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4936,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5749 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u36 Z2661 36),Z6757,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3575,(R (R Z7554 u88 88) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7708 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5004,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,(R (R Z5811 u102 102) u112 112),Z1809,Z1809⟩,⟨Z2753,(R Z6805 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R Z5159 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2039,(R Z6047 u88 88),Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z7002,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4593 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1287,Z5297,Z1287,Z1287⟩,⟨(R u108 Z2278 108),Z6271,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,(R (R Z7204 u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z688,Z4853,Z688,Z688⟩,⟨Z1438,Z5606,Z1438,Z1438⟩,⟨(R Z2475 u44 44),(R Z6662 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3327,(R Z7409 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7778,(R u65 Z67 65)⟩,⟨Z940,Z5033,Z940,Z940⟩,⟨Z1893,Z5845,Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4001,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1090 22),(R Z5189 u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6091 u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3012,Z7032,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z502 90),Z4740,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5446,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2341,(R Z6386 u88 88),Z2341,Z2341⟩,⟨(R Z3228 u94 94),(R Z7246 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z719,Z4888,Z719,Z719⟩,⟨(R Z1494 u94 94),Z5685,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2538 113),Z6712,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R (R Z7490 u88 88) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7820 u116 116),(R u65 Z129 65)⟩,⟨Z974,Z5062,Z974,Z974⟩,⟨Z1934,Z5931,Z1934,Z1934⟩,⟨Z2877,Z6902,Z2877,Z2877⟩⟩,⟨⟨Z356,Z4210,Z356,Z356⟩,⟨Z1171,(R Z5238 u102 102),Z1171,Z1171⟩,⟨(R Z2134 u97 97),Z6140,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3086,(R Z7087 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),Z4772,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R Z5474 u102 102),Z1390,Z1390⟩,⟨Z2358,(R Z6504 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7279,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4917 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5735,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6734 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,(R Z7537 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z184,Z3831,Z184,Z184⟩,⟨Z998,Z5116,Z998,Z998⟩,⟨Z2010,Z6014,Z2010,Z2010⟩,⟨(R u49 Z2921 49),(R Z6947 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z401,Z4426,Z401,Z401⟩,⟨(R u22 Z1196 22),Z5262,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6199,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u127 Z3151 127),Z7168,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z612,Z4811,Z612,Z612⟩,⟨(R u90 Z1422 90),(R Z5499 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2381,Z6595,Z2381,Z2381⟩,⟨(R u63 Z3272 63),(R Z7332 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4958,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),(R Z5790 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2667 36),Z6762,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3589,(R Z7562 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3680,(R Z7716 u94 94),Z35⟩,⟨Z864,Z5009,Z864,Z864⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5815 u102 102),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u22 Z2769 22),(R Z6833 u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3881,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1078 22),(R Z5163 u102 102),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u36 Z2043 36),Z6066,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u90 Z2995 90),Z7012,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4634 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1322 90),(R Z5307 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6314,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3201,(R Z7211 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z692,Z4857,Z692,Z692⟩,⟨Z1447,(R Z5643 u112 112),Z1447,Z1447⟩,⟨(R Z2479 u44 44),(R Z6690 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3380,(R Z7437 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3733,Z7785,(R u98 (R u65 Z71 65) 98)⟩,⟨Z951,(R Z5047 u112 112),Z951,Z951⟩,⟨Z1911,(R Z5853 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z6881 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4018,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1094 22),Z5210,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2084,Z6104,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7036,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4750,Z512,Z512⟩,⟨Z1356,Z5452,Z1356,Z1356⟩,⟨Z2345,(R (R Z6392 u88 88) u116 116),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z7263,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4898 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1499,Z5705,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6719,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7505 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3767,Z7829,(R u36 Z148 36)⟩,⟨Z979,Z5070,Z979,Z979⟩,⟨Z1944,Z5958,Z1944,Z1944⟩,⟨Z2883,Z6908,Z2883,Z2883⟩⟩,⟨⟨Z372,Z4318,Z372,Z372⟩,⟨(R Z1180 u88 88),(R Z5243 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z6148,Z2143,Z2143⟩,⟨(R u108 Z3100 108),(R (R Z7092 u88 88) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z579,Z4781,Z579,Z579⟩,⟨Z1399,(R Z5479 u102 102),Z1399,Z1399⟩,⟨Z2362,(R (R Z6524 u94 94) u116 116),Z2362,Z2362⟩,⟨(R u127 Z3259 127),(R Z7287 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4922,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5741,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6746,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7544 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3848,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5129 u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2027,(R Z6020 u116 116),Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z6953 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4482,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1207,Z5266,Z1207,Z1207⟩,⟨(R u98 Z2180 98),Z6219,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z3162 127),Z7176,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4834 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1426,(R Z5504 u112 112),Z1426,Z1426⟩,⟨(R (R Z2396 u102 102) u112 112),Z6607,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7351 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4964,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u98 Z1758 98),(R Z5794 u102 102),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2707 49),Z6775,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7566 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7671,(R u65 Z19 65)⟩,⟨(R u79 Z789 79),Z4989,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5802 u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2733 113),(R Z6794 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1025 22),Z5143,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2032,Z6030,Z2032,Z2032⟩,⟨(R u113 Z2958 113),Z6975,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4527,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z5283 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2214 u44 44),Z6225,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7186,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4845 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1431 90),Z5587,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7395 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7722 u94 94),(R u1 Z41 1)⟩,⟨(R u90 Z905 90),(R Z5023 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1828 36),(R Z5828 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z6854,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨(R u22 Z1083 22),Z5177,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u36 Z2049 36),Z6075,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z3004 90),(R Z7019 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4710 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1330 90),Z5312,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2300,(R Z6354 u88 88),Z2300,Z2300⟩,⟨Z3215,(R Z7235 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z697,(R Z4873 u102 102),Z697,Z697⟩,⟨Z1469,Z5651,Z1469,Z1469⟩,⟨(R u113 Z2526 113),(R Z6701 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7459,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,Z7801,(R u65 Z115 65)⟩,⟨Z966,(R Z5052 u112 112),Z966,Z966⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5865 u112 112),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),Z6893,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4078,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨Z2112,(R Z6116 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3057 127),Z7046,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4759 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1371,Z5458,Z1371,Z1371⟩,⟨Z2351,(R Z6399 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7270,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4903,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1509 22),(R Z5723 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2572 113),Z6725,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,(R (R Z7516 u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3794,(R Z7840 u116 116),(R u36 Z161 36)⟩,⟨Z984,Z5091,Z984,Z984⟩,⟨Z1977,(R Z5974 u88 88),Z1977,Z1977⟩,⟨(R Z2906 u116 116),(R Z6914 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z383,Z4342,Z383,Z383⟩,⟨(R u22 Z1186 22),(R Z5254 u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6163,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R Z3119 u116 116),Z7143,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u108 Z600 108),Z4802,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1404,Z5486,Z1404,Z1404⟩,⟨Z2367,Z6579,Z2367,Z2367⟩,⟨(R u63 Z3265 63),Z7292,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4933 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,Z5746,Z1629,Z1629⟩,⟨(R Z2645 u116 116),(R Z6753 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3561,(R Z7550 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7702 u94 94) u116 116),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4999,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1774 36),(R Z5808 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2744 113),(R Z6802 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z5147,Z1063,Z1063⟩,⟨(R u36 Z2036 36),Z6042,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2977,(R (R Z6989 u94 94) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),Z4542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),Z5289,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z3190,(R Z7199 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),(R Z4850 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1435 90),Z5603,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6647,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7405 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3706,(R (R Z7730 u94 94) u116 116),(R u65 Z64 65)⟩,⟨Z926,(R Z5027 u102 102),Z926,Z926⟩,⟨Z1873,Z5835,Z1873,Z1873⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6866 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3982,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1087 22),Z5186,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6085,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z3008,(R Z7024 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z498,Z4734,Z498,Z498⟩,⟨(R (R u90 Z1337 90) u94 94),Z5440,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2321,(R Z6375 u88 88),Z2321,Z2321⟩,⟨(R Z3225 u94 94),(R Z7241 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z712,(R Z4879 u112 112),Z712,Z712⟩,⟨Z1491,Z5661,Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z6707 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7472,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7815 u116 116),(R u65 Z126 65)⟩,⟨Z971,Z5056,Z971,Z971⟩,⟨Z1928,(R Z5870 u112 112),Z1928,Z1928⟩,⟨Z2871,Z6899,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z346 79),(R Z4154 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1155,Z5221,Z1155,Z1155⟩,⟨(R Z2130 u97 97),Z6135,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3071,Z7051,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4766,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨Z2355,Z6480,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z7275 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4912 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,Z5730,Z1516,Z1516⟩,⟨(R u113 Z2576 113),Z6730,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,(R (R Z7521 u88 88) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z178,Z3828,(R Z7852 u116 116),Z178⟩,⟨Z988,Z5099,Z988,Z988⟩,⟨Z2004,Z5999,Z2004,Z2004⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6932 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z394,Z4358,Z394,Z394⟩,⟨(R u22 Z1193 22),(R Z5259 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z6179 u88 88),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u63 Z3137 63),(R Z7155 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4808,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨Z2371,(R Z6591 u116 116),Z2371,Z2371⟩,⟨(R u63 Z3269 63),(R Z7313 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4953,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5750,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u36 Z2664 36),Z6758,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3578,(R Z7555 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7712 u94 94),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5006,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1811,(R (R Z5812 u102 102) u112 112),Z1811,Z1811⟩,⟨(R u22 Z2762 22),(R Z6826 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),(R Z5160 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2040,Z6050,Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z7006 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z459,(R Z4601 u102 102),Z459,Z459⟩,⟨(R u90 Z1316 90),Z5300,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2284 108),Z6280,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3197,(R Z7207 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z689,Z4854,Z689,Z689⟩,⟨Z1439,Z5607,Z1439,Z1439⟩,⟨(R Z2476 u44 44),(R Z6663 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3328,(R Z7423 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3719,(R Z7779 u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨Z948,(R Z5038 u112 112),Z948,Z948⟩,⟨Z1894,Z5846,Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z6872,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨(R u22 Z1091 22),Z5190,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6092 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3024 63),Z7033,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4747 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨Z2342,(R Z6388 u88 88),Z2342,Z2342⟩,⟨(R Z3229 u94 94),(R Z7247 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4890 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),Z5700,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6713,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3452,(R Z7494 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7821,(R u65 Z130 65)⟩,⟨Z975,(R Z5064 u102 102),Z975,Z975⟩,⟨Z1938,(R Z5943 u116 116),Z1938,Z1938⟩,⟨Z2878,(R Z6903 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z359,(R Z4238 u112 112),Z359,Z359⟩,⟨(R Z1176 u88 88),Z5239,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2135 u97 97),Z6143,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3094 u44 44),(R Z7088 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z562,Z4773,Z562,Z562⟩,⟨Z1392,(R Z5476 u102 102),Z1392,Z1392⟩,⟨Z2359,(R Z6507 u94 94),Z2359,Z2359⟩,⟨(R u127 Z3256 127),(R Z7280 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4918,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5736,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6737 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,(R Z7540 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z188,Z3832,Z188,Z188⟩,⟨Z999,(R Z5118 u102 102),Z999,Z999⟩,⟨Z2016,Z6015,Z2016,Z2016⟩,⟨(R u49 Z2930 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4454 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1197 22),Z5263,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6202,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u127 Z3152 127),(R Z7170 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4812,Z618,Z618⟩,⟨(R u90 Z1423 90),Z5500,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2384,Z6596,Z2384,Z2384⟩,⟨(R u63 Z3273 63),Z7336,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4961,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6763,Z2669,Z2669⟩,⟨Z3591,(R Z7563 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7717 u94 94),(R u1 Z36 1)⟩,⟨(R u22 Z876 22),Z5010,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5816 u102 102),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u22 Z2773 22),(R Z6835 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R u22 Z1079 22),(R Z5164 u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2044,Z6067,Z2044,Z2044⟩,⟨Z2997,(R Z7013 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z482 u26 26),Z4638,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1323 90),(R Z5308 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6318,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3203,(R (R Z7212 u88 88) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z693,Z4858,Z693,Z693⟩,⟨Z1452,Z5644,Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z6691 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z7441 u94 94) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7791 u116 116),Z88⟩,⟨Z952,Z5048,Z952,Z952⟩,⟨Z1912,(R Z5857 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z6883,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4034 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1095 22),Z5211,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2104,Z6108,Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R Z7039 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4751,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z5453,Z1364,Z1364⟩,⟨Z2347,(R Z6394 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7264,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4899 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1502 22),(R Z5717 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2545 49),(R Z6720 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R (R Z7509 u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3769,(R Z7830 u116 116),(R u36 Z150 36)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨(R Z1946 u34 34),Z5959,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2884,Z6909,Z2884,Z2884⟩⟩,⟨⟨Z375,Z4322,Z375,Z375⟩,⟨Z1181,Z5244,Z1181,Z1181⟩,⟨Z2146,Z6155,Z2146,Z2146⟩,⟨(R u108 Z3107 108),(R Z7093 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z586,Z4782,Z586,Z586⟩,⟨Z1400,(R Z5480 u102 102),Z1400,Z1400⟩,⟨Z2363,(R Z6528 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z7288,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4924,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5742,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6748,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7545 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3849,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5137,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2028,Z6022,Z2028,Z2028⟩,⟨(R u113 Z2952 113),(R Z6955 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4498 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨Z2181,Z6220,Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R Z7177 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4835,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1427,(R Z5505 u112 112),Z1427,Z1427⟩,⟨(R (R Z2398 u102 102) u112 112),Z6616,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7380 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4965,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5795 u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6776 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R Z7567 u94 94),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26176 ok26176)
